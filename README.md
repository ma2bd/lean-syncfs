# `lean-syncfs`

[![CI](https://github.com/ma2bd/lean-syncfs/actions/workflows/ci.yml/badge.svg)](https://github.com/ma2bd/lean-syncfs/actions/workflows/ci.yml)
[![API Docs](https://github.com/ma2bd/lean-syncfs/actions/workflows/docs.yml/badge.svg)](https://ma2bd.github.io/lean-syncfs/)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)

Minimal, crash-safe POSIX file, WAL, and directory durability for **Lean 4.36.0**.

- **API Documentation (GitHub Pages):** <https://ma2bd.github.io/lean-syncfs/>

Lean 4's `Init.System.IO` exposes `IO.FS.Handle.flush` (`fflush(3)` to the OS page cache), not storage durability barriers (`fdatasync(2)`, macOS `F_FULLFSYNC`, or directory `fsync(2)`). `lean-syncfs` fills that exact gap with:

- **Zero Lean dependencies** beyond `Init` (no `Lean.*`, no `Std`, no `Mathlib`).
- **Zero external C library dependencies** — pure POSIX C11 (`c/syncfs.c`) + `<lean/lean.h>`, compiled and statically archived automatically by Lake via `extern_lib`.
- **ABI-safe opaque handle** (`SyncFile`) backed by a dedicated `lean_external_class` owning a raw POSIX `int fd` (never casting or inspecting Lean's internal `IO.FS.Handle`).
- **Zero-copy borrowed FFI** (`@& ByteArray`, `@& Array ByteArray`, `@& System.FilePath`) compatible with Lean 4.36 linear `ByteArray`s (`LEAN_ABORT_ON_NONLINEAR=1`), plus vectored `writev(2)` batching without concatenating chunks.
- **Compatible with both Lean 4.36 `module` and non-`module` consumers.**

---

## Platform Durability Semantics (Linux vs macOS)

| Operation | `SyncMode` | Linux | macOS (`__APPLE__`) |
|---|---|---|---|
| `SyncFile.syncData` / `writeAllAndSync` / `writevAllAndSync` | `.full` (default) | `fdatasync(2)` | `fcntl(fd, F_FULLFSYNC)` (fallback to `fsync(2)` **only** on `ENOTSUP`, `EINVAL`, `ENOTTY`) |
| `SyncFile.syncAll` / `syncFile` | `.full` (default) | `fsync(2)` | `fcntl(fd, F_FULLFSYNC)` (same fallback) |
| `syncDir` | `.full` (default) | `open(..., O_RDONLY \| O_DIRECTORY \| O_CLOEXEC)` → `fsync(2)` → `close(2)` | `open(..., O_RDONLY \| O_DIRECTORY \| O_CLOEXEC)` → `fcntl(fd, F_FULLFSYNC)` (same fallback) → `close(2)` |
| Any sync | `.barrier` | `fdatasync(2)` (`syncData`) / `fsync(2)` (`syncAll`, `syncFile`, `syncDir`) | `fcntl(fd, F_BARRIERFSYNC)` if defined (same fallback to `fsync(2)`), else `fsync(2)` *(ordering only — **not** power-loss durable on macOS)* |
| Any sync | `.none` | No-op (benchmarks / ephemeral tests only) | No-op (benchmarks / ephemeral tests only) |

### Why macOS uses `F_FULLFSYNC` by default

On macOS (APFS / NVMe), `fsync(2)` only flushes data to the drive's volatile write cache and does **not** guarantee survival across sudden power loss. `F_FULLFSYNC` issues a full drive cache flush. Fallback to `fsync(2)` occurs **only** when the underlying mount does not support `F_FULLFSYNC` (`ENOTSUP`, `EINVAL`, `ENOTTY`, e.g., virtual/tmpfs/NFS filesystems).

### Crash-Safe Atomic Replacement (`atomicWriteFile` / `atomicWriteFilev`)

1. Creates a unique temporary file `.syncfs.<pid>.<counter>.tmp` in the **same parent directory** as `target` using `O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC` (mode `0644`, subject to `umask`), retrying on `EEXIST`.
2. Writes all bytes (`writeAll` or vectored `writevAll`, retrying `EINTR` and partial writes and chunking batches safely below `IOV_MAX` and 2 GiB).
3. Calls `syncAll` on the temporary file descriptor.
4. Explicitly `close(2)`s the temporary file descriptor and checks the return value (surfacing delayed writeback errors such as `EIO` / `ENOSPC`).
5. Atomically `rename(2)`s the temporary file over `target`.
6. Calls `syncDir` on `target`'s parent directory so the directory entry update is durable.
7. On any error before `rename(2)` succeeds, closes the descriptor (if open) and `unlink(2)`s the temporary file while preserving the original `errno`.

---

## Known Caveats

1. **New WAL files require a one-time `syncDir`:**
   `SyncFile.openAppend` / `openCreateTrunc` / `openReadWrite` create a file if absent, but do not automatically sync the parent directory. For a brand-new WAL segment whose directory entry must survive a crash immediately, call `SyncFs.syncDir (path.parent.getD ".")` once after creating the file.
2. **Single-owner handle:**
   `SyncFile` is not internally mutex-locked (matching thread-per-core WAL usage). Do not issue concurrent operations on the same `SyncFile` handle from multiple threads without external synchronization.
3. **Explicit `close` recommended on write paths:**
   Although `SyncFile` closes its descriptor automatically in its GC finalizer if forgotten, finalizers cannot surface delayed writeback errors from `close(2)`. Prefer `SyncFile.close` or `SyncFile.withAppend` on durable write paths.
4. **No `EINTR` retry on `close(2)`:**
   Following POSIX/Linux semantics, `close(2)` is never retried on `EINTR` (retrying can close an unrelated descriptor reused by another thread). Explicit `SyncFile.close` marks the handle closed before calling `close(2)` and reports any `close(2)` error cleanly; subsequent `close` calls are idempotent no-ops and any other use-after-close returns `EBADF`.
5. **Treat `syncData`/`syncAll` `EIO` as fatal (Linux `errseq_t`):**
   On Linux (≥ 4.13), writeback errors are reported once per descriptor and cleared from the page cache—retrying `fsync`/`fdatasync` after an `EIO` can falsely return `0`. `lean-syncfs` never retries sync on `EIO`; callers should treat a failed durability barrier as fatal/unrecoverable.
6. **File permissions & symlinks on `atomicWriteFile`:**
   `atomicWriteFile` / `atomicWriteFilev` accept an optional `(fileMode : UInt32 := 0o644)` parameter—pass `fileMode := 0o600` when replacing secret files (keys, salts) so permissions are not widened. Per POSIX `rename(2)`, replacing a symlink replaces the symlink itself rather than writing through it.
7. **`pread` pre-allocation:**
   `SyncFile.pread f offset len` pre-allocates a `ByteArray` of capacity `len` (matching `IO.FS.Handle.read`), so avoid passing arbitrarily huge `len` values when reading small files.
8. **POSIX-only (Linux and macOS):**
   Windows is not targeted.

---

## Quick Usage

### WAL append hot path

```lean
import SyncFs

open SyncFs

def appendWalBatch (walPath : System.FilePath) (records : Array ByteArray) : IO Unit := do
  let f ← SyncFile.openAppend walPath
  -- Persist directory entry once after initial file creation:
  syncDir (walPath.parent.getD ".")
  try
    -- Zero-copy vectored writev(2) + fdatasync / F_FULLFSYNC:
    f.writevAllAndSync records
  finally
    f.close
```

### Crash-safe atomic config / snapshot replacement

```lean
import SyncFs

def saveSnapshot (path : System.FilePath) (header body : ByteArray) : IO Unit :=
  SyncFs.atomicWriteFilev path #[header, body]
```

### Optional inter-process directory locking

```lean
import SyncFs

def runDaemon (dataDir : System.FilePath) : IO Unit :=
  -- Acquires non-blocking exclusive flock(2) on `<dataDir>/LOCK` (never unlinked);
  -- automatically released on exit or process crash.
  SyncFs.withDirLock dataDir do
    ...
```

---

## Importing in Downstream Repos

`lean-syncfs` compiles and links `libsyncfs.a` automatically via Lake's `extern_lib` mechanism.

### `lakefile.toml`

Path dependency (local sibling checkout):

```toml
[[require]]
name = "lean-syncfs"
path = "../lean-syncfs"
```

Git dependency:

```toml
[[require]]
name = "lean-syncfs"
git = "https://github.com/ma2bd/lean-syncfs"
rev = "main"
```

### `lakefile.lean`

Path dependency:

```lean
require «lean-syncfs» from "../lean-syncfs"
```

Git dependency:

```lean
require «lean-syncfs» from git
  "https://github.com/ma2bd/lean-syncfs" @ "main"
```

Then import `SyncFs` in either a Lean 4.36 `module` (`public import SyncFs` / `import SyncFs`) or a non-`module` Lean file (`import SyncFs`).

---

## Building & Testing

```sh
lake build
lake test
LEAN_ABORT_ON_NONLINEAR=1 lake test
```

## Formal Durability Contract (`SyncFs.Spec`)

`lean-syncfs` ships an optional, zero-`sorry`, constructive (`propext` / `Quot.sound` only — zero `Classical.choice`) specification library under `SyncFs.Spec` (not imported by the `SyncFs` runtime module, so runtime binaries incur zero proof overhead):

- **[`SyncFs.Spec.Contract`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Contract.html):** Abstract crash-recovery contracts under `SyncMode.full` (`AtomicWriteCrashSafe`, `AtomicWriteDurable`, `AtomicWriteRollback`, `WalAppendCrashSafe`, `WalAppendDurable`, `WalTruncateCrashSafe`, `WalTruncateDurable`, `AtomicRenameCrashSafe`, `AtomicRenameDurable`) designed to be placed directly in the premises of downstream verified WAL, consensus, or KV recovery theorems. `WalAppendCrashSafe` models faithful POSIX unsynced-append semantics (previously synced prefix strictly intact, arbitrary dirty/zeroed tail), requiring checksum validation on replay.
- **[`SyncFs.Spec.PosixModel`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/PosixModel.html):** Adversarial POSIX page-cache + **per-directory** non-volatile disk crash model parameterized by `Platform` (`.linux`/`.macos`), `SyncFs.SyncMode` (`modeDurableOn`), and Linux `errseq_t` writeback poisoning (`ioError`), turning "`mode = .full`" and "never retry sync after `EIO`" into kernel-checked theorem premises — plus seven mechanized negative counterexamples proving that omitting `syncAll`, omitting `syncDir`, syncing the wrong directory, omitting initial WAL `syncDir`, omitting `syncAll` after `truncate`, using `.barrier` on macOS, or retrying `sync` after `EIO` breaks durability.
- **[`SyncFs.Spec.Chunking`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Chunking.html):** Byte-for-byte preservation, POSIX precondition safety (`1 ≤ iovcnt ≤ IOV_MAX`, non-empty slices, `totalBytes ≤ maxBytes`), and termination/non-vacuity existence proofs (`writevAllTrace_exists_for_schedule`) for batched vectored `writev(2)` splitting across arbitrary `EINTR` retries and partial writes.
- **[`SyncFs.Spec.Composition`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Composition.html):** End-to-end composition of `Chunking` with `PosixModel` for `atomicWriteFilev` and `writevAllAndSync` (including mid-`writev` crash safety), plus the multi-step `SyncTrace` refinement capstone (`syncTrace_refines_abstract`) across `atomicWriteFilev`, `writevAllAndSync`, `walTruncate`, and `atomicRename`, backed by constructive witness `syncTrace_nonvacuous`.

Run the programmatic axiom + runtime TCB allowlist audit and standalone kernel check locally:

```sh
lake env lean Tests/Audit.lean
lake env leanchecker SyncFs
lake env leanchecker SyncFs.Spec
```

## API Documentation (`doc-gen4` & GitHub Pages)

The API reference is automatically built with `doc-gen4` and published to GitHub Pages on every push to `main`:

- **Site index:** <https://ma2bd.github.io/lean-syncfs/>
- **Root module:** [`SyncFs`](https://ma2bd.github.io/lean-syncfs/SyncFs.html)
- **Types (`SyncMode`, `SyncFile`):** [`SyncFs.Types`](https://ma2bd.github.io/lean-syncfs/SyncFs/Types.html)
- **File & WAL operations:** [`SyncFs.File`](https://ma2bd.github.io/lean-syncfs/SyncFs/File.html)
- **Directory sync & atomic replacement:** [`SyncFs.Atomic`](https://ma2bd.github.io/lean-syncfs/SyncFs/Atomic.html)
- **Optional directory locking:** [`SyncFs.Lock`](https://ma2bd.github.io/lean-syncfs/SyncFs/Lock.html)
- **Formal contracts & proofs:** [`SyncFs.Spec`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec.html) ([`Contract`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Contract.html), [`PosixModel`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/PosixModel.html), [`Chunking`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Chunking.html), [`Composition`](https://ma2bd.github.io/lean-syncfs/SyncFs/Spec/Composition.html))

To build the documentation locally via the isolated [`docbuild/`](docbuild/lakefile.toml) project (keeping the main package free of external Lean dependencies):

```sh
cd docbuild
lake build SyncFs:docs
```

The generated static site is written to `docbuild/.lake/build/doc/`.

## Public API Overview

- `SyncFs.SyncMode` — `.full` (default), `.barrier`, `.none`
- `SyncFs.SyncFile`:
  - `openAppend`, `openReadWriteAppend`, `openCreateTrunc`, `openReadWrite`, `openReadOnly`
  - `writeAll`, `writevAll`, `syncData`, `syncAll`
  - `writeAllAndSync`, `writevAllAndSync`
  - `pread`, `pwriteAll`, `size`, `truncate`
  - `close`, `lock`, `tryLock`, `unlock`
  - `withAppend`, `withReadWriteAppend`, `withReadWrite`, `withCreateTrunc`, `withReadOnly`
- `SyncFs.syncFile`, `SyncFs.syncDir`
- `SyncFs.atomicRename`, `SyncFs.atomicWriteFile`, `SyncFs.atomicWriteFilev`
- `SyncFs.DirLock.{tryAcquire, acquire, acquireBlocking, release}`, `SyncFs.withDirLock`

## License

Dual-licensed under either of:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option (`MIT OR Apache-2.0`). Unless you explicitly state otherwise, any contribution
intentionally submitted for inclusion in this repository shall be dual-licensed as above, without
any additional terms or conditions.
