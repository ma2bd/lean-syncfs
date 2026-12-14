import SyncFs
import Tests.ModuleCompat

/-!
Comprehensive test suite for `lean-syncfs`.
Note: This root test file intentionally uses non-`module` syntax while importing
`Tests.ModuleCompat` (a Lean 4.36 `module`), exercising both consumer modes.
-/

open SyncFs

@[extern "syncfs_test_file_mode"]
private opaque testFileMode (path : @& System.FilePath) : IO UInt32

@[extern "syncfs_test_get_umask"]
private opaque testGetUmask : IO UInt32

@[extern "syncfs_test_chdir"]
private opaque testChdir (dir : @& System.FilePath) : IO Unit

@[extern "syncfs_run_c_fault_tests"]
private opaque runCFaultTests : IO Unit

private def fail (msg : String) : IO α :=
  throw <| IO.userError s!"FAIL: {msg}"

private def assertEq [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    fail s!"{label}: expected {repr expected}, got {repr actual}"

private def assertByteArrayEq (label : String) (actual expected : ByteArray) : IO Unit := do
  if actual.size != expected.size then
    fail s!"{label}: size mismatch (expected {expected.size}, got {actual.size})"
  for i in [:expected.size] do
    if actual.get! i != expected.get! i then
      fail s!"{label}: byte mismatch at offset {i} (expected {expected.get! i}, got {actual.get! i})"

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    fail s!"{label}: assertion failed"

private def expectError (label : String) (action : IO α) (check : IO.Error → Bool) : IO Unit := do
  try
    let _ ← action
    fail s!"{label}: expected IO.Error, but succeeded"
  catch e =>
    if !check e then
      fail s!"{label}: unexpected error variant: {e}"

private def mkPattern (n : Nat) (seed : UInt8 := 0) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let b : UInt8 := ((i * 31 + seed.toNat * 17 + 7) % 251).toUInt8
    ba := ba.push b
  return ba

private def listDirNames (dir : System.FilePath) : IO (Array String) := do
  let entries ← dir.readDir
  return entries.map (·.fileName)

private def testAppendAndMultiMiB (dir : System.FilePath) : IO Unit := do
  let path := dir / "append.wal"
  let empty := ByteArray.empty
  let small := "hello-syncfs-wal\n".toUTF8
  let largeSize := 3 * 1024 * 1024 + 137 -- > 3 MiB
  let large := mkPattern largeSize 3

  let f ← SyncFile.openAppend path
  -- Empty write + sync
  f.writeAllAndSync empty
  -- Small write + sync
  f.writeAllAndSync small
  -- Large multi-MiB write + sync
  f.writeAllAndSync large
  f.syncAll .full
  f.close

  -- Reopen and read back via IO.FS.readBinFile
  let readback ← IO.FS.readBinFile path
  let expected := small ++ large
  assertByteArrayEq "append readback" readback expected

  -- Reopen with openAppend and append more (confirm O_APPEND preserves existing bytes)
  let tail := "tail-record".toUTF8
  SyncFile.withAppend path fun f2 => do
    f2.writeAll tail
    f2.syncData .barrier

  let readback2 ← IO.FS.readBinFile path
  assertByteArrayEq "append second open" readback2 (expected ++ tail)

private def testWritev (dir : System.FilePath) : IO Unit := do
  let path := dir / "writev.wal"
  let f ← SyncFile.openCreateTrunc path

  -- 0 chunks
  f.writevAllAndSync #[]
  assertEq "writev 0 chunks size" (← f.size) 0

  -- Only empty chunks
  f.writevAllAndSync #[ByteArray.empty, ByteArray.empty, ByteArray.empty]
  assertEq "writev empty chunks size" (← f.size) 0

  -- Mixed empty and non-empty chunks
  let c1 := "alpha-".toUTF8
  let c2 := "beta-".toUTF8
  let c3 := "gamma".toUTF8
  f.writevAllAndSync #[ByteArray.empty, c1, ByteArray.empty, c2, c3, ByteArray.empty]
  let expectedMixed := c1 ++ c2 ++ c3
  assertEq "writev mixed size" (← f.size) expectedMixed.size.toUInt64
  f.close

  let readMixed ← IO.FS.readBinFile path
  assertByteArrayEq "writev mixed bytes" readMixed expectedMixed

  -- > IOV_MAX chunks (2,000 small chunks)
  let pathBig := dir / "writev_many.wal"
  let numChunks := 2000
  let mut chunks : Array ByteArray := Array.mkEmpty numChunks
  let mut expectedBig := ByteArray.emptyWithCapacity (numChunks * 16)
  for i in [:numChunks] do
    if i % 17 == 0 then
      chunks := chunks.push ByteArray.empty
    else
      let chunk := s!"rec-{i}|".toUTF8
      chunks := chunks.push chunk
      expectedBig := expectedBig ++ chunk

  let fBig ← SyncFile.openCreateTrunc pathBig
  fBig.writevAllAndSync chunks .full
  assertEq "writev >IOV_MAX size" (← fBig.size) expectedBig.size.toUInt64
  fBig.close

  let readBig ← IO.FS.readBinFile pathBig
  assertByteArrayEq "writev >IOV_MAX bytes" readBig expectedBig

private def testPositionedAndMetadata (dir : System.FilePath) : IO Unit := do
  let path := dir / "positioned.dat"
  let f ← SyncFile.openCreateTrunc path
  let initial := "0123456789abcdef".toUTF8
  f.writeAll initial
  assertEq "initial size" (← f.size) 16

  -- pread full, middle, partial EOF, past EOF, zero length
  assertByteArrayEq "pread full" (← f.pread 0 16) initial
  assertByteArrayEq "pread middle" (← f.pread 4 6) "456789".toUTF8
  assertByteArrayEq "pread partial EOF" (← f.pread 12 100) "cdef".toUTF8
  assertByteArrayEq "pread past EOF" (← f.pread 50 10) ByteArray.empty
  assertByteArrayEq "pread zero len" (← f.pread 4 0) ByteArray.empty

  -- pwriteAll in middle
  f.pwriteAll 4 "WXYZ".toUTF8
  assertByteArrayEq "after pwriteAll middle" (← f.pread 0 16) "0123WXYZ89abcdef".toUTF8

  -- pwriteAll extending file
  f.pwriteAll 16 "GHIJ".toUTF8
  assertEq "size after pwriteAll extend" (← f.size) 20
  assertByteArrayEq "bytes after pwriteAll extend" (← f.pread 0 20) "0123WXYZ89abcdefGHIJ".toUTF8

  -- truncate shrink
  f.truncate 8
  assertEq "size after truncate shrink" (← f.size) 8
  assertByteArrayEq "bytes after truncate shrink" (← f.pread 0 32) "0123WXYZ".toUTF8

  -- truncate extend (zero-filled)
  f.truncate 12
  assertEq "size after truncate extend" (← f.size) 12
  let extBytes ← f.pread 8 4
  assertByteArrayEq "zero-filled extension" extBytes (ByteArray.mk #[0, 0, 0, 0])

  f.syncAll .full
  f.close

  -- openReadWrite must NOT truncate
  let f2 ← SyncFile.openReadWrite path
  assertEq "openReadWrite preserves size" (← f2.size) 12
  assertByteArrayEq "openReadWrite preserves bytes" (← f2.pread 0 8) "0123WXYZ".toUTF8
  f2.close

  -- openCreateTrunc MUST truncate
  let f3 ← SyncFile.openCreateTrunc path
  assertEq "openCreateTrunc resets size" (← f3.size) 0
  f3.close

private def testSyncFileAndDir (dir : System.FilePath) : IO Unit := do
  let nested := dir / "sub1" / "sub2"
  IO.FS.createDirAll nested
  let fpath := nested / "data.bin"
  IO.FS.writeBinFile fpath "sync-me".toUTF8

  syncFile fpath .full
  syncFile fpath .barrier
  syncFile fpath .none

  syncDir nested .full
  syncDir nested .barrier
  syncDir nested .none

  -- Relative path "." and empty path "" (maps to ".")
  syncDir "." .full
  syncDir "" .full

  -- parent fallback check on relative filename
  let rel : System.FilePath := "just-a-name.txt"
  syncDir (rel.parent.getD ".") .full

private def testAtomicWriteAndRename (dir : System.FilePath) : IO Unit := do
  let sub := dir / "atomic"
  IO.FS.createDirAll sub

  let target := sub / "config.bin"
  let v1 := "version-1-payload".toUTF8
  let v2 := mkPattern 65536 9

  -- Initial creation via atomicWriteFile
  atomicWriteFile target v1 .full
  assertByteArrayEq "atomicWriteFile create" (← IO.FS.readBinFile target) v1

  -- Overwrite existing file via atomicWriteFile
  atomicWriteFile target v2 .full
  assertByteArrayEq "atomicWriteFile overwrite" (← IO.FS.readBinFile target) v2

  -- Verify no stray temp files remain
  let names1 ← listDirNames sub
  assertEq "no stray temps after atomicWriteFile" names1 #["config.bin"]

  -- Vectored atomicWriteFilev (initial + overwrite + > IOV_MAX chunks)
  let targetV := sub / "snapshot.bin"
  let mut chunks : Array ByteArray := #[]
  let mut expectedV := ByteArray.empty
  for i in [:1500] do
    let c := if i % 10 == 0 then ByteArray.empty else s!"vchunk-{i};".toUTF8
    chunks := chunks.push c
    expectedV := expectedV ++ c

  atomicWriteFilev targetV chunks .full
  assertByteArrayEq "atomicWriteFilev create" (← IO.FS.readBinFile targetV) expectedV

  let v3Chunks := #[ByteArray.empty, "compact-".toUTF8, "final".toUTF8]
  atomicWriteFilev targetV v3Chunks .barrier
  assertByteArrayEq "atomicWriteFilev overwrite" (← IO.FS.readBinFile targetV) "compact-final".toUTF8

  -- Verify no stray temp files remain
  let names2 ← listDirNames sub
  assertEq "only expected files in atomic dir" names2.size 2
  assertTrue "no .syncfs temp files left" (names2.all fun n => !n.startsWith ".syncfs.")

  -- Failed atomicWriteFile in nonexistent parent leaves no side effects
  let missingTarget := sub / "no-such-dir" / "file.bin"
  expectError "atomicWriteFile nonexistent parent"
    (atomicWriteFile missingTarget v1)
    fun | .noFileOrDirectory .. => true | _ => false

  -- Failed atomicWriteFile over existing directory leaves directory and sibling files intact
  let existingSubdir := sub / "subdir_target"
  IO.FS.createDirAll existingSubdir
  expectError "atomicWriteFile over existing dir"
    (atomicWriteFile existingSubdir v1)
    fun _ => true
  -- Confirm no stray temp file was leaked in `sub` after failed rename
  let namesAfterFail ← listDirNames sub
  assertTrue "no stray temp after failed rename"
    (namesAfterFail.all fun n => !n.startsWith ".syncfs.")
  -- Existing file untouched
  assertByteArrayEq "existing file untouched after unrelated failure"
    (← IO.FS.readBinFile target) v2

  -- atomicRename (create & replace)
  let src := sub / "stage.bin"
  let dst := sub / "live.bin"
  let stageData := "staged-raft-metadata".toUTF8
  atomicWriteFile src stageData .none
  atomicRename src dst .full
  assertByteArrayEq "atomicRename readback" (← IO.FS.readBinFile dst) stageData
  assertTrue "atomicRename removes src" (!(← src.pathExists))

  -- Replace existing dst via atomicRename
  let src2 := sub / "stage2.bin"
  let stageData2 := "staged-raft-metadata-v2".toUTF8
  atomicWriteFile src2 stageData2 .full
  atomicRename src2 dst .full
  assertByteArrayEq "atomicRename replace" (← IO.FS.readBinFile dst) stageData2

  -- Cross-directory atomicRename (syncs both dst parent and src parent)
  let dirA := sub / "dirA"
  let dirB := sub / "dirB"
  IO.FS.createDirAll dirA
  IO.FS.createDirAll dirB
  let crossSrc := dirA / "moved.bin"
  let crossDst := dirB / "arrived.bin"
  atomicWriteFile crossSrc "cross-dir-payload".toUTF8 .full
  atomicRename crossSrc crossDst .full
  assertByteArrayEq "cross-dir atomicRename readback" (← IO.FS.readBinFile crossDst) "cross-dir-payload".toUTF8
  assertTrue "cross-dir atomicRename removes src" (!(← crossSrc.pathExists))

  -- Trailing slash rejected immediately with EISDIR (no stray temp files)
  let trailingSlash : System.FilePath := s!"{existingSubdir}/"
  expectError "atomicWriteFile trailing slash EISDIR"
    (atomicWriteFile trailingSlash v1 .full)
    fun | .inappropriateType .. => true | _ => false
  let subNames ← listDirNames existingSubdir
  assertEq "no temp files created inside trailing-slash dir" subNames #[]

private def testCloseAndUseAfterClose (dir : System.FilePath) : IO Unit := do
  let path := dir / "close_test.dat"
  let f ← SyncFile.openCreateTrunc path
  f.writeAll "abc".toUTF8
  f.close
  -- Idempotent close (call multiple times)
  f.close
  f.close

  -- Every operation after close must return a clean IO.Error (not crash/UB)
  let isErr : IO.Error → Bool := fun _ => true
  expectError "writeAll after close" (f.writeAll "x".toUTF8) isErr
  expectError "writeAll empty after close" (f.writeAll ByteArray.empty) isErr
  expectError "writevAll after close" (f.writevAll #["x".toUTF8]) isErr
  expectError "writevAll empty after close" (f.writevAll #[]) isErr
  expectError "syncData after close" (f.syncData .full) isErr
  expectError "syncAll after close" (f.syncAll .full) isErr
  expectError "writeAllAndSync after close" (f.writeAllAndSync "x".toUTF8) isErr
  expectError "writevAllAndSync after close" (f.writevAllAndSync #["x".toUTF8]) isErr
  expectError "pread after close" (f.pread 0 4) isErr
  expectError "pread zero after close" (f.pread 0 0) isErr
  expectError "pwriteAll after close" (f.pwriteAll 0 "x".toUTF8) isErr
  expectError "size after close" f.size isErr
  expectError "truncate after close" (f.truncate 0) isErr
  expectError "lock after close" (f.lock true) isErr
  expectError "tryLock after close" (f.tryLock true) isErr
  expectError "unlock after close" f.unlock isErr

  -- withAppend closes even on exception
  expectError "withAppend exception propagation"
    (SyncFile.withAppend (α := Unit) path fun fh => do
      fh.writeAll "def".toUTF8
      throw <| IO.userError "boom")
    fun | .userError "boom" => true | _ => false
  assertByteArrayEq "withAppend wrote before throwing" (← IO.FS.readBinFile path) "abcdef".toUTF8

private def testFdLeakAndFinalizer (dir : System.FilePath) : IO Unit := do
  let path := dir / "fd_leak.dat"
  -- 2,500 explicit open/write/close cycles (far exceeds default macOS RLIMIT_NOFILE=256 and typical Linux 1024)
  for _ in [:2500] do
    let f ← SyncFile.openAppend path
    f.writeAll "x".toUTF8
    f.close

  let fCheck ← SyncFile.openReadWrite path
  assertEq "explicit close loop size" (← fCheck.size) 2500
  fCheck.close

  -- 2,500 open cycles relying purely on Lean's GC/RC finalizer (no explicit close)
  for _ in [:2500] do
    let f ← SyncFile.openReadWrite path
    let sz ← f.size
    if sz != 2500 then
      fail s!"unexpected size {sz} during finalizer test"

private def testErrors (dir : System.FilePath) : IO Unit := do
  -- ENOENT on openAppend in missing directory
  expectError "openAppend ENOENT"
    (SyncFile.openAppend (dir / "missing_dir" / "f.wal"))
    fun | .noFileOrDirectory .. => true | _ => false

  -- ENOENT on syncFile
  expectError "syncFile ENOENT"
    (syncFile (dir / "does_not_exist.wal"))
    fun | .noFileOrDirectory .. => true | _ => false

  -- ENOENT on syncDir
  expectError "syncDir ENOENT"
    (syncDir (dir / "does_not_exist_dir"))
    fun | .noFileOrDirectory .. => true | _ => false

  -- ENOENT on atomicRename from missing src
  expectError "atomicRename ENOENT"
    (atomicRename (dir / "no_src") (dir / "no_dst"))
    fun | .noFileOrDirectory .. => true | _ => false

  -- EISDIR on openAppend of an existing directory
  expectError "openAppend EISDIR"
    (SyncFile.openAppend dir)
    fun | .inappropriateType .. => true | _ => false

  -- ENOTDIR on syncDir of a regular file
  let regFile := dir / "regular.txt"
  IO.FS.writeBinFile regFile "file".toUTF8
  expectError "syncDir ENOTDIR"
    (syncDir regFile)
    fun | .inappropriateType .. => true | .invalidArgument .. => true | _ => false

  -- Embedded NUL byte in path -> EINVAL
  let nulPath : System.FilePath := s!"{dir}/bad\x00name"
  expectError "embedded NUL path EINVAL"
    (SyncFile.openAppend nulPath)
    fun | .invalidArgument .. => true | _ => false

private def testLinearity (dir : System.FilePath) : IO Unit := do
  -- Exercise borrowed `@& ByteArray` / `@& Array ByteArray` parameters with linear ByteArrays.
  -- Under LEAN_ABORT_ON_NONLINEAR=1, any accidental refcount increment on a borrowed
  -- ByteArray would abort the process when `buf := buf.push ...` runs afterward.
  let path := dir / "linear.wal"
  let f ← SyncFile.openCreateTrunc path

  let mut buf := ByteArray.emptyWithCapacity 64 |>.markLinear
  buf := buf.push 0x41
  buf := buf.push 0x42
  f.writeAll buf
  -- Mutate `buf` in-place after borrowed `writeAll`
  buf := buf.push 0x43
  f.writeAllAndSync buf .full
  buf := buf.push 0x44
  f.pwriteAll 0 buf
  f.close

  -- Mutate `buf` again and pass to `atomicWriteFile`
  let atomicPath := dir / "linear_atomic.bin"
  buf := buf.push 0x45
  atomicWriteFile atomicPath buf .full
  buf := buf.push 0x46
  assertEq "linear buffer final size" buf.size 6
  assertByteArrayEq "linear atomic file contents" (← IO.FS.readBinFile atomicPath) "ABCDE".toUTF8

  -- Exercise borrowed `@& Array ByteArray` with a linear array of chunks
  let vecPath := dir / "linear_vec.wal"
  let fv ← SyncFile.openCreateTrunc vecPath
  let mut chunks := (Array.mkEmpty (α := ByteArray) 4).markLinear
  chunks := chunks.push "one-".toUTF8
  fv.writevAll chunks
  chunks := chunks.push "two-".toUTF8
  fv.writevAllAndSync chunks .full
  fv.close

  let atomicVecPath := dir / "linear_vec_atomic.bin"
  chunks := chunks.push "three".toUTF8
  atomicWriteFilev atomicVecPath chunks .full
  chunks := chunks.push "!".toUTF8
  assertEq "linear chunks array final size" chunks.size 4
  assertByteArrayEq "linear atomicWriteFilev contents" (← IO.FS.readBinFile atomicVecPath) "one-two-three".toUTF8

private def testModuleCompat (dir : System.FilePath) : IO Unit := do
  let path := dir / "module_compat.bin"
  let payload := "from-lean-4.36-module-consumer".toUTF8
  let out ← Tests.moduleConsumerRoundtrip path payload
  assertByteArrayEq "module consumer roundtrip" out payload

private def testPermissionsAndSyncFileFallbacks (dir : System.FilePath) : IO Unit := do
  let sub := dir / "perms"
  IO.FS.createDirAll sub
  let um ← testGetUmask
  let expected600 : UInt32 := (0o600 : UInt32) &&& (~~~um)

  let pAppend := sub / "append_600.wal"
  let f1 ← SyncFile.openAppend pAppend 0o600
  f1.close
  assertEq "openAppend mode 0o600" (← testFileMode pAppend) expected600

  let pTrunc := sub / "trunc_600.wal"
  let f2 ← SyncFile.openCreateTrunc pTrunc 0o600
  f2.close
  assertEq "openCreateTrunc mode 0o600" (← testFileMode pTrunc) expected600

  let pRw := sub / "rw_600.wal"
  let f3 ← SyncFile.openReadWrite pRw 0o600
  f3.close
  assertEq "openReadWrite mode 0o600" (← testFileMode pRw) expected600

  -- atomicWriteFile & atomicWriteFilev with explicit 0o600 (secret key / salt preservation)
  let pSecret := sub / "secret.key"
  atomicWriteFile pSecret "secret-v1".toUTF8 .full 0o600
  assertEq "atomicWriteFile mode 0o600" (← testFileMode pSecret) expected600
  atomicWriteFilev pSecret #["secret-".toUTF8, "v2".toUTF8] .full 0o600
  assertEq "atomicWriteFilev mode 0o600" (← testFileMode pSecret) expected600
  assertByteArrayEq "atomicWriteFilev 0o600 bytes" (← IO.FS.readBinFile pSecret) "secret-v2".toUTF8

  -- syncFile on read-only (0o400) file
  let pRo := sub / "readonly.bin"
  IO.FS.writeBinFile pRo "ro-data".toUTF8
  IO.setAccessRights pRo { user := { read := true } }
  try
    syncFile pRo .full
    syncFile pRo .barrier
  finally
    IO.setAccessRights pRo { user := { read := true, write := true } }

  -- syncFile on write-only (0o200) file (exercises O_RDONLY EACCES fallback)
  let pWo := sub / "writeonly.bin"
  IO.FS.writeBinFile pWo "wo-data".toUTF8
  IO.setAccessRights pWo { user := { write := true } }
  try
    syncFile pWo .full
  finally
    IO.setAccessRights pWo { user := { read := true, write := true } }

private def testOffTOverflowAndEmptyPwrite (dir : System.FilePath) : IO Unit := do
  let path := dir / "overflow.dat"
  let f ← SyncFile.openCreateTrunc path
  try
    f.writeAll "hello".toUTF8
    -- Empty pwriteAll at valid offset is a clean no-op
    f.pwriteAll 0 ByteArray.empty
    assertByteArrayEq "empty pwriteAll preserves data" (← f.pread 0 10) "hello".toUTF8

    -- Offsets >= 2^63 overflow signed 64-bit off_t and must return EINVAL
    let hugeOff : UInt64 := (1 : UInt64) <<< 63
    let isInvalidArg : IO.Error → Bool := fun | .invalidArgument .. => true | _ => false
    expectError "pread off_t overflow" (f.pread hugeOff 16) isInvalidArg
    expectError "pwriteAll off_t overflow" (f.pwriteAll hugeOff "x".toUTF8) isInvalidArg
    expectError "pwriteAll empty off_t overflow" (f.pwriteAll hugeOff ByteArray.empty) isInvalidArg
    expectError "truncate off_t overflow" (f.truncate hugeOff) isInvalidArg
  finally
    f.close

private def testBareRelativePaths (dir : System.FilePath) : IO Unit := do
  let sub := dir / "rel_cwd"
  IO.FS.createDirAll sub
  let origCwd ← IO.currentDir
  testChdir sub
  try
    atomicWriteFile "bare.bin" "bare-payload".toUTF8 .full
    assertByteArrayEq "bare atomicWriteFile" (← IO.FS.readBinFile "bare.bin") "bare-payload".toUTF8

    atomicWriteFilev "bare_v.bin" #["bare-".toUTF8, "vec".toUTF8] .full
    assertByteArrayEq "bare atomicWriteFilev" (← IO.FS.readBinFile "bare_v.bin") "bare-vec".toUTF8

    atomicRename "bare.bin" "bare_renamed.bin" .full
    assertByteArrayEq "bare atomicRename" (← IO.FS.readBinFile "bare_renamed.bin") "bare-payload".toUTF8
    assertTrue "bare src removed" (!(← ("bare.bin" : System.FilePath).pathExists))

    let names ← listDirNames "."
    assertTrue "no stray temp files in bare cwd" (names.all fun n => !n.startsWith ".syncfs.")
  finally
    testChdir origCwd

private def testConcurrentAtomicWriters (dir : System.FilePath) : IO Unit := do
  let sub := dir / "concurrent"
  IO.FS.createDirAll sub
  let target := sub / "shared.bin"
  let payloadLen : Nat := 4096

  -- Every valid payload is 4096 copies of a single non-zero tag byte `tag`.
  -- Any torn/interleaved write would show a wrong size or mixed bytes.
  let mkUniform (tag : UInt8) : ByteArray := Id.run do
    let mut ba := ByteArray.emptyWithCapacity payloadLen
    for _ in [:payloadLen] do
      ba := ba.push tag
    return ba

  atomicWriteFile target (mkUniform 0xFF) .full

  let numWorkers := 6
  let itersPerWorker := 20
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]

  for w in [:numWorkers] do
    let t ← IO.asTask (prio := .dedicated) do
      for i in [:itersPerWorker] do
        let tag : UInt8 := ((w * itersPerWorker + i) % 250 + 1).toUInt8
        if i % 2 == 0 then
          atomicWriteFile target (mkUniform tag) .barrier
        else
          let half := payloadLen / 2
          let mut p1 := ByteArray.emptyWithCapacity half
          let mut p2 := ByteArray.emptyWithCapacity half
          for _ in [:half] do
            p1 := p1.push tag
            p2 := p2.push tag
          atomicWriteFilev target #[p1, p2] .barrier
    tasks := tasks.push t

  -- Concurrent reader verifying every observed snapshot is completely intact (never torn)
  let readerTask ← IO.asTask (prio := .dedicated) do
    for _ in [:120] do
      let data ← IO.FS.readBinFile target
      if data.size != payloadLen then
        fail s!"concurrent reader observed torn size {data.size} (expected {payloadLen})"
      let tag := data.get! 0
      if tag == 0 then
        fail "concurrent reader observed zero tag byte"
      for j in [:payloadLen] do
        if data.get! j != tag then
          fail s!"concurrent reader observed torn byte at {j}: {data.get! j} != {tag}"

  for t in tasks do
    IO.ofExcept t.get
  IO.ofExcept readerTask.get

  -- Final file intact and zero stray temp files left in directory
  let finalData ← IO.FS.readBinFile target
  assertEq "concurrent final size" finalData.size payloadLen
  let names ← listDirNames sub
  assertEq "zero stray temps after concurrent writers" names #["shared.bin"]

private def testReadWriteAppendAndReadOnly (dir : System.FilePath) : IO Unit := do
  let sub := dir / "rwa_ro"
  IO.FS.createDirAll sub
  let walPath := sub / "replay_then_append.wal"

  -- openReadOnly on nonexistent file MUST fail with ENOENT and NOT create the file
  expectError "openReadOnly ENOENT"
    (SyncFile.openReadOnly walPath)
    fun | .noFileOrDirectory .. => true | _ => false
  assertTrue "openReadOnly did not create missing file" (!(← walPath.pathExists))

  -- Seed initial WAL via withCreateTrunc
  SyncFile.withCreateTrunc walPath fun f => do
    f.writeAllAndSync "hdr|rec1|".toUTF8 .full

  -- Replay via pread and then append via writevAllAndSync on the SAME handle (openReadWriteAppend)
  SyncFile.withReadWriteAppend walPath fun f => do
    let sz ← f.size
    let existing ← f.pread 0 sz.toUSize
    assertByteArrayEq "withReadWriteAppend pread replay" existing "hdr|rec1|".toUTF8
    -- pwriteAll on O_APPEND handle MUST fail with EINVAL (Linux/macOS consistency)
    expectError "pwriteAll on openReadWriteAppend EINVAL"
      (f.pwriteAll 0 "BAD".toUTF8)
      fun | .invalidArgument .. => true | _ => false
    -- Appending writes to EOF, never overwriting offset 0
    f.writevAllAndSync #["rec2|".toUTF8, "rec3|".toUTF8] .full

  -- Verify via withReadOnly (reads succeed, writes fail cleanly)
  let readOut ← SyncFile.withReadOnly walPath fun f => do
    let sz ← f.size
    expectError "writeAll on openReadOnly fails" (f.writeAll "x".toUTF8) (fun _ => true)
    f.pread 0 sz.toUSize
  assertByteArrayEq "openReadWriteAppend preserved header and appended" readOut "hdr|rec1|rec2|rec3|".toUTF8

  -- pwriteAll on openAppend also fails with EINVAL
  SyncFile.withAppend walPath fun f => do
    expectError "pwriteAll on openAppend EINVAL"
      (f.pwriteAll 0 "BAD".toUTF8)
      fun | .invalidArgument .. => true | _ => false

  -- withReadWrite allows positioned pwriteAll without O_APPEND
  SyncFile.withReadWrite walPath fun f => do
    f.pwriteAll 0 "HDR".toUTF8
    f.syncData .full
  assertByteArrayEq "withReadWrite pwriteAll" (← IO.FS.readBinFile walPath) "HDR|rec1|rec2|rec3|".toUTF8

private def testDirLockAndFlock (dir : System.FilePath) : IO Unit := do
  let sub := dir / "locks"
  IO.FS.createDirAll sub

  -- Low-level shared vs exclusive flock on two independent SyncFile handles
  let fpath := sub / "data.wal"
  let f1 ← SyncFile.openReadWrite fpath
  let f2 ← SyncFile.openReadWrite fpath
  try
    assertEq "f1 shared lock" (← f1.tryLock (exclusive := false)) true
    assertEq "f2 shared lock compatible" (← f2.tryLock (exclusive := false)) true
    assertEq "f2 exclusive blocked by f1 shared" (← f2.tryLock (exclusive := true)) false
    f1.unlock
    assertEq "f2 exclusive succeeds after f1 unlock" (← f2.tryLock (exclusive := true)) true
    assertEq "f1 shared blocked by f2 exclusive" (← f1.tryLock (exclusive := false)) false
    f2.unlock
  finally
    f1.close
    f2.close

  -- DirLock non-blocking contention, idempotent release, and sentinel file preservation
  let some l1 ← DirLock.tryAcquire sub
    | fail "DirLock.tryAcquire unexpectedly returned none"
  assertEq "DirLock path" l1.path (sub / "LOCK")
  assertTrue "second tryAcquire returns none while locked" (← DirLock.tryAcquire sub).isNone
  expectError "DirLock.acquire fails fast while locked"
    (DirLock.acquire sub)
    (fun _ => true)

  -- Blocking acquire from a background task unblocks when l1 releases
  let waiter ← IO.asTask (prio := .dedicated) do
    let l2 ← DirLock.acquireBlocking sub
    l2.release
  IO.sleep 30
  l1.release
  l1.release -- idempotent release
  IO.ofExcept waiter.get

  -- Sentinel file MUST remain in directory (never unlinked!)
  assertTrue "LOCK sentinel preserved after release" (← (sub / "LOCK").pathExists)

  -- withDirLock: normal execution, nested contention fails, and exception propagation releases lock
  let v ← withDirLock sub do
    assertTrue "nested tryAcquire blocked inside withDirLock" (← DirLock.tryAcquire sub).isNone
    return (42 : Nat)
  assertEq "withDirLock return value" v 42

  expectError "withDirLock exception propagation"
    (withDirLock (α := Unit) sub do
      throw <| IO.userError "lock-body-boom")
    fun | .userError "lock-body-boom" => true | _ => false

  -- After exception, lock is cleanly released and immediately re-acquirable
  let some l3 ← DirLock.tryAcquire sub
    | fail "DirLock was not released after withDirLock exception"
  l3.release

private def testCFaultInjection (_dir : System.FilePath) : IO Unit :=
  runCFaultTests

def main : IO UInt32 := do
  let tmpBase : System.FilePath := "/tmp"
  let pid ← IO.Process.getPID
  let testDir := tmpBase / s!"lean-syncfs-test-{pid}"
  if ← testDir.pathExists then
    IO.FS.removeDirAll testDir
  IO.FS.createDirAll testDir

  try
    let tests : List (String × (System.FilePath → IO Unit)) := [
      ("append + multi-MiB + withAppend", testAppendAndMultiMiB),
      ("writevAllAndSync (0, empty, >IOV_MAX)", testWritev),
      ("pread / pwriteAll / size / truncate", testPositionedAndMetadata),
      ("syncFile / syncDir", testSyncFileAndDir),
      ("atomicWriteFile / atomicWriteFilev / atomicRename", testAtomicWriteAndRename),
      ("idempotent close + use-after-close", testCloseAndUseAfterClose),
      ("FD leak regression + GC finalizer (2500+ FDs)", testFdLeakAndFinalizer),
      ("error handling (ENOENT, EISDIR, ENOTDIR, NUL)", testErrors),
      ("borrowed ByteArray linearity", testLinearity),
      ("Lean 4.36 module consumer compatibility", testModuleCompat),
      ("explicit file permissions + syncFile RO/WO fallbacks", testPermissionsAndSyncFileFallbacks),
      ("off_t overflow rejection + empty pwriteAll", testOffTOverflowAndEmptyPwrite),
      ("bare relative paths ('.' parent dir)", testBareRelativePaths),
      ("concurrent atomicWriteFile/atomicWriteFilev contention", testConcurrentAtomicWriters),
      ("openReadWriteAppend / openReadOnly / pwrite O_APPEND guard / with* helpers", testReadWriteAppendAndReadOnly),
      ("DirLock / withDirLock / SyncFile flock (shared, exclusive, blocking)", testDirLockAndFlock),
      ("C syscall fault-injection (EINTR, partial write/writev, close, fallbacks, cleanup)", testCFaultInjection)
    ]

    for (name, fn) in tests do
      fn testDir
      IO.println s!"  [PASS] {name}"

    IO.println s!"All {tests.length} test groups passed."
    return 0
  finally
    if ← testDir.pathExists then
      IO.FS.removeDirAll testDir
