import Lake
open Lake DSL

package «lean-syncfs» where
  version := v!"0.1.0"
  description := "Minimal crash-safe POSIX file, WAL, and directory durability for Lean 4"
  homepage := "https://ma2bd.github.io/lean-syncfs/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["LICENSE-MIT", "LICENSE-APACHE"]
  keywords := #["posix", "ffi", "fsync", "fdatasync", "wal", "durability", "storage"]
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

target syncfs.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "syncfs.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "syncfs.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-std=c11", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  buildO oFile srcJob weakArgs traceArgs

@[default_target]
extern_lib libsyncfs pkg := do
  let ffiO ← syncfs.o.fetch
  let name := nameToStaticLib "syncfs"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

@[default_target]
lean_lib SyncFs where
  roots := #[`SyncFs, `SyncFs.Spec]

lean_lib Tests where
  roots := #[`Tests]

target c_fault_test.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "c_fault_test.o"
  let srcJob ← inputTextFile <| pkg.dir / "Tests" / "c_fault_test.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-std=c11", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  let depTrace := computeTrace (TextFilePath.mk (pkg.dir / "c" / "syncfs.c"))
  buildO oFile srcJob weakArgs traceArgs (extraDepTrace := depTrace)

@[test_driver]
lean_exe «syncfs-test» where
  root := `Tests.Main
  moreLinkObjs := #[c_fault_test.o]
