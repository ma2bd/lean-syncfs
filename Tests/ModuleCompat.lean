module

public import SyncFs

public section

namespace Tests

/-- Verifies `SyncFs` can be cleanly imported and used from a Lean 4.36 `module` consumer. -/
def moduleConsumerRoundtrip (path : System.FilePath) (payload : ByteArray) : IO ByteArray := do
  SyncFs.atomicWriteFile path payload .full
  let f ← SyncFs.SyncFile.openReadWrite path
  try
    let sz ← f.size
    let out ← f.pread 0 sz.toUSize
    f.syncData .barrier
    return out
  finally
    f.close

end Tests
