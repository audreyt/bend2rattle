import Base

# May a build change or remove a file that is already under --out? The caller
# handles absent files, links and directories. It reads these facts:
#   marker  the manifest says "binary", as 0.2.0 to 0.7.0 did for Wasm
#   legacy  0.1.0 wrote this text path, and its manifest had no digests
#   same    the bytes still have the digest in the manifest
def keep(marker: Bool, legacy: Bool, same: Bool) -> Bool:
  match marker:
    case True{}: True{}
    case False{}:
      match legacy:
        case True{}: False{}
        case False{}: Bool.not(same)

# A recorded file that this build does not write. True leaves it there.
def keep_stale(input: Bool, marker: Bool, legacy: Bool, same: Bool) -> Bool:
  Bool.or(input, keep(marker, legacy, same))

# A file that this build writes. True refuses the whole build.
def refuse_write(equal: Bool, recorded: Bool, input: Bool, marker: Bool, legacy: Bool, same: Bool) -> Bool:
  Bool.and(Bool.not(equal), Bool.or(Bool.not(recorded), keep_stale(input, marker, legacy, same)))
