import Base
import ./kernel.bend as K

# Each of the 88 inputs of the three functions falls under exactly one law.

# A binary placeholder is never evidence of unchanged bytes.
law marker_keeps_edits:
  for +legacy: Bool
  for +same: Bool
  {K.keep(True{}, legacy, same) == True{} : Bool}

law changed_bytes_stay:
  {K.keep(False{}, False{}, False{}) == True{} : Bool}

law matching_bytes_may_change:
  {K.keep(False{}, False{}, True{}) == False{} : Bool}

# Only the enumerated 0.1.0 text paths are legacy.
law old_text_still_retires:
  for +same: Bool
  {K.keep(False{}, True{}, same) == False{} : Bool}

# No record gives away a file that the build reads.
law inputs_stay:
  for +marker: Bool
  for +legacy: Bool
  for +same: Bool
  {K.keep_stale(True{}, marker, legacy, same) == True{} : Bool}

# Otherwise the record decides, so an unchanged stale file still goes.
law stale_files_follow_the_record:
  for +marker: Bool
  for +legacy: Bool
  for +same: Bool
  {K.keep_stale(False{}, marker, legacy, same) == K.keep(marker, legacy, same) : Bool}

# This is how a marker becomes a digest: the build made the bytes that are there.
law equal_bytes_never_refuse:
  for +recorded: Bool
  for +input: Bool
  for +marker: Bool
  for +legacy: Bool
  for +same: Bool
  {K.refuse_write(True{}, recorded, input, marker, legacy, same) == False{} : Bool}

# A file that an earlier run kept is no longer in the manifest.
law unrecorded_files_stay:
  for +input: Bool
  for +marker: Bool
  for +legacy: Bool
  for +same: Bool
  {K.refuse_write(False{}, False{}, input, marker, legacy, same) == True{} : Bool}

# What a build may not remove it may not replace, and nothing more.
law replacing_follows_removing:
  for +input: Bool
  for +marker: Bool
  for +legacy: Bool
  for +same: Bool
  {K.refuse_write(False{}, True{}, input, marker, legacy, same) == K.keep_stale(input, marker, legacy, same) : Bool}
