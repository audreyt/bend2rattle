import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.marker_keeps_edits(legacy, same): {==}
def L.changed_bytes_stay(): {==}
def L.matching_bytes_may_change(): {==}
def L.old_text_still_retires(same): {==}
def L.inputs_stay(marker, legacy, same): {==}
def L.stale_files_follow_the_record(marker, legacy, same): {==}
def L.equal_bytes_never_refuse(recorded, input, marker, legacy, same): {==}
def L.unrecorded_files_stay(input, marker, legacy, same): {==}
def L.replacing_follows_removing(input, marker, legacy, same): {==}
