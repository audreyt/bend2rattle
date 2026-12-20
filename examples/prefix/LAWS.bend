import Base
import ./kernel.bend as K

law prefix_result:
  for s: String
  for p: String
  {K.begins(s, p) == String.starts_with(s, p) : Bool}

law empty_prefix:
  for s: String
  {K.begins(s, "") == True{} : Bool}

law exact:
  {K.begins("ab", "ab") == True{} : Bool}

law too_long:
  {K.begins("ab", "abc") == False{} : Bool}

law suffix_only:
  {K.begins("abc", "bc") == False{} : Bool}

law marked_tail:
  {K.marked("水🦀\n\0後") == True{} : Bool}

law past_nul:
  {K.fits("ab\0x") == False{} : Bool}

law escaped_text:
  {K.literal() == False{} : Bool}
