import Base
import ./kernel.bend as K

law angle:
  for text: String
  {K.decorate(K.Angle{}, text) == "<" ++ ("[" ++ text ++ "]") ++ ">" : String}

law corner:
  for text: String
  {K.decorate(K.Corner{}, text) == "「" ++ ("『" ++ text ++ "』") ++ "」" : String}
