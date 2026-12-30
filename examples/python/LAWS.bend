import Base
import ./kernel.bend as K

law keep_unicode:
  {K.greet("🐍") == "臺灣 🐍" : String}
