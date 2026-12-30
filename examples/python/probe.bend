import Base
import ./kernel.bend as K

def exact() -> Bool:
  String.eq(K.greet("🐍"), "臺灣 🐍")

def distinct() -> Bool:
  String.eq(K.greet(""), "臺灣 🐍")
