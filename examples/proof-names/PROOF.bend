import Base
import ./LAWS.bend as L

def L.empty_keeps_run(run):
  {==}

def L.character_flips_run(s, run):
  match s:
    case SNil{}: {==}
    case SCon{h, t}: {==}
