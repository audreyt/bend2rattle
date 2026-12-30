import Base
import ./targets.bend as P

law keep_three:
  {P.targets(True{}, True{}, True{}, False{}, 3n) == 3n : Nat}

law add_python:
  {P.targets(True{}, True{}, True{}, True{}, 4n) == 4n : Nat}

law no_replacement:
  {P.targets(True{}, True{}, False{}, True{}, 3n) == 0n : Nat}

law no_duplicate:
  {P.targets(True{}, True{}, True{}, True{}, 5n) == 0n : Nat}

law no_unknown:
  {P.targets(True{}, True{}, True{}, False{}, 4n) == 0n : Nat}
