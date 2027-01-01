import Base
import ./opcodes.bend as P

law push_data:
  {P.width(101n) == 7n : Nat}

law allow_store_memory:
  {P.width(82n) == 1n : Nat}

law no_storage:
  {P.width(85n) == 0n : Nat}

law no_call:
  {P.width(241n) == 0n : Nat}

law no_delegate:
  {P.width(244n) == 0n : Nat}

law no_destruction:
  {P.width(255n) == 0n : Nat}
