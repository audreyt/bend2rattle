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

law state_stores:
  {P.state_width(85n) == 1n : Nat}

law state_pays:
  {P.state_width(241n) == 1n : Nat}

law state_wide_push:
  {P.state_width(110n) == 16n : Nat}

law state_no_create:
  {P.state_width(240n) == 0n : Nat}

law state_no_delegate:
  {P.state_width(244n) == 0n : Nat}

law state_no_destruction:
  {P.state_width(255n) == 0n : Nat}

# No instruction that may run can change who gets paid.
law payees_are_fixed:
  for +slot: Nat
  for +people: Nat
  for +fields: Nat
  {Bool.and(P.payee(slot, people), P.writable(slot, people, fields)) == False{} : Bool}
