import Base
import ./opcodes.bend as P
import ./LAWS.bend as L

def L.push_data():
  {==}

def L.allow_store_memory():
  {==}

def L.no_storage():
  {==}

def L.no_call():
  {==}

def L.no_delegate():
  {==}

def L.no_destruction():
  {==}

def L.state_stores():
  {==}

def L.state_pays():
  {==}

def L.state_wide_push():
  {==}

def L.state_no_create():
  {==}

def L.state_no_delegate():
  {==}

def L.state_no_destruction():
  {==}

law apart:
  for +a: Nat
  for +b: Nat
  for +x: Bool
  {Bool.and(Nat.is_le(a, b), Bool.and(Nat.is_lt(b, a), x)) == False{} : Bool}

def apart(a, b, x):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      apart(p, q, x)

def L.payees_are_fixed(slot, people, fields):
  match slot:
    case 0n:
      {==}
    case 1n+p:
      apart(1n+p, people, Nat.is_le(1n+p, Nat.add(people, fields)))
