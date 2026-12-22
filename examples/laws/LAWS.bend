# What a law can say. None of these has a proof in Bend.

import Base
import ./kernel.bend as K

# A law can use functions that the program does not have.
def begins(slot: K.Slot) -> Nat:
  match slot:
    case K.Slot{start, stop}:
      start

def ends(slot: K.Slot) -> Nat:
  match slot:
    case K.Slot{start, stop}:
      stop

# A condition can have a name.
def Real(slot: K.Slot) -> Type:
  {Nat.is_lt(begins(slot), ends(slot)) == True{} : Bool}

# It does not matter which booking was first.
law clash_both_ways:
  for one: K.Slot
  for two: K.Slot
  {K.clash(one, two) == K.clash(two, one) : Bool}

# Nobody can book the same hours twice.
law clash_same:
  for slot: K.Slot
  for real: Real(slot)
  {K.clash(slot, slot) == True{} : Bool}

# But the next one can start when this one ends, or later.
law no_clash_after:
  for one: K.Slot
  for two: K.Slot
  for after: {begins(two) == ends(one) : Nat} | {Nat.is_lt(ends(one), begins(two)) == True{} : Bool}
  {K.clash(one, two) == False{} : Bool}

# Bookings that do not clash start at different hours.
law no_clash_differs:
  for one: K.Slot
  for two: K.Slot
  for real: Real(one) & Real(two)
  for apart: {K.clash(one, two) == False{} : Bool}
  {begins(one) != begins(two) : Nat}

# A value can bring its own condition.
type Booking is Data:
  Booking{start: Nat, stop: Nat, -real: Real(K.Slot{start, stop})}

def slot_of(booking: Booking) -> K.Slot:
  match booking:
    case Booking{start, stop, real}:
      K.Slot{start, stop}

law booking_has_hours:
  for booking: Booking
  {K.hours(slot_of(booking)) != 0n : Nat}
