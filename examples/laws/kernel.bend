import Base

# A room is booked from one hour until another.
type Slot is Data:
  Slot{start: Nat, stop: Nat}

def hours(slot: Slot) -> Nat:
  match slot:
    case Slot{start, stop}:
      Nat.sub(stop, start)

# Whether two bookings of the same room get in each other's way.
def clash(one: Slot, two: Slot) -> Bool:
  match one:
    case Slot{start, stop}:
      match two:
        case Slot{other_start, other_stop}:
          Bool.and(Nat.is_lt(start, other_stop), Nat.is_lt(other_start, stop))
