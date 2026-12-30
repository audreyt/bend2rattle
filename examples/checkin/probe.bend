import Base
import ./kernel.bend as K

# It is 20:00 on day 7. The helper wrote "we are both safe" at `minute`, and
# the model put the chance that this says so at `thousandths`. The first
# person has answered. Is the second person still asked?
def second_still_asked(+minute: Nat, +thousandths: Nat) -> Bool:
  K.asks_second(K.ask(True{}, K.counts(K.read(True{}, thousandths),
    K.ByHelper{}, K.Second{}, 7n, minute, K.Evening{}, 7n, 1200n)))

# The same message, about the first person, whom the helper may vouch for.
def first_still_asked(+minute: Nat, +thousandths: Nat) -> Bool:
  K.asks_first(K.ask(K.counts(K.read(True{}, thousandths),
    K.ByHelper{}, K.First{}, 7n, minute, K.Evening{}, 7n, 1200n), True{}))
