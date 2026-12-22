import Base

# Two people are asked, three times a day, to say that they are safe.
# A language model reads each message. This module decides what follows.
# It never sees text: only who wrote, when, and what the reader concluded.

# The day is divided so that each report has one slot:
#   01:00-08:59 Morning, asked at 06:00
#   09:00-15:59 Noon, asked at 12:00
#   16:00-23:59 Evening, asked at 20:00
#   00:00-00:59 Outside: too late for yesterday evening, too early for today
# A reply sent after its reminder, say at 20:10, belongs to that same slot. It
# does not count again for the next one.
type Slot is Data:
  Morning{}
  Noon{}
  Evening{}
  Outside{}

# "No", "maybe" and "no reply from the model" are one answer: Unclear.
type Reading is Data:
  Safe{}
  Unclear{}

type Person is Data:
  First{}
  Second{}

# Senders are identified by account, not by display name.
# The helper may vouch for the first person, and for nobody else.
type Author is Data:
  ByFirst{}
  BySecond{}
  ByHelper{}
  ByOther{}

type Ask is Data:
  Nobody{}
  OnlyFirst{}
  OnlySecond{}
  Both{}

def same_slot(x: Slot, y: Slot) -> Bool:
  match x:
    case Morning{}:
      match y:
        case Morning{}:
          True{}
        case Noon{}:
          False{}
        case Evening{}:
          False{}
        case Outside{}:
          False{}
    case Noon{}:
      match y:
        case Morning{}:
          False{}
        case Noon{}:
          True{}
        case Evening{}:
          False{}
        case Outside{}:
          False{}
    case Evening{}:
      match y:
        case Morning{}:
          False{}
        case Noon{}:
          False{}
        case Evening{}:
          True{}
        case Outside{}:
          False{}
    case Outside{}:
      False{}

# Minutes since midnight, on the day of the slot.
def slot_of(+minute: Nat) -> Slot:
  Bool.pick(Slot, Nat.is_lt(minute, 60n), Outside{},
    Bool.pick(Slot, Nat.is_lt(minute, 540n), Morning{},
      Bool.pick(Slot, Nat.is_lt(minute, 960n), Noon{},
        Bool.pick(Slot, Nat.is_lt(minute, 1440n), Evening{}, Outside{}))))

# `thousandths` is the probability that the person is safe, as the model gave
# it: 50 means "95% sure that this does not say so". It is not how sure the
# model is of its own answer; passing that would read a firm "no" as Safe.
def read(answered: Bool, +thousandths: Nat) -> Reading:
  Bool.pick(Reading,
    Bool.and(answered,
      Bool.and(Nat.is_le(800n, thousandths), Nat.is_le(thousandths, 1000n))),
    Safe{}, Unclear{})

def is_safe(reading: Reading) -> Bool:
  match reading:
    case Safe{}:
      True{}
    case Unclear{}:
      False{}

def may_speak(author: Author, person: Person) -> Bool:
  match author:
    case ByFirst{}:
      match person:
        case First{}:
          True{}
        case Second{}:
          False{}
    case BySecond{}:
      match person:
        case First{}:
          False{}
        case Second{}:
          True{}
    case ByHelper{}:
      match person:
        case First{}:
          True{}
        case Second{}:
          False{}
    case ByOther{}:
      False{}

# Does a message sent on day `sent` at `minute` answer `slot` for `person`,
# when we look on day `today` at minute `now`? Days are whole numbers.
def counts(reading: Reading, author: Author, person: Person, sent: Nat, +minute: Nat, slot: Slot, today: Nat, now: Nat) -> Bool:
  Bool.and(Bool.and(is_safe(reading), may_speak(author, person)),
    Bool.and(Nat.is_eq(sent, today),
      Bool.and(same_slot(slot_of(minute), slot), Nat.is_le(minute, now))))

def ask(first_ok: Bool, second_ok: Bool) -> Ask:
  match first_ok:
    case True{}:
      match second_ok:
        case True{}:
          Nobody{}
        case False{}:
          OnlySecond{}
    case False{}:
      match second_ok:
        case True{}:
          OnlyFirst{}
        case False{}:
          Both{}

def asks_first(a: Ask) -> Bool:
  match a:
    case Nobody{}:
      False{}
    case OnlyFirst{}:
      True{}
    case OnlySecond{}:
      False{}
    case Both{}:
      True{}

def asks_second(a: Ask) -> Bool:
  match a:
    case Nobody{}:
      False{}
    case OnlyFirst{}:
      False{}
    case OnlySecond{}:
      True{}
    case Both{}:
      True{}

def needed(a: Ask) -> Bool:
  match a:
    case Nobody{}:
      False{}
    case OnlyFirst{}:
      True{}
    case OnlySecond{}:
      True{}
    case Both{}:
      True{}

# The three dates are whole days, counted from any fixed day. The time of day
# is not checked here: the caller must ask at 06:00, 12:00 or 20:00.
# `tried` belongs to one slot of one day. The caller records it before sending,
# so an uncertain delivery is not repeated, and a crash in between loses one.
def may_send(armed: Bool, tried: Bool, +today: Nat, first_day: Nat, last_day: Nat, a: Ask) -> Bool:
  Bool.and(armed, Bool.and(Bool.not(tried),
    Bool.and(Bool.and(Nat.is_le(first_day, today), Nat.is_le(today, last_day)), needed(a))))

# Used only to state laws: "if p then q".
def implies(p: Bool, q: Bool) -> Bool:
  Bool.or(Bool.not(p), q)
