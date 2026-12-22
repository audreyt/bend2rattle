# What the check-in reminder promises.
#
# Read this file first. Each law is a claim about kernel.bend that holds for
# every input, not for a list of examples. PROOF.bend proves them all; the
# build fails if one becomes false.
#
# NOT promised here: that the language model reads a message correctly, that
# clocks and sender accounts are right, that the caller looks at every
# message, or that a sent reminder arrives. Tests and logs cover those.

import Base
import ./kernel.bend as K

# ---------------------------------------------------------------------------
# 1. One report answers one slot.
# ---------------------------------------------------------------------------

# If one message counts for two slots, they are the same slot. Without this,
# a reply to the noon reminder would silently cancel the evening one.
law one_report_one_slot:
  for reading: K.Reading
  for author: K.Author
  for person: K.Person
  for +minute: Nat
  for +slot: K.Slot
  for +other: K.Slot
  for now: Nat
  for later: Nat
  {K.implies(
    Bool.and(
      K.counts(reading, author, person, minute, slot, now),
      K.counts(reading, author, person, minute, other, later)),
    K.same_slot(slot, other)) == True{} : Bool}

# 12:10 is a noon reply. It does not answer 20:00.
law noon_reply_leaves_evening_open:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 730n, K.Evening{}, 1200n) == False{} : Bool}

# 18:00 does answer 20:00. Nobody is asked again two hours later.
law early_evening_report_counts:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 1080n, K.Evening{}, 1200n) == True{} : Bool}

# A message from after the moment of checking cannot be used.
law future_report_never_counts:
  for reading: K.Reading
  for author: K.Author
  for person: K.Person
  for +minute: Nat
  for slot: K.Slot
  for +now: Nat
  for from_later: {Nat.is_le(minute, now) == False{} : Bool}
  {K.counts(reading, author, person, minute, slot, now) == False{} : Bool}

# ---------------------------------------------------------------------------
# 2. Doubt never cancels a reminder.
# ---------------------------------------------------------------------------

# A greeting, a wish, an emoji or an uncertain reading: the reminder stays,
# whoever wrote it and whenever it arrived.
law unclear_never_counts:
  for author: K.Author
  for person: K.Person
  for minute: Nat
  for slot: K.Slot
  for now: Nat
  {K.counts(K.Unclear{}, author, person, minute, slot, now) == False{} : Bool}

# If the model is offline, late or malformed, the message is unclear.
law no_answer_is_unclear:
  for thousandths: Nat
  {K.read(False{}, thousandths) == K.Unclear{} : K.Reading}

# So is any answer below 0.800.
law low_confidence_is_unclear:
  for answered: Bool
  for +thousandths: Nat
  for too_low: {Nat.is_le(800n, thousandths) == False{} : Bool}
  {K.read(answered, thousandths) == K.Unclear{} : K.Reading}

# ---------------------------------------------------------------------------
# 3. Nobody answers for somebody else, with one named exception.
# ---------------------------------------------------------------------------

law first_cannot_answer_for_second:
  for reading: K.Reading
  for minute: Nat
  for slot: K.Slot
  for now: Nat
  {K.counts(reading, K.ByFirst{}, K.Second{}, minute, slot, now) == False{} : Bool}

law second_cannot_answer_for_first:
  for reading: K.Reading
  for minute: Nat
  for slot: K.Slot
  for now: Nat
  {K.counts(reading, K.BySecond{}, K.First{}, minute, slot, now) == False{} : Bool}

# The exception: the helper may vouch for the first person only.
law helper_cannot_answer_for_second:
  for reading: K.Reading
  for minute: Nat
  for slot: K.Slot
  for now: Nat
  {K.counts(reading, K.ByHelper{}, K.Second{}, minute, slot, now) == False{} : Bool}

law stranger_never_counts:
  for reading: K.Reading
  for person: K.Person
  for minute: Nat
  for slot: K.Slot
  for now: Nat
  {K.counts(reading, K.ByOther{}, person, minute, slot, now) == False{} : Bool}

# ---------------------------------------------------------------------------
# 4. Ask exactly the people who have not answered.
# ---------------------------------------------------------------------------

law first_asked_exactly_when_missing:
  for first_ok: Bool
  for second_ok: Bool
  {K.asks_first(K.ask(first_ok, second_ok)) == Bool.not(first_ok) : Bool}

law second_asked_exactly_when_missing:
  for first_ok: Bool
  for second_ok: Bool
  {K.asks_second(K.ask(first_ok, second_ok)) == Bool.not(second_ok) : Bool}

# ---------------------------------------------------------------------------
# 5. When a reminder may be sent, and when it must be.
# ---------------------------------------------------------------------------

law disarmed_never_sends:
  for tried: Bool
  for day: Nat
  for start: Nat
  for end: Nat
  for who: K.Ask
  {K.may_send(False{}, tried, day, start, end, who) == False{} : Bool}

# At most one attempt per slot, even if the first outcome is uncertain.
law second_attempt_never_sends:
  for armed: Bool
  for day: Nat
  for start: Nat
  for end: Nat
  for who: K.Ask
  {K.may_send(armed, True{}, day, start, end, who) == False{} : Bool}

law before_window_never_sends:
  for armed: Bool
  for tried: Bool
  for +day: Nat
  for +start: Nat
  for end: Nat
  for who: K.Ask
  for too_early: {Nat.is_le(start, day) == False{} : Bool}
  {K.may_send(armed, tried, day, start, end, who) == False{} : Bool}

law after_window_never_sends:
  for armed: Bool
  for tried: Bool
  for +day: Nat
  for start: Nat
  for +end: Nat
  for who: K.Ask
  for too_late: {Nat.is_le(day, end) == False{} : Bool}
  {K.may_send(armed, tried, day, start, end, who) == False{} : Bool}

# The safety half: armed, inside the window and not yet tried, a reminder is
# due unless both people have answered. Silence always needs two reports.
law missing_report_must_send:
  for first_ok: Bool
  for second_ok: Bool
  for +day: Nat
  for +start: Nat
  for +end: Nat
  for started: {Nat.is_le(start, day) == True{} : Bool}
  for not_over: {Nat.is_le(day, end) == True{} : Bool}
  {K.may_send(True{}, False{}, day, start, end, K.ask(first_ok, second_ok))
    == Bool.not(Bool.and(first_ok, second_ok)) : Bool}
