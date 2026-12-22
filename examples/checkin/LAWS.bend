# What the check-in reminder promises.
#
# Read this file first. Each law is a claim about kernel.bend that holds for
# every input, not for a list of examples. PROOF.bend proves them all; the
# build fails if one becomes false.
#
# NOT promised here: that the language model reads a message correctly, that
# clocks and sender accounts are right, that the caller looks at every
# message and asks at the right time of day, that it keeps a separate `tried`
# for each slot of each day, or that a sent reminder arrives. With one `tried`
# for the whole period, the first reminder would silence all the others. Tests
# and logs cover those.
#
# A reminder can also be lost. If the program stops after it has recorded
# `tried` and before it has sent, nothing here sends that reminder later.
#
# By choice, bad news does not take back an earlier report. Somebody who says
# at 16:05 that all is well, and at 19:30 that it is not, still counts as safe
# at 20:00. Nothing here notices that. The people who read the chat have to.
#
# Times are minutes since midnight: 720 is 12:00.

import Base
import ./kernel.bend as K

# ---------------------------------------------------------------------------
# 1. A clear report counts.
#
# Without these, a program that ignored everybody would keep every other
# promise and go on reminding people who had answered.
# ---------------------------------------------------------------------------

# The model gave "this person says they are safe" a probability from 0.800 to
# 1.000. That is not the same as how sure it is of its own answer.
law confident_answer_is_safe:
  for +thousandths: Nat
  for high_enough: {Nat.is_le(800n, thousandths) == True{} : Bool}
  for possible: {Nat.is_le(thousandths, 1000n) == True{} : Bool}
  {K.read(True{}, thousandths) == K.Safe{} : K.Reading}

# Both people can answer for themselves, at any time that belongs to the slot.
law first_can_answer_for_themselves:
  for +sent: Nat
  for +minute: Nat
  for +slot: K.Slot
  for +today: Nat
  for +now: Nat
  for same_day: {Nat.is_eq(sent, today) == True{} : Bool}
  for right_slot: {K.same_slot(K.slot_of(minute), slot) == True{} : Bool}
  for arrived: {Nat.is_le(minute, now) == True{} : Bool}
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, sent, minute, slot, today, now) == True{} : Bool}

law second_can_answer_for_themselves:
  for +sent: Nat
  for +minute: Nat
  for +slot: K.Slot
  for +today: Nat
  for +now: Nat
  for same_day: {Nat.is_eq(sent, today) == True{} : Bool}
  for right_slot: {K.same_slot(K.slot_of(minute), slot) == True{} : Bool}
  for arrived: {Nat.is_le(minute, now) == True{} : Bool}
  {K.counts(K.Safe{}, K.BySecond{}, K.Second{}, sent, minute, slot, today, now) == True{} : Bool}

# The helper can vouch for the first person.
law helper_can_answer_for_first:
  for +sent: Nat
  for +minute: Nat
  for +slot: K.Slot
  for +today: Nat
  for +now: Nat
  for same_day: {Nat.is_eq(sent, today) == True{} : Bool}
  for right_slot: {K.same_slot(K.slot_of(minute), slot) == True{} : Bool}
  for arrived: {Nat.is_le(minute, now) == True{} : Bool}
  {K.counts(K.Safe{}, K.ByHelper{}, K.First{}, sent, minute, slot, today, now) == True{} : Bool}

# Each slot can be answered before its reminder: at 05:50, 11:50 and 18:00.
# Day 7 stands for any day.
law morning_report_counts:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 7n, 350n, K.Morning{}, 7n, 360n) == True{} : Bool}

law noon_report_counts:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 7n, 710n, K.Noon{}, 7n, 720n) == True{} : Bool}

law evening_report_counts:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 7n, 1080n, K.Evening{}, 7n, 1200n) == True{} : Bool}

# ---------------------------------------------------------------------------
# 2. One report answers one slot, on one day.
# ---------------------------------------------------------------------------

# Every minute has exactly the slot named here, with no gap in between.
# From 00:00 to 00:59 a message answers nothing, not even the evening before.
law after_midnight_has_no_slot:
  for +minute: Nat
  for slot: K.Slot
  for before_0100: {Nat.is_lt(minute, 60n) == True{} : Bool}
  {K.same_slot(K.slot_of(minute), slot) == False{} : Bool}

law morning_is_0100_to_0859:
  for +minute: Nat
  for from_0100: {Nat.is_lt(minute, 60n) == False{} : Bool}
  for before_0900: {Nat.is_lt(minute, 540n) == True{} : Bool}
  {K.same_slot(K.slot_of(minute), K.Morning{}) == True{} : Bool}

law noon_is_0900_to_1559:
  for +minute: Nat
  for +from_0900: {Nat.is_lt(minute, 540n) == False{} : Bool}
  for before_1600: {Nat.is_lt(minute, 960n) == True{} : Bool}
  {K.same_slot(K.slot_of(minute), K.Noon{}) == True{} : Bool}

law evening_is_1600_to_2359:
  for +minute: Nat
  for +from_1600: {Nat.is_lt(minute, 960n) == False{} : Bool}
  for before_2400: {Nat.is_lt(minute, 1440n) == True{} : Bool}
  {K.same_slot(K.slot_of(minute), K.Evening{}) == True{} : Bool}

# No day has a minute 1440. Such a time is a fault, and answers nothing.
law impossible_time_has_no_slot:
  for +minute: Nat
  for slot: K.Slot
  for +too_late: {Nat.is_lt(minute, 1440n) == False{} : Bool}
  {K.same_slot(K.slot_of(minute), slot) == False{} : Bool}

# If one message counts for two slots, they are the same slot. Without this,
# a reply to the noon reminder would silently cancel the evening one.
law one_report_one_slot:
  for reading: K.Reading
  for author: K.Author
  for person: K.Person
  for +sent: Nat
  for +minute: Nat
  for +slot: K.Slot
  for +other: K.Slot
  for today: Nat
  for now: Nat
  for other_day: Nat
  for later: Nat
  {K.implies(
    Bool.and(
      K.counts(reading, author, person, sent, minute, slot, today, now),
      K.counts(reading, author, person, sent, minute, other, other_day, later)),
    K.same_slot(slot, other)) == True{} : Bool}

# 12:10 is a noon reply. It does not answer 20:00.
law noon_reply_leaves_evening_open:
  {K.counts(K.Safe{}, K.ByFirst{}, K.First{}, 7n, 730n, K.Evening{}, 7n, 1200n) == False{} : Bool}

# Yesterday's report says nothing about today, at whatever hour it was sent.
law report_from_another_day_never_counts:
  for reading: K.Reading
  for author: K.Author
  for person: K.Person
  for +sent: Nat
  for +minute: Nat
  for slot: K.Slot
  for +today: Nat
  for now: Nat
  for another_day: {Nat.is_eq(sent, today) == False{} : Bool}
  {K.counts(reading, author, person, sent, minute, slot, today, now) == False{} : Bool}

# A message from after the moment of checking cannot be used.
law future_report_never_counts:
  for reading: K.Reading
  for author: K.Author
  for person: K.Person
  for sent: Nat
  for +minute: Nat
  for slot: K.Slot
  for today: Nat
  for +now: Nat
  for from_later: {Nat.is_le(minute, now) == False{} : Bool}
  {K.counts(reading, author, person, sent, minute, slot, today, now) == False{} : Bool}

# ---------------------------------------------------------------------------
# 3. Doubt never cancels a reminder.
# ---------------------------------------------------------------------------

# A greeting, a wish, an emoji or an uncertain reading: the reminder stays,
# whoever wrote it and whenever it arrived.
law unclear_never_counts:
  for author: K.Author
  for person: K.Person
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(K.Unclear{}, author, person, sent, minute, slot, today, now) == False{} : Bool}

# If the model is offline, late or malformed, the message is unclear.
law no_answer_is_unclear:
  for thousandths: Nat
  {K.read(False{}, thousandths) == K.Unclear{} : K.Reading}

# So is any answer below 0.800. An answer of 0.050 is a firm "not safe".
law low_confidence_is_unclear:
  for answered: Bool
  for +thousandths: Nat
  for too_low: {Nat.is_le(800n, thousandths) == False{} : Bool}
  {K.read(answered, thousandths) == K.Unclear{} : K.Reading}

# A probability above 1.000 is a fault, not a strong yes.
law impossible_probability_is_unclear:
  for answered: Bool
  for +thousandths: Nat
  for too_high: {Nat.is_le(thousandths, 1000n) == False{} : Bool}
  {K.read(answered, thousandths) == K.Unclear{} : K.Reading}

# ---------------------------------------------------------------------------
# 4. Nobody answers for somebody else, with one named exception.
# ---------------------------------------------------------------------------

law first_cannot_answer_for_second:
  for reading: K.Reading
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(reading, K.ByFirst{}, K.Second{}, sent, minute, slot, today, now) == False{} : Bool}

law second_cannot_answer_for_first:
  for reading: K.Reading
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(reading, K.BySecond{}, K.First{}, sent, minute, slot, today, now) == False{} : Bool}

# The exception: the helper may vouch for the first person only.
law helper_cannot_answer_for_second:
  for reading: K.Reading
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(reading, K.ByHelper{}, K.Second{}, sent, minute, slot, today, now) == False{} : Bool}

law stranger_never_counts:
  for reading: K.Reading
  for person: K.Person
  for sent: Nat
  for minute: Nat
  for slot: K.Slot
  for today: Nat
  for now: Nat
  {K.counts(reading, K.ByOther{}, person, sent, minute, slot, today, now) == False{} : Bool}

# ---------------------------------------------------------------------------
# 5. Ask exactly the people who have not answered.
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
# 6. When a reminder may be sent, and when it must be.
# ---------------------------------------------------------------------------

law disarmed_never_sends:
  for tried: Bool
  for today: Nat
  for first_day: Nat
  for last_day: Nat
  for who: K.Ask
  {K.may_send(False{}, tried, today, first_day, last_day, who) == False{} : Bool}

# At most one attempt per slot, even if the first outcome is uncertain.
law second_attempt_never_sends:
  for armed: Bool
  for today: Nat
  for first_day: Nat
  for last_day: Nat
  for who: K.Ask
  {K.may_send(armed, True{}, today, first_day, last_day, who) == False{} : Bool}

law before_window_never_sends:
  for armed: Bool
  for tried: Bool
  for +today: Nat
  for +first_day: Nat
  for last_day: Nat
  for who: K.Ask
  for too_early: {Nat.is_le(first_day, today) == False{} : Bool}
  {K.may_send(armed, tried, today, first_day, last_day, who) == False{} : Bool}

law after_window_never_sends:
  for armed: Bool
  for tried: Bool
  for +today: Nat
  for first_day: Nat
  for +last_day: Nat
  for who: K.Ask
  for too_late: {Nat.is_le(today, last_day) == False{} : Bool}
  {K.may_send(armed, tried, today, first_day, last_day, who) == False{} : Bool}

# The safety half: armed, inside the window and not yet tried, a reminder is
# due unless both people have answered. Silence always needs two reports.
law missing_report_must_send:
  for first_ok: Bool
  for second_ok: Bool
  for +today: Nat
  for +first_day: Nat
  for +last_day: Nat
  for started: {Nat.is_le(first_day, today) == True{} : Bool}
  for not_over: {Nat.is_le(today, last_day) == True{} : Bool}
  {K.may_send(True{}, False{}, today, first_day, last_day, K.ask(first_ok, second_ok))
    == Bool.not(Bool.and(first_ok, second_ok)) : Bool}
