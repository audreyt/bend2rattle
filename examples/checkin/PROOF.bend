import Base
import ./kernel.bend as K
import ./LAWS.bend as L

# Small facts about `and`, and the case analysis behind one_report_one_slot.

law and_false_deep:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.and(a, Bool.and(b, Bool.and(c, False{}))) == False{} : Bool}

def and_false_deep(a, b, c):
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
        case False{}:
          {==}
        case True{}:
          match c:
            case False{}:
              {==}
            case True{}:
              {==}

law and_false:
  for a: Bool
  {Bool.and(a, False{}) == False{} : Bool}

def and_false(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law unclear_unless_both:
  for a: Bool
  {Bool.pick(K.Reading, Bool.and(a, False{}), K.Safe{}, K.Unclear{}) == K.Unclear{} : K.Reading}

def unclear_unless_both(a):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law and_middle_false:
  for a: Bool
  for b: Bool
  {Bool.and(Bool.and(a, False{}), b) == False{} : Bool}

def and_middle_false(a, b):
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

law silence_needs_both:
  for f: Bool
  for s: Bool
  {K.needed(K.ask(f, s)) == Bool.not(Bool.and(f, s)) : Bool}

def silence_needs_both(f, s):
  match f:
    case False{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}
    case True{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}

law one_slot:
  for +p: Bool
  for d: Bool
  for +x: K.Slot
  for +s: K.Slot
  for q: Bool
  for c: Bool
  for +t: K.Slot
  for u: Bool
  {K.implies(Bool.and(Bool.and(p, Bool.and(d, Bool.and(K.same_slot(x, s), q))),
    Bool.and(p, Bool.and(c, Bool.and(K.same_slot(x, t), u)))), K.same_slot(s, t)) == True{} : Bool}

def one_slot(p, d, x, s, q, c, t, u):
  match p:
    case False{}:
      {==}
    case True{}:
      match d:
        case False{}:
          {==}
        case True{}:
          match x:
            case K.Morning{}:
              match s:
                case K.Morning{}:
                  match q:
                    case False{}:
                      {==}
                    case True{}:
                      match c:
                        case False{}:
                          {==}
                        case True{}:
                          match t:
                            case K.Morning{}:
                              match u:
                                case False{}:
                                  {==}
                                case True{}:
                                  {==}
                            case K.Noon{}:
                              {==}
                            case K.Evening{}:
                              {==}
                            case K.Outside{}:
                              {==}
                case K.Noon{}:
                  {==}
                case K.Evening{}:
                  {==}
                case K.Outside{}:
                  {==}
            case K.Noon{}:
              match s:
                case K.Morning{}:
                  {==}
                case K.Noon{}:
                  match q:
                    case False{}:
                      {==}
                    case True{}:
                      match c:
                        case False{}:
                          {==}
                        case True{}:
                          match t:
                            case K.Morning{}:
                              {==}
                            case K.Noon{}:
                              match u:
                                case False{}:
                                  {==}
                                case True{}:
                                  {==}
                            case K.Evening{}:
                              {==}
                            case K.Outside{}:
                              {==}
                case K.Evening{}:
                  {==}
                case K.Outside{}:
                  {==}
            case K.Evening{}:
              match s:
                case K.Morning{}:
                  {==}
                case K.Noon{}:
                  {==}
                case K.Evening{}:
                  match q:
                    case False{}:
                      {==}
                    case True{}:
                      match c:
                        case False{}:
                          {==}
                        case True{}:
                          match t:
                            case K.Morning{}:
                              {==}
                            case K.Noon{}:
                              {==}
                            case K.Evening{}:
                              match u:
                                case False{}:
                                  {==}
                                case True{}:
                                  {==}
                            case K.Outside{}:
                              {==}
                case K.Outside{}:
                  {==}
            case K.Outside{}:
              {==}

# The table of slots, by its four questions, and one fact about their order: a
# minute that is not below a border is not below an earlier one either.
def table(a: Bool, b: Bool, c: Bool, d: Bool) -> K.Slot:
  Bool.pick(K.Slot, a, K.Outside{}, Bool.pick(K.Slot, b, K.Morning{},
    Bool.pick(K.Slot, c, K.Noon{}, Bool.pick(K.Slot, d, K.Evening{}, K.Outside{}))))

law not_below_smaller:
  for +n: Nat
  for +a: Nat
  for k: Nat
  for e: {Nat.is_lt(n, Nat.add(a, k)) == False{} : Bool}
  {Nat.is_lt(n, a) == False{} : Bool}

def not_below_smaller(n, a, k, e):
  match n a:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      e
    case 1n+m 0n:
      {==}
    case 1n+m 1n+b:
      not_below_smaller(m, b, k, e)

def L.one_report_one_slot(r, a, p, sent, minute, s, t, today, now, other_day, later):
  one_slot(Bool.and(K.is_safe(r), K.may_speak(a, p)), Nat.is_eq(sent, today),
    K.slot_of(minute), s, Nat.is_le(minute, now),
    Nat.is_eq(sent, other_day), t, Nat.is_le(minute, later))

def L.noon_reply_leaves_evening_open():
  {==}

def L.morning_report_counts():
  {==}

def L.noon_report_counts():
  {==}

def L.evening_report_counts():
  {==}

def L.confident_answer_is_safe(n, high_enough, possible):
  %Equal.sym(Bool, Nat.is_le(800n, n), True{}, high_enough) : {Bool.pick(K.Reading,
    Bool.and(_, Nat.is_le(n, 1000n)), K.Safe{}, K.Unclear{}) == K.Safe{} : K.Reading}
  %Equal.sym(Bool, Nat.is_le(n, 1000n), True{}, possible) : {Bool.pick(K.Reading,
    _, K.Safe{}, K.Unclear{}) == K.Safe{} : K.Reading}
  {==}

def L.first_can_answer_for_themselves(sent, minute, slot, today, now, same_day, right_slot, arrived):
  %Equal.sym(Bool, Nat.is_eq(sent, today), True{}, same_day) : {Bool.and(_,
    Bool.and(K.same_slot(K.slot_of(minute), slot), Nat.is_le(minute, now))) == True{} : Bool}
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.second_can_answer_for_themselves(sent, minute, slot, today, now, same_day, right_slot, arrived):
  %Equal.sym(Bool, Nat.is_eq(sent, today), True{}, same_day) : {Bool.and(_,
    Bool.and(K.same_slot(K.slot_of(minute), slot), Nat.is_le(minute, now))) == True{} : Bool}
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.helper_can_answer_for_first(sent, minute, slot, today, now, same_day, right_slot, arrived):
  %Equal.sym(Bool, Nat.is_eq(sent, today), True{}, same_day) : {Bool.and(_,
    Bool.and(K.same_slot(K.slot_of(minute), slot), Nat.is_le(minute, now))) == True{} : Bool}
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.future_report_never_counts(r, a, p, sent, minute, s, today, now, e):
  %Equal.sym(Bool, Nat.is_le(minute, now), False{}, e) : {Bool.and(Bool.and(K.is_safe(r), K.may_speak(a, p)),
    Bool.and(Nat.is_eq(sent, today), Bool.and(K.same_slot(K.slot_of(minute), s), _))) == False{} : Bool}
  and_false_deep(Bool.and(K.is_safe(r), K.may_speak(a, p)), Nat.is_eq(sent, today),
    K.same_slot(K.slot_of(minute), s))

def L.unclear_never_counts(a, p, sent, minute, s, today, now):
  {==}

def L.no_answer_is_unclear(n):
  {==}

def L.low_confidence_is_unclear(answered, n, e):
  match answered:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, Nat.is_le(800n, n), False{}, e) : {Bool.pick(K.Reading,
        Bool.and(_, Nat.is_le(n, 1000n)), K.Safe{}, K.Unclear{}) == K.Unclear{} : K.Reading}
      {==}

def L.first_cannot_answer_for_second(r, sent, minute, s, today, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.second_cannot_answer_for_first(r, sent, minute, s, today, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.helper_cannot_answer_for_second(r, sent, minute, s, today, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.stranger_never_counts(r, p, sent, minute, s, today, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.first_asked_exactly_when_missing(f, s):
  match f:
    case False{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}
    case True{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}

def L.second_asked_exactly_when_missing(f, s):
  match f:
    case False{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}
    case True{}:
      match s:
        case False{}:
          {==}
        case True{}:
          {==}

def L.disarmed_never_sends(tried, day, start, end, a):
  {==}

def L.second_attempt_never_sends(armed, day, start, end, a):
  match armed:
    case False{}:
      {==}
    case True{}:
      {==}

def L.before_window_never_sends(armed, tried, day, start, end, a, e):
  match armed:
    case False{}:
      {==}
    case True{}:
      match tried:
        case False{}:
          %Equal.sym(Bool, Nat.is_le(start, day), False{}, e) : {Bool.and(Bool.and(_, Nat.is_le(day, end)),
            K.needed(a)) == False{} : Bool}
          {==}
        case True{}:
          {==}

def L.after_window_never_sends(armed, tried, day, start, end, a, e):
  match armed:
    case False{}:
      {==}
    case True{}:
      match tried:
        case False{}:
          %Equal.sym(Bool, Nat.is_le(day, end), False{}, e) : {Bool.and(Bool.and(Nat.is_le(start, day), _),
            K.needed(a)) == False{} : Bool}
          and_middle_false(Nat.is_le(start, day), K.needed(a))
        case True{}:
          {==}

def L.missing_report_must_send(f, s, day, start, end, e1, e2):
  %Equal.sym(Bool, Nat.is_le(start, day), True{}, e1) : {Bool.and(Bool.and(_, Nat.is_le(day, end)),
    K.needed(K.ask(f, s))) == Bool.not(Bool.and(f, s)) : Bool}
  %Equal.sym(Bool, Nat.is_le(day, end), True{}, e2) : {Bool.and(_,
    K.needed(K.ask(f, s))) == Bool.not(Bool.and(f, s)) : Bool}
  silence_needs_both(f, s)

def L.report_from_another_day_never_counts(r, a, p, sent, minute, s, today, now, e):
  %Equal.sym(Bool, Nat.is_eq(sent, today), False{}, e) : {Bool.and(Bool.and(K.is_safe(r), K.may_speak(a, p)),
    Bool.and(_, Bool.and(K.same_slot(K.slot_of(minute), s), Nat.is_le(minute, now)))) == False{} : Bool}
  and_false(Bool.and(K.is_safe(r), K.may_speak(a, p)))

def L.impossible_probability_is_unclear(answered, n, e):
  match answered:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool, Nat.is_le(n, 1000n), False{}, e) : {Bool.pick(K.Reading,
        Bool.and(Nat.is_le(800n, n), _), K.Safe{}, K.Unclear{}) == K.Unclear{} : K.Reading}
      unclear_unless_both(Nat.is_le(800n, n))

def L.after_midnight_has_no_slot(minute, slot, e):
  %Equal.sym(Bool, Nat.is_lt(minute, 60n), True{}, e) : {K.same_slot(table(_, Nat.is_lt(minute, 540n),
    Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), slot) == False{} : Bool}
  {==}

def L.morning_is_0100_to_0859(minute, e1, e2):
  %Equal.sym(Bool, Nat.is_lt(minute, 60n), False{}, e1) : {K.same_slot(table(_, Nat.is_lt(minute, 540n),
    Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Morning{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 540n), True{}, e2) : {K.same_slot(table(False{}, _,
    Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Morning{}) == True{} : Bool}
  {==}

def L.noon_is_0900_to_1559(minute, e1, e2):
  %Equal.sym(Bool, Nat.is_lt(minute, 60n), False{}, not_below_smaller(minute, 60n, 480n, e1)) : {K.same_slot(
    table(_, Nat.is_lt(minute, 540n), Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Noon{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 540n), False{}, e1) : {K.same_slot(
    table(False{}, _, Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Noon{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 960n), True{}, e2) : {K.same_slot(
    table(False{}, False{}, _, Nat.is_lt(minute, 1440n)), K.Noon{}) == True{} : Bool}
  {==}

def L.evening_is_1600_to_2359(minute, e1, e2):
  %Equal.sym(Bool, Nat.is_lt(minute, 60n), False{}, not_below_smaller(minute, 60n, 900n, e1)) : {K.same_slot(
    table(_, Nat.is_lt(minute, 540n), Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Evening{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 540n), False{}, not_below_smaller(minute, 540n, 420n, e1)) : {K.same_slot(
    table(False{}, _, Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), K.Evening{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 960n), False{}, e1) : {K.same_slot(
    table(False{}, False{}, _, Nat.is_lt(minute, 1440n)), K.Evening{}) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 1440n), True{}, e2) : {K.same_slot(
    table(False{}, False{}, False{}, _), K.Evening{}) == True{} : Bool}
  {==}

def L.impossible_time_has_no_slot(minute, slot, e):
  %Equal.sym(Bool, Nat.is_lt(minute, 60n), False{}, not_below_smaller(minute, 60n, 1380n, e)) : {K.same_slot(
    table(_, Nat.is_lt(minute, 540n), Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), slot) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 540n), False{}, not_below_smaller(minute, 540n, 900n, e)) : {K.same_slot(
    table(False{}, _, Nat.is_lt(minute, 960n), Nat.is_lt(minute, 1440n)), slot) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 960n), False{}, not_below_smaller(minute, 960n, 480n, e)) : {K.same_slot(
    table(False{}, False{}, _, Nat.is_lt(minute, 1440n)), slot) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(minute, 1440n), False{}, e) : {K.same_slot(
    table(False{}, False{}, False{}, _), slot) == False{} : Bool}
  {==}
