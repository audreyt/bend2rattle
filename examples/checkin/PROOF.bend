import Base
import ./kernel.bend as K
import ./LAWS.bend as L

# Two facts about `and`, and the case analysis behind the first law.

law and_last_false:
  for a: Bool
  for b: Bool
  {Bool.and(a, Bool.and(b, False{})) == False{} : Bool}

def and_last_false(a, b):
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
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
  for +x: K.Slot
  for +s: K.Slot
  for q: Bool
  for +t: K.Slot
  for u: Bool
  {K.implies(Bool.and(Bool.and(p, Bool.and(K.same_slot(x, s), q)),
    Bool.and(p, Bool.and(K.same_slot(x, t), u))), K.same_slot(s, t)) == True{} : Bool}

def one_slot(p, x, s, q, t, u):
  match p:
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

def L.one_report_one_slot(r, a, p, minute, s, t, now, later):
  one_slot(Bool.and(K.is_safe(r), K.may_speak(a, p)), K.slot_of(minute), s,
    Nat.is_le(minute, now), t, Nat.is_le(minute, later))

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

def L.first_can_answer_for_themselves(minute, slot, now, right_slot, arrived):
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.second_can_answer_for_themselves(minute, slot, now, right_slot, arrived):
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.helper_can_answer_for_first(minute, slot, now, right_slot, arrived):
  %Equal.sym(Bool, K.same_slot(K.slot_of(minute), slot), True{}, right_slot) : {Bool.and(_,
    Nat.is_le(minute, now)) == True{} : Bool}
  arrived

def L.future_report_never_counts(r, a, p, minute, s, now, e):
  %Equal.sym(Bool, Nat.is_le(minute, now), False{}, e) : {Bool.and(Bool.and(K.is_safe(r), K.may_speak(a, p)),
    Bool.and(K.same_slot(K.slot_of(minute), s), _)) == False{} : Bool}
  and_last_false(Bool.and(K.is_safe(r), K.may_speak(a, p)),
    K.same_slot(K.slot_of(minute), s))

def L.unclear_never_counts(a, p, minute, s, now):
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

def L.first_cannot_answer_for_second(r, minute, s, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.second_cannot_answer_for_first(r, minute, s, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.helper_cannot_answer_for_second(r, minute, s, now):
  match r:
    case K.Safe{}:
      {==}
    case K.Unclear{}:
      {==}

def L.stranger_never_counts(r, p, minute, s, now):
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
