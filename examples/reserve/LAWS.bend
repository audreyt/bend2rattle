import Base
import ./finance.bend as K

# Even when the reserve is already short, spending cannot deepen the shortfall.
law monthly_spending_limit:
  for +balance: Nat
  for +reserve: Nat
  for bill: Nat
  {Nat.is_le(Nat.sub(balance, K.after_month(balance, reserve, bill)), Nat.sub(balance, reserve)) == True{} : Bool}

law no_new_funds:
  for +balance: Nat
  for reserve: Nat
  for first: Nat
  for second: Nat
  {Nat.is_le(K.after_two_months(balance, reserve, first, second), balance) == True{} : Bool}

# Skipping every bill would be safe but would buy no books.
law pays_both_when_funded:
  for +balance: Nat
  for +reserve: Nat
  for +first: Nat
  for +second: Nat
  for fits: {Nat.is_le(Nat.add(reserve, Nat.add(first, second)), balance) == True{} : Bool}
  {Nat.add(K.after_two_months(balance, reserve, first, second), Nat.add(first, second)) == balance : Nat}
