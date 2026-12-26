import Base

# A community library buys books in whole units of currency. Pay this month's
# bill in full or skip it. A balance below the reserve has nothing to spend.
def after_month(+balance: Nat, reserve: Nat, +bill: Nat) -> Nat:
  available = Nat.sub(balance, reserve)
  Bool.pick(Nat, Nat.is_le(bill, available), Nat.sub(balance, bill), balance)

# Each month has its own bill. Only the money left carries over.
def after_two_months(balance: Nat, +reserve: Nat, first: Nat, second: Nat) -> Nat:
  carried = after_month(balance, reserve, first)
  after_month(carried, reserve, second)
