import Base
import ./batch.bend as B

def show_pair(balances: Nat & Nat) -> String:
  (a, b) = balances
  String.append(Nat.show(a), String.append(" ", Nat.show(b)))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(show_pair(B.batch(14n, 8192n)))
