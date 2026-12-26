import Base
import ./batch.bend as B
import ./kernel.bend as K

law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
