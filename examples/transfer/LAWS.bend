import Base
import ./kernel.bend as K

# A transfer neither makes money nor loses any.
law transfer_keeps_total:
  for +amount: Nat
  for +payer: Nat
  for +payee: Nat
  {K.sum(K.transfer(amount, payer, payee)) == Nat.add(payer, payee) : Nat}
