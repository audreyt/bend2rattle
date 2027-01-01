import Base
import ./kernel.bend as K

law seed:
  for +deposit: Nat
  {K.mint(deposit, 0n, 0n) == deposit : Nat}

law prior_rewards:
  {K.mint(8n, 33n, 32n) == 7n : Nat}

law insolvent:
  {K.mint(8n, 0n, 32n) == 0n : Nat}

law overburn:
  {K.redeem(33n, 35n, 32n) == 0n : Nat}

law payout:
  {K.redeem(8n, 35n, 32n) == 8n : Nat}

law remainder:
  {K.remaining(8n, 35n, 32n) == 27n : Nat}
