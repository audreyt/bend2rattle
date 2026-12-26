# Checked in the law proof file only when it has a large numeral.
def law_decimal_same(+s: String, +acc: Nat) -> {BS.digits(s, acc) == digits(s, acc) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, r}: law_decimal_same(r, Nat.add(Nat.mul(acc, 10n), Nat.sub(U32.to_nat(c), 48n)))

def law_decimal_value(+s: String, +n: Nat, h: {B.bin_to_nat(B.dec_to_bin(s)) == n : Nat}) -> {digits(s, 0n) == n : Nat}:
  %law_decimal_same(s, 0n) : {_ == n : Nat}
  %BS.decimal(s) : {_ == n : Nat}
  h

# Keep both coordinates as indices: checking the next certificate need not
# reduce the previous binary number to a (possibly enormous) unary Nat.
type LawBits<-n: Nat, -b: B.Bin> is Data:
  LawBits{-meaning: {B.bin_to_nat(b) == n : Nat}}

def law_add(+k: B.Bin, +a: B.Bin, +n: Nat, prev: {B.bin_to_nat(a) == n : Nat}) -> {B.bin_to_nat(B.bin_add(k, a)) == Nat.add(B.bin_to_nat(k), n) : Nat}:
  %prev : {B.bin_to_nat(B.bin_add(k, a)) == Nat.add(B.bin_to_nat(k), _) : Nat}
  BL.bin_to_nat_add(k, a)

def law_jump(+k: B.Bin, +a: B.Bin, +b: B.Bin, +n: Nat, +m: Nat, prev: LawBits<n, a>,
  step: {Nat.add(B.bin_to_nat(k), n) == m : Nat}, bits: {B.bin_add(k, a) == b : B.Bin}) -> LawBits<m, b>:
  match prev:
    case LawBits{h}:
      %bits : LawBits<m, _>
      %step : LawBits<_, B.bin_add(k, a)>
      LawBits{law_add(k, a, n, h)}

def law_entry(+s: String, +n: Nat, cert: LawBits<n, B.dec_to_bin(s)>) -> LawNat:
  match cert:
    case LawBits{h}: LawNat{s, n, law_decimal_value(s, n, h)}
