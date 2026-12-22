import Base

# Base only declares some functions, and Bend's runtime has its own code for
# them. Runtime.X says here what that code does for X.

# Texts of floats
# ===============
#
# A decimal number is a list of digits, the lowest first, and a scale: the
# digits times 10^-scale. A float is given by its bits without the sign, so
# that the next float up has the next bits up.

# The inverse of F32.bits.
def F32.of_bits(a: U32) -> F32:
  match a:
    case U32{w}:
      F32{w}

# The digits of ds * by + carry, for a carry of one digit.
def F32.text.times(ds: List<&2, U32>, +by: U32, +carry: U32) -> List<&2, U32>:
  match ds:
    case Nil{}:
      Bool.pick(List<&2, U32>, U32.is_eq(carry, 0), Nil{}, [carry])
    case +d <> t:
      +n = (d * by + carry : U32)
      (n % 10 : U32) <> F32.text.times(t, by, (n / 10 : U32))

# The digits of ds * by^k.
def F32.text.power(k: Nat, +by: U32, ds: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      ds
    case 1n+p:
      F32.text.power(p, by, F32.text.times(ds, by, 0))

# The digits of n. A U32 has at most ten.
def F32.text.whole(fuel: Nat, +n: U32) -> List<&2, U32>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+p:
      Bool.pick(List<&2, U32>, U32.is_eq(n, 0), Nil{}, (n % 10 : U32) <> F32.text.whole(p, (n / 10 : U32)))

def F32.text.zeros(k: Nat, ds: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      ds
    case 1n+p:
      0 <> F32.text.zeros(p, ds)

def F32.text.count(ds: List<&2, U32>, n: U32) -> U32:
  match ds:
    case Nil{}:
      n
    case _ <> t:
      F32.text.count(t, (n + 1 : U32))

# a - b, or 0 if that is negative.
def F32.text.minus(a: U32, b: U32) -> Nat:
  Nat.sub(U32.to_nat(a), U32.to_nat(b))

# Floats as decimal numbers
# -------------------------

def F32.text.mantissa(+b: U32) -> U32:
  ((b .&. 8388607) + Bool.pick(U32, U32.is_lt(b, 8388608), 0, 8388608) : U32)

def F32.text.exponent(+b: U32) -> U32:
  Bool.pick(U32, U32.is_lt(b, 8388608), 1, (b >> 23n : U32))

# The digits and the scale of m * 2^(e - bias). A half is five tenths.
def F32.text.digits(m: U32, +e: U32, +bias: U32) -> List<&2, U32>:
  F32.text.power(F32.text.minus(bias, e), 5, F32.text.power(F32.text.minus(e, bias), 2, F32.text.whole(10n, m)))

def F32.text.scale(+e: U32, +bias: U32) -> U32:
  Bool.pick(U32, U32.is_lt(e, bias), (bias - e : U32), 0)

def F32.text.cmp.then(high: Cmp, low: Cmp) -> Cmp:
  match high:
    case LT{}:
      LT{}
    case EQ{}:
      low
    case GT{}:
      GT{}

# Compare two whole numbers whose highest digits are not 0.
def F32.text.cmp(xs: List<&2, U32>, ys: List<&2, U32>) -> Cmp:
  match xs ys:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} _ <> _:
      LT{}
    case _ <> _ Nil{}:
      GT{}
    case x <> xt y <> yt:
      F32.text.cmp.then(F32.text.cmp(xt, yt), U32.cmp(x, y))

def F32.text.above.if(c: Cmp, odd: Bool) -> Bool:
  match c:
    case LT{}:
      False{}
    case EQ{}:
      odd
    case GT{}:
      True{}

# Whether a number rounds to a float above b. The border is half way to the
# next one, and a number on it goes to the even one of the two.
def F32.text.above(+b: U32, ds: List<&2, U32>, +scale: U32) -> Bool:
  +e = F32.text.exponent(b)
  +half = F32.text.scale(e, 151)
  F32.text.above.if(
    F32.text.cmp(
      F32.text.zeros(F32.text.minus(half, scale), ds),
      F32.text.zeros(F32.text.minus(scale, half), F32.text.digits((2 * F32.text.mantissa(b) + 1 : U32), e, 151))),
    U32.is_eq((b .&. 1 : U32), 1))

# Show
# ----

# Round away the k lowest digits, a half upwards, and put zeros there.
def F32.text.round(k: Nat, up: Bool, ds: List<&2, U32>) -> List<&2, U32>:
  match k ds:
    case 0n _:
      F32.text.times(ds, 1, Bool.pick(U32, up, 1, 0))
    case 1n+p Nil{}:
      Nil{}
    case 1n+p d <> t:
      0 <> F32.text.round(p, U32.is_ge(d, 5), t)

# Whether b, which is not 0, is the float nearest to a number.
def F32.text.reads_as(+b: U32, +ds: List<&2, U32>, +scale: U32) -> Bool:
  Bool.and(F32.text.above((b - 1 : U32), ds, scale), Bool.not(F32.text.above(b, ds, scale)))

# The number with the fewest digits that reads back as b. Nine always do.
def F32.text.shortest(more: Nat, found: Bool, +short: List<&2, U32>, +b: U32, +ds: List<&2, U32>, +scale: U32, +drop: Nat) -> List<&2, U32>:
  match more found:
    case 0n _:
      short
    case 1n+p True{}:
      short
    case 1n+p False{}:
      +next = F32.text.round(drop, False{}, ds)
      F32.text.shortest(p, F32.text.reads_as(b, next, scale), next, b, ds, scale, Nat.sub(drop, 1n))

def F32.text.chars(ds: List<&2, U32>, after: String) -> String:
  match ds:
    case Nil{}:
      after
    case d <> t:
      F32.text.chars(t, SCon{Chr{(d + 48 : U32)}, after})

def F32.text.point(fraction: String) -> String:
  match fraction:
    case SNil{}:
      ""
    case SCon{h, t}:
      SCon{'.', SCon{h, t}}

# Put a digit before a fraction, but no 0 at the end of it.
def F32.text.put(+d: U32, fraction: String) -> String:
  match fraction:
    case SNil{}:
      Bool.pick(String, U32.is_eq(d, 0), "", SCon{Chr{(d + 48 : U32)}, ""})
    case SCon{h, t}:
      SCon{Chr{(d + 48 : U32)}, SCon{h, t}}

def F32.text.fixed(scale: Nat, ds: List<&2, U32>, fraction: String) -> String:
  match scale ds:
    case 0n Nil{}:
      SCon{'0', F32.text.point(fraction)}
    case 0n d <> t:
      F32.text.chars(d <> t, F32.text.point(fraction))
    case 1n+p Nil{}:
      F32.text.fixed(p, Nil{}, F32.text.put(0, fraction))
    case 1n+p d <> t:
      F32.text.fixed(p, t, F32.text.put(d, fraction))

def F32.text.power_of_ten(+above: Bool, n: U32) -> String:
  SCon{'e', SCon{Bool.pick(Char, above, '+', '-'), F32.text.chars(F32.text.whole(10n, n), "")}}

# One digit, the point and the rest, for the digits from the highest down.
def F32.text.scientific(digits: String, exponent: String) -> String:
  match digits:
    case SNil{}:
      exponent
    case SCon{h, t}:
      SCon{h, String.append(F32.text.point(t), exponent)}

def F32.text.significant(ds: List<&2, U32>, after: String) -> String:
  match ds:
    case Nil{}:
      after
    case d <> t:
      F32.text.significant(t, F32.text.put(d, after))

# From 1e-6 up to 1e21 without an exponent, as JavaScript writes a number.
def F32.text.write.if(plain: Bool, ds: List<&2, U32>, +size: U32, +scale: U32) -> String:
  match plain:
    case True{}:
      F32.text.fixed(U32.to_nat(scale), ds, "")
    case False{}:
      F32.text.scientific(F32.text.significant(ds, ""),
        Bool.pick(String, U32.is_lt(scale, size),
          F32.text.power_of_ten(True{}, (size - scale - 1 : U32)),
          F32.text.power_of_ten(False{}, (scale - size + 1 : U32))))

# From 1e-6 up to 1e21 without an exponent, as JavaScript writes a number.
def F32.text.write(+ds: List<&2, U32>, +scale: U32) -> String:
  +size = F32.text.count(ds, 0)
  F32.text.write.if(Bool.and(U32.is_le(size, (scale + 21 : U32)), U32.is_lt(scale, (size + 6 : U32))), ds, size, scale)

def F32.text.finite(+b: U32) -> String:
  +e = F32.text.exponent(b)
  +ds = F32.text.digits(F32.text.mantissa(b), e, 150)
  +scale = F32.text.scale(e, 150)
  F32.text.write(F32.text.shortest(9n, False{}, Nil{}, b, ds, scale, F32.text.minus(F32.text.count(ds, 0), 1)), scale)

def F32.text.magnitude(zero: Bool, infinite: Bool, +b: U32) -> String:
  match zero infinite:
    case True{} _:
      "0"
    case False{} True{}:
      "inf"
    case False{} False{}:
      F32.text.finite(b)

def F32.text.signed(nan: Bool, positive: Bool, +b: U32) -> String:
  match nan positive:
    case True{} _:
      "nan"
    case False{} True{}:
      F32.text.magnitude(U32.is_eq(b, 0), U32.is_eq(b, 2139095040), b)
    case False{} False{}:
      SCon{'-', F32.text.magnitude(U32.is_eq(b, 0), U32.is_eq(b, 2139095040), b)}

def Runtime.F32.show(a: F32) -> String:
  +bits = F32.bits(a)
  +b = (bits .&. 2147483647 : U32)
  F32.text.signed(U32.is_gt(b, 2139095040), U32.is_eq(b, bits), b)

# Read
# ----

# b, if a number rounds to it or to a float above it. None is above infinity.
def F32.text.raise(+b: U32, otherwise: U32, ds: List<&2, U32>, +scale: U32) -> U32:
  Bool.pick(U32, Bool.and(U32.is_le(b, 2139095040), F32.text.above((b - 1 : U32), ds, scale)), b, otherwise)

# The float nearest to a number, by its bits from the highest down.
def F32.text.nearest(k: Nat, +bit: U32, +found: U32, +ds: List<&2, U32>, +scale: U32) -> U32:
  match k:
    case 0n:
      found
    case 1n+p:
      F32.text.nearest(p, (bit / 2 : U32), F32.text.raise((found + bit : U32), found, ds, scale), ds, scale)

def F32.text.significand.put(+d: U32, high: List<&2, U32>) -> List<&2, U32>:
  match high:
    case Nil{}:
      Bool.pick(List<&2, U32>, U32.is_eq(d, 0), Nil{}, [d])
    case h <> t:
      d <> h <> t

# Drop the zeros above the highest digit.
def F32.text.significand(ds: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      Nil{}
    case d <> t:
      F32.text.significand.put(d, F32.text.significand(t))

# The digits times 10^-scale and 10^up or 10^-down. Beyond 1e39 it is infinite
# and below 1e-46 it is 0, so that only a short row of zeros is ever added.
def F32.text.value.if(small: Bool, large: Bool, ds: List<&2, U32>, +scale: U32, +up: U32, +down: U32) -> U32:
  match small large:
    case True{} _:
      0
    case False{} True{}:
      2139095040
    case False{} False{}:
      F32.text.nearest(31n, 1073741824, 0, F32.text.zeros(F32.text.minus(up, scale), ds),
        (U32.from_nat(F32.text.minus(scale, up)) + down : U32))

# The digits times 10^-scale and 10^up or 10^-down. Beyond 1e39 it is infinite
# and below 1e-46 it is 0, so that only a short row of zeros is ever added.
def F32.text.value(+ds: List<&2, U32>, +scale: U32, +up: U32, +down: U32) -> U32:
  +size = F32.text.count(ds, 0)
  +point = (2147483648 + size - scale + up - down : U32)
  F32.text.value.if(Bool.or(U32.is_eq(size, 0), U32.is_lt(point, 2147483603)), U32.is_gt(point, 2147483687), ds, scale, up, down)

def F32.text.done(ok: Bool, sign: U32, b: U32) -> Maybe<&2, F32>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{F32.of_bits((sign + b : U32))}

def F32.text.is_digit(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))

# Read digits with at most one point, and then perhaps an exponent: `e`, a sign
# if it is `first`, and digits. More than nine of those change nothing. `any`
# says whether the part being read has a digit yet.
def F32.text.read.number(s: String, valid: Bool, power: Bool, +first: Bool, +any: Bool, +dot: Bool, +below: Bool, +sign: U32, +ds: List<&2, U32>, +scale: U32, +n: U32) -> Maybe<&2, F32>:
  match s valid power:
    case _ False{} _:
      None{}
    case SNil{} True{} _:
      F32.text.done(any, sign,
        F32.text.value(F32.text.significand(ds), scale, Bool.pick(U32, below, 0, n), Bool.pick(U32, below, n, 0)))
    case SCon{Chr{+c}, t} True{} False{}:
      +digit = F32.text.is_digit(c)
      +point = Bool.and(U32.is_eq(c, 46), Bool.not(dot))
      +e = Bool.and(any, Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)))
      F32.text.read.number(t, Bool.or(digit, Bool.or(point, e)), e, e, Bool.and(Bool.or(any, digit), Bool.not(e)),
        Bool.or(dot, point), False{}, sign, Bool.pick(List<&2, U32>, digit, (c - 48 : U32) <> ds, ds),
        (scale + Bool.pick(U32, Bool.and(digit, dot), 1, 0) : U32), 0)
    case SCon{Chr{+c}, t} True{} True{}:
      +digit = F32.text.is_digit(c)
      +minus = Bool.and(first, U32.is_eq(c, 45))
      F32.text.read.number(t, Bool.or(digit, Bool.or(minus, Bool.and(first, U32.is_eq(c, 43)))), True{}, False{}, Bool.or(any, digit),
        dot, Bool.or(below, minus), sign, ds, scale,
        Bool.pick(U32, Bool.and(digit, U32.is_lt(n, 100000000)), (n * 10 + c - 48 : U32), n))

def F32.text.lower(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{+c}, t}:
      SCon{Chr{(c + Bool.pick(U32, Bool.and(U32.is_ge(c, 65), U32.is_le(c, 90)), 32, 0) : U32)}, F32.text.lower(t)}

def F32.text.read.word(nan: Bool, infinite: Bool, s: String, +sign: U32) -> Maybe<&2, F32>:
  match nan infinite:
    case True{} _:
      Some{F32.of_bits(2143289344)}
    case False{} True{}:
      Some{F32.of_bits((sign + 2139095040 : U32))}
    case False{} False{}:
      F32.text.read.number(s, True{}, False{}, False{}, False{}, False{}, False{}, sign, Nil{}, 0, 0)

def F32.text.read.unsigned(+s: String, +sign: U32) -> Maybe<&2, F32>:
  +word = F32.text.lower(s)
  F32.text.read.word(String.eq(word, "nan"), Bool.or(String.eq(word, "inf"), String.eq(word, "infinity")), s, sign)

def F32.text.read.sign(s: String) -> Maybe<&2, F32>:
  match s:
    case SNil{}:
      None{}
    case SCon{Chr{+c}, +t}:
      +minus = U32.is_eq(c, 45)
      F32.text.read.unsigned(Bool.pick(String, Bool.or(minus, U32.is_eq(c, 43)), t, SCon{Chr{c}, t}), Bool.pick(U32, minus, 2147483648, 0))

def F32.text.trim(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{+c}, +t}:
      Bool.pick(String, Bool.or(U32.is_eq(c, 32), Bool.and(U32.is_ge(c, 9), U32.is_le(c, 13))), F32.text.trim(t), SCon{Chr{c}, t})

def Runtime.F32.read(s: String) -> Maybe<&2, F32>:
  F32.text.read.sign(F32.text.trim(s))

# Atomics
# =======
#
# Each writes one slot of an array and returns the array with the old value.
# Here one thread runs at a time, so nothing can come between.

def Array.atomic.write(f: U32 -> U32 -> U32, r: Array<U32> & U32, +i: U32, v: U32) -> Array<U32> & U32:
  (a, +old) = r
  (Array.set(U32, a, i, f(old, v)), old)

def Runtime.Array.atomic.add(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.add, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.min(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.min, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.max(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.max, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.and(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.and, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.or(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.or, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.xor(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.write(U32.xor, Array.get(U32, a, i), i, v)

def Runtime.Array.atomic.exch(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.swap(U32, a, i, v)

def Array.atomic.replace(r: Array<U32> & U32, +i: U32, x: U32, v: U32) -> Array<U32> & U32:
  (a, +old) = r
  (Array.set(U32, a, i, Bool.pick(U32, U32.is_eq(old, x), v, old)), old)

# Write v only where x stands.
def Runtime.Array.atomic.cas(a: Array<U32>, +i: U32, +x: U32, +v: U32) -> Array<U32> & U32:
  Array.atomic.replace(Array.get(U32, a, i), i, x, v)

def Array.atomic.increase(r: Array<F32> & F32, +i: U32, v: F32) -> Array<F32> & F32:
  (a, +old) = r
  (Array.set(F32, a, i, F32.add(old, v)), old)

def Runtime.Array.atomic.fadd(a: Array<F32>, +i: U32, +v: F32) -> Array<F32> & F32:
  Array.atomic.increase(Array.get(F32, a, i), i, v)
