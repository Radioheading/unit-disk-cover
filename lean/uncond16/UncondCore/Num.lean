/-!
# Fixed point arithmetic with error bounds

All numbers are integers over `one = 2^48`. A `Ball` ⟨c,e⟩ encloses the reals x
with |x*2^48 - c| ≤ e. An `AF` is an affine form in three variables of [-1,1]
with an error term. Soundness of every operation is proved in `Uncond.Num`.
This file has no Mathlib import so that it can be compiled to native code.
-/
namespace Cert

def one : Int := 281474976710656

/-- Division by 2^48, rounded down. -/
@[inline] def sh (a : Int) : Int := a >>> 48

@[inline] def iabs (a : Int) : Int := if a < 0 then -a else a
@[inline] def pos (a : Int) : Int := if a < 0 then 0 else a

structure Ball where
  c : Int
  e : Int
deriving Inhabited, Repr

namespace Ball

@[inline] def ofInt (n : Int) : Ball := ⟨n * one, 0⟩
/-- p/q for q > 0. -/
@[inline] def rat (p : Int) (q : Nat) : Ball := ⟨p * one / q, 1⟩
@[inline] def add (a b : Ball) : Ball := ⟨a.c + b.c, a.e + b.e⟩
@[inline] def sub (a b : Ball) : Ball := ⟨a.c - b.c, a.e + b.e⟩
@[inline] def neg (a : Ball) : Ball := ⟨-a.c, a.e⟩
@[inline] def mul (a b : Ball) : Ball :=
  ⟨sh (a.c * b.c), sh ((iabs a.c + a.e) * b.e + iabs b.c * a.e) + 2⟩
@[inline] def scale (n : Int) (a : Ball) : Ball := ⟨n * a.c, iabs n * a.e⟩
/-- Division by a positive natural number. -/
@[inline] def divN (a : Ball) (n : Nat) : Ball := ⟨a.c / n, a.e / n + 2⟩
@[inline] def widen (a : Ball) (r : Int) : Ball := ⟨a.c, a.e + r⟩
@[inline] def lo (a : Ball) : Int := a.c - a.e
@[inline] def hi (a : Ball) : Int := a.c + a.e

/-- Square root of a nonnegative real. -/
def sqrt (a : Ball) : Ball :=
  let l : Int := Nat.sqrt ((a.lo * one).toNat)
  let h : Int := Nat.sqrt ((a.hi * one).toNat) + 1
  ⟨(l + h) / 2, h - l⟩

/-- Reciprocal. Only meaningful if 0 < lo. -/
def inv (a : Ball) : Ball :=
  let q := one * one / a.c
  ⟨q, one * one * a.e / (a.c * a.lo) + 2⟩

end Ball

/-- c + y ηy + s ηs + d ηd with error e. -/
structure AF where
  c : Int
  y : Int
  s : Int
  d : Int
  e : Int
deriving Inhabited, Repr

namespace AF

@[inline] def ofBall (a : Ball) : AF := ⟨a.c, 0, 0, 0, a.e⟩
@[inline] def rad (a : AF) : Int := iabs a.y + iabs a.s + iabs a.d
@[inline] def lo (a : AF) : Int := a.c - a.rad - a.e
@[inline] def hi (a : AF) : Int := a.c + a.rad + a.e
/-- Bound for the absolute value. -/
@[inline] def mag (a : AF) : Int := iabs a.c + a.rad + a.e
@[inline] def add (a b : AF) : AF := ⟨a.c + b.c, a.y + b.y, a.s + b.s, a.d + b.d, a.e + b.e⟩
@[inline] def sub (a b : AF) : AF := ⟨a.c - b.c, a.y - b.y, a.s - b.s, a.d - b.d, a.e + b.e⟩
@[inline] def addB (a : AF) (b : Ball) : AF := ⟨a.c + b.c, a.y, a.s, a.d, a.e + b.e⟩
@[inline] def addI (a : AF) (n : Int) : AF := ⟨a.c + n, a.y, a.s, a.d, a.e⟩
@[inline] def neg (a : AF) : AF := ⟨-a.c, -a.y, -a.s, -a.d, a.e⟩
/-- Add a quantity known to lie in [0,r]. -/
@[inline] def addUp (a : AF) (r : Int) : AF := ⟨a.c + r / 2, a.y, a.s, a.d, a.e + r / 2 + 1⟩
@[inline] def widen (a : AF) (r : Int) : AF := ⟨a.c, a.y, a.s, a.d, a.e + r⟩

@[inline] def mulB (a : AF) (k : Ball) : AF :=
  ⟨sh (a.c * k.c), sh (a.y * k.c), sh (a.s * k.c), sh (a.d * k.c),
    sh (iabs k.c * a.e + k.e * a.mag) + 5⟩

def mul (a b : AF) : AF :=
  let ra := a.rad
  let rb := b.rad
  ⟨sh (a.c * b.c), sh (a.c * b.y + b.c * a.y), sh (a.c * b.s + b.c * a.s),
    sh (a.c * b.d + b.c * a.d),
    sh (ra * rb + (iabs a.c + ra) * b.e + (iabs b.c + rb + b.e) * a.e) + 5⟩

/-- 1/x = q(1+δ) + δ²/x with δ = 1 - qx. Needs 0 < lo. -/
def inv (a : AF) : AF :=
  let q := one * one / a.c
  let t := (a.mulB ⟨q, 0⟩).neg.addI one
  let m := t.mag
  ((t.addI one).mulB ⟨q, 0⟩).addUp (m * m / a.lo + 1)

/-- √x = q + (x-q²)/(2q) - (√x-q)²/(2q). Needs 0 ≤ lo and 0 < q. -/
def sqrt (a : AF) (q : Int) : AF :=
  let t := a.addB ⟨-sh (q * q), 1⟩
  let m := t.mag
  let k : Ball := ⟨one * one / (2 * q), 1⟩
  ((t.mulB k).addI q).neg.addUp (m * m * one * one / (2 * q * q * q) + 1) |>.neg

/-- Largest value over the box at one corner. -/
@[inline] def corner (a : AF) (y s d : Bool) : Int :=
  a.c + (if y then a.y else -a.y) + (if s then a.s else -a.s) + (if d then a.d else -a.d) + a.e

end AF

/-! ## Sine and cosine of a fixed point number -/

/-- 2π up to one unit. -/
def twoPi : Int := 1768559438007110
def piB : Ball := ⟨884279719003555, 1⟩

structure CS where
  cos : Ball
  sin : Ball
deriving Inhabited

/-- Taylor sums of degree 14 at x with |x| ≤ 1/2. -/
def taylor (x : Ball) : CS :=
  let u := x.mul x
  let c := (Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub
    ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub
    (u.divN 132))).divN 90))).divN 56))).divN 30))).divN 12))).divN 2)
  let s := x.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub
    ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub ((u.mul ((Ball.ofInt 1).sub
    (u.divN 156))).divN 110))).divN 72))).divN 42))).divN 20))).divN 6))
  ⟨c.widen 1, s.widen 1⟩

@[inline] def CS.double (a : CS) : CS :=
  ⟨((a.cos.mul a.cos).scale 2).sub (Ball.ofInt 1), (a.sin.mul a.cos).scale 2⟩

/-- cos x and sin x. Any integer k would be sound in the reduction. -/
def cosSin (x : Ball) : CS :=
  let k := (x.c + twoPi / 2) / twoPi
  let r : Ball := ⟨x.c - k * twoPi, x.e + iabs k⟩
  if iabs r.c + r.e ≤ 4 * one then
    (taylor (r.divN 8)).double.double.double
  else ⟨⟨0, one⟩, ⟨0, one⟩⟩

end Cert
