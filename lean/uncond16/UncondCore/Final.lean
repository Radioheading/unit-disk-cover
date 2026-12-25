import UncondCore.Cover
import UncondCore.Radial
import UncondCore.Coef
/-!
# The combined check D + R < -3/64

The coefficients of R are literals (`coefHex`); `specCheck` compares them with the
certified computation in `Radial`. Radii are integers over 2^48.
-/
namespace Cert

/-! ## The stored coefficients -/

/-- Dense coefficient table by n: 16 bits n, 64 bits center, 40 bits error for each entry.
Nothing about the decoding needs a proof. -/
def coefA (h : Nat) : Array Ball :=
  let rec go : Nat → Nat → Array Ball → Array Ball
    | 0, _, a => a
    | k + 1, h, a =>
      let w := h % 2 ^ 120
      go k (h >>> 120) (a.setIfInBounds (w >>> 104)
        ⟨((w >>> 40) % 2 ^ 64 : Nat) - 2 ^ 63, ((w % 2 ^ 40 : Nat) : Int)⟩)
  go coefCount h (Array.replicate (cutoff + 1) ⟨0, 0⟩)

/-- Weights and frequencies (over 20) of the four extra waves. -/
def wavesL : List (Nat × Nat) := [(101, 479017223), (102, 57900872), (226, 2490183), (227, 142082737)]

/-- The stored values are the computed ones: coefficients, constant part, tail. -/
def specCheck (nn : Nat) : Bool :=
  let t := tables nn
  let a := accumulate t
  let c := coefA coefHex
  match constants nn t a with
  | none => false
  | some (k, tail) =>
    let s := (List.range (cutoff + 1)).foldl (fun (s : Ball) n => s.add (a.coef.getD n ⟨0, 0⟩)) ⟨0, 0⟩
    let w := wavesL.foldl (fun (s : Ball) p => s.add (Ball.rat p.2 1000000000)) ⟨0, 0⟩
    a.ok &&
    (List.range (cutoff + 1)).all (fun n =>
      let b := a.coef.getD n ⟨0, 0⟩
      let v := c.getD n ⟨0, 0⟩
      b.c = v.c && b.e = v.e) &&
    ((k.add (s.scale 16)).add ((tail.scale 16).add (w.divN 15))).hi ≤ constHi &&
    0 ≤ tail.lo && tail.hi ≤ tailHi

/-! ## The oscillating part -/

structure Term where
  f : Ball
  a : Ball
deriving Inhabited

/-- Terms A·J₀(f d): 240 Cₙ with fₙ, and the four waves. -/
def terms (h : Nat) : List Term :=
  let c := coefA h
  ((List.range (cutoff + 1)).filterMap fun n =>
    let v := c.getD n ⟨0, 0⟩
    if n = 0 ∨ (v.c = 0 ∧ v.e = 0) then none else some ⟨freqB n, v.scale 240⟩) ++
  wavesL.map fun p => ⟨Ball.rat p.1 20, Ball.rat p.2 1000000000⟩

def oscB (T : List Term) (d : Int) : Ball :=
  T.foldl (fun s t => s.add (t.a.mul (waveB (t.f.mul ⟨d, 0⟩)))) ⟨0, 0⟩

/-- Upper bound for |J₀''| on [x,∞). -/
def w2Up (x : Int) : Int :=
  if 12 * one ≤ x then 9 * one * one / (10 * Nat.sqrt ((x * one).toNat)) + 1 else one / 2 + 1
/-- Upper bound for |J₀| on [x,∞). -/
def ampUp (x : Int) : Int :=
  if 12 * one ≤ x then 41 * one * one / (50 * Nat.sqrt ((x * one).toNat)) + 1 else one

/-- Upper bound for the second derivative of the oscillating part on [d,∞). -/
def curv (T : List Term) (d : Int) : Int :=
  T.foldl (fun s t => s + (iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1) / one * w2Up (t.f.mul ⟨d, 0⟩).lo / one + 2) 0

/-- Upper bound on [a,b] for R minus the chord of the oscillating part. -/
def extra (T : List Term) (a b : Int) : Int :=
  constHi + 240 * tailHi * ampUp (piB.scale 176 |>.mul ⟨a, 0⟩).lo / one + 1
    + curv T a * (b - a) * (b - a) / (8 * one * one) + 1

def targetI : Int := -13194139533312   -- -3/64

/-- The interval [l,r], split into N parts for R, given bounds for D at both ends. -/
def radialOK (T : List Term) (l r : Int) (p : Int × Int) (N : Nat) : Bool :=
  let x := fun t : Nat => l + (r - l) * t / N
  let v := (Array.range (N + 1)).map fun t => (oscB T (x t)).hi
  let ok := fun (e : Int) (t : Nat) =>
    (r - x t) * p.1 + (x t - l) * p.2 + (v.getD t 0 + e - targetI) * (r - l) < 0
  l < r && 0 < N && (List.range N).all fun t =>
    let e := extra T (x t) (x (t + 1))
    x t < x (t + 1) && ok e t && ok e (t + 1)

structure Env where
  ang : Array CS
  vel : Array (Array (Int × Int))
  trm : List Term

def mkEnv (h : Nat) : Env := ⟨buildAngles h, velT h, terms h⟩

/-- Smallest radius treated by the geometric bound: 1/1024. -/
def rmin : Int := 274877906944

end Cert
