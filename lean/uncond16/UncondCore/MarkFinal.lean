import UncondCore.Final
import UncondCore.Mark
import UncondCore.MarkSpec
/-!
# The combined check for a pair that contains the marked site

All coefficients of the radial function are computed when the check runs.
-/
namespace Cert.Mark

structure Spec where
  trm : List Term
  ch : Int     -- constant part, rounded up
  th : Int     -- tail energy, rounded up

def terms (a : Array Ball) : List Term :=
  ((List.range (cutoff + 1)).filterMap fun n =>
    let v := a.getD n ⟨0, 0⟩
    if n = 0 ∨ (v.c = 0 ∧ v.e = 0) then none else some ⟨freqB n, v.scale 240⟩) ++
  wavesL.map fun p => ⟨Ball.rat p.1 20, Ball.rat p.2 1000000000⟩

/-- 8·(diagonal sums) + 16·tail + 240·(zero mode of the pair) + Σ wave weights/15. -/
def spec (nn : Nat) : Option Spec :=
  let t := tables nn
  let a := accumulate t (markDisc nn)
  if a.ok then
    match constants nn t a with
    | none => none
    | some (k, tail) =>
      let w := wavesL.foldl (fun (s : Ball) p => s.add (Ball.rat p.2 1000000000)) ⟨0, 0⟩
      let K := ((((k.dia.add a.dia).scale 8).add (tail.scale 16)).add (k.mix.scale 240)).add (w.divN 15)
      some ⟨terms a.coef, K.hi, tail.hi⟩
  else none

def extra (s : Spec) (a b : Int) : Int :=
  s.ch + 240 * s.th * ampUp (piB.scale 176 |>.mul ⟨a, 0⟩).lo / one + 1
    + curv s.trm a * (b - a) * (b - a) / (8 * one * one) + 1

/-- 21/64 -/
def targetI : Int := 92358976733184

def radialOK (s : Spec) (l r : Int) (p : Int × Int) (N : Nat) : Bool :=
  let x := fun t : Nat => l + (r - l) * t / N
  let v := (Array.range (N + 1)).map fun t => (oscB s.trm (x t)).hi
  let ok := fun (e : Int) (t : Nat) =>
    (r - x t) * p.1 + (x t - l) * p.2 + (v.getD t 0 + e - targetI) * (r - l) < 0
  l < r && 0 < N && (List.range N).all fun t =>
    let e := extra s (x t) (x (t + 1))
    x t < x (t + 1) && ok e t && ok e (t + 1)

structure Env where
  ang : Array CS
  vel : Array (Array (Int × Int))
  spc : Spec

/-- One interval: left end, right end, refinement threshold, parts for R. -/
structure Piece where
  l : Int
  r : Int
  thr : Int
  parts : Nat

/-- Right end in units of 2^-16, threshold in units of 10^-9, number of parts. -/
def pieces : Int → List (Nat × Nat × Nat) → List Piece
  | _, [] => []
  | l, (r, t, N) :: L => ⟨l, r * 4294967296, t * 79228162514264337593, N⟩ :: pieces (r * 4294967296) L

def lastEnd : Int → List (Nat × Nat × Nat) → Int
  | l, [] => l
  | _, (r, _, _) :: L => lastEnd (r * 4294967296) L

/-- Mean of the two directed costs, as a pair of bounds at the ends. -/
def both (E : Env) (l r thr : Int) : Int × Int :=
  let p := boundD true E.ang E.vel l r thr
  let q := boundD false E.ang E.vel l r thr
  ((p.1 + q.1) / 2 + 1, (p.2 + q.2) / 2 + 1)

def pieceOK (E : Env) (q : Piece) : Bool :=
  rmin ≤ q.l && q.r ≤ 2 ^ 64 && radialOK E.spc q.l q.r (both E q.l q.r q.thr) q.parts

/-- The check of all radii for a given spectrum. -/
def certWith (h : Nat) (plan : List (Nat × Nat × Nat)) (s : Spec) : Bool :=
  let E : Env := ⟨buildAngles h, velT h, s⟩
  radialOK s 0 rmin (4 * one, 4 * one) 1 &&
    60 * one ≤ lastEnd rmin plan && (parMap (pieceOK E) (pieces rmin plan)).all id

def certOK (h nn : Nat) (plan : List (Nat × Nat × Nat)) : Bool :=
  (spec nn).any (certWith h plan)

end Cert.Mark
