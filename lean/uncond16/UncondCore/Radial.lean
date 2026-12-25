import UncondCore.Num
import UncondCore.Data
/-!
# Enclosures for the radial function R

`specData` computes the coefficients of R(d) = K + Σ Cₙ·240·J₀(fₙd) + W(d) + tail with
fₙ = 2π√(n/3), n = i²-ij+j² ≤ 23232 (frequency at most 176π).
-/
namespace Cert

/-! ## Bessel functions -/

/-- Horner form of Σ_{j<k ≤ 32} for J₀: p ↦ 1 - u/(j²) p. -/
def j0Loop (u : Ball) : Nat → Ball → Ball
  | 0, p => p
  | k + 1, p => j0Loop u k ((Ball.ofInt 1).sub ((u.mul p).divN ((k + 1) * (k + 1))))
def j1Loop (u : Ball) : Nat → Ball → Ball
  | 0, p => p
  | k + 1, p => j1Loop u k ((Ball.ofInt 1).sub ((u.mul p).divN ((k + 1) * (k + 2))))

/-- Value of a polynomial with rational coefficients (numerator, denominator). -/
def horner (t : Ball) : List (Int × Nat) → Ball
  | [] => ⟨0, 0⟩
  | (p, q) :: l => (Ball.rat p q).add (t.mul (horner t l))

/-- 1/√(πx). -/
def bessScale (x : Ball) : Ball := ((piB.mul x).sqrt).inv

/-- Error 1/10^6 of the asymptotic formulas. -/
def bessErr : Int := 281474977

def waveB (x : Ball) : Ball :=
  if 12 * one ≤ x.lo then
    let t := x.inv
    let u := t.mul t
    let a := cosSin x
    let P := horner u [(1, 1), (-9, 128), (3675, 32768), (-2401245, 4194304)]
    let Q := t.mul (horner u [(-1, 8), (75, 1024), (-59535, 262144), (57972915, 33554432)])
    ((((a.cos.add a.sin).mul P).add ((a.cos.sub a.sin).mul Q)).widen bessErr).mul (bessScale x)
  else if 2 * x.hi ≤ 25 * one then
    (j0Loop ((x.mul x).divN 4) 31 (Ball.ofInt 1)).widen 300
  else ⟨0, one⟩

def J1B (x : Ball) : Ball :=
  if 12 * one ≤ x.lo then
    let t := x.inv
    let u := t.mul t
    let a := cosSin x
    let P := horner u [(1, 1), (15, 128), (-4725, 32768), (2837835, 4194304)]
    let Q := t.mul (horner u [(3, 8), (-105, 1024), (72765, 262144), (-66891825, 33554432)])
    ((((a.sin.sub a.cos).mul P).add ((a.sin.add a.cos).mul Q)).widen bessErr).mul (bessScale x)
  else if 2 * x.hi ≤ 25 * one then
    ((x.divN 2).mul (j1Loop ((x.mul x).divN 4) 31 (Ball.ofInt 1))).widen 300
  else ⟨0, one⟩

/-! ## Quadrature for the moments of the cell functions -/

def gTI : Array Int := #[-274130317432727, -243493690992024, -191236792413965, -121989958469035,
  -41904401097669, 41904401097669, 121989958469035, 191236792413965, 243493690992024, 274130317432727]
def gWI : Array Int := #[18766315086556, 42066815021536, 61667328786808, 75791843546736, 83182674269020,
  83182674269020, 75791843546736, 61667328786808, 42066815021536, 18766315086556]

/-- Pure parallel map: tasks change the evaluation order only. -/
def parMap {α β : Type} (f : α → β) (l : List α) : List β :=
  (l.map fun a => Task.spawn fun _ => f a).map Task.get

/-- The 1280 nodes: node = 10 n + q. -/
def nodeYB (N : Nat) : Ball := ⟨((2 * (N / 10 : Nat) + 1) * one + gTI.getD (N % 10) 0) / 512, 1⟩
def nodeWB (N : Nat) : Ball := ⟨gWI.getD (N % 10) 0 / 512, 1⟩

def rB (c : Nat) : Ball := Ball.rat (rT.getD c 0) 1000000000
def zB (c : Nat) : Ball := Ball.rat (zT.getD c 0) 1000000000

structure Pair where
  r : Ball
  z : Ball
deriving Inhabited

/-- √3 and 1/√3. -/
def r3 : Ball := (Ball.ofInt 3).sqrt
def ir3 : Ball := r3.divN 3

/-- Sum of w(a,b)·(segment b), given the 17 values of a primitive. -/
def rowGo (a : Nat) (g : Nat → Ball) : Nat → Pair
  | 0 => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  | b + 1 =>
    let p := rowGo a g b
    let s := (g (b + 1)).sub (g b)
    ⟨p.r.add ((rB (16 * a + b)).mul s), p.z.add ((zB (16 * a + b)).mul s)⟩

/-- Weighted row sums for frequency index m at a node. -/
def rowB (m N : Nat) : Pair :=
  let y := nodeYB N
  let h := ((Ball.ofInt 1).sub (y.mul y)).sqrt
  let w := (((Ball.ofInt 2).sub y).mul ir3).sub h
  let cut := fun b : Nat => h.add ((w.scale b).divN 16)
  let a := N / 80
  if m = 0 then rowGo a cut 16
  else
    let f := (piB.scale m).mul ir3
    let i := f.inv
    let t := (Array.range 17).map fun b => (cosSin (f.mul (cut b))).sin
    let p := rowGo a (fun b => t.getD b ⟨0, 0⟩) 16
    ⟨p.r.mul i, p.z.mul i⟩

/-- Number of quadrature nodes. The tables take it as an argument so that they are not
evaluated when the module is loaded. -/
def nodesN : Nat := 1280
def rowTable (nn : Nat) : Array (Array Pair) :=
  (parMap (fun m => Array.ofFn (n := nn) fun N => rowB m N.val) (List.range 306)).toArray

/-- cos(π i y)·weight/512 at all nodes. -/
def colB (i N : Nat) : Ball := (cosSin ((piB.scale i).mul (nodeYB N))).cos.mul (nodeWB N)
def colTable (nn : Nat) : Array (Array Ball) :=
  (parMap (fun i => Array.ofFn (n := nn) fun N => colB i N.val) (List.range 177)).toArray

def dotGo (a : Array Ball) (b : Array Pair) : Nat → Pair
  | 0 => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  | N + 1 =>
    let p := dotGo a b N
    let x := a.getD N ⟨0, 0⟩
    let y := b.getD N ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    ⟨p.r.add (x.mul y.r), p.z.add (x.mul y.z)⟩

/-- quadPart for |i| ≤ 176, |m| ≤ 305 inside the cutoff and with i ≡ m (mod 2). -/
def partTable (nn : Nat) (C : Array (Array Ball)) (H : Array (Array Pair)) : Array (Array Pair) :=
  (parMap (fun i => Array.ofFn (n := 306) fun m =>
    if 3 * i * i + m.val * m.val ≤ 92928 ∧ (i + m.val) % 2 = 0 then
      dotGo (C.getD i #[]) (H.getD m.val #[]) nn
    else ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) (List.range 177)).toArray

/-! ## Multipliers -/

/-- cos(πn/72) for n < 144. -/
def cosT : Array Ball := Array.ofFn (n := 144) fun n => (cosSin ((piB.scale (n.val : Int)).divN 72)).cos
def cosAtN (C : Array Ball) (n : Nat) : Ball := C.getD (n % 144) ⟨0, 0⟩

structure Four where
  a : Ball
  b : Ball
  x : Ball
  c : Ball
deriving Inhabited

def Four.zero : Four := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Σ over the shifts of (alpha, beta, excess, core)·cos(π i u/24)·cos(π j v/72), over 10^9. -/
def lamB (C : Array Ball) (u v : Nat) : Four :=
  let p := shiftT.foldl (fun (t : Four) (s : Nat × Nat × Nat × Nat × Nat × Nat) =>
    let k := (cosAtN C (3 * s.1 * u)).mul (cosAtN C (s.2.1 * v))
    ⟨t.a.add (k.scale s.2.2.1), t.b.add (k.scale s.2.2.2.1), t.x.add (k.scale s.2.2.2.2.1),
      t.c.add (k.scale s.2.2.2.2.2)⟩) Four.zero
  ⟨p.a.divN 1000000000, p.b.divN 1000000000, p.x.divN 1000000000, p.c.divN 1000000000⟩

/-- Residues: u mod 48, v mod 144. -/
def lamTable (C : Array Ball) : Array (Array Four) :=
  (parMap (fun u => Array.ofFn (n := 144) fun v => lamB C u v.val) (List.range 48)).toArray

/-- Taper coefficient for 0 ≤ n. -/
def taperB (n : Nat) : Ball :=
  if n < 76 then
    let a := cosSin (piB.divN 76)
    let t := cosSin ((piB.scale n).divN 76)
    ((t.cos.scale (76 - n : Nat)).add ((t.sin.mul a.cos).mul a.sin.inv)).divN 76
  else ⟨0, 0⟩
def taperT : Array Ball := Array.ofFn (n := 354) fun n => taperB n.val

/-! ## Coefficients -/

structure Tables where
  part : Array (Array Pair)
  lam : Array (Array Four)
  tap : Array Ball
  hk : Array Ball   -- -π J₁(f)/(√3 f), by n
  dk : Array Ball   -- π J₁(f/12)/(12√3 f), by n

def freqB (n : Nat) : Ball := ((Ball.rat n 3).sqrt).mul ⟨twoPi, 1⟩

def cutoff : Nat := 23232

def tables (nn : Nat) : Tables :=
  let C := cosT
  let l := (parMap (fun b => (List.range 256).map fun a =>
      let n := 256 * b + a
      if n = 0 ∨ cutoff < n then (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Pair) else
      let f := freqB n
      let i := (r3.mul f).inv
      ⟨((piB.mul (J1B f)).mul i).neg, ((piB.mul (J1B (f.divN 12))).mul i).divN 12⟩)
    (List.range 91)).flatten.toArray
  ⟨partTable nn (colTable nn) (rowTable nn), lamTable C, taperT, l.map (·.r), l.map (·.z)⟩

@[inline] def absN (i : Int) : Nat := i.natAbs

/-- 2/√3 · Σ of the three rotated quadratures, with the quadrature error 10^-10. -/
def momB (t : Tables) (i j : Int) : Pair :=
  let g := fun (i j : Int) => (t.part.getD (absN i) #[]).getD (absN (2 * j - i)) ⟨⟨0, one⟩, ⟨0, one⟩⟩
  let a := g i j
  let b := g (-j) (i - j)
  let c := g (j - i) (-i)
  let k := ir3.scale 2
  ⟨(((a.r.add b.r).add c.r).mul k).widen 28148, (((a.z.add b.z).add c.z).mul k).widen 28148⟩

/-- The four multipliers at mode (i,j). -/
def multB (t : Tables) (i j : Int) : Four :=
  let g := fun (i j : Int) => (t.lam.getD (i % 48).toNat #[]).getD ((2 * j - i) % 144).toNat Four.zero
  let a := g i j
  let b := g (-j) (i - j)
  let c := g (j - i) (-i)
  let p := t.tap.getD (absN i) ⟨0, 0⟩
  let q := t.tap.getD (absN j) ⟨0, 0⟩
  let r := t.tap.getD (absN (i - j)) ⟨0, 0⟩
  let s := (((p.mul q).add (p.mul r)).add (q.mul r)).divN 9
  ⟨((a.a.add b.a).add c.a).mul s, ((a.b.add b.b).add c.b).mul s,
    ((a.x.add b.x).add c.x).mul s, ((a.c.add b.c).add c.c).mul s⟩

/-- (c + u + F + Q v)²/ell - u² - 2uc; `none` if ell is not certified positive. -/
def realCoeffB (M : Four) (c u n d v : Ball) : Option Ball :=
  let F := (M.x.mul n).add (M.c.mul d)
  let ell := ((Ball.ofInt 1).sub M.a).add (M.b.scale 2)
  let s := ((c.add u).add F).add (M.b.mul v)
  if 0 < ell.lo then
    some ((((s.mul s).mul ell.inv).sub (u.mul u)).sub ((u.mul c).scale 2))
  else none

/-- Coefficient and squared moment of a nonzero mode. -/
def modeB (t : Tables) (i j : Int) (n : Nat) : Option (Ball × Ball) :=
  let m := momB t i j
  let H := t.hk.getD n ⟨0, 0⟩
  let D := t.dk.getD n ⟨0, 0⟩
  let U := H.add m.z
  match realCoeffB (multB t i j) m.r U H D (U.sub (H.divN 12)) with
  | some c => some (c, m.r.mul m.r)
  | none => none

/-- Modes with the given first index inside the cutoff. -/
def rowModes (t : Tables) (i : Int) : List (Nat × Option (Ball × Ball)) :=
  (List.range 353).filterMap fun (b : Nat) =>
    let j : Int := (b : Int) - 176
    let n := (i * i - i * j + j * j).toNat
    if 0 < n ∧ n ≤ cutoff then some (n, modeB t i j n) else none

structure Acc where
  coef : Array Ball
  energy : Ball
  ok : Bool

def Acc.step (a : Acc) (p : Nat × Option (Ball × Ball)) : Acc :=
  match p.2 with
  | some (c, e) => ⟨a.coef.modify p.1 (·.add c), a.energy.add e, a.ok⟩
  | none => ⟨a.coef, a.energy, false⟩

def accumulate (t : Tables) : Acc :=
  (parMap (fun a : Nat => rowModes t ((a : Int) - 176)) (List.range 353)).foldl
    (fun a l => l.foldl Acc.step a) ⟨Array.replicate (cutoff + 1) ⟨0, 0⟩, ⟨0, 0⟩, true⟩

/-! ## Constants -/

def bB : Ball := Ball.rat 1190401447 1000000000
/-- 1/area = 1/(2√3), q = 1 - π/area. -/
def iareaB : Ball := ir3.divN 2
def muB : Ball := ((Ball.ofInt 1).sub (piB.mul iareaB)).scale 16

/-- Σ over the cells of rc² times the cell area, over area. -/
def squareGo : Nat → Ball
  | 0 => ⟨0, 0⟩
  | N + 1 =>
    let y := nodeYB N
    let h := ((Ball.ofInt 1).sub (y.mul y)).sqrt
    let w := ((((Ball.ofInt 2).sub y).mul ir3).sub h).divN 16
    let s := (List.range 16).foldl (fun (t : Ball) b => t.add ((rB (16 * (N / 80) + b)).mul (rB (16 * (N / 80) + b)))) ⟨0, 0⟩
    (squareGo N).add ((nodeWB N).mul (w.mul s))

/-- The part of R that does not depend on d, and the tail energy. -/
def constants (nn : Nat) (t : Tables) (a : Acc) : Option (Ball × Ball) :=
  let m := momB t 0 0
  let c := (m.r.scale 16).sub bB
  let u := (muB.sub (Ball.ofInt 2)).add (m.z.scale 16)
  let n := muB.sub (Ball.ofInt 1)
  let d := ((piB.mul iareaB).scale 16).divN 144
  let v := (u.add (Ball.ofInt 1)).sub (n.divN 12)
  let sq := (((squareGo nn).mul (ir3.scale 6))).widen 28148
  let tail := (sq.sub (m.r.mul m.r)).sub a.energy
  match realCoeffB (multB t 0 0) c u n d v with
  | some k => some (k, tail)
  | none => none

end Cert
