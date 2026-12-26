import UncondCore.Radial
/-!
# The radial function of a pair that contains the marked site

For a mode k let c, u, S be the ordinary coefficients (`Cert.realCoeffB` is S²/ℓ - u² - 2uc)
and u', S' the ones of the marked site. The pair coefficient is SS'/ℓ - uu' - (u+u')c and the
two diagonal ones are S²/ℓ - u² - 2uc and S'²/ℓ - u'² - 2u'c.
-/
namespace Cert.Mark

/-- -π s J₁(s f)/(√3 f) with s = 799/800, by n. -/
def markDisc (nn : Nat) : Array Ball :=
  (parMap (fun b => (List.range 256).map fun a =>
      let n := nn * 0 + 256 * b + a
      if n = 0 ∨ cutoff < n then (⟨0, 0⟩ : Ball) else
      let f := freqB n
      (((piB.mul (J1B ((f.scale 799).divN 800))).mul (r3.mul f).inv).scale (-799)).divN 800)
    (List.range 91)).flatten.toArray

structure Three where
  mix : Ball    -- pair coefficient
  dia : Ball    -- sum of the two diagonal ones
deriving Inhabited

/-- Common formula for the zero mode and the others. -/
def threeB (M : Four) (c u n v u' n' v' d : Ball) : Option Three :=
  let ell := ((Ball.ofInt 1).sub M.a).add (M.b.scale 2)
  let s := ((c.add u).add ((M.x.mul n).add (M.c.mul d))).add (M.b.mul v)
  let s' := ((c.add u').add ((M.x.mul n').add (M.c.mul d))).add (M.b.mul v')
  if 0 < ell.lo then
    let i := ell.inv
    some ⟨((((s.mul s').mul i).sub (u.mul u')).sub ((u.add u').mul c)),
      ((((s.mul s).mul i).sub (u.mul u)).sub ((u.mul c).scale 2)).add
        ((((s'.mul s').mul i).sub (u'.mul u')).sub ((u'.mul c).scale 2))⟩
  else none

/-- Coefficients and squared moment of a nonzero mode. -/
def modeB (t : Tables) (hs : Array Ball) (i j : Int) (n : Nat) : Option (Three × Ball) :=
  let m := momB t i j
  let H := t.hk.getD n ⟨0, 0⟩
  let D := t.dk.getD n ⟨0, 0⟩
  let H' := hs.getD n ⟨0, 0⟩
  let U := H.add m.z
  let U' := ((H'.scale 2).sub H).add m.z
  match threeB (multB t i j) m.r U H (U.sub (H.divN 12)) U' H' (U'.sub (H'.divN 12)) D with
  | some c => some (c, m.r.mul m.r)
  | none => none

def rowModes (t : Tables) (hs : Array Ball) (i : Int) : List (Nat × Option (Three × Ball)) :=
  (List.range 353).filterMap fun (b : Nat) =>
    let j : Int := (b : Int) - 176
    let n := (i * i - i * j + j * j).toNat
    if 0 < n ∧ n ≤ cutoff then some (n, modeB t hs i j n) else none

structure Acc where
  coef : Array Ball
  dia : Ball
  energy : Ball
  ok : Bool

def Acc.step (a : Acc) (p : Nat × Option (Three × Ball)) : Acc :=
  match p.2 with
  | some (c, e) => ⟨a.coef.modify p.1 (·.add c.mix), a.dia.add c.dia, a.energy.add e, a.ok⟩
  | none => ⟨a.coef, a.dia, a.energy, false⟩

def accumulate (t : Tables) (hs : Array Ball) : Acc :=
  (parMap (fun a : Nat => rowModes t hs ((a : Int) - 176)) (List.range 353)).foldl
    (fun a l => l.foldl Acc.step a) ⟨Array.replicate (cutoff + 1) ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, true⟩

/-- 1 - π/area and 1 - π s²/area. -/
def qB : Ball := (Ball.ofInt 1).sub (piB.mul iareaB)
def qMarkB : Ball := (Ball.ofInt 1).sub (((piB.mul iareaB).scale 638401).divN 640000)

/-- The zero mode and the tail energy. -/
def constants (nn : Nat) (t : Tables) (a : Acc) : Option (Three × Ball) :=
  let m := momB t 0 0
  let c := m.r.sub (bB.divN 16)
  let n := qB.sub (Ball.rat 1 16)
  let n' := qMarkB.sub (Ball.rat 1 16)
  let u := (qB.sub (Ball.rat 2 16)).add m.z
  let u' := (((qMarkB.scale 2).sub (Ball.rat 2 16)).sub qB).add m.z
  let v := (u.add (Ball.rat 1 16)).sub (n.divN 12)
  let v' := (u'.add (Ball.rat 1 16)).sub (n'.divN 12)
  let d := (piB.mul iareaB).divN 144
  let sq := (((squareGo nn).mul (ir3.scale 6))).widen 28148
  let tail := (sq.sub (m.r.mul m.r)).sub a.energy
  match threeB (multB t 0 0) c u n v u' n' v' d with
  | some k => some (k, tail)
  | none => none

end Cert.Mark
