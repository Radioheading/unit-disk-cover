import UncondCore.MarkFinal
import Uncond.Spec

/-!
# Soundness of the spectral part for a pair with the marked site

The values are written per site: `s` is the radius of the site (1 or 799/800).
-/

noncomputable section
open scoped Real
namespace Sixteen.Mark
open Cert (Ball)
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

/-! ## The values -/

def sM : ℝ := 799/800
/-- 1 at the zero mode. -/
def e0 (k : Mode) : ℝ := if k = 0 then 1 else 0
/-- Fourier coefficient of the complement of the packing of disks of radius s. -/
def hV (s : ℝ) (k : Mode) : ℝ := e0 k - (if k = 0 then π*s^2/area else π*s*J1 (s*‖dual k‖)/(√3*‖dual k‖))
def dV (k : Mode) : ℝ := if k = 0 then π*(1/12)^2/area else π*(1/12)*J1 (1/12*‖dual k‖)/(√3*‖dual k‖)
def cV (k : Mode) : ℝ := moment rc k - b/16*e0 k
def uV (s : ℝ) (k : Mode) : ℝ := 2*hV s k - 2/16*e0 k - (hV 1 k - moment zc k)
def nV (s : ℝ) (k : Mode) : ℝ := hV s k - 1/16*e0 k
def vV (s : ℝ) (k : Mode) : ℝ := uV s k + 1/16*e0 k - nV s k*(1/12)
def yV (s : ℝ) (k : Mode) : ℝ :=
  cV k + uV s k + (excessOp.mult k*nV s k + coreOp.mult k*dV k) + Q.mult k*vV s k
def crossV (s t : ℝ) (k : Mode) : ℝ :=
  yV s k*yV t k/ell P Q k - uV s k*uV t k - 2*(uV s k*cV k)
def diaV (k : Mode) : ℝ := crossV 1 1 k + crossV sM sM k
def mixV (k : Mode) : ℝ := (crossV 1 sM k + crossV sM 1 k)/2

/-! ## The common formula -/

theorem has_threeB {M : Cert.Four} {k : Mode} (hM : FHas M (fun w => (average w).mult k))
    {c u n v u' n' v' d : Ball} (hc : c.Has (cV k)) (hu : u.Has (uV 1 k)) (hn : n.Has (nV 1 k))
    (hv : v.Has (vV 1 k)) (hu' : u'.Has (uV sM k)) (hn' : n'.Has (nV sM k)) (hv' : v'.Has (vV sM k))
    (hd : d.Has (dV k)) {z : Cert.Mark.Three} (h : Cert.Mark.threeB M c u n v u' n' v' d = some z) :
    z.mix.Has (mixV k) ∧ z.dia.Has (diaV k) := by
  obtain ⟨ha,hb,hx,hc'⟩ := hM
  unfold Cert.Mark.threeB at h
  dsimp only at h
  have he := ((Ball.has_ofInt 1).sub ha).add (hb.scale 2)
  have hs := ((hc.add hu).add ((hx.mul hn).add (hc'.mul hd))).add (hb.mul hv)
  have hs' := ((hc.add hu').add ((hx.mul hn').add (hc'.mul hd))).add (hb.mul hv')
  split at h
  · rename_i hl
    have hi := he.inv hl
    have h1 := (((hs.mul hs').mul hi).sub (hu.mul hu')).sub ((hu.add hu').mul hc)
    have h2 := ((((hs.mul hs).mul hi).sub (hu.mul hu)).sub ((hu.mul hc).scale 2)).add
      ((((hs'.mul hs').mul hi).sub (hu'.mul hu')).sub ((hu'.mul hc).scale 2))
    rw [← Option.some.inj h]
    refine ⟨recast h1 ?_,recast h2 ?_⟩
    · unfold mixV crossV yV ell P Q excessOp coreOp
      push_cast
      ring
    · unfold diaV crossV yV ell P Q excessOp coreOp
      push_cast
      ring
  · exact absurd h (by simp)

/-! ## The transform of the marked disk -/

theorem thin_mark {n : ℕ} (hn : 1 ≤ n) : Thin (((Cert.freqB n).scale 799).divN 800) := by
  obtain ⟨h0,h1,h2⟩ := freq_thin hn
  intro h
  unfold Ball.divN Ball.scale Ball.lo Ball.hi at *
  dsimp only at *
  rw [iabs_pos (by norm_num : (0:ℤ) ≤ 799)] at *
  unfold Cert.one at h
  push_cast at *
  omega

def markEntry (n : ℕ) : Ball :=
  if n = 0 ∨ Cert.cutoff < n then (⟨0, 0⟩ : Ball) else
  let f := Cert.freqB n
  (((Cert.piB.mul (Cert.J1B ((f.scale 799).divN 800))).mul (Cert.r3.mul f).inv).scale (-799)).divN 800

theorem mark_get (nn : ℕ) {n : ℕ} (hn : n ≤ 23232) (d : Ball) :
    (Cert.Mark.markDisc nn).getD n d = markEntry n := by
  have e : Cert.Mark.markDisc nn = ((List.range (91*256)).map markEntry).toArray := by
    unfold Cert.Mark.markDisc
    rw [parMap_eq,← flat_range markEntry 256 91]
    simp only [Nat.mul_zero,Nat.zero_add]
    rfl
  have h : n < 91*256 := by omega
  rw [e,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map,List.getElem?_range h]
  rfl

theorem has_mark {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 23232) :
    (markEntry n).Has (-(π*sM*J1 (sM*freqN n)/(√3*freqN n))) := by
  have hf := has_freqB n
  have hp : 0 < freqN n := by
    unfold freqN; have : (0:ℝ) < n := by exact_mod_cast h1
    positivity
  obtain ⟨t0,t1,t2⟩ := freq_thin h1
  have hl : 0 < (Cert.r3.mul (Cert.freqB n)).lo := by
    rw [r3_val]
    unfold Ball.mul Ball.lo
    dsimp only
    rw [iabs_pos (by norm_num : (0:ℤ) ≤ 487528960722122),
      iabs_pos (by omega : 0 ≤ (Cert.freqB n).c),sh_int,sh_int]
    omega
  have hi := (has_r3.mul hf).inv hl
  have hg := recast ((hf.scale 799).divN (n := 800) (by norm_num)) (y := sM*freqN n)
    (by unfold sM; push_cast; ring)
  unfold markEntry Cert.cutoff
  rw [ite_eq_right (by omega)]
  refine recast (((((Cert.has_pi.mul (has_J1B hg (by unfold sM; positivity) (thin_mark h1))).mul
      hi).scale (-799)).divN (n := 800) (by norm_num))) ?_
  unfold sM
  rw [div_eq_mul_inv (π*(799/800)*_)]
  push_cast
  ring

/-! ## One mode -/

theorem has_modeB {k : Mode} {n : ℕ} (hn : modeNorm k = n) (h1 : 1 ≤ n) (h2 : n ≤ 23232)
    {c : Cert.Mark.Three} {e : Ball} (h : Cert.Mark.modeB (Cert.tables 1280) (Cert.Mark.markDisc 1280)
      (k 0) (k 1) n = some (c,e)) :
    (c.mix.Has (mixV k) ∧ c.dia.Has (diaV k)) ∧ e.Has (moment rc k^2) := by
  have hk : modeNorm k ≤ 23232 := by rw [hn]; exact_mod_cast h2
  have h0 : k ≠ 0 := by
    rintro rfl
    rw [norm_zero_mode] at hn
    omega
  obtain ⟨mr,mz⟩ := has_mom hk
  obtain ⟨dr,dz⟩ := has_disc h1 h2
  have ds := has_mark h1 h2
  have hM := has_multB (tables_lam 1280) (tables_tap 1280) hk
  unfold Cert.Mark.modeB at h
  dsimp only at h
  rw [hk_get _ h2,dk_get _ h2,mark_get _ h2] at h
  have e1 : e0 k = 0 := ite_eq_right h0
  have hh : hV 1 k = -π*J1 (freqN n)/(√3*freqN n) := by
    unfold hV; rw [e1,ite_eq_right h0,dual_freq k hn]; simp only [one_mul,mul_one]; ring
  have hs : hV sM k = -(π*sM*J1 (sM*freqN n)/(√3*freqN n)) := by
    unfold hV; rw [e1,ite_eq_right h0,dual_freq k hn]; ring
  rw [← hh] at dr
  rw [← hs] at ds
  have hc := recast mr (y := cV k) (by unfold cV; rw [e1]; ring)
  have hU := recast (dr.add mz) (y := uV 1 k) (by unfold uV; rw [e1]; ring)
  have hN := recast dr (y := nV 1 k) (by unfold nV; rw [e1]; ring)
  have hV' := recast (hU.sub (dr.divN (n := 12) (by norm_num))) (y := vV 1 k)
    (by unfold vV nV; rw [e1]; push_cast; ring)
  have hU2 := recast (((ds.scale 2).sub dr).add mz) (y := uV sM k) (by unfold uV; rw [e1]; push_cast; ring)
  have hN2 := recast ds (y := nV sM k) (by unfold nV; rw [e1]; ring)
  have hV2 := recast (hU2.sub (ds.divN (n := 12) (by norm_num))) (y := vV sM k)
    (by unfold vV nV; rw [e1]; push_cast; ring)
  have hD := recast dz (y := dV k) (by
    unfold dV; rw [ite_eq_right h0,dual_freq k hn,one_div,inv_mul_eq_div]; ring)
  split at h
  · rename_i z hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨has_threeB hM hc hU hN hV' hU2 hN2 hV2 hD hz,recast (mr.mul mr) (pow_two _).symm⟩
  · exact absurd h (by simp)

/-! ## The zero mode -/

theorem has_q : Cert.Mark.qB.Has (hV 1 0) := by
  refine recast ((Ball.has_ofInt 1).sub (Cert.has_pi.mul has_iarea)) ?_
  unfold hV e0; simp only [ite_true]; push_cast; ring
theorem has_qMark : Cert.Mark.qMarkB.Has (hV sM 0) := by
  refine recast ((Ball.has_ofInt 1).sub (((Cert.has_pi.mul has_iarea).scale 638401).divN
    (n := 640000) (by norm_num))) ?_
  unfold hV e0 sM; simp only [ite_true]; push_cast; ring

theorem has_constants {a : Cert.Mark.Acc} {E : ℝ} (hE : a.energy.Has E) {k : Cert.Mark.Three} {t : Ball}
    (h : Cert.Mark.constants 1280 (Cert.tables 1280) a = some (k,t)) :
    (k.mix.Has (mixV 0) ∧ k.dia.Has (diaV 0)) ∧
      t.Has (moment (fun c => rc c*rc c) 0-moment rc 0*moment rc 0-E) := by
  have hk : modeNorm (0:Mode) ≤ 23232 := by simp [modeNorm]
  obtain ⟨mr,mz⟩ := has_mom hk
  have hM := has_multB (tables_lam 1280) (tables_tap 1280) hk
  simp only [Pi.zero_apply] at mr mz hM
  unfold Cert.Mark.constants at h
  dsimp only at h
  have e1 : e0 0 = 1 := ite_eq_left rfl
  have r1 := Ball.has_rat 1 (q := 16) (by norm_num)
  have r2 := Ball.has_rat 2 (q := 16) (by norm_num)
  have hc := recast (mr.sub (has_b.divN (n := 16) (by norm_num))) (y := cV 0)
    (by unfold cV; rw [e1]; push_cast; ring)
  have hn := recast (has_q.sub r1) (y := nV 1 0) (by unfold nV; rw [e1]; push_cast; ring)
  have hn' := recast (has_qMark.sub r1) (y := nV sM 0) (by unfold nV; rw [e1]; push_cast; ring)
  have hu := recast ((has_q.sub r2).add mz) (y := uV 1 0) (by unfold uV; rw [e1]; push_cast; ring)
  have hu' := recast ((((has_qMark.scale 2).sub r2).sub has_q).add mz) (y := uV sM 0)
    (by unfold uV; rw [e1]; push_cast; ring)
  have hv := recast ((hu.add r1).sub (hn.divN (n := 12) (by norm_num))) (y := vV 1 0)
    (by unfold vV; rw [e1]; push_cast; ring)
  have hv' := recast ((hu'.add r1).sub (hn'.divN (n := 12) (by norm_num))) (y := vV sM 0)
    (by unfold vV; rw [e1]; push_cast; ring)
  have hd := recast ((Cert.has_pi.mul has_iarea).divN (n := 144) (by norm_num)) (y := dV 0)
    (by unfold dV; simp only [ite_true]; push_cast; ring)
  split at h
  · rename_i z hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨has_threeB hM hc hu hn hv hu' hn' hv' hd hz,(has_square.sub (mr.mul mr)).sub hE⟩
  · exact absurd h (by simp)

/-! ## Accumulation -/

def mixPart (n : ℕ) (k : Mode) : ℝ := if Inside k ∧ modeNorm k = n then mixV k else 0
def diaPart (k : Mode) : ℝ := if Inside k then diaV k else 0

def AHas (A : Cert.Mark.Acc) (cf : ℕ → ℝ) (Di E : ℝ) : Prop :=
  A.coef.size = 23233 ∧ (∀ n ≤ 23232, (A.coef.getD n ⟨0,0⟩).Has (cf n)) ∧ A.dia.Has Di ∧ A.energy.Has E

abbrev mB (i j : ℤ) (n : ℕ) := Cert.Mark.modeB (Cert.tables 1280) (Cert.Mark.markDisc 1280) i j n

theorem step_has {A : Cert.Mark.Acc} {k : Mode} {n : ℕ} (hn : modeNorm k = n) (h1 : 1 ≤ n) (h2 : n ≤ 23232)
    (h : (Cert.Mark.Acc.step A (n,mB (k 0) (k 1) n)).ok = true) :
    A.ok = true ∧ ∀ {cf : ℕ → ℝ} {Di E : ℝ}, AHas A cf Di E →
      AHas (Cert.Mark.Acc.step A (n,mB (k 0) (k 1) n))
        (fun m => cf m+mixPart m k) (Di+diaPart k) (E+energyPart k) := by
  have hi : Inside k := by unfold Inside; rw [hn]; constructor <;> exact_mod_cast (by omega)
  unfold Cert.Mark.Acc.step at h ⊢
  dsimp only at h ⊢
  cases hm : mB (k 0) (k 1) n with
  | none => rw [hm] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨c,e⟩ := p
    rw [hm] at h
    obtain ⟨⟨hc,hd⟩,he⟩ := has_modeB hn h1 h2 hm
    refine ⟨h,fun {cf Di E} hA => ⟨?_,?_,?_,?_⟩⟩
    · simpa using hA.1
    · intro m hm'
      have ha := hA.2.1 m hm'
      have hs : m < A.coef.size := by rw [hA.1]; omega
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hs] at ha
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_modify,Array.getElem?_eq_getElem hs]
      unfold mixPart
      dsimp only
      by_cases hnm : n = m
      · subst hnm
        rw [ite_eq_left rfl,ite_eq_left ⟨hi,hn⟩]
        exact ha.add hc
      · have : ¬ modeNorm k = m := by rw [hn]; exact_mod_cast hnm
        rw [ite_eq_right hnm,ite_eq_right (fun h => this h.2),add_zero]
        exact ha
    · unfold diaPart
      rw [ite_eq_left hi]
      exact hA.2.2.1.add hd
    · unfold energyPart
      rw [ite_eq_left hi]
      exact hA.2.2.2.add he

theorem row_has (a : ℕ) (A : Cert.Mark.Acc) : ∀ m : ℕ,
    (((List.range m).filterMap fun b : ℕ =>
      let j : ℤ := (b:ℤ)-176
      let n := (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*j+j*j).toNat
      if 0 < n ∧ n ≤ Cert.cutoff then some (n,mB ((a:ℤ)-176) j n)
        else none).foldl Cert.Mark.Acc.step A).ok = true →
    A.ok = true ∧ ∀ {cf : ℕ → ℝ} {Di E : ℝ}, AHas A cf Di E →
      AHas (((List.range m).filterMap fun b : ℕ =>
        let j : ℤ := (b:ℤ)-176
        let n := (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*j+j*j).toNat
        if 0 < n ∧ n ≤ Cert.cutoff then some (n,mB ((a:ℤ)-176) j n)
          else none).foldl Cert.Mark.Acc.step A)
        (fun n => cf n+∑ b ∈ Finset.range m, mixPart n (modeAt a b))
        (Di+∑ b ∈ Finset.range m, diaPart (modeAt a b))
        (E+∑ b ∈ Finset.range m, energyPart (modeAt a b))
  | 0 => fun h => ⟨h,fun hA => by simpa using hA⟩
  | m+1 => by
    intro h
    rw [List.range_succ,List.filterMap_append,List.foldl_append] at h ⊢
    simp only [Finset.sum_range_succ,← add_assoc]
    have ih := row_has a A m
    revert h ih
    generalize ((List.range m).filterMap _).foldl Cert.Mark.Acc.step A = X
    intro h ih
    have en : (((a:ℤ)-176)*((a:ℤ)-176)-((a:ℤ)-176)*((m:ℤ)-176)+((m:ℤ)-176)*((m:ℤ)-176)) =
        modeNorm (modeAt a m) := by
      simp only [modeNorm,modeAt,Matrix.cons_val_zero,Matrix.cons_val_one]; ring
    have e0 : (a:ℤ)-176 = modeAt a m 0 := rfl
    have e1 : (m:ℤ)-176 = modeAt a m 1 := rfl
    simp only [List.filterMap_cons,List.filterMap_nil] at h ⊢
    rw [en] at h ⊢
    by_cases hc : 0 < (modeNorm (modeAt a m)).toNat ∧ (modeNorm (modeAt a m)).toNat ≤ Cert.cutoff
    · rw [ite_eq_left hc] at h ⊢
      have hc2 : (modeNorm (modeAt a m)).toNat ≤ 23232 := hc.2
      have hz : modeNorm (modeAt a m) = ((modeNorm (modeAt a m)).toNat : ℕ) := by omega
      simp only [List.foldl_cons,List.foldl_nil] at h ⊢
      rw [e0,e1] at h ⊢
      obtain ⟨g1,g2⟩ := step_has hz hc.1 hc2 h
      obtain ⟨i1,i2⟩ := ih g1
      exact ⟨i1,fun hA => g2 (i2 hA)⟩
    · rw [ite_eq_right hc] at h ⊢
      simp only [List.foldl_nil] at h ⊢
      obtain ⟨i1,i2⟩ := ih h
      have hn : ¬ Inside (modeAt a m) := by
        unfold Inside; unfold Cert.cutoff at hc; omega
      refine ⟨i1,fun hA => ?_⟩
      have := i2 hA
      simpa only [mixPart,diaPart,energyPart,hn,false_and,ite_false,add_zero] using this

theorem start_has : AHas ⟨Array.replicate (Cert.cutoff+1) ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,true⟩ (fun _ => 0) 0 0 := by
  refine ⟨by rw [Array.size_replicate]; rfl,fun n hn => ?_,has_zero,has_zero⟩
  have : n < Cert.cutoff+1 := by unfold Cert.cutoff; omega
  dsimp only
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_replicate,ite_eq_left this]
  exact has_zero

def rowsAcc (m : ℕ) : Cert.Mark.Acc :=
  ((List.range m).map fun a : ℕ =>
    Cert.Mark.rowModes (Cert.tables 1280) (Cert.Mark.markDisc 1280) ((a:ℤ)-176)).foldl
    (fun (a : Cert.Mark.Acc) (l : List (ℕ × Option (Cert.Mark.Three × Ball))) => l.foldl Cert.Mark.Acc.step a)
    ⟨Array.replicate (Cert.cutoff+1) ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,true⟩

theorem rows_has : ∀ m : ℕ, (rowsAcc m).ok = true → AHas (rowsAcc m)
      (fun n => ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range 353, mixPart n (modeAt a b))
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range 353, diaPart (modeAt a b))
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range 353, energyPart (modeAt a b))
  | 0 => fun _ => by
    simp only [Finset.sum_range_zero]
    exact start_has
  | m+1 => by
    intro h
    have e : rowsAcc (m+1) = (Cert.Mark.rowModes (Cert.tables 1280) (Cert.Mark.markDisc 1280)
        ((m:ℤ)-176)).foldl Cert.Mark.Acc.step (rowsAcc m) := by
      unfold rowsAcc
      rw [List.range_succ,List.map_append,List.foldl_append]
      rfl
    rw [e] at h ⊢
    simp only [Finset.sum_range_succ (n := m)]
    obtain ⟨h1,h2⟩ := row_has m _ 353 h
    exact h2 (rows_has m h1)

theorem accumulate_eq : Cert.Mark.accumulate (Cert.tables 1280) (Cert.Mark.markDisc 1280) = rowsAcc 353 := by
  unfold Cert.Mark.accumulate rowsAcc
  rw [parMap_eq]

theorem has_accumulate (h : (Cert.Mark.accumulate (Cert.tables 1280) (Cert.Mark.markDisc 1280)).ok = true) :
    AHas (Cert.Mark.accumulate (Cert.tables 1280) (Cert.Mark.markDisc 1280))
      (fun n => ∑ k ∈ modeBox, mixPart n k) (∑ k ∈ modeBox, diaPart k) (∑ k ∈ modeBox, energyPart k) := by
  rw [accumulate_eq] at h ⊢
  have := rows_has 353 h
  simp only [box_sum] at this
  exact this

/-! ## The radial function of the pair -/

attribute [local irreducible] modeBox

/-- Sum of the pair coefficients with the given norm. -/
def mixN (n : ℕ) : ℝ := ∑ k ∈ modeBox.filter (fun k => modeNorm k = n), mixV k

theorem mixPart_sum {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 23232) : ∑ k ∈ modeBox, mixPart n k = mixN n := by
  unfold mixN mixPart
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Inside k ∧ modeNorm k = n ↔ modeNorm k = n := by unfold Inside; omega
  simp only [this]

/-- Coefficients of the comparison of a mixed pair: the values above inside the cutoff, and
the squared moment outside. -/
structure Symbols (dia mix : Mode → ℝ) : Prop where
  low : ∀ k, modeNorm k ≤ 23232 → dia k = diaV k ∧ mix k = mixV k
  high : ∀ k, 23232 < modeNorm k → dia k = 2*moment rc k^2 ∧ mix k = moment rc k^2
  sd : Summable dia
  sm : Summable mix

def radialM (dia mix : Mode → ℝ) (d : ℝ) : ℝ :=
  W d + ∑' k, (8*dia k + 240*(mix k*wave (‖dual k‖*d)))

theorem inside_mix (F : ℕ → ℝ) : (∑ k ∈ modeBox.filter Inside, mixV k*F (modeNorm k).toNat) =
    ∑ n ∈ Finset.Icc 1 23232, mixN n*F n := by
  have hm : ∀ k ∈ modeBox.filter Inside, (modeNorm k).toNat ∈ Finset.Icc 1 23232 := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    unfold Inside at this
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  unfold mixN
  rw [Finset.sum_mul,Finset.filter_filter]
  have e : (modeBox.filter fun k => Inside k ∧ (modeNorm k).toNat = n) =
      modeBox.filter fun k => modeNorm k = n := by
    refine Finset.filter_congr fun k _ => ?_
    unfold Inside; omega
  rw [e]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2,Int.toNat_natCast]

theorem radialM_split {dia mix : Mode → ℝ} (hS : Symbols dia mix) {d A : ℝ} (hd : 0 ≤ d)
    (hA : ∀ x, 176*π*d ≤ x → |wave x| ≤ A) :
    radialM dia mix d ≤ W d+(8*diaV 0+240*mixV 0)+(8*∑ k ∈ modeBox, diaPart k)+
      ∑ n ∈ Finset.Icc 1 23232, mixN n*(240*wave (freqN n*d))+
      (moment (fun c => rc c*rc c) 0-moment rc 0*moment rc 0-∑ k ∈ modeBox, energyPart k)*(16+240*A) := by
  unfold radialM
  rw [add_assoc,add_assoc,add_assoc]
  apply add_le_add le_rfl
  rw [← add_assoc,← add_assoc,← inside_mix fun n => 240*wave (freqN n*d)]
  have h0 : HasSum (fun k : Mode => if k = 0 then 8*diaV 0+240*mixV 0 else 0) (8*diaV 0+240*mixV 0) :=
    hasSum_ite_eq 0 _
  have hdi : HasSum (fun k => 8*diaPart k) (8*∑ k ∈ modeBox, diaPart k) := by
    apply HasSum.mul_left
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    unfold diaPart
    rw [ite_eq_right]
    intro hi
    exact hk (inside_box hi.2)
  have hin : HasSum (fun k => if Inside k then mixV k*(240*wave (freqN (modeNorm k).toNat*d)) else 0)
      (∑ k ∈ modeBox.filter Inside, mixV k*(240*wave (freqN (modeNorm k).toNat*d))) := by
    rw [Finset.sum_filter]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [ite_eq_right]
    intro hi
    exact hk (inside_box hi.2)
  have hall := ((h0.add hdi).add hin).add (outside_energy.mul_right (16+240*A))
  have hw : Summable fun k => mix k*wave (‖dual k‖*d) :=
    Summable.of_norm_bounded hS.sm.norm fun k => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (wave_bound _)
  have hs : Summable fun k => 8*dia k+240*(mix k*wave (‖dual k‖*d)) :=
    (hS.sd.mul_left 8).add (hw.mul_left 240)
  refine hasSum_le (fun k => ?_) hs.hasSum hall
  by_cases hk : k = 0
  · subst hk
    have a1 : ¬ Outside 0 := by unfold Outside; rw [norm_zero_mode]; omega
    have a2 : ¬ Inside 0 := by unfold Inside; rw [norm_zero_mode]; omega
    have hz : dual 0 = 0 := by apply Complex.ext <;> simp [dual]
    obtain ⟨e1,e2⟩ := hS.low 0 (by rw [norm_zero_mode]; omega)
    rw [ite_eq_right a1,ite_eq_right a2,ite_eq_left rfl,diaPart,ite_eq_right a2,e1,e2,hz,norm_zero,
      zero_mul,show wave 0 = 1 by simp [wave]]
    linarith
  · have hp := norm_pos hk
    rw [ite_eq_right hk]
    by_cases hc : Outside k
    · have a2 : ¬ Inside k := by unfold Inside; unfold Outside at hc; omega
      obtain ⟨-,-,hf⟩ := outside_mode hc
      obtain ⟨e1,e2⟩ := hS.high k hc
      rw [ite_eq_left hc,ite_eq_right a2,diaPart,ite_eq_right a2,e1,e2]
      have := (le_abs_self _).trans (hA (‖dual k‖*d) (mul_le_mul_of_nonneg_right hf.le hd))
      have h3 := mul_le_mul_of_nonneg_left this (sq_nonneg (moment rc k))
      linarith
    · have a2 : Inside k := by unfold Inside; unfold Outside at hc; omega
      have hz : modeNorm k = ((modeNorm k).toNat : ℕ) := by omega
      obtain ⟨e1,e2⟩ := hS.low k a2.2
      rw [ite_eq_right hc,ite_eq_left a2,diaPart,ite_eq_left a2,e1,e2,← dual_freq k hz]
      linarith

/-- The oscillating part. -/
def oscM (d : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 23232, 240*mixN n*wave (freqN n*d) +
  ∑ i, planeWeight i*wave (((waves i).1/20 : ℝ)*d)

/-- What a successful computation of the spectrum gives. -/
theorem spec_sound {s : Cert.Mark.Spec} (h : Cert.Mark.spec 1280 = some s) :
    ∃ C : Array Ball, s.trm = Cert.Mark.terms C ∧
      (∀ n, 1 ≤ n → n ≤ 23232 → (C.getD n ⟨0,0⟩).Has (mixN n)) ∧
      ∀ {dia mix : Mode → ℝ}, Symbols dia mix → ∀ {d A : ℝ}, 0 ≤ d →
        (∀ x, 176*π*d ≤ x → |wave x| ≤ A) →
        radialM dia mix d ≤ s.ch/Cert.S+240*(s.th/Cert.S)*A+oscM d := by
  unfold Cert.Mark.spec at h
  dsimp only at h
  split at h
  swap; · exact absurd h (by simp)
  rename_i ok
  split at h
  · exact absurd h (by simp)
  rename_i k tail hk
  have hacc := has_accumulate ok
  obtain ⟨⟨hK,hK'⟩,hT⟩ := has_constants hacc.2.2.2 hk
  have h1 := hi_cast ((((hK'.add hacc.2.2.1).scale 8).add (hT.scale 16)).add (hK.scale 240) |>.add
    (has_waves.divN (n := 15) (by norm_num))) le_rfl
  have h2 := hi_cast hT le_rfl
  cases Option.some.inj h
  refine ⟨_,rfl,fun n n1 n2 => by rw [← mixPart_sum n1 n2]; exact hacc.2.1 n n2,?_⟩
  intro dia mix hS d A hd hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA _ le_rfl)
  have h3 := radialM_split hS hd hA
  have h4 := mul_le_mul_of_nonneg_right h2 hA0
  have eW : W d = (∑ i, planeWeight i)/15+∑ i, planeWeight i*wave (((waves i).1/20 : ℝ)*d) := by
    unfold W waveTerm
    rw [Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have eC : ∑ n ∈ Finset.Icc 1 23232, mixN n*(240*wave (freqN n*d)) =
      ∑ n ∈ Finset.Icc 1 23232, 240*mixN n*wave (freqN n*d) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [eW,eC] at h3
  unfold oscM
  dsimp only
  push_cast at h1
  linarith

end Sixteen.Mark
