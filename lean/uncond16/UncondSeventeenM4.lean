import SeventeenM3
import Uncond.MarkFinal
import Uncond.MarkCertificate
import Uncond.Certificate
import Uncond.Ell

/-!
# The marked radial bounds, and seventeen points with one premise left

`Seventeen.Marked.RadialBounds` compares, for each ordered pair of sixteen sites of which one
(index 0) is served with radius 799/800, a radial function with a constant. Up to the choice
of the constant t there are two cases.

* Two ordinary sites. The comparison differs from the function `Sixteen.D + Sixteen.R` of the
  sixteen-point theorem by a constant, which is absorbed in t. The bound is
  `Cert.certOK_sound Cert.cert_ok`, already used for sixteen points.
* The marked site and an ordinary one. `Cert.Mark.certOK_sound` (proved without
  `native_decide`) reduces it to a boolean check, evaluated in `Uncond/MarkCertificate.lean`.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Seventeen.Marked
attribute [local instance] markedData

/-! ## The repair cost -/

theorem policy_same : ∀ i j : Fin 16, (policy i j).left = (Sixteen.policy i j).left ∧
    (policy i j).right = (Sixteen.policy i j).right ∧ (policy i j).weight = (Sixteen.policy i j).weight := by
  intro i j
  fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl,rfl⟩

theorem charge_same (i j : Index) (a : Motion) (x y : ℂ) :
    charge i j a x y = Sixteen.Mark.chargeC (rad i) (rad j) a x y := rfl

theorem D_same (i j : Index) (r : ℝ) : D i j r = Sixteen.Mark.DC (rad i) (rad j) r := by
  have h (x y : ℂ) : payoff i j x y = Sixteen.Mark.payoffC (rad i) (rad j) x y := by
    obtain ⟨h1,h2,h3⟩ := policy_same (square x).1 (square x).2
    unfold payoff blend
    dsimp only
    rw [h1,h2,h3]
    rfl
  unfold D sectorCost directionCost
  simp only [h]
  rfl

theorem rad_zero : rad 0 = Sixteen.Mark.sM := by norm_num [rad,Sixteen.Mark.sM]
theorem rad_other {i : Index} (h : i ≠ 0) : rad i = 1 := ite_eq_right h

theorem ordinary_cost (r : ℝ) : Sixteen.Mark.DC 1 1 r = Sixteen.D r := by
  have h (x y : ℂ) : Sixteen.Mark.payoffC 1 1 x y = Sixteen.payoff x y := by
    have hc (a) : Sixteen.Mark.chargeC 1 1 a x y = Sixteen.charge a x y := by
      unfold Sixteen.Mark.chargeC Sixteen.charge
      have e1 : Sixteen.Mark.missC 1 y = Sixteen.H y := by rw [Sixteen.H_eq]; rfl
      have e2 : Sixteen.Mark.tauC 1 a x = Sixteen.tau a x := by
        unfold Sixteen.Mark.tauC Sixteen.tau; simp only [one_pow]
      rw [e1,e2]
      rfl
    unfold Sixteen.Mark.payoffC Sixteen.payoff
    simp only [hc]
  unfold Sixteen.Mark.DC Sixteen.Mark.sectorC Sixteen.Mark.directionC
  simp only [h]
  rfl

/-! ## The multipliers -/

theorem shift_same : ∀ i : Fin 325, (shifts i).i = (Sixteen.shifts i).i ∧ (shifts i).j = (Sixteen.shifts i).j ∧
    (shifts i).alpha = (Sixteen.shifts i).alpha ∧ (shifts i).beta = (Sixteen.shifts i).beta ∧
    (shifts i).excess = (Sixteen.shifts i).excess ∧ (shifts i).core = (Sixteen.shifts i).core := by
  decide +kernel

theorem mult_same {w : Shift → ℕ} {w' : Sixteen.Shift → ℕ} (h : ∀ i, w (shifts i) = w' (Sixteen.shifts i))
    (k : Mode) : (average w).mult k = (Sixteen.average w').mult k := by
  rw [multiplier_formula,Sixteen.multiplier_formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1,h2,-⟩ := shift_same i
  have e (k : Mode) : cosinePair (shifts i) k = Sixteen.cosinePair (Sixteen.shifts i) k := by
    unfold cosinePair Sixteen.cosinePair
    rw [h1,h2]
  rw [h i,shift_formula,Sixteen.shift_formula,e,e,e]
  rfl

theorem P_same (k : Mode) : P.mult k = Sixteen.P.mult k := mult_same (fun i => (shift_same i).2.2.1) k
theorem Q_same (k : Mode) : Q.mult k = Sixteen.Q.mult k := mult_same (fun i => (shift_same i).2.2.2.1) k
theorem excess_same (k : Mode) : excessOp.mult k = Sixteen.excessOp.mult k :=
  mult_same (fun i => (shift_same i).2.2.2.2.1) k
theorem core_same (k : Mode) : coreOp.mult k = Sixteen.coreOp.mult k :=
  mult_same (fun i => (shift_same i).2.2.2.2.2) k
theorem ell_same (k : Mode) : ell P Q k = Sixteen.ell Sixteen.P Sixteen.Q k := by
  unfold ell Sixteen.ell; rw [P_same,Q_same]

/-! ## Fourier coefficients of the signals of one site -/

open Sixteen.Mark (e0 hV dV cV uV nV vV yV crossV diaV mixV sM)

theorem const_mode (a : ℝ) (k : Mode) : hat (fun _ => a) k = ((a*e0 k : ℝ) : ℂ) := by
  rw [constant_hat]
  unfold e0
  by_cases h : k = 0
  · subst h; simp
  · rw [ite_eq_right h,ite_eq_right h]; simp

theorem small_mode {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (k : Mode) :
    hat (smallDisk a) k = ((if k = 0 then π*a^2/area else π*a*J1 (a*‖dual k‖)/(√3*‖dual k‖) : ℝ) : ℂ) := by
  by_cases h : k = 0
  · subst h; rw [ite_eq_left rfl]; exact disk_mean ha hb
  · rw [ite_eq_right h]; exact disk_transform h ha hb

theorem miss_mode (i : Index) (k : Mode) : hat (fun y => miss i (rep y)) k = (hV (rad i) k : ℂ) := by
  have h : (fun y => miss i (rep y)) = fun y => 1 - smallDisk (rad i) y := by
    funext y; rw [miss,smallDisk]; split_ifs <;> norm_num <;> linarith
  rw [h,hat_sub (BM.const 1) (small_good _),const_mode,
    small_mode ((by norm_num : (0:ℝ) ≤ 3995/4000).trans (rad_lo i)) (rad_hi i),← Complex.ofReal_sub,one_mul]
  rfl

theorem miss_one_eq (x : ℂ) : miss 1 x = H x := by
  rw [H_eq,miss,rad_other (by decide)]

theorem c_mode (i : Index) (k : Mode) : hat (C₁ i) k = (cV k : ℂ) := by
  have hr : hat (fun x => r (rep x)) k = (moment rc k : ℂ) := tile_hat _ _
  unfold C₁
  rw [hat_sub (bmR.comp rep_meas) (BM.const _),hr,const_mode,← Complex.ofReal_sub]
  rfl

theorem h_mode (k : Mode) : hat (fun x => h (rep x)) k = ((hV 1 k - moment zc k : ℝ) : ℂ) := by
  have hz : hat (fun x => z (rep x)) k = (moment zc k : ℂ) := tile_hat _ _
  have hh : hat (fun x => H (rep x)) k = (hV 1 k : ℂ) := by
    have := miss_mode 1 k
    rw [rad_other (by decide)] at this
    rw [← this]
    simp only [miss_one_eq]
  unfold h
  rw [hat_sub (bmH.comp rep_meas) (bmZ.comp rep_meas),hz,hh,← Complex.ofReal_sub]

theorem u_mode (i : Index) (k : Mode) : hat (U₁ i) k = (uV (rad i) k : ℂ) := by
  have hm : hat (fun x => 2*miss i (rep x)) k = ((2*hV (rad i) k : ℝ) : ℂ) := by
    have e : (fun x => 2*miss i (rep x)) = fun x => miss i (rep x)*2 := by funext x; ring
    rw [e,hat_right (fun x => miss i (rep x)),miss_mode]
    push_cast; ring
  have hg : BM (fun x => h (rep x)) := (bmH.sub bmZ).comp rep_meas
  unfold U₁
  rw [hat_sub (((BM.const _).mul ((missBM i).comp rep_meas)).sub (BM.const _)) hg,
    hat_sub ((BM.const _).mul ((missBM i).comp rep_meas)) (BM.const _),hm,h_mode,const_mode,
    ← Complex.ofReal_sub,← Complex.ofReal_sub]
  rfl

theorem n_mode (i : Index) (k : Mode) : hat (N₁ i) k = (nV (rad i) k : ℂ) := by
  unfold N₁
  rw [hat_sub ((missBM i).comp rep_meas) (BM.const _),miss_mode,const_mode,← Complex.ofReal_sub]
  rfl

theorem v_mode (i : Index) (k : Mode) : hat (V₁ i) k = (vV (rad i) k : ℂ) := by
  unfold V₁
  rw [hat_sub ((uGood i).add (BM.const _)) ((nGood i).mul (BM.const _)),hat_add (uGood i) (BM.const _),
    hat_right,u_mode,n_mode,const_mode,← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_sub]
  rfl

theorem d_mode (i : Index) (k : Mode) : hat (L₁ i) k = (dV k : ℂ) :=
  small_mode (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num) k

theorem y_mode (i : Index) (k : Mode) : hat (Y₁ i) k = (yV (rad i) k : ℂ) := by
  unfold Y₁
  rw [B_hat _ (cGood i) (uGood i) (F_good (nGood i) (lGood i)) (vGood i),
    F_hat (nGood i) (lGood i),c_mode,u_mode,n_mode,d_mode,v_mode,excess_same,core_same,Q_same]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add]
  rfl

theorem entry_value (i j : Index) (k : Mode) : entry i j k = crossV (rad i) (rad j) k := by
  unfold entry realMode crossV
  rw [y_mode,y_mode,u_mode,u_mode,c_mode,ell_same]
  simp only [Complex.ofReal_re]

/-! ## The two radial functions -/

theorem entry_congr {i j i' j' : Index} (h : rad i = rad i') (g : rad j = rad j') :
    entry i j = entry i' j' := by
  funext k; rw [entry_value,entry_value,h,g]

theorem radial_congr {i j i' j' : Index} (h : rad i = rad i') (g : rad j = rad j') (x : ℝ) :
    radial i j x = radial i' j' x := by unfold radial; rw [entry_congr h g]

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem radial_origin (i j : Index) : radial i j 0 = ∑' k, entry i j k := by
  unfold radial; simp only [mul_zero,wave_zero,mul_one]

theorem wave_sum (i j : Index) (x : ℝ) : Summable fun k => entry i j k*wave (‖dual k‖*x) :=
  Summable.of_norm_bounded (entry_sum i j).norm fun k => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Sixteen.wave_bound _)

theorem diag_value : diag = radial 0 0 0 + 15*radial 1 1 0 := by
  have h (i : Fin 15) : radial i.succ i.succ 0 = radial 1 1 0 := by
    have e : rad i.succ = rad 1 := by rw [rad_other (Fin.succ_ne_zero i),rad_other (by decide)]
    exact radial_congr e e 0
  unfold diag
  rw [Fin.sum_univ_succ]
  simp only [h]
  simp

theorem symbols : Sixteen.Mark.Symbols (fun k => entry 0 0 k + entry 1 1 k)
    (fun k => (entry 0 1 k + entry 1 0 k)/2) where
  low k _ := by
    have h1 : rad 1 = 1 := rad_other (by decide)
    simp only [entry_value,rad_zero,h1]
    exact ⟨add_comm _ _,by unfold mixV; rw [add_comm]⟩
  high k hk := by
    have hf : 176*π < ‖dual k‖ := (Sixteen.outside_mode hk).2.2
    have h0 := tail 0 0 k hf
    have h1 := tail 1 1 k hf
    refine ⟨?_,tail 0 1 k hf⟩
    change _ = 2*(moment rc k)^2
    linarith
  sd := (entry_sum 0 0).add (entry_sum 1 1)
  sm := ((entry_sum 0 1).add (entry_sum 1 0)).div_const 2

theorem mixed_value (x : ℝ) :
    Sixteen.Mark.radialM (fun k => entry 0 0 k + entry 1 1 k) (fun k => (entry 0 1 k + entry 1 0 k)/2) x =
      W x + 8*(radial 0 0 0 + radial 1 1 0) + 120*(radial 0 1 x + radial 1 0 x) := by
  have h1 := ((entry_sum 0 0).hasSum.add (entry_sum 1 1).hasSum).mul_left 8
  have h2 := ((wave_sum 0 1 x).hasSum.add (wave_sum 1 0 x).hasSum).mul_left 120
  have h := (h1.add h2).tsum_eq
  rw [← radial_origin,← radial_origin] at h
  unfold Sixteen.Mark.radialM
  rw [add_assoc]
  refine congrArg₂ (· + ·) rfl (Eq.trans (tsum_congr fun k => ?_) h)
  change 8*(entry 0 0 k + entry 1 1 k) + 240*((entry 0 1 k + entry 1 0 k)/2*wave (‖dual k‖*x)) = _
  ring

theorem coeff_value (k : Mode) : Sixteen.coeff k = crossV 1 1 k := by
  by_cases hk : k = 0
  · subst hk
    have h := Sixteen.coeff_zero
    have e : Sixteen.constantMode = 256*crossV 1 1 0 := by
      unfold Sixteen.constantMode Sixteen.realCoeff crossV yV vV uV nV cV dV hV e0 Sixteen.mu Sixteen.q
      simp only [ite_true]
      ring
    linarith
  · rw [Sixteen.coeff_nonzero hk]
    unfold Sixteen.nonconstant Sixteen.realCoeff crossV yV vV uV nV cV dV hV e0
    simp only [ite_eq_right hk,one_mul,one_div,inv_mul_eq_div]
    ring

theorem ordinary_value (x : ℝ) : Sixteen.R x = 16*radial 1 1 0 + 240*radial 1 1 x + W x := by
  have h1 := (entry_sum 1 1).hasSum.mul_left 16
  have h2 := (wave_sum 1 1 x).hasSum.mul_left 240
  have h := (h1.add h2).tsum_eq
  rw [← radial_origin] at h
  unfold Sixteen.R
  refine congrArg₂ (· + ·) (Eq.trans (tsum_congr fun k => ?_) h) rfl
  unfold Sixteen.radialMode
  rw [coeff_value,entry_value,rad_other (by decide : (1:Index) ≠ 0)]
  change crossV 1 1 k*(16+240*wave (‖dual k‖*x)) = _
  ring

/-! ## The bounds -/

theorem comparison_comm (i j : Index) (x : ℝ) : comparison i j x = comparison j i x := by
  unfold comparison; ring

theorem ordinary_pair {i j : Index} (hi : i ≠ 0) (hj : j ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 60) :
    comparison i j x < -3/64 + (radial 0 0 0 - radial 1 1 0) := by
  have h := Cert.certOK_sound Cert.cert_ok x hx
  rw [ordinary_value] at h
  have e1 : rad i = rad 1 := by rw [rad_other hi,rad_other (by decide)]
  have e2 : rad j = rad 1 := by rw [rad_other hj,rad_other (by decide)]
  unfold comparison directed
  rw [diag_value,radial_congr e1 e2,radial_congr e2 e1,D_same,D_same,rad_other hi,rad_other hj,
    ordinary_cost]
  linarith

theorem mixed_pair {j : Index} (hj : j ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 60) :
    comparison 0 j x < -7*(-3/64 + (radial 0 0 0 - radial 1 1 0)) := by
  have h := Cert.Mark.certOK_sound Cert.Mark.cert_ok symbols x hx
  rw [mixed_value] at h
  have e2 : rad j = rad 1 := by rw [rad_other hj,rad_other (by decide)]
  have d1 : D 0 j x = Cert.Mark.DM true x := by
    rw [D_same,rad_zero,rad_other hj]; rfl
  have d2 : D j 0 x = Cert.Mark.DM false x := by
    rw [D_same,rad_zero,rad_other hj]; rfl
  unfold Cert.Mark.meanD at h
  unfold comparison directed
  rw [diag_value,radial_congr rfl e2,radial_congr e2 rfl,d1,d2]
  linarith

/-- The marked radial bounds. -/
theorem radialBounds : RadialBounds := by
  refine ⟨-3/64 + (radial 0 0 0 - radial 1 1 0),fun i j hij x hx => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left (Or.inl rfl)]
    exact mixed_pair hij hx
  · by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (Or.inr rfl),comparison_comm]
      exact mixed_pair hi hx
    · rw [ite_eq_right (not_or.mpr ⟨hi,hj⟩)]
      exact ordinary_pair hi hj hx

end Seventeen.Marked

end

open Seventeen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Every 17 points in the plane can be covered by disjoint open unit disks, provided the
final triangle inequality holds. -/
theorem seventeen_coverable_one_premise
    (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) :
    DiskCover.Universal 17 :=
  seventeen_coverable_uncond Seventeen.Marked.radialBounds H_phi_neg

#print axioms Cert.Mark.certOK_sound
#print axioms Cert.certOK_sound
#print axioms Seventeen.Marked.radialBounds
#print axioms seventeen_coverable_one_premise
