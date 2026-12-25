import Sixteen
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The moments of the cell tables as finite sums

`moment_sector` folds the integral over all holes onto one sector,
`sector_rows` integrates exactly in the second coordinate, and the
remaining integral uses a rounded ten point Gauss rule on 128 panels.
`rule_error` bounds its error for any holomorphic integrand; the bounds
come from the extension `integrand` of the real integrand `panelFn`.
-/

noncomputable section
open scoped Classical Real ENNReal NNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry
namespace Sixteen

/-! ## Folding onto one sector -/

def phase (k : Mode) (x : ℂ) := Real.cos (dual k*x).re

theorem dual_re (k : Mode) (x : ℂ) :
    (dual k*x).re = π*k 0*x.re + π*(2*k 1-k 0)/√3*x.im := by
  simp only [dual,Complex.mul_re]; ring

theorem phase_turn (k : Mode) (x : ℂ) : phase k (turn*x) = phase (nextK k) x := by
  unfold phase
  rw [← Real.cos_neg]
  congr 1
  rw [dual_re,dual_re]
  simp only [turn,nextK,Complex.mul_re,Complex.mul_im,Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  field_simp
  ring_nf
  rw [root_sq]; ring

theorem phase_conj (k : Mode) (x : ℂ) : phase k x + phase k (conj x) =
    2*(Real.cos (π*k 0*x.re) * Real.cos (π*(2*k 1-k 0)/√3*x.im)) := by
  unfold phase
  rw [dual_re,dual_re]
  simp only [Complex.conj_re,Complex.conj_im,mul_neg,Real.cos_add,Real.cos_neg,Real.sin_neg]
  ring

theorem local_turn (x : ℂ) : localCell (turn*x) = localCell x := by
  unfold localCell; rw [low_turn,norm_mul,turn_norm,one_mul]
theorem local_conj (x : ℂ) : localCell (conj x) = localCell x := by
  unfold localCell; rw [low_conj,Complex.norm_conj]

theorem phase_bm (k : Mode) (w : Cell → ℝ) : BM fun x => phase k x * w (localCell x) :=
  BM.mul ⟨by unfold phase; fun_prop,1,fun _ => Real.abs_cos_le_one _⟩
    ((BM.finite w).comp local_meas)

/-- One of the three coordinate integrals over the fundamental sector. -/
def sectorPart (w : Cell → ℝ) (i m : ℤ) :=
  ∫ x, Real.cos (π*i*x.re) * Real.cos (π*m/√3*x.im) * w (square x) ∂inSector

theorem moment_sector (w : Cell → ℝ) (k : Mode) : moment w k = 4/area *
    (sectorPart w (k 0) (2*k 1-k 0) + sectorPart w (nextK k 0) (2*nextK k 1-nextK k 0) +
      sectorPart w (nextK (nextK k) 0) (2*nextK (nextK k) 1-nextK (nextK k) 0)) := by
  let f := fun (l : Mode) x => phase l x * w (localCell x)
  have hi (l : Mode) (ν : Measure ℂ) [IsFiniteMeasure ν] : Integrable (f l) ν := (phase_bm l w).int ν
  have hic (l : Mode) (ν : Measure ℂ) [IsFiniteMeasure ν] : Integrable (fun x => f l (conj x)) ν :=
    ((phase_bm l w).comp (by fun_prop)).int ν
  have ht (l : Mode) (x : ℂ) : f l (turn*x) = f (nextK l) x := by
    unfold f; rw [phase_turn,local_turn]
  have step (l : Mode) : (∫ x, f (nextK l) x ∂inHoles) = ∫ x, f l x ∂inHoles := by
    rw [← spin_inv (f l)]; simp only [ht]
  let G := fun x => f k x + f (nextK k) x + f (nextK (nextK k)) x
  have hG : Integrable G inHoles := ((hi _ _).add (hi _ _)).add (hi _ _)
  have h3 : (∫ x, G x ∂inHoles) = 3 * ∫ x, f k x ∂inHoles := by
    unfold G
    rw [integral_add ((hi _ _).fun_add (hi _ _)) (hi _ _),integral_add (hi _ _) (hi _ _),
      step (nextK k),step k]
    ring
  have hf := fold_integral hG (fun z => by unfold G; simp only [ht,next_three]; ring)
  have part (l : Mode) : (∫ x, f l x ∂inSector) + (∫ x, f l (conj x) ∂inSector) =
      2 * sectorPart w (l 0) (2*l 1-l 0) := by
    rw [← integral_add (hi _ _) (hic _ _),sectorPart,← integral_const_mul]
    apply setIntegral_congr_fun sector_meas
    intro x hx
    unfold f
    simp only
    rw [local_conj,local_eq hx,← add_mul,phase_conj]
    push_cast
    ring
  have hs : (∫ x, G x ∂inSector) = (∫ x, f k x ∂inSector) + (∫ x, f (nextK k) x ∂inSector) +
      ∫ x, f (nextK (nextK k)) x ∂inSector := by
    unfold G
    rw [integral_add ((hi _ _).fun_add (hi _ _)) (hi _ _),integral_add (hi _ _) (hi _ _)]
  have hc : (∫ x, G (conj x) ∂inSector) = (∫ x, f k (conj x) ∂inSector) +
      (∫ x, f (nextK k) (conj x) ∂inSector) + ∫ x, f (nextK (nextK k)) (conj x) ∂inSector := by
    unfold G
    rw [integral_add ((hic _ _).fun_add (hic _ _)) (hic _ _),integral_add (hic _ _) (hic _ _)]
  rw [moment_formula]
  change (∫ x, f k x ∂inHoles)/area = _
  have p1 := part k
  have p2 := part (nextK k)
  have p3 := part (nextK (nextK k))
  rw [div_mul_eq_mul_div]
  apply congrArg (· / area)
  linarith only [h3,hf,hs,hc,p1,p2,p3]

/-! Exact integration in the second coordinate. -/

def cutX (b : ℕ) (y : ℝ) := chord y + (b/16 : ℝ)*widthAt y
def seg (f X Y : ℝ) := if f = 0 then Y-X else (Real.sin (f*Y)-Real.sin (f*X))/f

theorem seg_integral (f X Y : ℝ) : (∫ x in X..Y, Real.cos (f*x)) = seg f X Y := by
  unfold seg
  split
  · next h => simp [h]
  · next h =>
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) h,integral_cos]
    simp only [smul_eq_mul]; ring

theorem slice (f c w : ℝ) (b : ℕ) :
    w * (∫ s in (b/16 : ℝ)..((b+1:ℕ)/16 : ℝ), Real.cos (f*(c+s*w))) =
      seg f (c+(b/16:ℝ)*w) (c+((b+1:ℕ)/16:ℝ)*w) := by
  rw [← seg_integral]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (b/16 : ℝ)) (b := ((b+1:ℕ)/16 : ℝ))
    (fun x => Real.cos (f*x)) w c
  rw [smul_eq_mul] at h
  rw [mul_comm (b/16:ℝ) w,mul_comm (((b+1:ℕ):ℝ)/16) w,← h]
  simp only [mul_comm w]

theorem bin_eq {n : ℕ} (hn : n < 16) {x : ℝ} (hx : x ∈ Set.Ico (n/16 : ℝ) ((n+1:ℕ)/16 : ℝ)) :
    bin x = ⟨n,hn⟩ := by
  have h : ⌊16*x⌋₊ = n := by
    rw [Nat.floor_eq_iff (by linarith [hx.1,show (0:ℝ) ≤ n/16 by positivity])]
    have h1 := hx.1; have h2 := hx.2
    push_cast at h2
    constructor <;> linarith
  apply Fin.ext
  simp only [bin,h]
  omega

/-- Integral over the whole second coordinate, for a function of its bin. -/
theorem bins_integral {g : ℝ → ℝ} (hg : Continuous g) (w : Fin 16 → ℝ) :
    (∫ s in Set.Icc (0:ℝ) 1, g s * w (bin s)) =
      ∑ b : Fin 16, w b * ∫ s in (b.val/16 : ℝ)..((b.val+1:ℕ)/16 : ℝ), g s := by
  have hb : BM fun s : ℝ => w (bin s) := (BM.finite w).comp bin_meas
  obtain ⟨C,hC⟩ := hb.bd
  have hI (a b : ℝ) : IntervalIntegrable (fun s => g s * w (bin s)) volume a b := by
    rw [intervalIntegrable_iff]
    exact ((hg.intervalIntegrable a b).def').mul_bdd (c := C)
      hb.meas.aestronglyMeasurable (Eventually.of_forall hC)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := 16)
    (a := fun n : ℕ => (n/16 : ℝ)) (f := fun s => g s * w (bin s)) (μ := volume) (fun n _ => hI _ _)
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_div,div_self] at h
  rw [← h,← Fin.sum_univ_eq_sum_range
    (fun n => ∫ s in (n/16 : ℝ)..((n+1:ℕ)/16 : ℝ), g s * w (bin s)) 16]
  refine sum_congr rfl fun b _ => ?_
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by push_cast; linarith),
    intervalIntegral.integral_of_le (by push_cast; linarith),← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro s hs
  simp only [bin_eq b.isLt hs]
  ring

/-- Row function: everything except the cosine in y, for a fixed first bin. -/
def rowSum (w : Cell → ℝ) (m : ℤ) (a : Fin 16) (y : ℝ) :=
  ∑ b : Fin 16, w (a,b) * seg (π*m/√3) (cutX b y) (cutX (b+1) y)

theorem sector_rows (w : Cell → ℝ) (i m : ℤ) : sectorPart w i m =
    ∫ y in Set.Icc (0:ℝ) (1/2), Real.cos (π*i*y) * rowSum w m (bin (2*y)) y := by
  have hbm : BM fun x : ℂ => Real.cos (π*i*x.re) * Real.cos (π*m/√3*x.im) * w (square x) :=
    BM.mul (BM.mul ⟨by fun_prop,1,fun _ => Real.abs_cos_le_one _⟩
      ⟨by fun_prop,1,fun _ => Real.abs_cos_le_one _⟩) ((BM.finite w).comp square_meas)
  rw [sectorPart,sector_integral (hbm.int _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp only
  by_cases hw : widthAt y = 0
  · simp [hw,rowSum,cutX,seg]
  have hs (s : ℝ) : square (point y s) = (bin (2*y),bin s) := by
    simp only [square,point,timeAt,add_sub_cancel_left,mul_div_cancel_right₀ s hw]
  simp only [hs]
  have e : (fun s => Real.cos (π*i*(point y s).re) * Real.cos (π*m/√3*(point y s).im) *
      w (bin (2*y),bin s)) = fun s => Real.cos (π*i*y) *
        (Real.cos (π*m/√3*(chord y+s*widthAt y)) * w (bin (2*y),bin s)) := by
    funext s; simp only [point]; ring
  rw [e,integral_const_mul,bins_integral (g := fun s => Real.cos (π*m/√3*(chord y+s*widthAt y)))
    (by fun_prop) (fun b => w (bin (2*y),b)),mul_left_comm,mul_sum]
  congr 1
  unfold rowSum
  refine sum_congr rfl fun b _ => ?_
  rw [mul_left_comm,slice]
  simp only [cutX,Nat.cast_add,Nat.cast_one]

/-! ## The rounded Gauss rule -/

/-- Nodes and weights of the rounded ten point Gauss rule, over 2^48. -/
def gT : Fin 10 → ℤ :=
  ![-274130317432727, -243493690992024, -191236792413965, -121989958469035, -41904401097669,
    41904401097669, 121989958469035, 191236792413965, 243493690992024, 274130317432727]
def gW : Fin 10 → ℤ :=
  ![18766315086556, 42066815021536, 61667328786808, 75791843546736, 83182674269020,
    83182674269020, 75791843546736, 61667328786808, 42066815021536, 18766315086556]

theorem gW_nonneg : ∀ q, 0 ≤ gW q := by decide +kernel
theorem gT_bound : ∀ q, |gT q| ≤ 2^48 := by decide +kernel
theorem gW_sum : ∑ q, gW q = 2^49 := by decide +kernel
theorem rule_int : ∀ n : Fin 20,
    |((n.val:ℤ)+1) * ∑ q, gW q * gT q ^ n.val - (1+(-1)^n.val) * (2^48)^(n.val+1)| * 2^48 ≤
      ((n.val:ℤ)+1) * (2^48)^(n.val+1) := by decide +kernel

def nodeT (q : Fin 10) : ℝ := gT q / 2^48
def nodeW (q : Fin 10) : ℝ := gW q / 2^48

theorem nodeW_nonneg (q : Fin 10) : 0 ≤ nodeW q :=
  div_nonneg (by exact_mod_cast gW_nonneg q) (by positivity)
theorem nodeT_bound (q : Fin 10) : |nodeT q| ≤ 1 := by
  unfold nodeT
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^48),div_le_one (by positivity)]
  exact_mod_cast gT_bound q
theorem nodeW_sum : ∑ q, nodeW q = 2 := by
  unfold nodeW
  rw [← sum_div,show (∑ q, (gW q : ℝ)) = 2^49 by exact_mod_cast gW_sum]
  norm_num

theorem rule_moment {n : ℕ} (hn : n < 20) :
    |(∫ t in (-1:ℝ)..1, t^n) - ∑ q, nodeW q * nodeT q^n| ≤ 1/2^48 := by
  have h := rule_int ⟨n,hn⟩
  have h' : |((n:ℝ)+1) * ∑ q, (gW q:ℝ) * (gT q:ℝ)^n - (1+(-1)^n) * (2^48)^(n+1)| * 2^48 ≤
      ((n:ℝ)+1) * (2^48)^(n+1) := by exact_mod_cast h
  have e : ∑ q, nodeW q * nodeT q^n = (∑ q, (gW q:ℝ) * (gT q:ℝ)^n) / (2^48)^(n+1) := by
    rw [sum_div]
    refine sum_congr rfl fun q _ => ?_
    unfold nodeW nodeT
    rw [div_pow,div_mul_div_comm,pow_succ' _ n]
  rw [e,integral_pow]
  have hp : (0:ℝ) < (2^48)^(n+1) := by positivity
  have hq : (0:ℝ) < (n:ℝ)+1 := by positivity
  set A := ∑ q, (gW q:ℝ) * (gT q:ℝ)^n
  set B : ℝ := (2^48)^(n+1)
  have e2 : ((1:ℝ)^(n+1) - (-1)^(n+1))/((n:ℝ)+1) - A/B =
      -((((n:ℝ)+1)*A - (1+(-1)^n)*B)/(((n:ℝ)+1)*B)) := by
    field_simp
    ring
  rw [e2,abs_neg,abs_div,abs_of_pos (mul_pos hq hp),div_le_div_iff₀ (mul_pos hq hp) (by positivity),
    one_mul]
  exact h'

/-- The rule applied to a complex function on [-1,1]. -/
def ruleErr (f : ℝ → ℂ) : ℂ := (∫ t in (-1:ℝ)..1, f t) - ∑ q, (nodeW q : ℂ) * f (nodeT q)

theorem ruleErr_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ruleErr (fun t => f t + g t) = ruleErr f + ruleErr g := by
  unfold ruleErr
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num)]))]
  simp only [mul_add,sum_add_distrib]
  ring

theorem ruleErr_bound {g : ℝ → ℂ} {C : ℝ} (hg : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖g t‖ ≤ C) :
    ‖ruleErr g‖ ≤ 4*C := by
  have h1 : ‖∫ t in (-1:ℝ)..1, g t‖ ≤ C * |1-(-1)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hg t (by
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact ⟨ht.1.le,ht.2⟩)
  have h2 : ‖∑ q, (nodeW q : ℂ) * g (nodeT q)‖ ≤ 2*C := by
    calc _ ≤ ∑ q, nodeW q * C := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nodeW_nonneg q)]
          exact mul_le_mul_of_nonneg_left (hg _ (abs_le.mp (nodeT_bound q))) (nodeW_nonneg q)
      _ = 2*C := by rw [← sum_mul,nodeW_sum]
  norm_num at h1
  unfold ruleErr
  linarith [norm_sub_le (∫ t in (-1:ℝ)..1, g t) (∑ q, (nodeW q : ℂ) * g (nodeT q))]

theorem ruleErr_poly (a : ℕ → ℂ) {m : ℝ} (ha : ∀ n, ‖a n‖ ≤ m) :
    ‖ruleErr (fun t => ∑ n ∈ range 20, a n * (t:ℂ)^n)‖ ≤ 20*m/2^48 := by
  have e : ruleErr (fun t => ∑ n ∈ range 20, a n * (t:ℂ)^n) =
      ∑ n ∈ range 20, a n * (((∫ t in (-1:ℝ)..1, t^n) - ∑ q, nodeW q * nodeT q^n : ℝ) : ℂ) := by
    unfold ruleErr
    rw [intervalIntegral.integral_finsetSum fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [mul_sum]
    rw [sum_comm,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul]
    push_cast [← intervalIntegral.integral_ofReal]
    rw [mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl fun q _ => by ring
  rw [e]
  calc _ ≤ ∑ n ∈ range 20, m * (1/2^48) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (ha n) (rule_moment (mem_range.mp hn)) (abs_nonneg _)
          ((norm_nonneg _).trans (ha n))
    _ = _ := by simp; ring

theorem coeff_le {F : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ sphere c r, ‖F z‖ ≤ M) (n : ℕ) :
    ‖(cauchyPowerSeries F c r).coeff n‖ ≤ M * r⁻¹^n := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le F c r n).trans ?_
  rw [abs_of_pos hr]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : ‖∫ θ in (0:ℝ)..2*π, ‖F (circleMap c r θ)‖‖ ≤ M * |2*π-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [norm_norm]; exact hM _ (circleMap_mem_sphere c hr.le θ)
  rw [sub_zero,abs_of_pos Real.two_pi_pos] at h
  rw [inv_mul_le_iff₀ Real.two_pi_pos]
  linarith [le_abs_self (∫ θ in (0:ℝ)..2*π, ‖F (circleMap c r θ)‖),
    Real.norm_eq_abs (∫ θ in (0:ℝ)..2*π, ‖F (circleMap c r θ)‖)]

/-- Error of the ten point rule for a function holomorphic near the panel. -/
theorem rule_error {F : ℂ → ℂ} {c : ℂ} {η R m M : ℝ} (hη : 0 < η) (hR : η < R)
    (hd : DifferentiableOn ℂ F (closedBall c R))
    (hm : ∀ z ∈ sphere c η, ‖F z‖ ≤ m) (hM : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) :
    ‖ruleErr (fun t => F (c + η*t))‖ ≤ 20*m/2^48 + 4*(M*(η/R)^20/(1-η/R)) := by
  have hR0 : 0 < R := hη.trans hR
  let R' : ℝ≥0 := ⟨R,hR0.le⟩
  have hs := DifferentiableOn.hasFPowerSeriesOnBall (R := ⟨R,hR0.le⟩) hd (by exact_mod_cast hR0)
  have hs' := DifferentiableOn.hasFPowerSeriesOnBall (R := ⟨η,hη.le⟩) (f := F) (c := c)
    (hd.mono (closedBall_subset_closedBall hR.le)) (by exact_mod_cast hη)
  have he := hs.hasFPowerSeriesAt.eq_formalMultilinearSeries hs'.hasFPowerSeriesAt
  let a := fun n => (cauchyPowerSeries F c R).coeff n * (η:ℂ)^n
  have ha1 (n) : ‖a n‖ ≤ m := by
    have h := coeff_le hη hm n
    change cauchyPowerSeries F c R = cauchyPowerSeries F c η at he
    unfold a
    rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη.le]
    calc _ ≤ m * η⁻¹^n * η^n := mul_le_mul_of_nonneg_right h (by positivity)
      _ = m := by rw [mul_assoc,← mul_pow,inv_mul_cancel₀ hη.ne',one_pow,mul_one]
  have hq0 : 0 ≤ η/R := by positivity
  have hq1 : η/R < 1 := (div_lt_one hR0).mpr hR
  have ha2 (n) : ‖a n‖ ≤ M*(η/R)^n := by
    have h := coeff_le hR0 hM n
    unfold a
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη.le]
    calc _ ≤ M * R⁻¹^n * η^n := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow,inv_mul_eq_div]
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (ha2 0)
  let P := fun t : ℝ => ∑ n ∈ range 20, a n * (t:ℂ)^n
  let S := fun t : ℝ => F (c + η*t) - P t
  have hmem {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) : ‖(η:ℂ)*t‖ ≤ η := by
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hη.le]
    exact mul_le_of_le_one_right hη.le (abs_le.mpr ht)
  have hS (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) : ‖S t‖ ≤ M*(η/R)^20/(1-η/R) := by
    have hy : (η:ℂ)*t ∈ Metric.eball (0:ℂ) (R' : ℝ≥0∞) := by
      rw [Metric.eball_coe,mem_ball_zero_iff]
      exact (hmem ht).trans_lt hR
    have h := hs.hasSum hy
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at h
    have h2 : HasSum (fun n => a n * (t:ℂ)^n) (F (c+η*t)) := by
      convert h using 2 with n
      unfold a
      change _ = _ * (cauchyPowerSeries F c R).coeff n
      rw [mul_pow]; ring
    have h3 := norm_sub_le_of_geometric_bound_of_hasSum hq1 (C := M) (fun n => by
      rw [norm_mul,norm_pow,Complex.norm_real]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (abs_le.mpr ht))).trans (ha2 n)) h2 20
    rw [norm_sub_rev]; exact h3
  have hc : ContinuousOn S (Set.Icc (-1) 1) := by
    apply ContinuousOn.sub _ (Continuous.continuousOn (by fun_prop))
    apply hd.continuousOn.comp (by fun_prop)
    intro t ht
    rw [mem_closedBall,dist_self_add_left]
    exact (hmem ht).trans hR.le
  have e : (fun t : ℝ => F (c+η*t)) = fun t => P t + S t := by
    funext t; unfold S; ring
  rw [e,ruleErr_add (by fun_prop) hc]
  exact (norm_add_le _ _).trans (add_le_add (ruleErr_poly a ha1) (ruleErr_bound hS))
/-! Holomorphic extension of the integrand to a disk around each panel. -/

/-- The part of the complex plane containing every disk used below. -/
def Near (y : ℂ) := |y.re| ≤ 33/64 ∧ |y.im| ≤ 1/64
def cchord (y : ℂ) : ℂ := (1-y^2)^(2⁻¹ : ℂ)
def ccut (b : ℕ) (y : ℂ) : ℂ := cchord y + (b/16 : ℂ)*((2-y)/√3 - cchord y)
def cseg (f : ℝ) (X Y : ℂ) : ℂ :=
  if f = 0 then Y-X else (Complex.sin (f*Y)-Complex.sin (f*X))/f
def crow (w : Cell → ℝ) (m : ℤ) (a : Fin 16) (y : ℂ) : ℂ :=
  ∑ b : Fin 16, (w (a,b) : ℂ) * cseg (π*m/√3) (ccut b y) (ccut (b+1) y)
def integrand (w : Cell → ℝ) (i m : ℤ) (a : Fin 16) (y : ℂ) : ℂ :=
  Complex.cos ((π*i : ℝ)*y) * crow w m a y

theorem near_re {y : ℂ} (h : Near y) : 0.734 ≤ (1-y^2).re := by
  have e : (1-y^2).re = 1-y.re^2+y.im^2 := by simp [sq,Complex.mul_re]; ring
  rw [e]
  have := sq_le_sq' (abs_le.mp h.1).1 (abs_le.mp h.1).2
  nlinarith [sq_nonneg y.im]

theorem cchord_sq (y : ℂ) : cchord y^2 = 1-y^2 := by
  have h := Complex.cpow_nat_inv_pow (1-y^2) (n := 2) (by norm_num)
  exact_mod_cast h

theorem cchord_re {y : ℂ} (h : Near y) : 0.85 ≤ (cchord y).re := by
  unfold cchord
  rw [Complex.cpow_inv_two_re]
  apply Real.le_sqrt_of_sq_le
  have h1 := near_re h
  have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (1-y^2))
  linarith

theorem cchord_im {y : ℂ} (h : Near y) : |(cchord y).im| ≤ 0.61*|y.im| := by
  have e := congrArg Complex.im (cchord_sq y)
  have hr := cchord_re h
  have e' : (cchord y).re*(cchord y).im = -(y.re*y.im) := by
    simp only [sq,Complex.mul_im,Complex.sub_im,Complex.one_im] at e
    linarith
  have ea := congrArg abs e'
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < (cchord y).re)] at ea
  have h1 : |y.re| * |y.im| ≤ 33/64 * |y.im| := mul_le_mul_of_nonneg_right h.1 (abs_nonneg _)
  have h2 : 0.85 * |(cchord y).im| ≤ (cchord y).re * |(cchord y).im| :=
    mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  linarith [abs_nonneg y.im]

theorem cchord_norm {y : ℂ} (h : Near y) : ‖cchord y‖ ≤ 1.2 := by
  have e : ‖cchord y‖^2 ≤ 1 + ‖y‖^2 := by
    rw [← norm_pow,cchord_sq]
    exact (norm_sub_le _ _).trans (by simp)
  have hy : ‖y‖^2 ≤ 0.27 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    have h1 := sq_le_sq' (abs_le.mp h.1).1 (abs_le.mp h.1).2
    have h2 := sq_le_sq' (abs_le.mp h.2).1 (abs_le.mp h.2).2
    nlinarith
  nlinarith [norm_nonneg (cchord y)]

theorem cchord_real {y : ℝ} (hy : |y| ≤ 1) : cchord y = (chord y : ℂ) := by
  unfold cchord chord
  have h : 0 ≤ 1-y^2 := by nlinarith [sq_abs y,abs_nonneg y]
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow h]
  push_cast
  norm_num

theorem ccut_real {y : ℝ} (hy : |y| ≤ 1) (b : ℕ) : ccut b y = (cutX b y : ℂ) := by
  unfold ccut cutX widthAt edge
  rw [cchord_real hy]; push_cast; ring

theorem inv_root : 1/√3 ≤ 0.61 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [root_sq,root_bounds.1]

theorem ccut_im {y : ℂ} (h : Near y) {b : ℕ} (hb : b ≤ 16) :
    |(ccut b y).im| ≤ 0.61*|y.im| := by
  have hβ : (b:ℝ)/16 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hb
  have hβ0 : 0 ≤ (b:ℝ)/16 := by positivity
  have e : (ccut b y).im = (1-(b:ℝ)/16)*(cchord y).im + (b:ℝ)/16*(-(1/√3)*y.im) := by
    have h1 : ((b:ℂ)/16) = (((b:ℝ)/16 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2-y)/(√3:ℂ) = ((1/√3 : ℝ):ℂ)*(2-y) := by push_cast; ring
    rw [ccut,h1,h2,Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im,
      Complex.im_ofReal_mul,Complex.sub_im]
    simp only [Complex.im_ofNat]
    ring
  rw [e]
  have h1 := cchord_im h
  have h2 : |-(1/√3)*y.im| ≤ 0.61*|y.im| := by
    rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/√3)]
    exact mul_le_mul_of_nonneg_right inv_root (abs_nonneg _)
  calc _ ≤ |(1-(b:ℝ)/16)*(cchord y).im| + |(b:ℝ)/16*(-(1/√3)*y.im)| := abs_add_le _ _
    _ = (1-(b:ℝ)/16)*|(cchord y).im| + (b:ℝ)/16*|-(1/√3)*y.im| := by
      rw [abs_mul,abs_mul (_/_),abs_of_nonneg (by linarith : 0 ≤ 1-(b:ℝ)/16),abs_of_nonneg hβ0]
    _ ≤ (1-(b:ℝ)/16)*(0.61*|y.im|) + (b:ℝ)/16*(0.61*|y.im|) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hβ0)
    _ = _ := by ring

theorem near_norm {y : ℂ} (h : Near y) : ‖y‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
  linarith [h.1,h.2]

theorem ccut_norm {y : ℂ} (h : Near y) {b : ℕ} (hb : b ≤ 16) : ‖ccut b y‖ ≤ 2 := by
  have hβ : (b:ℝ)/16 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hb
  have hβ0 : 0 ≤ (b:ℝ)/16 := by positivity
  have e : ccut b y = (((1-(b:ℝ)/16 : ℝ)) : ℂ)*cchord y + (((b:ℝ)/16 : ℝ):ℂ)*((2-y)*((1/√3 : ℝ):ℂ)) := by
    unfold ccut; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1-(b:ℝ)/16),Real.norm_of_nonneg hβ0,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/√3)]
  have h1 := cchord_norm h
  have h2 : ‖2-y‖ ≤ 3 := (norm_sub_le _ _).trans (by simp; linarith [near_norm h])
  have h3 : ‖2-y‖*(1/√3) ≤ 3*0.61 :=
    mul_le_mul h2 inv_root (by positivity) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1-(b:ℝ)/16),
    mul_le_mul_of_nonneg_left h3 hβ0]

theorem cos_growth (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  unfold Complex.cos
  rw [norm_div,Complex.norm_two,div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp]
  have h1 : Real.exp (z*Complex.I).re ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (by
    simp; exact neg_le_abs _)
  have h2 : Real.exp (-z*Complex.I).re ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (by
    simp; exact le_abs_self _)
  linarith

theorem sin_growth (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h := cos_growth (z-π/2)
  rw [Complex.cos_sub_pi_div_two] at h
  simpa using h

theorem cseg_growth {f : ℝ} (hf : f = 0 ∨ 1 ≤ |f|) {X Y : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hX : ‖X‖ ≤ 2) (hY : ‖Y‖ ≤ 2) (hX' : |X.im| ≤ T) (hY' : |Y.im| ≤ T) :
    ‖cseg f X Y‖ ≤ 4*Real.exp (|f| * T) := by
  have h1 : 1 ≤ Real.exp (|f| * T) := Real.one_le_exp (by positivity)
  unfold cseg
  split
  · exact (norm_sub_le _ _).trans (by linarith)
  · next h =>
    have hf' := hf.resolve_left h
    have s {Z : ℂ} (hZ : |Z.im| ≤ T) : ‖Complex.sin (f*Z)‖ ≤ Real.exp (|f| * T) := by
      refine (sin_growth _).trans (Real.exp_le_exp.mpr ?_)
      rw [Complex.im_ofReal_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by linarith)]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [s hX',s hY']

theorem freq_cases (m : ℤ) : π*m/√3 = 0 ∨ 1 ≤ |π*m/√3| := by
  by_cases h : m = 0
  · left; simp [h]
  right
  have hm : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < √3),
    le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three,root_bounds.2]

theorem integrand_growth (w : Cell → ℝ) (hw : ∀ c, |w c| ≤ 1) (i m : ℤ) (a : Fin 16) {y : ℂ}
    (h : Near y) : ‖integrand w i m a y‖ ≤
      64*Real.exp ((|π*i| + 0.61*|π*m/√3|)*|y.im|) := by
  have hr : ‖crow w m a y‖ ≤ 16*(4*Real.exp (|π*m/√3| * (0.61*|y.im|))) := by
    calc _ ≤ ∑ _b : Fin 16, 4*Real.exp (|π*m/√3| * (0.61*|y.im|)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have hb := b.isLt
          exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans
            (cseg_growth (freq_cases m) (by positivity) (ccut_norm h hb.le) (ccut_norm h (by omega))
              (ccut_im h hb.le) (ccut_im h (by omega)))
      _ = _ := by simp
  have hc : ‖Complex.cos ((π*i : ℝ)*y)‖ ≤ Real.exp (|π*i| * |y.im|) := by
    refine (cos_growth _).trans (Real.exp_le_exp.mpr ?_)
    rw [Complex.im_ofReal_mul,abs_mul]
  unfold integrand
  rw [norm_mul]
  refine (mul_le_mul hc hr (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [show (|π*i| + 0.61*|π*m/√3|)*|y.im| = |π*i| * |y.im| + |π*m/√3| * (0.61*|y.im|) by ring,Real.exp_add]
  ring

theorem integrand_diff (w : Cell → ℝ) (i m : ℤ) (a : Fin 16) {y : ℂ} (h : Near y) :
    DifferentiableAt ℂ (integrand w i m a) y := by
  have hs : DifferentiableAt ℂ cchord y := by
    unfold cchord
    exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
      (Or.inl (by linarith [near_re h]))
  have hc (b : ℕ) : DifferentiableAt ℂ (ccut b) y := by unfold ccut; fun_prop
  have hg (f : ℝ) (b : ℕ) : DifferentiableAt ℂ (fun y => cseg f (ccut b y) (ccut (b+1) y)) y := by
    have h1 := hc b
    have h2 := hc (b+1)
    unfold cseg
    split <;> fun_prop
  have hr : DifferentiableAt ℂ (crow w m a) y := by
    unfold crow
    exact DifferentiableAt.fun_sum fun b _ => (hg _ b).const_mul _
  unfold integrand
  fun_prop

theorem integrand_real (w : Cell → ℝ) (i m : ℤ) (a : Fin 16) {y : ℝ} (hy : |y| ≤ 1) :
    integrand w i m a y = ((Real.cos (π*i*y) * rowSum w m a y : ℝ) : ℂ) := by
  have hg (f X Y : ℝ) : cseg f X Y = (seg f X Y : ℂ) := by
    unfold cseg seg; split <;> push_cast <;> rfl
  unfold integrand crow rowSum
  have hcut (b : ℕ) := ccut_real hy b
  simp only [hcut,hg]
  push_cast
  rfl

theorem exponent_bound {A B : ℝ} (h : A^2+B^2 ≤ (176*π)^2) :
    A + 0.61*B ≤ 648 := by
  have hp : π^2 < 9.8697 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have : (A+0.61*B)^2 ≤ 648^2 := by nlinarith [sq_nonneg (0.61*A-B)]
  exact (abs_le_of_sq_le_sq' this (by norm_num)).2

theorem exp_two : Real.exp (648/512) ≤ 8 := by
  have h : Real.exp (648/512) ≤ Real.exp 1^2 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by norm_num)
  nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]

theorem exp_eleven : Real.exp (648/64) ≤ 60000 := by
  have h : Real.exp (648/64) ≤ Real.exp 1^11 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by norm_num)
  refine h.trans ((pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11).trans ?_)
  norm_num

/-! The composite rule on 128 equal panels, eight to each bin in y. -/

def panelBin (n : Fin 128) : Fin 16 := ⟨n.val/8,by omega⟩
def nodeY (n : Fin 128) (q : Fin 10) : ℝ := (2*n.val+1+nodeT q)/512
def quadPart (w : Cell → ℝ) (i m : ℤ) : ℝ := ∑ n : Fin 128, ∑ q : Fin 10,
  nodeW q/512 * (Real.cos (π*i*nodeY n q) * rowSum w m (panelBin n) (nodeY n q))
def quadMoment (w : Cell → ℝ) (k : Mode) : ℝ := 4/area *
  (quadPart w (k 0) (2*k 1-k 0) + quadPart w (nextK k 0) (2*nextK k 1-nextK k 0) +
    quadPart w (nextK (nextK k) 0) (2*nextK (nextK k) 1-nextK (nextK k) 0))

theorem rowSum_neg (w : Cell → ℝ) (m : ℤ) (a : Fin 16) (y : ℝ) :
    rowSum w (-m) a y = rowSum w m a y := by
  have h (f X Y : ℝ) : seg (-f) X Y = seg f X Y := by
    simp only [seg,neg_eq_zero,neg_mul,Real.sin_neg]
    split
    · rfl
    · rw [div_neg,← neg_div]; congr 1; ring
  unfold rowSum
  have e : π*((-m : ℤ):ℝ)/√3 = -(π*m/√3) := by push_cast; ring
  simp only [e,h]

theorem quadPart_neg_left (w : Cell → ℝ) (i m : ℤ) : quadPart w (-i) m = quadPart w i m := by
  unfold quadPart
  have e (y : ℝ) : Real.cos (π*((-i : ℤ):ℝ)*y) = Real.cos (π*i*y) := by
    rw [← Real.cos_neg]; congr 1; push_cast; ring
  simp only [e]
theorem quadPart_neg_right (w : Cell → ℝ) (i m : ℤ) : quadPart w i (-m) = quadPart w i m := by
  unfold quadPart; simp only [rowSum_neg]
theorem quadPart_abs (w : Cell → ℝ) (i m : ℤ) : quadPart w |i| |m| = quadPart w i m := by
  rcases abs_choice i with h | h <;> rcases abs_choice m with g | g <;>
    rw [h,g] <;> simp only [quadPart_neg_left,quadPart_neg_right]

theorem chord_cont : Continuous chord := by unfold chord; fun_prop
theorem rowSum_cont (w : Cell → ℝ) (m : ℤ) (a : Fin 16) : Continuous (rowSum w m a) := by
  have h (b : ℕ) : Continuous (cutX b) := by
    have := chord_cont
    unfold cutX widthAt edge; fun_prop
  have g (f : ℝ) (b : ℕ) : Continuous fun y => seg f (cutX b y) (cutX (b+1) y) := by
    have h1 := h b
    have h2 := h (b+1)
    unfold seg; split <;> fun_prop
  unfold rowSum
  exact continuous_finsetSum _ fun b _ => continuous_const.mul (g _ b)

def panelFn (w : Cell → ℝ) (i m : ℤ) (n : Fin 128) (y : ℝ) :=
  Real.cos (π*i*y) * rowSum w m (panelBin n) y
theorem panelFn_cont (w : Cell → ℝ) (i m : ℤ) (n : Fin 128) : Continuous (panelFn w i m n) := by
  have := rowSum_cont w m (panelBin n)
  unfold panelFn; fun_prop

theorem panel_bin (n : Fin 128) {y : ℝ} (hy : y ∈ Set.Ioo (n.val/256 : ℝ) ((n.val+1:ℕ)/256 : ℝ)) :
    bin (2*y) = panelBin n := by
  apply bin_eq
  have h1 : ((n.val/8 : ℕ):ℝ)*8 ≤ n.val := by exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (n.val:ℝ)+1 ≤ ((n.val/8 : ℕ):ℝ)*8+8 := by exact_mod_cast (by omega : n.val+1 ≤ n.val/8*8+8)
  have h3 := hy.1; have h4 := hy.2
  push_cast at h4 ⊢
  constructor <;> linarith

theorem sector_panels (w : Cell → ℝ) (i m : ℤ) : sectorPart w i m =
    ∑ n : Fin 128, ∫ y in (n.val/256 : ℝ)..((n.val+1:ℕ)/256 : ℝ), panelFn w i m n y := by
  let g := fun y => Real.cos (π*i*y) * rowSum w m (bin (2*y)) y
  have le (n : ℕ) : (n/256 : ℝ) ≤ ((n+1:ℕ)/256 : ℝ) := by push_cast; linarith
  have eq (n : Fin 128) : Set.EqOn (panelFn w i m n) g
      (Set.Ioo (n.val/256 : ℝ) ((n.val+1:ℕ)/256 : ℝ)) := by
    intro y hy
    simp only [g,panelFn,panel_bin n hy]
  have hI (n : ℕ) (hn : n < 128) :
      IntervalIntegrable g volume (n/256 : ℝ) ((n+1:ℕ)/256 : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le n)]
    have h := ((panelFn_cont w i m ⟨n,hn⟩).intervalIntegrable (μ := volume) (n/256 : ℝ)
      ((n+1:ℕ)/256 : ℝ))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le n)] at h
    exact h.congr_fun (eq ⟨n,hn⟩) measurableSet_Ioo
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := 128)
    (a := fun n : ℕ => (n/256 : ℝ)) (f := g) (μ := volume) hI
  rw [sector_rows,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  change (∫ y in (0:ℝ)..1/2, g y) = _
  rw [show (∫ y in (0:ℝ)..1/2, g y) = ∫ y in (((0:ℕ):ℝ)/256)..(((128:ℕ):ℝ)/256), g y by norm_num,← h,
    ← Fin.sum_univ_eq_sum_range (fun n => ∫ y in (n/256 : ℝ)..((n+1:ℕ)/256 : ℝ), g y) 128]
  refine sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_of_le (le n),intervalIntegral.integral_of_le (le n),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_congr_fun measurableSet_Ioo (eq n)).symm

/-- Error of the rule on one panel. -/
theorem panel_error (w : Cell → ℝ) (hw : ∀ c, |w c| ≤ 1) (i m : ℤ)
    (hf : (π*i)^2+(π*m/√3)^2 ≤ (176*π)^2) (n : Fin 128) :
    |(∫ y in (n.val/256 : ℝ)..((n.val+1:ℕ)/256 : ℝ), panelFn w i m n y) -
      ∑ q, nodeW q/512 * panelFn w i m n (nodeY n q)| ≤ 1/(512*10^10) := by
  let c : ℝ := (2*n.val+1)/512
  let F := integrand w i m (panelBin n)
  have hn : (n.val:ℝ) ≤ 127 := by exact_mod_cast (by omega : n.val ≤ 127)
  have hn0 : (0:ℝ) ≤ n.val := by positivity
  have hc : c ∈ Set.Icc (1/512:ℝ) (255/512) := by
    unfold c; constructor <;> linarith
  have near {y : ℂ} {r : ℝ} (hr : r ≤ 1/64) (hy : dist y (c:ℂ) ≤ r) : Near y ∧ |y.im| ≤ r := by
    rw [dist_eq_norm] at hy
    have h1 := (Complex.abs_re_le_norm _).trans hy
    have h2 := (Complex.abs_im_le_norm _).trans hy
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at h1
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h2
    exact ⟨⟨abs_le.mpr ⟨by linarith [hc.1,h1.1],by linarith [hc.2,h1.2]⟩,h2.trans hr⟩,h2⟩
  have hE : |π*i| + 0.61 * |π*m/√3| ≤ 648 := exponent_bound (by simpa only [sq_abs] using hf)
  have hE0 : 0 ≤ |π*i| + 0.61 * |π*m/√3| := by positivity
  have grow {r C : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/64) (hC : Real.exp (648*r) ≤ C) (y : ℂ)
      (hy : y ∈ sphere (c:ℂ) r) : ‖F y‖ ≤ 64*C := by
    obtain ⟨hN,hi⟩ := near hr (mem_sphere.mp hy).le
    refine (integrand_growth w hw i m _ hN).trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr ?_).trans hC) (by norm_num))
    exact mul_le_mul hE hi (abs_nonneg _) (by norm_num)
  have h := rule_error (F := F) (c := c) (η := 1/512) (R := 1/64) (m := 64*8) (M := 64*60000)
    (by norm_num) (by norm_num)
    (fun y hy => (integrand_diff w i m _ (near le_rfl (mem_closedBall.mp hy)).1).differentiableWithinAt)
    (grow (by norm_num) (by norm_num) (by convert exp_two using 2; norm_num))
    (grow (by norm_num) le_rfl (by convert exp_eleven using 2; norm_num))
  have hreal (t : ℝ) (ht : |t| ≤ 1) :
      F ((c:ℂ)+((1/512 : ℝ):ℂ)*t) = (panelFn w i m n (c+1/512*t) : ℂ) := by
    have e : (c:ℂ)+((1/512 : ℝ):ℂ)*t = ((c+1/512*t : ℝ):ℂ) := by push_cast; ring
    rw [e]
    apply integrand_real
    have := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have er : ruleErr (fun t => F ((c:ℂ)+((1/512 : ℝ):ℂ)*t)) =
      (((∫ t in (-1:ℝ)..1, panelFn w i m n (c+1/512*t)) -
        ∑ q, nodeW q * panelFn w i m n (nodeY n q) : ℝ) : ℂ) := by
    unfold ruleErr
    rw [Complex.ofReal_sub,← intervalIntegral.integral_ofReal,Complex.ofReal_sum]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hreal t (abs_le.mpr ht)
    · refine sum_congr rfl fun q _ => ?_
      change (nodeW q : ℂ) * F ((c:ℂ)+((1/512 : ℝ):ℂ)*(nodeT q : ℝ)) = _
      rw [hreal _ (nodeT_bound q),Complex.ofReal_mul,
        show c+1/512*nodeT q = nodeY n q by unfold c nodeY; ring]
  rw [er,Complex.norm_real,Real.norm_eq_abs] at h
  have hs := intervalIntegral.smul_integral_comp_add_mul (a := (-1:ℝ)) (b := 1)
    (panelFn w i m n) (1/512) c
  rw [smul_eq_mul,show c+1/512*(-1) = (n.val/256 : ℝ) by unfold c; ring,
    show c+1/512*1 = ((n.val+1:ℕ)/256 : ℝ) by unfold c; push_cast; ring] at hs
  have ew : ∑ q, nodeW q/512 * panelFn w i m n (nodeY n q) =
      1/512 * ∑ q, nodeW q * panelFn w i m n (nodeY n q) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [← hs,ew,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/512)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  norm_num

theorem part_error (w : Cell → ℝ) (hw : ∀ c, |w c| ≤ 1) (i m : ℤ)
    (hf : (π*i)^2+(π*m/√3)^2 ≤ (176*π)^2) :
    |sectorPart w i m - quadPart w i m| ≤ 1/(4*10^10) := by
  rw [sector_panels,quadPart,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => panel_error w hw i m hf n).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem dual_parts (k : Mode) :
    (π*k 0)^2+(π*((2*k 1-k 0 : ℤ):ℝ)/√3)^2 = ‖dual k‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [dual]
  push_cast
  ring

theorem dual_next (k : Mode) : ‖dual (nextK k)‖ = ‖dual k‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),dual_sq,dual_sq]
  simp [nextK]
  ring

private theorem three_parts {a s₁ s₂ s₃ t₁ t₂ t₃ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 4/3)
    (h₁ : |s₁-t₁| ≤ 1/(4*10^10)) (h₂ : |s₂-t₂| ≤ 1/(4*10^10)) (h₃ : |s₃-t₃| ≤ 1/(4*10^10)) :
    |a*(s₁+s₂+s₃) - a*(t₁+t₂+t₃)| ≤ 1/10^10 := by
  have h : |(s₁+s₂+s₃)-(t₁+t₂+t₃)| ≤ 3/(4*10^10) := by
    rw [abs_le] at *
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  refine (mul_le_mul ha' h (abs_nonneg _) (by norm_num)).trans ?_
  norm_num

/-- The moments used by the spectral bound, as finite sums. -/
theorem moment_quad (w : Cell → ℝ) (hw : ∀ c, |w c| ≤ 1) (k : Mode) (hk : ‖dual k‖ ≤ 176*π) :
    |moment w k - quadMoment w k| ≤ 1/10^10 := by
  have h (l : Mode) (hl : ‖dual l‖ ≤ 176*π) :
      |sectorPart w (l 0) (2*l 1-l 0) - quadPart w (l 0) (2*l 1-l 0)| ≤ 1/(4*10^10) := by
    apply part_error w hw
    rw [dual_parts]
    exact pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h1 := h k hk
  have h2 := h (nextK k) (by rwa [dual_next])
  have h3 := h (nextK (nextK k)) (by rwa [dual_next,dual_next])
  have ha : 4/area ≤ 4/3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    unfold area; linarith [root_bounds.1]
  have ha0 : 0 ≤ 4/area := div_nonneg (by norm_num) area_pos.le
  rw [moment_sector,quadMoment]
  exact three_parts ha0 ha h1 h2 h3

/-! The two tables satisfy the hypothesis of `moment_quad`. -/

theorem rc_abs (c : Cell) : |rc c| ≤ 1 := by
  have h : ∀ i j, |rTable i j| ≤ 1000000000 := by decide +kernel
  rw [rc,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000000000),div_le_one (by norm_num)]
  exact_mod_cast h c.1 c.2
theorem zc_abs (c : Cell) : |zc c| ≤ 1 := by
  rw [abs_of_nonneg (zc_bounds c).1]; exact (zc_bounds c).2

end Sixteen

#print axioms Sixteen.moment_quad
#print axioms Sixteen.rc_abs
#print axioms Sixteen.zc_abs
