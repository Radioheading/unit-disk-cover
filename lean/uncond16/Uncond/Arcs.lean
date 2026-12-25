import Sixteen

/-!
# Angular loss of a moving disk

A unit disk centred at `z` meets the circle of radius `r` about the origin
in an arc centred at the direction of `z`. This file bounds the length of
the part of such an arc that no moved disk covers, in terms of angles which
an arithmetic checker can enclose. The final statement is `loss_le`.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Sixteen.Arc

/-! ## One disk on one circle -/

theorem disc_arc {z : ℂ} (hz : z ≠ 0) {r φ : ℝ} (hr : 0 < r) (hφ : z = ‖z‖ • u φ) (θ : ℝ) :
    ‖r • u θ - z‖ < 1 ↔ (‖z‖^2+r^2-1)/(2*‖z‖*r) < Real.cos (θ-φ) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have re : z.re = ‖z‖ * Real.cos φ := by
    have := congrArg Complex.re hφ
    simpa [u,-Complex.ofReal_cos,-Complex.ofReal_sin] using this
  have im : z.im = ‖z‖ * Real.sin φ := by
    have := congrArg Complex.im hφ
    simpa [u,-Complex.ofReal_cos,-Complex.ofReal_sin] using this
  have e : ‖r • u θ - z‖^2 = ‖z‖^2 + r^2 - 2*‖z‖*r*Real.cos (θ-φ) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Real.cos_sub]
    simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,re,im]
    simp only [u,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ + ‖z‖^2 * Real.sin_sq_add_cos_sq φ
  rw [div_lt_iff₀ (by positivity),← sq_lt_sq₀ (norm_nonneg _) zero_le_one,e]
  constructor <;> intro h <;> linarith

theorem polar_arctan {z : ℂ} {ψ : ℝ} (h : 0 < (z * u (-ψ)).re) :
    z = ‖z‖ • u (ψ + Real.arctan ((z * u (-ψ)).im / (z * u (-ψ)).re)) := by
  set w := z * u (-ψ) with hw
  have nw : ‖w‖ = ‖z‖ := by rw [hw,norm_mul,u_norm,mul_one]
  have zw : z = w * u ψ := by
    rw [hw,mul_assoc,← u_add,neg_add_cancel]; simp [u]
  have hs : 0 < √(1+(w.im/w.re)^2) := Real.sqrt_pos.mpr (by positivity)
  have nn : ‖w‖ = w.re * √(1+(w.im/w.re)^2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity),
      Complex.sq_norm,Complex.normSq_apply]
    field_simp
  have polar : w = ‖w‖ • u (Real.arctan (w.im/w.re)) := by
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul]
      rw [show (u (Real.arctan (w.im/w.re))).re = Real.cos (Real.arctan (w.im/w.re)) by
        simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin],Real.cos_arctan,nn]
      field_simp
    · simp only [Complex.smul_im,smul_eq_mul]
      rw [show (u (Real.arctan (w.im/w.re))).im = Real.sin (Real.arctan (w.im/w.re)) by
        simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin],Real.sin_arctan,nn]
      field_simp
  rw [← nw,add_comm ψ,u_add,← smul_mul_assoc,← polar]
  exact zw

theorem arctan_cubic (t : ℝ) : |Real.arctan t - t| ≤ |t|^3/3 := by
  have pos {t : ℝ} (ht : 0 ≤ t) : |Real.arctan t - t| ≤ t^3/3 := by
    let g := fun x : ℝ => Real.arctan x - x + x^3/3
    have hd (x : ℝ) : HasDerivAt g (1/(1+x^2) - 1 + x^2) x := by
      convert ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 3 x).div_const 3) using 1
      norm_num
    have mono : Monotone g := monotone_of_hasDerivAt_nonneg hd fun x => by
      change 0 ≤ 1/(1+x^2) - 1 + x^2
      have : 1/(1+x^2) - 1 + x^2 = x^4/(1+x^2) := by field_simp; ring
      rw [this]; positivity
    have h := mono ht
    simp only [g,Real.arctan_zero] at h
    rw [abs_le]
    constructor
    · linarith
    · have := Real.arctan_le_self ht
      linarith [pow_nonneg ht 3]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact pos h
  · have := pos (neg_nonneg.mpr h)
    rw [Real.arctan_neg,← abs_neg] at this
    rw [abs_of_nonpos h]
    convert this using 2; ring

/-! ## Half widths -/

theorem cos_tangent {α β : ℝ} (hα : α ∈ Set.Icc 0 (π/2)) (hβ : β ∈ Set.Icc 0 (π/2)) :
    Real.cos β ≤ Real.cos α - Real.sin α * (β-α) := by
  have mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ π/2) : Real.sin x ≤ Real.sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy h
  rcases lt_trichotomy α β with h | rfl | h
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) h
      Real.continuous_cos.continuousOn fun t _ => Real.hasDerivAt_cos t
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    have := mul_le_mul_of_nonneg_right (mono hα.1 hx.1.le (hx.2.le.trans hβ.2)) (sub_pos.mpr h).le
    linarith
  · simp
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t => -Real.sin t) h
      Real.continuous_cos.continuousOn fun t _ => Real.hasDerivAt_cos t
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    have := mul_le_mul_of_nonneg_right (mono (hβ.1.trans hx.1.le) hx.2.le hα.2) (sub_pos.mpr h).le
    linarith

theorem exists_lift (x : ℝ) : ∃ n : ℤ, |x + 2*π*n| ≤ π := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
  refine ⟨-toIocDiv Real.two_pi_pos (-π) x,?_⟩
  have e := self_sub_toIocDiv_zsmul Real.two_pi_pos (-π) x
  rw [zsmul_eq_mul] at e
  rw [show x + 2*π*((-toIocDiv Real.two_pi_pos (-π) x : ℤ) : ℝ) =
    toIocMod Real.two_pi_pos (-π) x by rw [← e]; push_cast; ring,abs_le]
  exact ⟨h.1.le,by linarith [h.2]⟩

theorem upper_half {α c θ φ : ℝ} (hα : 0 < α) (hα' : α ≤ π/2) (hc : 0 ≤ c)
    (h : c < Real.cos (θ-φ)) :
    ∃ n : ℤ, |θ + 2*π*n - φ| < α + (Real.cos α - c)/Real.sin α := by
  obtain ⟨n,hn⟩ := exists_lift (θ-φ)
  refine ⟨n,?_⟩
  rw [show θ + 2*π*n - φ = θ-φ+2*π*n by ring]
  set β := |θ-φ+2*π*n| with hb
  have e : Real.cos β = Real.cos (θ-φ) := by
    rw [hb,Real.cos_abs,mul_comm (2*π)]; exact Real.cos_add_int_mul_two_pi _ _
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have small : β ≤ π/2 := by
    by_contra hh
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hh).le (by linarith [Real.pi_pos])
    linarith
  have t := cos_tangent ⟨hα.le,hα'⟩ ⟨abs_nonneg _,small⟩
  rw [← hb,e] at t
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hs]
  linarith

theorem lower_half {αl αh c β : ℝ} (hl : 0 ≤ αl) (hh : αl < αh) (hh' : αh ≤ π/2)
    (hc : Real.cos αh ≤ c) (hc' : αl = 0 ∨ c ≤ Real.cos αl)
    (h : |β| < αl + (Real.cos αl - c)*(αh-αl)/(Real.cos αl - Real.cos αh)) :
    c < Real.cos β := by
  have hd : 0 < Real.cos αl - Real.cos αh := sub_pos.mpr
    (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hl hh' hh)
  have hw := sub_pos.mpr hh
  have hcl : c ≤ Real.cos αl := by
    rcases hc' with rfl | h'
    · by_contra hn
      have : (Real.cos 0 - c)*(αh-0)/(Real.cos 0 - Real.cos αh) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hw) hd
      linarith [abs_nonneg β]
    · exact h'
  rw [← Real.cos_abs]
  set γ := |β|
  have hg : 0 ≤ γ := abs_nonneg _
  have key : (γ-αl)*(Real.cos αl - Real.cos αh) < (Real.cos αl - c)*(αh-αl) := by
    rwa [← sub_lt_iff_lt_add',lt_div_iff₀ hd] at h
  rcases lt_or_ge γ αl with hs | hs
  · exact hcl.trans_lt (Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hg (by linarith) hs)
  have top : γ ≤ αh := by
    by_contra hn
    nlinarith [mul_lt_mul_of_pos_right (sub_lt_sub_right (not_le.mp hn) αl) hd,
      mul_le_mul_of_nonneg_right (sub_le_sub_left hc (Real.cos αl)) hw.le]
  have hp := Real.pi_pos
  have conc := strictConcaveOn_cos_Icc.concaveOn.2
    (show αl ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show αh ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,hh'⟩)
    (show 0 ≤ (αh-γ)/(αh-αl) from div_nonneg (by linarith) hw.le)
    (show 0 ≤ (γ-αl)/(αh-αl) from div_nonneg (by linarith) hw.le)
    (by rw [← add_div,sub_add_sub_cancel,div_self hw.ne'])
  simp only [smul_eq_mul] at conc
  rw [show (αh-γ)/(αh-αl)*αl + (γ-αl)/(αh-αl)*αh = γ by field_simp; ring] at conc
  refine lt_of_lt_of_le ?_ conc
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,lt_div_iff₀ hw]
  linarith

/-! ## Arc bounds in coordinates

`UpperArc X Y r φ A`: the unit disk centred at (X,Y) meets the circle only
within `A` of `φ`. `LowerArc X Y r φ R`: it covers everything within `R`. -/

def UpperArc (z : ℂ) (r φ A : ℝ) : Prop :=
  ∀ θ : ℝ, ‖r • u θ - z‖ < 1 → ∃ n : ℤ, |θ + 2*π*n - φ| < A

def LowerArc (z : ℂ) (r φ R : ℝ) : Prop :=
  ∀ (θ : ℝ) (n : ℤ), |θ + 2*π*n - φ| < R → ‖r • u θ - z‖ < 1

theorem UpperArc.mono {z : ℂ} {r φ A B : ℝ} (h : UpperArc z r φ A) (hab : A ≤ B) :
    UpperArc z r φ B := fun θ ht => (h θ ht).imp fun _ hn => hn.trans_le hab

theorem LowerArc.mono {z : ℂ} {r φ A B : ℝ} (h : LowerArc z r φ A) (hab : B ≤ A) :
    LowerArc z r φ B := fun θ n ht => h θ n (ht.trans_le hab)

/-- Direction of (X,Y) read off after turning by the approximate angle `-ψ`. -/
def angleOf (X Y ψ : ℝ) :=
  ψ + Real.arctan ((Y*Real.cos ψ - X*Real.sin ψ)/(X*Real.cos ψ + Y*Real.sin ψ))

def cosAt (ρ r : ℝ) := (ρ^2+r^2-1)/(2*ρ*r)

theorem polar_coords {X Y ρ ψ : ℝ} (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) :
    ‖(⟨X,Y⟩ : ℂ)‖ = ρ ∧ (⟨X,Y⟩ : ℂ) = ρ • u (angleOf X Y ψ) := by
  have hn : ‖(⟨X,Y⟩ : ℂ)‖ = ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le,Complex.sq_norm,Complex.normSq_apply,he]
    ring
  have hr : ((⟨X,Y⟩ : ℂ) * u (-ψ)).re = X*Real.cos ψ + Y*Real.sin ψ := by
    simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin]
  have hi : ((⟨X,Y⟩ : ℂ) * u (-ψ)).im = Y*Real.cos ψ - X*Real.sin ψ := by
    simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin]; ring
  have h := polar_arctan (z := ⟨X,Y⟩) (ψ := ψ) (by rwa [hr])
  rw [hr,hi,hn] at h
  exact ⟨hn,h⟩

theorem disc_coords {X Y ρ ψ r : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (θ : ℝ) :
    ‖r • u θ - ⟨X,Y⟩‖ < 1 ↔ cosAt ρ r < Real.cos (θ - angleOf X Y ψ) := by
  obtain ⟨hn,hu⟩ := polar_coords hρ he hp
  have hz : (⟨X,Y⟩ : ℂ) ≠ 0 := by rw [← norm_pos_iff,hn]; exact hρ
  have h := disc_arc hz (φ := angleOf X Y ψ) hr (by rw [hn]; exact hu) θ
  rwa [hn] at h

theorem upperArc_of {X Y ρ ψ r α A : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hα : 0 < α) (hα' : α ≤ π/2)
    (hc : 0 ≤ cosAt ρ r) (hA : α + (Real.cos α - cosAt ρ r)/Real.sin α ≤ A) :
    UpperArc ⟨X,Y⟩ r (angleOf X Y ψ) A := by
  intro θ ht
  obtain ⟨n,hn⟩ := upper_half hα hα' hc ((disc_coords hr hρ he hp θ).mp ht)
  exact ⟨n,hn.trans_le hA⟩

theorem lowerArc_of {X Y ρ ψ r αl αh R : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hl : 0 ≤ αl) (hh : αl < αh) (hh' : αh ≤ π/2)
    (hc : Real.cos αh ≤ cosAt ρ r) (hc' : αl = 0 ∨ cosAt ρ r ≤ Real.cos αl)
    (hR : R ≤ αl + (Real.cos αl - cosAt ρ r)*(αh-αl)/(Real.cos αl - Real.cos αh)) :
    LowerArc ⟨X,Y⟩ r (angleOf X Y ψ) R := by
  intro θ n ht
  rw [disc_coords hr hρ he hp]
  have h := lower_half hl hh hh' hc hc' (ht.trans_le hR)
  rwa [show θ + 2*π*n - angleOf X Y ψ = θ - angleOf X Y ψ + n*(2*π) by ring,
    Real.cos_add_int_mul_two_pi] at h

/-! ## Gaps between open intervals -/

def chain (l : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], u => max 0 (u-l)
  | p :: t, u => max 0 (p.1-l) + chain p.2 t u

theorem chain_nonneg (l : ℝ) (L : List (ℝ × ℝ)) (u : ℝ) : 0 ≤ chain l L u := by
  induction L generalizing l with
  | nil => exact le_max_left _ _
  | cons p t ih => exact add_nonneg (le_max_left _ _) (ih _)

def Missed (L : List (ℝ × ℝ)) (t : ℝ) : Prop := ∀ p ∈ L, ¬ (p.1 < t ∧ t < p.2)

theorem missed_meas (L : List (ℝ × ℝ)) : MeasurableSet {t | Missed L t} := by
  induction L with
  | nil => simp [Missed]
  | cons p t ih =>
    have e : {x | Missed (p :: t) x} = (Set.Ioo p.1 p.2)ᶜ ∩ {x | Missed t x} := by
      ext x; simp [Missed]
    rw [e]; exact measurableSet_Ioo.compl.inter ih

theorem chain_volume (l : ℝ) (L : List (ℝ × ℝ)) (u : ℝ) :
    volume (Set.Ico l u ∩ {t | Missed L t}) ≤ ENNReal.ofReal (chain l L u) := by
  induction L generalizing l with
  | nil =>
    refine (measure_mono Set.inter_subset_left).trans ?_
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  | cons p t ih =>
    have sub : Set.Ico l u ∩ {x | Missed (p :: t) x} ⊆
        Set.Icc l p.1 ∪ (Set.Ico p.2 u ∩ {x | Missed t x}) := by
      rintro x ⟨hx,hm⟩
      have hp := hm p List.mem_cons_self
      rcases le_or_gt x p.1 with h | h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨⟨not_lt.mp fun h' => hp ⟨h,h'⟩,hx.2⟩,
          fun q hq => hm q (List.mem_cons_of_mem _ hq)⟩
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    rw [chain,ENNReal.ofReal_add (le_max_left _ _) (chain_nonneg _ _ _)]
    refine add_le_add ?_ (ih _)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ## Averages of indicators over a full turn -/

def share (P : ℝ → Prop) := ∫ θ, (if P θ then (1 : ℝ) else 0) ∂rot

theorem share_nonneg (P : ℝ → Prop) : 0 ≤ share P :=
  integral_nonneg fun _ => by dsimp only [Pi.zero_apply]; split <;> norm_num

theorem share_le_one (P : ℝ → Prop) : share P ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := rot)
    (f := fun θ => if P θ then (1 : ℝ) else 0) (C := 1)
    (Eventually.of_forall fun _ => by split <;> norm_num)
  rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem share_zero {P : ℝ → Prop} (h : ∀ θ, ¬ P θ) : share P = 0 := by
  simp [share,h]

theorem share_int {P : ℝ → Prop} (hP : MeasurableSet {θ | P θ}) :
    Integrable (fun θ => if P θ then (1:ℝ) else 0) rot :=
  Integrable.of_bound (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => by split <;> norm_num)

theorem share_mono {P Q : ℝ → Prop} (hP : MeasurableSet {θ | P θ})
    (hQ : MeasurableSet {θ | Q θ}) (h : ∀ θ, P θ → Q θ) : share P ≤ share Q := by
  refine integral_mono (share_int hP) (share_int hQ) fun θ => ?_
  dsimp only
  by_cases hp : P θ
  · simp [hp,h θ hp]
  · rw [ite_eq_right hp]; split <;> norm_num

theorem share_sum {ι : Type} (N : Finset ι) {P : ℝ → Prop} {Q : ι → ℝ → Prop}
    (hP : MeasurableSet {θ | P θ}) (hQ : ∀ i, MeasurableSet {θ | Q i θ})
    (h : ∀ θ, P θ → ∃ i ∈ N, Q i θ) : share P ≤ ∑ i ∈ N, share (Q i) := by
  unfold share
  rw [← integral_finsetSum _ fun i _ => share_int (hQ i)]
  refine integral_mono (share_int hP) (integrable_finsetSum _ fun i _ => share_int (hQ i))
    fun θ => ?_
  dsimp only
  have nn : ∀ i ∈ N, 0 ≤ (if Q i θ then (1:ℝ) else 0) := fun _ _ => by
    split <;> norm_num
  by_cases hp : P θ
  · obtain ⟨i,hi,hq⟩ := h θ hp
    rw [ite_eq_left hp]
    refine le_trans ?_ (single_le_sum nn hi)
    rw [ite_eq_left hq]
  · rw [ite_eq_right hp]; exact sum_nonneg nn

theorem turn_volume {T : Set ℝ} (hT : MeasurableSet T) :
    volume ({θ | ∃ n : ℤ, θ + 2*π*n ∈ T} ∩ Set.Ioo (-π) π) ≤ volume T := by
  let J : ℤ → Set ℝ := fun n => {t : ℝ | -π < t - 2*π*n ∧ t - 2*π*n < π}
  have hJ (n) : MeasurableSet (J n) :=
    (measurableSet_Ioo (a := -π) (b := π)).preimage
      (by fun_prop : Measurable fun t : ℝ => t - 2*π*n)
  have sub : {θ | ∃ n : ℤ, θ + 2*π*n ∈ T} ∩ Set.Ioo (-π) π ⊆
      ⋃ n : ℤ, (fun t : ℝ => t + 2*π*n) ⁻¹' (T ∩ J n) := by
    rintro θ ⟨⟨n,hn⟩,hI⟩
    refine Set.mem_iUnion.mpr ⟨n,hn,?_⟩
    change -π < θ + 2*π*n - 2*π*n ∧ θ + 2*π*n - 2*π*n < π
    rwa [add_sub_cancel_right]
  have dis : Pairwise (Function.onFun Disjoint fun n => T ∩ J n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun t hm hn => hmn ?_
    obtain ⟨h₁,h₂⟩ : -π < t - 2*π*m ∧ t - 2*π*m < π := hm.2
    obtain ⟨h₃,h₄⟩ : -π < t - 2*π*n ∧ t - 2*π*n < π := hn.2
    have p := Real.pi_pos
    have a : (m:ℝ) < n + 1 := by nlinarith
    have b : (n:ℝ) < m + 1 := by nlinarith
    have a' : m < n + 1 := by exact_mod_cast a
    have b' : n < m + 1 := by exact_mod_cast b
    omega
  calc _ ≤ volume (⋃ n : ℤ, (fun t : ℝ => t + 2*π*n) ⁻¹' (T ∩ J n)) := measure_mono sub
    _ ≤ ∑' n : ℤ, volume ((fun t : ℝ => t + 2*π*n) ⁻¹' (T ∩ J n)) := measure_iUnion_le _
    _ = ∑' n : ℤ, volume (T ∩ J n) := by simp_rw [measure_preimage_add_right]
    _ = volume (⋃ n : ℤ, T ∩ J n) := (measure_iUnion dis fun n => hT.inter (hJ n)).symm
    _ ≤ volume T := measure_mono (Set.iUnion_subset fun n => Set.inter_subset_left)

theorem share_turn {P : ℝ → Prop} {T : Set ℝ} (hP : MeasurableSet {θ | P θ})
    (hT : MeasurableSet T) (h : ∀ θ, P θ → ∃ n : ℤ, θ + 2*π*n ∈ T) {G : ℝ} (hG : 0 ≤ G)
    (hv : volume T ≤ ENNReal.ofReal G) : share P ≤ G/(2*π) := by
  have e : share P = rot.real {θ | P θ} := by
    rw [← integral_indicator_one hP]
    rfl
  have total : angles Set.univ = ENNReal.ofReal (2*π) := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,show π - -π = 2*π by ring]
  have b : angles {θ | P θ} ≤ ENNReal.ofReal G := by
    rw [Measure.restrict_apply hP]
    exact ((measure_mono (Set.inter_subset_inter_left _
      (show {θ | P θ} ⊆ {θ | ∃ n : ℤ, θ + 2*π*n ∈ T} from h))).trans (turn_volume hT)).trans hv
  rw [e,Measure.real_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,total,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hG b) (by positivity)

/-- The chain bound modulo a full turn. -/
theorem share_chain {P : ℝ → Prop} (hP : MeasurableSet {θ | P θ}) {φ A : ℝ}
    {L : List (ℝ × ℝ)}
    (h : ∀ θ, P θ → (∃ n : ℤ, |θ + 2*π*n - φ| < A) ∧
      ∀ p ∈ L, ¬ ∃ n : ℤ, p.1 < θ + 2*π*n ∧ θ + 2*π*n < p.2) :
    share P ≤ chain (φ-A) L (φ+A)/(2*π) := by
  refine share_turn hP (measurableSet_Ico.inter (missed_meas L)) ?_ (chain_nonneg _ _ _)
    (chain_volume (φ-A) L (φ+A))
  intro θ hθ
  obtain ⟨⟨n,hn⟩,hm⟩ := h θ hθ
  rw [abs_lt] at hn
  exact ⟨n,⟨by linarith [hn.1],by linarith [hn.2]⟩,fun p hp hh => hm p hp ⟨n,hh⟩⟩

/-! ## The loss of a motion -/

/-- Centre of a lattice disk relative to the trial point, at time `t`. -/
def relative (a : Motion) (t : ℝ) (x : ℂ) (i : Node) : ℂ := moved a t i - swapXY x

/-- Share of directions lost by the disk `i` and served by no moved disk. -/
def nodeLoss (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :=
  share fun θ => ‖r • u θ - relative a 0 x i‖ < 1 ∧ ¬ Served a (tau a x) (trial x r θ)

theorem trial_dist (a : Motion) (t : ℝ) (x : ℂ) (r θ : ℝ) (i : Node) :
    dist (trial x r θ) (moved a t i) = ‖r • u θ - relative a t x i‖ := by
  rw [dist_eq_norm,trial,relative]; congr 1; abel

theorem served_iff (a : Motion) (t : ℝ) (x : ℂ) (r θ : ℝ) :
    Served a t (trial x r θ) ↔ ∃ i, ‖r • u θ - relative a t x i‖ < 1 := by
  simp only [Served,trial_dist]

theorem near_open (z : ℂ) (r : ℝ) : IsOpen {θ | ‖r • u θ - z‖ < 1} :=
  isOpen_lt (by have := u_cont; fun_prop) continuous_const

theorem served_open (a : Motion) (t : ℝ) (x : ℂ) (r : ℝ) :
    IsOpen {θ | Served a t (trial x r θ)} := by
  simp only [served_iff,Set.ofPred_exists]
  exact isOpen_iUnion fun i => near_open _ _

theorem nodeLoss_meas (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :
    MeasurableSet {θ | ‖r • u θ - relative a 0 x i‖ < 1 ∧
      ¬ Served a (tau a x) (trial x r θ)} :=
  (near_open _ _).measurableSet.inter (served_open _ _ _ _).measurableSet.compl

theorem relative_rest {a : Motion} {i : Node} (h : velocity a i.val.1 i.val.2 = 0)
    (t : ℝ) (x : ℂ) : relative a t x i = relative a 0 x i := by
  simp only [relative,moved,h,smul_zero]

theorem relative_zero (a : Motion) (x : ℂ) (i : Node) :
    relative a 0 x i = basePt i.val.1 i.val.2 - swapXY x := by
  simp only [relative,moved,zero_smul,add_zero]

theorem loss_share (a : Motion) (x : ℂ) (r : ℝ) : lossFraction a x r =
    share fun θ => Served a 0 (trial x r θ) ∧ ¬ Served a (tau a x) (trial x r θ) := by
  unfold lossFraction share
  congr 1; funext θ
  by_cases h : Served a 0 (trial x r θ) ∧ ¬ Served a (tau a x) (trial x r θ)
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

/-- Only the listed nodes contribute. The unlisted ones must miss the
circle or stand still. -/
theorem loss_le_sum (a : Motion) (x : ℂ) (r : ℝ) (N : Finset Node)
    (hN : ∀ i θ, ‖r • u θ - relative a 0 x i‖ < 1 → i ∈ N ∨ velocity a i.val.1 i.val.2 = 0) :
    lossFraction a x r ≤ ∑ i ∈ N, nodeLoss a x r i := by
  rw [loss_share]
  refine share_sum N ((served_open a 0 x r).measurableSet.inter
    (served_open a (tau a x) x r).measurableSet.compl) (fun i => nodeLoss_meas a x r i) ?_
  rintro θ ⟨h,h'⟩
  obtain ⟨i,hi⟩ := (served_iff _ _ _ _ _).mp h
  rcases hN i θ hi with hm | hv
  · exact ⟨i,hm,hi,h'⟩
  · exact (h' ((served_iff _ _ _ _ _).mpr ⟨i,by rwa [relative_rest hv]⟩)).elim

theorem loss_le (a : Motion) (x : ℂ) (r : ℝ) (N : Finset Node) (G : Node → ℝ)
    (hN : ∀ i θ, ‖r • u θ - relative a 0 x i‖ < 1 → i ∈ N ∨ velocity a i.val.1 i.val.2 = 0)
    (hG : ∀ i ∈ N, nodeLoss a x r i ≤ G i/(2*π)) :
    lossFraction a x r ≤ (∑ i ∈ N, G i)/(2*π) :=
  (loss_le_sum a x r N hN).trans ((sum_le_sum hG).trans_eq (sum_div _ _ _).symm)

/-- An unlisted node may be excluded by its distance alone. -/
theorem miss_circle {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : 1 ≤ |‖z‖-r|) (θ : ℝ) :
    ¬ ‖r • u θ - z‖ < 1 := by
  have e : ‖r • u θ‖ = r := by rw [norm_smul,u_norm,mul_one,Real.norm_of_nonneg hr]
  have := abs_norm_sub_norm_le (r • u θ) z
  rw [e,abs_sub_comm] at this
  exact not_lt.mpr (h.trans this)

theorem node_far (a : Motion) (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (i : Node)
    (h : 1 ≤ |‖relative a 0 x i‖-r|) : nodeLoss a x r i ≤ 0/(2*π) := by
  rw [zero_div]
  exact (share_zero fun θ hh => miss_circle hr h θ hh.1).le

theorem node_rest (a : Motion) (x : ℂ) (r : ℝ) (i : Node)
    (h : velocity a i.val.1 i.val.2 = 0) : nodeLoss a x r i ≤ 0/(2*π) := by
  rw [zero_div]
  exact (share_zero fun θ hh => hh.2 ((served_iff _ _ _ _ _).mpr
    ⟨i,by rw [relative_rest h]; exact hh.1⟩)).le

theorem node_trivial (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :
    nodeLoss a x r i ≤ (2*π)/(2*π) := by
  rw [div_self (by positivity)]; exact share_le_one _

/-- One moved disk together with an arc it covers entirely. -/
structure Served.Arc where
  node : Node
  angle : ℝ
  half : ℝ

def Served.Arc.pair (p : Served.Arc) : ℝ × ℝ := (p.angle-p.half,p.angle+p.half)

theorem node_chain (a : Motion) (x : ℂ) (r : ℝ) (i : Node) {φ A : ℝ}
    (hi : UpperArc (relative a 0 x i) r φ A) (L : List Served.Arc)
    (hL : ∀ p ∈ L, LowerArc (relative a (tau a x) x p.node) r p.angle p.half) :
    nodeLoss a x r i ≤ chain (φ-A) (L.map Served.Arc.pair) (φ+A)/(2*π) := by
  refine share_chain (nodeLoss_meas a x r i) fun θ hθ => ⟨hi θ hθ.1,?_⟩
  intro q hq ⟨n,h₁,h₂⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  refine hθ.2 ((served_iff _ _ _ _ _).mpr ⟨p.node,hL p hp θ n ?_⟩)
  simp only [Served.Arc.pair] at h₁ h₂
  rw [abs_lt]; constructor <;> linarith

/-! ## Coordinates of the relative centres -/

theorem relative_coords (a : Motion) (t : ℝ) (x : ℂ) (i : Node) :
    relative a t x i =
      ⟨√3*i.val.1 + t*(velocity a i.val.1 i.val.2).re - x.im,
       i.val.2 + t*(velocity a i.val.1 i.val.2).im - x.re⟩ := by
  apply Complex.ext <;> simp [relative,moved,basePt,swapXY]

theorem velocity_coords (a : Motion) (i j : ℤ) :
    velocity a i j =
      ⟨((proj (fields a).1 (label ((i+j)/2) ((i-j)/2)) +
          proj (fields a).2 (label ((i+j)/2) ((i-j)/2)) : ℤ) : ℝ)/1440,
       √3*((proj (fields a).1 (label ((i+j)/2) ((i-j)/2)) -
          proj (fields a).2 (label ((i+j)/2) ((i-j)/2)) : ℤ) : ℝ)/1440⟩ := by
  apply Complex.ext <;> simp [velocity,uv,flow] <;> ring

theorem velocity_zero {a : Motion} {i j : ℤ}
    (h₁ : proj (fields a).1 (label ((i+j)/2) ((i-j)/2)) = 0)
    (h₂ : proj (fields a).2 (label ((i+j)/2) ((i-j)/2)) = 0) : velocity a i j = 0 := by
  rw [velocity_coords,h₁,h₂]
  apply Complex.ext <;> simp

/-- Numbers from which a covered arc of one moved disk is read off. -/
structure ArcData where
  node : Node
  X : ℝ
  Y : ℝ
  ρ : ℝ
  ψ : ℝ
  αl : ℝ
  αh : ℝ
  R : ℝ

structure ArcData.Ok (p : ArcData) (a : Motion) (x : ℂ) (r : ℝ) : Prop where
  centre : relative a (tau a x) x p.node = ⟨p.X,p.Y⟩
  pos : 0 < p.ρ
  sq : p.ρ^2 = p.X^2+p.Y^2
  front : 0 < p.X*Real.cos p.ψ + p.Y*Real.sin p.ψ
  low : 0 ≤ p.αl
  order : p.αl < p.αh
  high : p.αh ≤ π/2
  above : Real.cos p.αh ≤ cosAt p.ρ r
  below : p.αl = 0 ∨ cosAt p.ρ r ≤ Real.cos p.αl
  width : p.R ≤ p.αl + (Real.cos p.αl - cosAt p.ρ r)*(p.αh-p.αl)/
    (Real.cos p.αl - Real.cos p.αh)

def ArcData.pair (p : ArcData) : ℝ × ℝ :=
  (angleOf p.X p.Y p.ψ - p.R,angleOf p.X p.Y p.ψ + p.R)

/-- The bound for one node, entirely in real coordinates. -/
theorem node_bound (a : Motion) (x : ℂ) {r : ℝ} (hr : 0 < r) (i : Node)
    {X Y ρ ψ α A : ℝ} (hi : relative a 0 x i = ⟨X,Y⟩) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hα : 0 < α) (hα' : α ≤ π/2)
    (hc : 0 ≤ cosAt ρ r) (hA : α + (Real.cos α - cosAt ρ r)/Real.sin α ≤ A)
    (L : List ArcData) (hL : ∀ p ∈ L, p.Ok a x r) :
    nodeLoss a x r i ≤
      chain (angleOf X Y ψ - A) (L.map ArcData.pair) (angleOf X Y ψ + A)/(2*π) := by
  have h := node_chain a x r i (φ := angleOf X Y ψ) (A := A)
    (by rw [hi]; exact upperArc_of hr hρ he hp hα hα' hc hA)
    (L.map fun p => ⟨p.node,angleOf p.X p.Y p.ψ,p.R⟩) (by
      intro q hq
      obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hq
      have o := hL p hm
      dsimp only
      rw [o.centre]
      exact lowerArc_of hr o.pos o.sq o.front o.low o.order o.high o.above o.below o.width)
  rwa [List.map_map] at h

end Sixteen.Arc

#print axioms Sixteen.Arc.loss_le
#print axioms Sixteen.Arc.node_chain
#print axioms Sixteen.Arc.node_bound
#print axioms Sixteen.Arc.velocity_zero
#print axioms Sixteen.Arc.node_far
#print axioms Sixteen.Arc.node_trivial
#print axioms Sixteen.Arc.upperArc_of
#print axioms Sixteen.Arc.lowerArc_of
#print axioms Sixteen.Arc.arctan_cubic
