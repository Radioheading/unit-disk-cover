import Uncond.Arcs

/-!
# Arcs of disks whose radius is not one

The statements of `Uncond.Arcs` that mention the radius, for a radius `c`.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Sixteen.Mark
open Sixteen.Arc

/-- Radii: `true` is the site with the extra clearance. -/
def cR (m : Bool) : ℝ := if m then 799/800 else 1

theorem cR_lo (m : Bool) : 799/800 ≤ cR m := by unfold cR; split <;> norm_num
theorem cR_hi (m : Bool) : cR m ≤ 1 := by unfold cR; split <;> norm_num
theorem cR_pos (m : Bool) : 0 < cR m := by linarith [cR_lo m]

def cosAtC (c ρ r : ℝ) := (ρ^2+r^2-c^2)/(2*ρ*r)

theorem disc_arcC {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) {r φ : ℝ} (hr : 0 < r)
    (hφ : z = ‖z‖ • u φ) (θ : ℝ) :
    ‖r • u θ - z‖ < c ↔ (‖z‖^2+r^2-c^2)/(2*‖z‖*r) < Real.cos (θ-φ) := by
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
  rw [div_lt_iff₀ (by positivity),← sq_lt_sq₀ (norm_nonneg _) hc.le,e]
  constructor <;> intro h <;> linarith

def UpperArcC (c : ℝ) (z : ℂ) (r φ A : ℝ) : Prop :=
  ∀ θ : ℝ, ‖r • u θ - z‖ < c → ∃ n : ℤ, |θ + 2*π*n - φ| < A

def LowerArcC (c : ℝ) (z : ℂ) (r φ R : ℝ) : Prop :=
  ∀ (θ : ℝ) (n : ℤ), |θ + 2*π*n - φ| < R → ‖r • u θ - z‖ < c

theorem disc_coordsC {c X Y ρ ψ r : ℝ} (hc : 0 < c) (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (θ : ℝ) :
    ‖r • u θ - ⟨X,Y⟩‖ < c ↔ cosAtC c ρ r < Real.cos (θ - angleOf X Y ψ) := by
  obtain ⟨hn,hu⟩ := polar_coords hρ he hp
  have hz : (⟨X,Y⟩ : ℂ) ≠ 0 := by rw [← norm_pos_iff,hn]; exact hρ
  have h := disc_arcC hc hz (φ := angleOf X Y ψ) hr (by rw [hn]; exact hu) θ
  rwa [hn] at h

theorem upperArcC_of {c X Y ρ ψ r α A : ℝ} (hc0 : 0 < c) (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hα : 0 < α) (hα' : α ≤ π/2)
    (hc : 0 ≤ cosAtC c ρ r) (hA : α + (Real.cos α - cosAtC c ρ r)/Real.sin α ≤ A) :
    UpperArcC c ⟨X,Y⟩ r (angleOf X Y ψ) A := by
  intro θ ht
  obtain ⟨n,hn⟩ := upper_half hα hα' hc ((disc_coordsC hc0 hr hρ he hp θ).mp ht)
  exact ⟨n,hn.trans_le hA⟩

theorem lowerArcC_of {c X Y ρ ψ r αl αh R : ℝ} (hc0 : 0 < c) (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hl : 0 ≤ αl) (hh : αl < αh) (hh' : αh ≤ π/2)
    (hc : Real.cos αh ≤ cosAtC c ρ r) (hc' : αl = 0 ∨ cosAtC c ρ r ≤ Real.cos αl)
    (hR : R ≤ αl + (Real.cos αl - cosAtC c ρ r)*(αh-αl)/(Real.cos αl - Real.cos αh)) :
    LowerArcC c ⟨X,Y⟩ r (angleOf X Y ψ) R := by
  intro θ n ht
  rw [disc_coordsC hc0 hr hρ he hp]
  have h := lower_half hl hh hh' hc hc' (ht.trans_le hR)
  rwa [show θ + 2*π*n - angleOf X Y ψ = θ - angleOf X Y ψ + n*(2*π) by ring,
    Real.cos_add_int_mul_two_pi] at h

/-- The constant bound. It needs no sign of the cosine. -/
theorem lowerArcC_flat {c X Y ρ ψ r α : ℝ} (hc0 : 0 < c) (hr : 0 < r) (hρ : 0 < ρ) (he : ρ^2 = X^2+Y^2)
    (hp : 0 < X*Real.cos ψ + Y*Real.sin ψ) (hα : α ≤ π/2)
    (hc : α = 0 ∨ cosAtC c ρ r ≤ Real.cos α) :
    LowerArcC c ⟨X,Y⟩ r (angleOf X Y ψ) α := by
  intro θ n ht
  rcases hc with rfl | hc
  · exact absurd ht (not_lt.mpr (abs_nonneg _))
  rw [disc_coordsC hc0 hr hρ he hp]
  refine hc.trans_lt ?_
  have h : Real.cos α < Real.cos |θ + 2*π*n - angleOf X Y ψ| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) hα ht
  rwa [Real.cos_abs,show θ + 2*π*n - angleOf X Y ψ = θ - angleOf X Y ψ + n*(2*π) by ring,
    Real.cos_add_int_mul_two_pi] at h

/-! ## Contact and the loss of one node -/

def ServedC (c : ℝ) (a : Motion) (t : ℝ) (x : ℂ) := ∃ z, dist x (moved a t z) < c

/-- Contact time of the site x of radius c. -/
def tauC (c : ℝ) (a : Motion) (x : ℂ) :=
  let v := originV a
  let B := dot (swapXY x) v
  (B - √(B^2-‖v‖^2*(‖x‖^2-c^2))) / ‖v‖^2

theorem tauC_meas (c : ℝ) (a : Motion) : Measurable (tauC c a) := by
  unfold tauC dot swapXY; fun_prop

theorem servedC_iff (c : ℝ) (a : Motion) (t : ℝ) (x : ℂ) (r θ : ℝ) :
    ServedC c a t (trial x r θ) ↔ ∃ i, ‖r • u θ - relative a t x i‖ < c := by
  simp only [ServedC,Arc.trial_dist]

theorem near_openC (c : ℝ) (z : ℂ) (r : ℝ) : IsOpen {θ | ‖r • u θ - z‖ < c} :=
  isOpen_lt (by have := u_cont; fun_prop) continuous_const

theorem served_openC (c : ℝ) (a : Motion) (t : ℝ) (x : ℂ) (r : ℝ) :
    IsOpen {θ | ServedC c a t (trial x r θ)} := by
  simp only [servedC_iff,Set.ofPred_exists]
  exact isOpen_iUnion fun i => near_openC _ _ _

/-- Share of directions that node i serves at time 0 and no node at contact.
`c` is the radius of the moved site, `e` the one of the partner. -/
def shareC (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :=
  share fun θ => ‖r • u θ - relative a 0 x i‖ < e ∧ ¬ ServedC e a (tauC c a x) (trial x r θ)

theorem shareC_meas (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :
    MeasurableSet {θ | ‖r • u θ - relative a 0 x i‖ < e ∧
      ¬ ServedC e a (tauC c a x) (trial x r θ)} :=
  (near_openC _ _ _).measurableSet.inter (served_openC _ _ _ _ _).measurableSet.compl

theorem shareC_far (c : ℝ) {e : ℝ} (he : e ≤ 1) (a : Motion) (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (i : Node)
    (h : 1 ≤ |‖relative a 0 x i‖-r|) : shareC c e a x r i ≤ 0 :=
  (share_zero fun θ hh => miss_circle hr h θ (hh.1.trans_le he)).le

theorem shareC_chain (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) (i : Node) {φ A : ℝ}
    (hi : UpperArcC e (relative a 0 x i) r φ A) (L : List Served.Arc)
    (hL : ∀ p ∈ L, LowerArcC e (relative a (tauC c a x) x p.node) r p.angle p.half) :
    shareC c e a x r i ≤ chain (φ-A) (L.map Served.Arc.pair) (φ+A)/(2*π) := by
  refine share_chain (shareC_meas c e a x r i) fun θ hθ => ⟨hi θ hθ.1,?_⟩
  intro q hq ⟨n,h₁,h₂⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  refine hθ.2 ((servedC_iff _ _ _ _ _ _).mpr ⟨p.node,hL p hp θ n ?_⟩)
  simp only [Served.Arc.pair] at h₁ h₂
  rw [abs_lt]; constructor <;> linarith

/-- The contact of the marked or the ordinary site. -/
theorem contactC (m : Bool) {x : ℂ} (hx : x ∈ sector) (a : Motion) :
    0 ≤ tauC (cR m) a x ∧ tauC (cR m) a x < 42/95 ∧
    ‖swapXY x - tauC (cR m) a x • originV a‖^2 = (cR m)^2 := by
  let v := originV a
  obtain ⟨hy,hl,hu⟩ := (sector_iff _).mp hx
  have h1 : 1 ≤ ‖x‖ := (show 1 ≤ d x from hx.1.2).trans (d_norm x)
  have low := (chord_facts hy).2.1.trans hl
  have v₁ : v.re = 1 := (origin_bounds a).1
  have v₂ : |v.im| ≤ √3/4 := (origin_bounds a).2
  have vn : ‖v‖^2 = 1 + v.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,v₁]; ring
  have vn' : ‖v‖^2 ≤ 19/16 := by nlinarith [sq_abs v.im,abs_nonneg v.im,root_sq]
  have xn : ‖x‖^2 ≤ 4/3 := by
    have t := (le_div_iff₀ (by positivity : 0 < √3)).mp hu
    have r := mul_self_le_mul_self (mul_nonneg ((chord_bound _).1.trans hl) (Real.sqrt_nonneg _)) t
    rw [← sq,mul_pow,root_sq] at r
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [hy.1,hy.2]
  have lo : 129/200 < dot (swapXY x) v := by
    simp only [dot,swapXY,v₁]
    have : 43/25 < √3 := by nlinarith [root_sq,root_bounds.1]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp v₂).1 hy.1,
      mul_le_mul_of_nonneg_right hy.2 (Real.sqrt_nonneg 3)]
  have hr := cR_lo m
  have hr' := cR_hi m
  have hr₂ : (799/800)^2 ≤ (cR m)^2 := by nlinarith
  obtain ⟨hn,ht,he,-⟩ := contact_root (A := ‖v‖^2) (B := dot (swapXY x) v)
    (C := ‖x‖^2-(cR m)^2) (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  change ‖v‖^2 * tauC (cR m) a x ^ 2 - 2 * dot (swapXY x) v * tauC (cR m) a x + (‖x‖^2-(cR m)^2) = 0 at he
  refine ⟨hn,ht.trans (by norm_num),?_⟩
  simp only [Complex.sq_norm,Complex.normSq_apply,dot,swapXY,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,v] at he ⊢
  linarith only [he]

end Sixteen.Mark
