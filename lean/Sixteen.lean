import Universal
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Sixteen points and disjoint open unit disks

The theorem `sixteen_coverable` takes the three numerical bounds stated
at the end of this file. A site family may have repetitions. Complex
coordinates use DiskCover.Area except inside the motion (axes swapped).

* `connected`, `pad`, `Bad.lower` and `Bad.upper` localize an obstruction.
* `checked`, `clearance` and `strict_repair` handle all 80 motions.
* `singleton_bound` gives the repair inequality and `D_formula` its integral.
* `pointwise_identity` and `square_completion` imply `two_operator`.
* `fixed_rotation` and `average_series` reduce this to ordered pairs.
* `multiplier_formula`, `shift_formula`, `tail_formula` and `R_formula`
  identify the spectral quantities used by radial.cpp.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Sixteen

/-! ## Localization and indexed configurations -/

abbrev Site := Fin 16
abbrev Sites := Site → ℂ

def Bad (p : Sites) := ¬ Coverable (univ.image p)

/-- Reachability by short edges, with the distance estimate accumulated
as we grow a connected set from the chosen root. -/
theorem connected {s : Finset ℂ} (h : MinimalBad s) {x : ℂ} (hx : x ∈ s) :
    ∀ y ∈ s, Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ dist a b ≤ 4) x y ∧
      dist x y ≤ 4 * ((s.card : ℝ) - 1) := by
  let P (t : Finset ℂ) := ∀ y ∈ t,
    Relation.ReflTransGen (fun a b => a ∈ s ∧ b ∈ s ∧ dist a b ≤ 4) x y ∧
      dist x y ≤ 4 * ((t.card : ℝ) - 1)
  suffices ∀ t ⊆ s, x ∈ t → P t → P s by
    apply this {x} (singleton_subset_iff.mpr hx) (by simp)
    simp [P, Relation.ReflTransGen.refl]
  intro t ht
  refine strongDownwardInductionOn (n := s.card) (p := fun t => t ⊆ s → x ∈ t → P t → P s)
    t ?_ (card_le_card ht) ht
  · intro t ih _ ht hxt hP
    by_cases he : t = s
    · exact he ▸ hP
    have hs := Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩
    obtain ⟨a,ha,b,hb,hab⟩ := h.cut hs ⟨x,hxt⟩
    obtain ⟨hbs,hbt⟩ := mem_sdiff.mp hb
    apply ih (card_le_card (insert_subset hbs ht)) (ssubset_insert hbt) (insert_subset hbs ht)
      (mem_insert_of_mem hxt)
    intro y hy
    rw [card_insert_of_notMem hbt, Nat.cast_add, Nat.cast_one]
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨(hP a ha).1.tail ⟨ht ha,hbs,hab.le⟩,
        by linarith [(hP a ha).2,dist_triangle x a y]⟩
    · exact ⟨(hP y hy).1,by linarith [(hP y hy).2]⟩

theorem pad {s : Finset ℂ} (h : MinimalBad s) (hs : s.card ≤ 16) :
    ∃ p : Sites, Bad p ∧ ∀ i j, dist (p i) (p j) ≤ 60 := by
  let : Nonempty s := h.nonempty.to_subtype
  let e := s.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
  let p : Sites := fun i => (Function.invFun e i : s).val
  refine ⟨p, fun hc => h.1 (hc.mono ?_), ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Function.invFun_surjective e.injective (⟨x,hx⟩ : s)
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro i j
    have hc : (s.card : ℝ) ≤ 16 := by exact_mod_cast hs
    exact ((connected h (Function.invFun e i).property _ (Function.invFun e j).property).2).trans
      (by linarith)

theorem Bad.map {p : Sites} (hp : Bad p) {f : ℂ → ℂ} (hf : Isometry f)
    (hs : Function.Surjective f) : Bad (fun i => f (p i)) := by
  rintro ⟨c,hc,ha⟩
  have mem (x) (hx : x ∈ univ.image p) : f x ∈ univ.image (fun i => f (p i)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem (fun i => f (p i)) hi
  apply hp
  refine ⟨fun x => Function.invFun f (c (f x)), ?_, ?_⟩
  · intro x hx
    rw [← hf.dist_eq x, Function.rightInverse_invFun hs]
    exact hc _ (mem _ hx)
  · intro x hx y hy
    rw [← hf.injective.eq_iff, ← hf.dist_eq, Function.rightInverse_invFun hs,
      Function.rightInverse_invFun hs]
    exact ha _ (mem _ hx) _ (mem _ hy)

theorem Bad.add {p : Sites} (hp : Bad p) (z : ℂ) : Bad (fun i => z + p i) :=
  hp.map (isometry_add_left z) (fun x => ⟨x-z,by abel⟩)

theorem Bad.rotate {p : Sites} (hp : Bad p) (θ : ℝ) : Bad (fun i => u θ * p i) := by
  intro hc
  apply hp
  apply Coverable.of_unit_mul (u_norm θ)
  rwa [image_image]

theorem Bad.miss {p : Sites} (hp : Bad p) : ∃ i, 1 ≤ d (p i) := by
  by_contra! h
  apply hp
  apply coverable_of_hit 0
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  by_contra hn
  have hh : 1 ≤ d (0 - p i) := (D_iff _ _).mpr hn
  rw [zero_sub,d_neg] at hh
  exact (h i).not_ge hh

abbrev Node := {ij : ℤ × ℤ // Even (ij.1 + ij.2)}

def zeroNode : Node := ⟨(0,0), by simp⟩

def basePt (i j : ℤ) : ℂ := ⟨√3 * i, j⟩

theorem root_sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem root_bounds : 3/2 < √3 ∧ √3 < 2 := by
  constructor <;> nlinarith [root_sq, Real.sqrt_nonneg 3]

def dot (z v : ℂ) := z.re * v.re + z.im * v.im

/-! ## The four half-periods

Use a strict miss for the closed disks during the tiling argument. -/

def H (x : ℂ) := mark DiskCover.Loss.Geometry.D x
def outside (x : ℂ) : ℝ := if 1 < d x then 1 else 0
def four (x : ℂ) := outside x + outside (x+1) + outside (x+turn) + outside (x+1+turn)

theorem H_eq (x : ℂ) : H x = if 1 ≤ d x then 1 else 0 := by
  rw [H,mark_val]; rfl

theorem H_add (g : lattice) (x : ℂ) : H (g+x) = H x := by rw [H_eq,H_eq,d_add]

theorem outside_period {c : ℂ} (hc : 2*c ∈ lattice) (x : ℂ) :
    outside (x+c+c) = outside x := by
  have he : d (x+c+c) = d x := by
    rw [show x+c+c = ((⟨2*c,hc⟩ : lattice) : ℂ) + x by change _ = 2*c + x; ring,d_add]
  simp only [outside,he]

theorem twoTurn : 2*turn ∈ lattice := by simpa using axis_one.2.2

theorem four_one : Function.Periodic four 1 := by
  intro x
  simp only [four,show x+1+1+turn = x+turn+1+1 by abel,outside_period axis_one.2.1]; ring

theorem four_turn : Function.Periodic four turn := by
  intro x
  simp only [four,show x+turn+1 = x+1+turn by abel,outside_period twoTurn]
  ring

theorem four_neg (x : ℂ) : four (-x) = four x := by
  have neg (y : ℂ) : outside (-y) = outside y := by simp only [outside,d_neg]
  have eq : four (-(x+1+turn)) = four (-x) := by
    rw [← four_turn (-(x+1+turn)), ← four_one (-(x+1+turn)+turn)]
    congr 1; abel
  rw [← eq, four, four,
    show -(x+1+turn)+1 = -(x+turn) by abel, show -(x+1+turn)+turn = -(x+1) by abel,
    show -(x+turn)+turn = -x by abel, neg,neg,neg,neg]
  ring

/-- The whole side-one triangle lies in each of the three closed
vertex disks. This applies to all corner triangles by isometry. -/
theorem corner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    let x := a • (1 : ℂ) + b • turn
    ‖x‖ ≤ 1 ∧ ‖x-1‖ ≤ 1 ∧ ‖x-turn‖ ≤ 1 := by
  have edgeLen : ‖turn-1‖ = 1 := by rw [← turn_sq,norm_mul,turn_norm,one_mul]
  have tri (v w : ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
      (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s ≤ 1) : ‖r • v + s • w‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rwa [norm_smul,norm_smul,hv,hw,mul_one,mul_one,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  refine ⟨tri _ _ norm_one turn_norm _ _ ha hb hab,?_,?_⟩
  · rw [show a • (1 : ℂ) + b • turn - 1 = (1-a-b) • (-1 : ℂ) + b • (turn-1) by
          simp only [Complex.real_smul]; push_cast; ring]
    exact tri _ _ (by simp) edgeLen _ _ (by linarith) hb (by linarith)
  · rw [show a • (1 : ℂ) + b • turn - turn = a • (1-turn) + (1-a-b) • (-turn) by
          simp only [Complex.real_smul]; push_cast; ring]
    exact tri _ _ (by rw [norm_sub_rev,edgeLen]) (by rw [norm_neg,turn_norm])
      _ _ ha (by linarith) (by linarith)

theorem triangle_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    four (a • (1 : ℂ) + b • turn) ≤ 1 := by
  let x := a • (1 : ℂ) + b • turn
  have hz (z : ℂ) (h : ‖z‖ ≤ 1) : outside z = 0 := ite_eq_right (not_lt.mpr ((d_norm _).trans h))
  have h₁ : outside (x+1) = outside (x-1) := by
    rw [← outside_period axis_one.2.1 (x-1),sub_add_cancel]
  have h₂ : outside (x+turn) = outside (x-turn) := by
    rw [← outside_period twoTurn (x-turn),sub_add_cancel]
  obtain ⟨h,h',h''⟩ := corner ha hb hab
  change four x ≤ 1
  rw [four,h₁,h₂,hz _ h,hz _ h',hz _ h'']
  unfold outside
  split <;> norm_num

theorem four_bound (x : ℂ) : four x ≤ 1 := by
  let a := x.re - x.im / √3
  let b := 2*x.im / √3
  have rep : x = a • (1 : ℂ) + b • turn := by
    apply Complex.ext <;> simp [turn,a,b] <;> field_simp; ring
  have red : four x = four (Int.fract a • (1 : ℂ) + Int.fract b • turn) := by
    rw [← four_turn.zsmul ⌊b⌋ (Int.fract a • (1 : ℂ) + Int.fract b • turn),
      ← four_one.zsmul ⌊a⌋ (_ + _ + _)]
    congr 1
    conv_lhs => rw [rep]
    simp only [Int.fract,Complex.real_smul,zsmul_eq_mul]
    push_cast
    ring
  rw [red]
  rcases le_or_gt (Int.fract a + Int.fract b) 1 with h | h
  · exact triangle_bound (Int.fract_nonneg _) (Int.fract_nonneg _) h
  rw [← four_neg, ← four_one, ← four_turn,
    show -(Int.fract a • (1 : ℂ) + Int.fract b • turn) + 1 + turn =
      (1-Int.fract a) • (1 : ℂ) + (1-Int.fract b) • turn by
        rw [sub_smul,sub_smul,one_smul,one_smul]; abel]
  exact triangle_bound (sub_nonneg.mpr (Int.fract_lt_one _).le)
    (sub_nonneg.mpr (Int.fract_lt_one _).le) (by linarith)

theorem off_boundary (v : ℂ) : ∀ᵐ x : ℂ, H (x+v) = outside (x+v) := by
  have avoid : ∀ᵐ x : ℂ, ∀ g : lattice, dist x ((g : ℂ)-v) ≠ 1 := by
    refine ae_all_iff.mpr fun g => ?_
    rw [ae_iff]
    exact measure_mono_null (fun _ h => not_not.mp h) (Measure.addHaar_sphere volume _ _)
  filter_upwards [avoid] with x hx
  obtain ⟨g,hg⟩ := nearest (x+v)
  have he : d (x+v) ≠ 1 := by
    rw [hg,show x+v-g = x-((g : ℂ)-v) by abel,← dist_eq_norm]; exact hx _
  simp only [H_eq,outside,le_iff_lt_or_eq, Ne.symm he,or_false]

def countMiss (p : Sites) : ℝ := ∑ i, H (p i)

theorem H_binary (x : ℂ) : H x = 0 ∨ H x = 1 := by rw [H_eq]; split <;> simp

theorem H_nonneg (x : ℂ) : 0 ≤ H x := mark_nn _ _

theorem Bad.lower {p : Sites} (hp : Bad p) : 1 ≤ countMiss p := by
  obtain ⟨i,hi⟩ := hp.miss
  have he : H (p i) = 1 := by rw [H_eq,ite_eq_left hi]
  exact he.ge.trans (single_le_sum (f := fun j => H (p j)) (fun _ _ => H_nonneg _) (mem_univ i))

theorem four_sum (p : Sites) : ∀ᵐ x : ℂ,
    countMiss (fun i => x+p i) + countMiss (fun i => x+1+p i) +
    countMiss (fun i => x+turn+p i) + countMiss (fun i => x+1+turn+p i) ≤ 16 := by
  have each : ∀ᵐ x : ℂ, ∀ i, H (x+p i) + H (x+1+p i) + H (x+turn+p i) +
      H (x+1+turn+p i) ≤ 1 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [off_boundary (p i),off_boundary (1+p i),off_boundary (turn+p i),
      off_boundary (1+turn+p i)] with x h₀ h₁ h₂ h₃
    rw [h₀, add_assoc x 1, h₁,add_assoc x turn,h₂,add_assoc (x+1),add_assoc x 1,
      ← add_assoc 1 turn,h₃]
    simpa only [four,add_assoc,add_left_comm,add_comm] using four_bound (x+p i)
  filter_upwards [each] with x hx
  unfold countMiss
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact (sum_le_sum (fun i _ => hx i)).trans (by simp [Site])

theorem Bad.upper {p : Sites} (hp : Bad p) :
    ∀ᵐ x : ℂ, countMiss (fun i => x+p i) ≤ 13 := by
  filter_upwards [four_sum p] with x hx
  linarith [(hp.add (x+1)).lower,(hp.add (x+turn)).lower,(hp.add (x+1+turn)).lower]

def single (p : Sites) : ℝ := if countMiss p = 1 then 1 else 0
def row (p : Sites) (i : Site) := H (p i) * single p

theorem row_sum (p : Sites) : ∑ i, row p i = single p := by
  unfold row
  rw [← sum_mul]
  change countMiss p * single p = single p
  unfold single
  split <;> simp_all

/-! ## Pose averages -/

def area : ℝ := 2*√3
def q : ℝ := 1 - π/area
def mu : ℝ := 16*q

theorem area_pos : 0 < area := by unfold area; positivity

def shiftLaw : Measure ℂ := (ENNReal.ofReal area)⁻¹ • torus

instance : IsProbabilityMeasure shiftLaw := by
  constructor
  rw [shiftLaw,smul_apply,Measure.restrict_apply_univ,cell_volume,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr area_pos).ne' ENNReal.ofReal_ne_top

theorem shiftLaw_integral (f : ℂ → ℝ) :
    (∫ x, f x ∂shiftLaw) = (∫ x, f x ∂torus) / area := by
  rw [shiftLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal area_pos.le,
    smul_eq_mul,div_eq_inv_mul]

abbrev Pose := ℝ × ℂ
abbrev law := rot.prod shiftLaw
def place (p : Sites) (t : ℂ) (z : Pose) : Sites := fun i => z.2 + (t + u z.1 * p i)
def misses (p : Sites) (t : ℂ) (z : Pose) := countMiss (place p t z)

theorem Bad.place_bad {p : Sites} (hp : Bad p) (t : ℂ) (z : Pose) : Bad (place p t z) :=
  ((hp.rotate z.1).add t).add z.2

theorem place_cont (p : Sites) (t : ℂ) (i : Site) : Continuous fun z => place p t z i :=
  continuous_snd.add (continuous_const.add ((u_cont.comp continuous_fst).mul continuous_const))

theorem H_meas : Measurable H := mark_meas D_meas

theorem H_le (x : ℂ) : ‖H x‖ ≤ 1 := by
  rcases H_binary x with h | h <;> simp [h]

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {p : X → Sites}

theorem count_meas (hp : ∀ i, Measurable fun x => p x i) :
    Measurable fun x => countMiss (p x) :=
  Finset.measurable_sum _ (fun i _ => H_meas.comp (hp i))

theorem single_meas (hp : ∀ i, Measurable fun x => p x i) :
    Measurable fun x => single (p x) :=
  Measurable.ite (measurableSet_eq_fun (count_meas hp) measurable_const)
    measurable_const measurable_const

theorem single_int (hp : ∀ i, Measurable fun x => p x i) :
    Integrable (fun x => single (p x)) ν := by
  apply Integrable.of_bound (single_meas hp).aestronglyMeasurable 1
  filter_upwards with x
  unfold single
  split <;> simp

theorem row_int (hp : ∀ i, Measurable fun x => p x i) (i : Site) :
    Integrable (fun x => row (p x) i) ν :=
  (single_int hp).bdd_mul (H_meas.comp (hp i)).aestronglyMeasurable
    (Eventually.of_forall fun _ => H_le _)

end

theorem hit_int (p : Sites) (t : ℂ) (i : Site) :
    Integrable (fun z => H (place p t z i)) law :=
  Integrable.of_bound (H_meas.comp (place_cont p t i).measurable).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => H_le _)

theorem misses_int (p : Sites) (t : ℂ) : Integrable (misses p t) law :=
  integrable_finsetSum univ (fun i _ => hit_int p t i)

theorem mean_H (v : ℂ) : (∫ x, H (x+v) ∂shiftLaw) = q := by
  rw [shiftLaw_integral]
  have he : (fun x => H (x+v)) = hole (-v) := by funext x; simp [hole,H]
  rw [he,hole_area,q,area]; field_simp

theorem mean_misses (p : Sites) (t : ℂ) : (∫ z, misses p t z ∂law) = mu := by
  unfold misses countMiss
  rw [integral_finsetSum _ fun i _ => hit_int p t i]
  have h (i : Site) : (∫ z, H (place p t z i) ∂law) = q := by
    rw [integral_prod _ (hit_int p t i)]
    simp [place,mean_H]
  simp [h,Site,mu]

theorem upper_ae {p : Sites} (hp : Bad p) : ∀ᵐ z ∂law, misses p 0 z ≤ 13 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (count_meas fun i => (place_cont p 0 i).measurable) measurable_const)).mpr ?_
  filter_upwards with θ
  apply Measure.ae_smul_measure
  exact ae_restrict_of_ae (((hp.rotate θ).add 0).upper)

/-- Ordered pairs, with all sixteen diagonal terms removed. -/
def pairs (f : Site → Site → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem split_pairs (f : Site → Site → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + pairs f := by
  rw [pairs,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase univ (f i) (mem_univ i)).symm

theorem pairs_const (r : ℝ) : pairs (fun _ _ => r) = 240*r := by
  simp [pairs,card_erase_of_mem,Site]; ring

theorem pairs_linear (f g : Site → Site → ℝ) (a b : ℝ) :
    pairs (fun i j => a*f i j + b*g i j) = a*pairs f + b*pairs g := by
  simp only [pairs,sum_add_distrib,mul_sum]

def radius (p : Sites) (i j : Site) := ‖p j - p i‖
def pairTotal (p : Sites) (f : ℝ → ℝ) := pairs fun i j => f (radius p i j)
/-! ## Plane waves -/

def wave (s : ℝ) := ∫ θ, Real.cos (s * Real.cos θ) ∂rot

theorem plane_wave (v : Site → ℝ) :
    ‖∑ i, Complex.exp ((v i : ℂ) * Complex.I)‖^2 =
      ∑ i, ∑ j, Real.cos (v j - v i) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sum_mul_sum,
    Real.cos_sub,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (Real.cos (v i)),mul_comm (Real.sin (v i))]

theorem wave_mean (f : ℝ) (z : ℂ) :
    (∫ θ, Real.cos (f * (u θ * z).re) ∂rot) = wave (f * ‖z‖) := by
  rw [shift_mean (fun x => Real.cos (f * x.re))]
  simp [wave,u,← mul_assoc,-Complex.ofReal_cos]

/-- The real projection of u θ * z is the dot
product with the unit vector of angle -θ. -/
theorem wave_positive (p : Sites) (f : ℝ) :
    0 ≤ 1/15 + pairTotal p (fun r => wave (f*r)) / 240 := by
  have hc (i j : Site) : Integrable (fun θ => Real.cos (f * (u θ * (p j-p i)).re)) rot := by
    apply Integrable.of_bound (by have := u_cont; fun_prop) 1
    filter_upwards with θ
    exact Real.abs_cos_le_one _
  have h : 0 ≤ ∫ θ, ∑ i, ∑ j, Real.cos (f * (u θ * (p j-p i)).re) ∂rot := by
    apply integral_nonneg
    intro θ
    simp only [Pi.zero_apply,mul_sub,Complex.sub_re]
    rw [← plane_wave (fun i => f * (u θ * p i).re)]
    exact sq_nonneg _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hc i j] at h
  simp_rw [integral_finsetSum _ fun j _ => hc _ j,wave_mean] at h
  rw [split_pairs] at h
  have he : wave 0 = 1 := by simp [wave]
  simp only [sub_self,norm_zero,mul_zero,he,sum_const,card_univ,Fintype.card_fin,
    Site,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  unfold pairTotal radius
  linarith

def avg (p : Sites) (f : ℝ → ℝ) := pairTotal p f / 240

theorem avg_add (p : Sites) (f g : ℝ → ℝ) :
    avg p (fun r => f r + g r) = avg p f + avg p g := by
  simp only [avg,pairTotal,pairs,sum_add_distrib,add_div]

theorem avg_affine (p : Sites) (a b : ℝ) (f : ℝ → ℝ) :
    avg p (fun r => a + b*f r) = a + b*avg p f := by
  have h := pairs_linear (fun _ _ => a) (fun i j => f (radius p i j)) 1 b
  simp only [one_mul,pairs_const] at h
  rw [avg,pairTotal,h,avg,pairTotal]; ring

theorem avg_weighted {ι : Type} [Fintype ι] (p : Sites) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ avg p (f i)) :
    0 ≤ avg p (fun r => ∑ i, w i * f i r) := by
  have h : avg p (fun r => ∑ i, w i * f i r) = ∑ i, w i * avg p (f i) := by
    unfold avg pairTotal pairs
    simp only [← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun i k =>
      ∑ j ∈ univ.erase i, w k * f k (radius p i j)) |>.symm]
    exact congrArg (· / (240 : ℝ)) (sum_congr rfl fun i _ => sum_comm)
  rw [h]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

def edge (y : ℝ) := (2-y)/√3
def widthAt (y : ℝ) := edge y - chord y
def timeAt (z : ℂ) := z.im - chord z.re
def swapXY (z : ℂ) : ℂ := ⟨z.im,z.re⟩

theorem swap_iso : Isometry swapXY := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [dist_eq_norm,Complex.norm_def,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,swapXY,add_comm]

theorem Bad.swap {p : Sites} (hp : Bad p) : Bad (fun i => swapXY (p i)) :=
  hp.map swap_iso (fun x => ⟨swapXY x,rfl⟩)

theorem chord_facts {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1/2)) :
    (chord y)^2 + y^2 = 1 ∧ √3/2 ≤ chord y ∧ √3*y ≤ chord y ∧
    0 ≤ widthAt y ∧ widthAt y ≤ 2/√3 - 1 ∧ 2/√3 - 1 < 1/2 := by
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have hc := chord_sq hy'
  have hn := (chord_bound y).1
  have hl : √3/2 ≤ chord y := by nlinarith [root_sq,hy.1,hy.2]
  have hr := root_bounds.1
  have hu : 1 - y/√3 ≤ chord y := by
    have hd : y / 2 ≤ y / √3 := div_le_div_of_nonneg_left hy.1 (by positivity) root_bounds.2.le
    nlinarith [hy.1,hy.2]
  refine ⟨by linarith,hl,by nlinarith [hy.2],?_,?_,?_⟩
  · unfold widthAt edge
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    have hid : (chord y * √3)^2 = (1-y^2)*3 := by rw [mul_pow,root_sq,hc]
    nlinarith [sq_nonneg (2*y-1),hy.2]
  · unfold widthAt edge
    rw [sub_div]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith

/-! ## Folding a missed site

Use coordinates (y,X) on the original lattice. Swapping the axes sends
this chamber to the one used by the motion. -/

def holes := V ∩ DiskCover.Loss.Geometry.D
def cone : Set ℂ := {z | 3*z.re^2 ≤ z.im^2}
def rightCone := cone ∩ {z : ℂ | 0 ≤ z.re}
def chamber := rightCone ∩ {z : ℂ | 0 ≤ z.im}
def sector := holes ∩ chamber

theorem holes_meas : MeasurableSet holes := V_meas.inter D_meas
theorem cone_meas : MeasurableSet cone := measurableSet_le (by fun_prop) (by fun_prop)
theorem right_meas : MeasurableSet rightCone :=
  cone_meas.inter (measurableSet_le measurable_const (by fun_prop))
theorem chamber_meas : MeasurableSet chamber :=
  right_meas.inter (measurableSet_le measurable_const (by fun_prop))
theorem sector_meas : MeasurableSet sector := holes_meas.inter chamber_meas

abbrev inHoles := (volume : Measure ℂ).restrict holes
abbrev inSector := (volume : Measure ℂ).restrict sector

instance : IsFiniteMeasure inHoles := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr (measure_ne_top_of_subset Set.inter_subset_left V_finite)

instance : IsFiniteMeasure inSector := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (show sector ⊆ V from fun _ h => h.1.1)).trans_lt
    (lt_top_iff_ne_top.mpr V_finite)

theorem sector_iff (z : ℂ) : z ∈ sector ↔
    z.re ∈ Set.Icc (0 : ℝ) (1/2) ∧ z.im ∈ Set.Icc (chord z.re) (edge z.re) := by
  have hr := root_bounds.1
  let w := turn * conj z
  have wr : w.re = (z.re + √3*z.im)/2 := by simp [w,turn]; ring
  have wi : √3*w.im = (3*z.re - √3*z.im)/2 := by
    simp [w,turn]; linear_combination z.re/2 * root_sq
  have hv : w ∈ V ↔ z ∈ V := by
    simp only [w,V,Set.mem_ofPred_eq,d_turn,d_conj,norm_mul,turn_norm,one_mul,Complex.norm_conj]
  have hn : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have hs : (√3*z.re)^2 = 3*z.re^2 := by rw [mul_pow,root_sq]
  have he : z.im ≤ edge z.re ↔ z.im * √3 ≤ 2-z.re := le_div_iff₀ (by positivity)
  constructor
  · rintro ⟨⟨hz,hd⟩,⟨hc,hx⟩,hy⟩
    change 0 ≤ z.im at hy
    change 1 ≤ d z at hd
    rw [show d z = ‖z‖ from hz] at hd
    change 3*z.re^2 ≤ z.im^2 at hc
    have hb := V_re (hv.mpr hz)
    rw [wr] at hb
    have hle : √3*z.re ≤ z.im := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 3)
    rw [← mul_assoc,← sq,root_sq] at hmul
    refine ⟨⟨hx,by linarith⟩, (Real.sqrt_le_iff.mpr ⟨hy,?_⟩),he.mpr (by linarith)⟩
    nlinarith
  · rintro ⟨hx,hl,hu⟩
    have h := (chord_facts hx).2.2.1.trans hl
    have hy := (chord_bound _).1.trans hl
    have ha := he.mp hu
    have hb := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 3)
    rw [← mul_assoc,← sq,root_sq] at hb
    have hz : z ∈ V := by
      apply hv.mp
      apply box_in_V
      · rw [wr,abs_le]
        constructor <;> nlinarith [hx.1,Real.sqrt_nonneg 3]
      · rw [wi,abs_le]
        constructor <;> linarith [hx.1]
    refine ⟨⟨hz,?_⟩,⟨?_,hx.1⟩,hy⟩
    · change 1 ≤ d z
      rw [show d z = ‖z‖ from hz]
      nlinarith [norm_nonneg z,(Real.sqrt_le_iff.mp hl).2]
    · change 3*z.re^2 ≤ z.im^2
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hx.1]

theorem time_mem {z : ℂ} (hz : z ∈ sector) : timeAt z ∈ Set.Icc 0 (widthAt z.re) :=
  ⟨sub_nonneg.mpr ((sector_iff _).mp hz).2.1,
    sub_le_sub ((sector_iff _).mp hz).2.2 le_rfl⟩

def spin : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ofSurjective
  { toFun := fun z => turn*z
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_smul_comm _ _ _
    norm_map' := fun z => by change ‖turn*z‖ = _; rw [norm_mul,turn_norm,one_mul] }
  (fun z => ⟨z/turn, mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [turn_norm]; norm_num))⟩)

theorem preserve (e : ℂ ≃ₗᵢ[ℝ] ℂ) (h : ∀ z, d (e z) = d z) :
    MeasurePreserving e inHoles inHoles := by
  have he : e ⁻¹' holes = holes := by
    ext z
    simp only [holes,V,DiskCover.Loss.Geometry.D,Set.mem_preimage,Set.mem_inter_iff,
      Set.mem_ofPred_eq,h,e.norm_map]
  simpa only [he] using e.measurePreserving.restrict_preimage holes_meas

theorem spin_inv (f : ℂ → ℝ) : (∫ z, f (turn*z) ∂inHoles) = ∫ z, f z ∂inHoles :=
  (preserve spin d_turn).integral_comp spin.toMeasurableEquiv.measurableEmbedding f

theorem conj_inv (f : ℂ → ℝ) : (∫ z, f (conj z) ∂inHoles) = ∫ z, f z ∂inHoles :=
  (preserve Complex.conjLIE d_conj).integral_comp
    Complex.conjLIE.toMeasurableEquiv.measurableEmbedding f

theorem neg_inv (f : ℂ → ℝ) : (∫ z, f (-z) ∂inHoles) = ∫ z, f z ∂inHoles :=
  (preserve (LinearIsometryEquiv.neg ℝ) d_neg).integral_comp
    (LinearIsometryEquiv.neg ℝ).toMeasurableEquiv.measurableEmbedding f

theorem line_null (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : ∀ᵐ z ∂inHoles, a*z.re + b*z.im ≠ 0 := by
  have ne : (⟨a,b⟩ : ℂ) ≠ -⟨a,b⟩ := by
    intro he
    have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    simp only [Complex.neg_re,Complex.neg_im] at h₁ h₂
    rcases h with h|h <;> apply h <;> linarith
  filter_upwards [ae_restrict_of_ae (bisectors_null ne)] with z hz he
  apply hz
  rw [dist_eq_norm,dist_eq_norm,Complex.norm_def,Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
  linear_combination -4*he

theorem cone_partition (f : ℂ → ℝ) (hf : ∀ z, f (turn*z) = f z) : ∀ᵐ z ∂inHoles,
    cone.indicator f z + cone.indicator f (turn*z) + cone.indicator f (turn*(turn*z)) =
      f z := by
  filter_upwards [line_null 0 1 (by simp),line_null (√3) (-1) (by simp),
    line_null (√3) 1 (by simp)] with z h₀ h₁ h₂
  have aux (x : ℂ) : x ∈ cone ↔ 0 ≤ x.im^2 - 3*x.re^2 := by
    rw [sub_nonneg]; rfl
  have ha : (turn*z).im^2 - 3*(turn*z).re^2 = 2*z.im*(√3*z.re-z.im) := by
    simp [turn]
    linear_combination (z.re^2-3*z.im^2)/4 * root_sq
  have hb : (turn*(turn*z)).im^2 - 3*(turn*(turn*z)).re^2 =
      -2*z.im*(√3*z.re+z.im) := by
    rw [← mul_assoc,turn_sq,sub_mul,one_mul]
    simp [turn]
    linear_combination (z.re^2-3*z.im^2)/4 * root_sq
  have hc : z.im^2 - 3*z.re^2 = -(√3*z.re-z.im)*(√3*z.re+z.im) := by
    linear_combination z.re^2 * root_sq
  simp only [Set.indicator,aux,hf,ha,hb,hc]
  simp only [zero_mul,zero_add,one_mul,neg_one_mul,← sub_eq_add_neg] at h₀ h₁ h₂
  simp only [mul_nonneg_iff,neg_nonneg,neg_nonpos]
  split_ifs <;> grind

/-- Three cones, two opposite halves, two mirror images. The integrand
need only be invariant under a sixth-turn, not under reflections. -/
theorem fold_integral {f : ℂ → ℝ} (hi : Integrable f inHoles)
    (hf : ∀ z, f (turn*z) = f z) :
    (∫ z, f z ∂inHoles) = 6*((∫ z, f z ∂inSector) + ∫ z, f (conj z) ∂inSector) := by
  have hn (z : ℂ) : f (-z) = f z := by
    have he : turn*(turn*(turn*z)) = -z := by
      rw [← mul_assoc,turn_sq,sub_mul,one_mul,← mul_assoc,turn_sq,sub_mul,one_mul]
      abel
    rw [← he,hf,hf,hf]
  have step (g : ℂ → ℝ) (hg : Integrable g inHoles) :
      Integrable (fun z => g (turn*z)) inHoles :=
    ((preserve spin d_turn).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hc := hi.indicator cone_meas
  have ht := step _ hc
  have h3 := integral_congr_ae (cone_partition f hf)
  rw [integral_add (hc.fun_add ht) (step _ ht),integral_add hc ht,
    spin_inv (fun z => cone.indicator f (turn*z)),spin_inv] at h3
  have h2 : (∫ z, cone.indicator f z ∂inHoles) =
      2 * ∫ z, rightCone.indicator f z ∂inHoles := by
    have hr := hi.indicator right_meas
    have hr' : Integrable (fun z => rightCone.indicator f (-z)) inHoles :=
      ((preserve (LinearIsometryEquiv.neg ℝ) d_neg).integrable_comp hr.aestronglyMeasurable).mpr hr
    rw [two_mul]
    conv_rhs => rhs; rw [← neg_inv]
    rw [← integral_add hr hr']
    apply integral_congr_ae
    filter_upwards [line_null 1 0 (by simp)] with z hz
    simp only [one_mul,zero_mul,add_zero] at hz
    simp only [Set.indicator,rightCone,cone,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Complex.neg_re,Complex.neg_im,neg_sq,hn]
    split_ifs <;> grind
  let g := fun z => f (conj z)
  have hg : Integrable g inHoles :=
    ((preserve Complex.conjLIE d_conj).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h1 : (∫ z, rightCone.indicator f z ∂inHoles) =
      (∫ z, f z ∂inSector) + ∫ z, g z ∂inSector := by
    have ha (u : ℂ → ℝ) : (∫ z, u z ∂inSector) = ∫ z, chamber.indicator u z ∂inHoles :=
      (setIntegral_indicator chamber_meas).symm
    rw [ha,ha,← conj_inv (chamber.indicator g)]
    have hg' := hg.indicator chamber_meas
    have hc' : Integrable (fun z => chamber.indicator g (conj z)) inHoles :=
      ((preserve Complex.conjLIE d_conj).integrable_comp hg'.aestronglyMeasurable).mpr hg'
    rw [← integral_add (hi.indicator chamber_meas) hc']
    apply integral_congr_ae
    filter_upwards [line_null 0 1 (by simp)] with z hz
    simp only [one_mul,zero_mul,zero_add] at hz
    simp only [Set.indicator,chamber,rightCone,cone,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Complex.conj_re,Complex.conj_im,neg_sq,g,starRingEnd_self_apply]
    split_ifs <;> grind
  change _ = 6*((∫ z, f z ∂inSector) + ∫ z, g z ∂inSector)
  linarith only [h1,h2,h3]

/-- The Cartesian sector integral, with the exact Jacobian of X = l + s w. -/
def point (y s : ℝ) : ℂ := ⟨y,chord y + s*widthAt y⟩

theorem coordinates (y s : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1/2)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    point y s ∈ sector ∧ timeAt (point y s) = s*widthAt y := by
  have hw := (chord_facts hy).2.2.2.1
  rw [sector_iff]
  simp only [point,timeAt,add_sub_cancel_left,and_true]
  exact ⟨hy,le_add_of_nonneg_right (mul_nonneg hs.1 hw),
    by linarith [mul_le_of_le_one_left hw hs.2,show widthAt y = edge y - chord y from rfl]⟩

theorem sector_integral {f : ℂ → ℝ} (hi : Integrable f inSector) :
    (∫ z, f z ∂inSector) =
      ∫ y in Set.Icc (0 : ℝ) (1/2), widthAt y * ∫ s in Set.Icc (0 : ℝ) 1, f (point y s) := by
  let e := Complex.measurableEquivRealProd
  have he := MeasurePreserving.symm e Complex.volume_preserving_equiv_real_prod
  have h := (integrable_indicator_iff sector_meas).mpr hi
  have hp := (he.integrable_comp h.aestronglyMeasurable).mpr h
  rw [Measure.volume_eq_prod] at hp
  unfold inSector
  rw [← integral_indicator sector_meas,← he.integral_comp',Measure.volume_eq_prod]
  refine (integral_prod _ hp).trans ?_
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ x : ℝ, sector.indicator f ⟨y,x⟩) = _
  by_cases hy : y ∈ Set.Icc (0 : ℝ) (1/2)
  · rw [Set.indicator_of_mem hy]
    have hslice : (∫ x : ℝ, sector.indicator f ⟨y,x⟩) =
        ∫ x in Set.Icc (chord y) (edge y), f ⟨y,x⟩ := by
      rw [← integral_indicator measurableSet_Icc]
      simp only [Set.indicator,sector_iff,hy,true_and]
    rw [hslice,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
    have hw := (chord_facts hy).2.2.2.1
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mp hw),
      ← intervalIntegral.integral_of_le zero_le_one]
    rcases hw.eq_or_lt with heq | hpos
    · rw [← heq, zero_mul, (sub_eq_zero.mp heq.symm : edge y = chord y)]
      simp
    have hlin := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1)
      (fun x => f ⟨y,x⟩) hpos.ne' (chord y)
    rw [mul_zero,add_zero,mul_one,show chord y + widthAt y = edge y by
      unfold widthAt; ring,smul_eq_mul] at hlin
    simp only [point,mul_comm (widthAt y)] at hlin ⊢
    rw [hlin]
    field_simp
  · simp only [Set.indicator,sector_iff,hy,false_and,ite_false,integral_zero]

def bin (x : ℝ) : Fin 16 := ⟨min ⌊16*x⌋₊ 15,by omega⟩

def square (z : ℂ) : Fin 16 × Fin 16 := (bin (2*z.re),bin (timeAt z / widthAt z.re))

theorem bin_meas : Measurable bin := by
  let k : ℕ → Fin 16 := fun n => ⟨min n 15,by omega⟩
  exact (measurable_of_countable k).comp (Nat.floor_mono.measurable.comp
    (show Measurable (fun x : ℝ => 16*x) by fun_prop))

theorem square_meas : Measurable square := by
  refine (bin_meas.comp ?_).prodMk (bin_meas.comp ?_)
  · fun_prop
  · unfold timeAt widthAt edge chord; fun_prop

/-! ## The 37 central labels and 12 exterior labels

In axial coordinates a=(i+j)/2 and b=(i-j)/2 the third coordinate is
c=a+b. The six rays are the zeros of the three coordinates. Numbering
starts at a=0, b>0 and proceeds counterclockwise in the swapped plane. -/

def outer (a b c : ℤ) : Fin 49 :=
  if c = 0 then (if 0 < a then 41 else 47)
  else if 0 < c then
    if a = 0 then 37 else if a < 0 then 48 else
    if b = 0 then 39 else if b < 0 then 40 else 38
  else
    if a = 0 then 43 else if a > 0 then 42 else
    if b = 0 then 45 else if b > 0 then 46 else 44

def label (a b : ℤ) : Fin 49 :=
  let i := a+b
  if |a| ≤ 3 ∧ |b| ≤ 3 ∧ |i| ≤ 3 then
    let start : ℕ := if i = -3 then 0 else if i = -2 then 4 else if i = -1 then 9
      else if i = 0 then 15 else if i = 1 then 22 else if i = 2 then 28 else 33
    ⟨min 36 (start + (a + 3 - max 0 i).toNat), by omega⟩
  else outer a b i

/-- Agreement to within one step of the sign changes. -/
def Same (x y : ℤ) := x = y ∨ (2 ≤ x ∧ 2 ≤ y) ∨ (x ≤ -2 ∧ y ≤ -2)
def Far (a b : ℤ) := 5 ≤ |a| ∨ 5 ≤ |b| ∨ 5 ≤ |a+b|

theorem Same.neg {x y : ℤ} (h : Same x y) : Same (-x) (-y) := by
  unfold Same at *; omega

theorem Same.step {x y : ℤ} (h : Same x y) {d : ℤ} (hd : |d| ≤ 1) :
    (x+d = 0 ↔ y+d = 0) ∧ (x+d < 0 ↔ y+d < 0) ∧ (0 < x+d ↔ 0 < y+d) := by
  unfold Same at *; (simp only [abs_eq_max_neg] at *; omega)

def Proxy (a b : ℤ) := ∃ A B : ℤ, |A| ≤ 6 ∧ |B| ≤ 6 ∧ |A+B| ≤ 6 ∧
  Far A B ∧ Same a A ∧ Same b B ∧ Same (a+b) (A+B)

theorem proxy_pos {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 5 ≤ a+b) : Proxy a b := by
  by_cases e : a ≤ 1
  · refine ⟨a,5,?_⟩; simp [Far,Same,abs_eq_max_neg]; omega
  by_cases f : b ≤ 1
  · refine ⟨5,b,?_⟩; simp [Far,Same,abs_eq_max_neg]; omega
  refine ⟨3,3,?_⟩; simp [Far,Same]; omega

theorem Proxy.neg {a b : ℤ} (h : Proxy a b) : Proxy (-a) (-b) := by
  obtain ⟨A,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  refine ⟨-A,-B,by simpa using h₁,by simpa using h₂,by rwa [← neg_add,abs_neg],?_,h₅.neg,h₆.neg,?_⟩
  · unfold Far at *; (simp only [abs_eq_max_neg] at *; omega)
  · simpa only [neg_add] using h₇.neg

theorem proxy {a b : ℤ} (h : Far a b) : Proxy a b := by
  have aux (a b : ℤ) (hf : Far a b) (hc : 0 ≤ a+b) : Proxy a b := by
    unfold Far at hf
    by_cases ha : a < 0
    · obtain ⟨A,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := proxy_pos (a := -a) (b := a+b)
        (by omega) hc (by simp only [abs_eq_max_neg] at hf; omega)
      refine ⟨-A,A+B,by simpa using h₁,h₃,by simpa using h₂,?_,?_,?_,?_⟩
      · unfold Far at *; (simp only [abs_eq_max_neg] at *; omega)
      · simpa using h₅.neg
      · simpa using h₇
      · simpa using h₆
    by_cases hb : b < 0
    · obtain ⟨A,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := proxy_pos (a := a+b) (b := -b)
        hc (by omega) (by simp only [abs_eq_max_neg] at hf; omega)
      refine ⟨A+B,-B,h₃,by simpa using h₂,by simpa using h₁,?_,?_,?_,?_⟩
      · unfold Far at *; (simp only [abs_eq_max_neg] at *; omega)
      · simpa using h₇
      · simpa using h₆.neg
      · simpa using h₅
    exact proxy_pos (by omega) (by omega) (by simp only [abs_eq_max_neg] at hf; omega)
  rcases le_total 0 (a+b) with e | e
  · exact aux _ _ h e
  simpa using (aux (-a) (-b) (by unfold Far at *; (simp only [abs_eq_max_neg] at *; omega)) (by omega)).neg

theorem proxy_labels {a b A B : ℤ} (ha : Far a b) (hA : Far A B)
    (h₁ : Same a A) (h₂ : Same b B) (h₃ : Same (a+b) (A+B))
    {r s : ℤ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) (ht : |r+s| ≤ 1) :
    label (a+r) (b+s) = label (A+r) (B+s) := by
  have aux {x y : ℤ} (h : Far x y) : label (x+r) (y+s) = outer (x+r) (y+s) (x+y+(r+s)) := by
    unfold Far at h
    simp only [label,show ¬(|x+r| ≤ 3 ∧ |y+s| ≤ 3 ∧ |x+y+(r+s)| ≤ 3) by (simp only [abs_eq_max_neg] at *; omega),
      ite_false,add_add_add_comm x r y s]
  rw [aux ha,aux hA]
  obtain ⟨e,f,g⟩ := h₁.step hr
  obtain ⟨i,j,k⟩ := h₂.step hs
  obtain ⟨l,_,m⟩ := h₃.step ht
  simp only [outer,e,f,g,i,j,k,l,m,gt_iff_lt]

/-- All three outgoing edges have representatives starting inside the
verifier's rectangle. The same representative works for all three. -/
theorem edge_reduction (a b : ℤ) :
    ∃ A B : ℤ, |A| ≤ 6 ∧ |B| ≤ 6 ∧ |A+B| ≤ 6 ∧ label a b = label A B ∧
      label (a+1) b = label (A+1) B ∧ label a (b+1) = label A (B+1) ∧
      label (a+1) (b-1) = label (A+1) (B-1) := by
  by_cases h : Far a b
  · obtain ⟨A,B,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := proxy h
    have eq := @proxy_labels a b A B h h₄ h₅ h₆ h₇
    refine ⟨A,B,h₁,h₂,h₃,?_,?_,?_,?_⟩
    · simpa using eq (r := 0) (s := 0) (by decide) (by decide) (by decide)
    · simpa using eq (r := 1) (s := 0) (by decide) (by decide) (by decide)
    · simpa using eq (r := 0) (s := 1) (by decide) (by decide) (by decide)
    · simpa only [sub_eq_add_neg] using eq (r := 1) (s := -1) (by decide) (by decide) (by decide)
  · unfold Far at h
    exact ⟨a,b,by (simp only [abs_eq_max_neg] at *; omega),by (simp only [abs_eq_max_neg] at *; omega),by (simp only [abs_eq_max_neg] at *; omega),rfl,rfl,rfl,rfl⟩

/-- Rotation through minus sixty degrees in axial coordinates. The
wedge test is the verifier's -i ≤ j < i with i positive. -/
def sweep : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => if 0 ≤ a ∧ 0 < b then (if a = 0 then 0 else 1)
    else 2 + sweep n (-b) (a+b)

theorem axial_step (a b : ℤ) :
    let i := a+b
    let j := a-b
    ((|i| ≤ 3 ∧ |i|+|j| ≤ 6) ↔ |a| ≤ 3 ∧ |b| ≤ 3 ∧ |a+b| ≤ 3) ∧
    ((0 < i ∧ -i ≤ j ∧ j < i) ↔ 0 ≤ a ∧ 0 < b) ∧ (j = -i ↔ a = 0) ∧
    (i+j)/2 = -b+(a+b) ∧ (j-3*i)/2 = -b-(a+b) := by
  simp only [abs_eq_max_neg]; omega

set_option maxHeartbeats 800000 in
theorem exterior_iteration (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (outer a b (a+b)).val = 37 + sweep 6 a b := by
  simp only [outer,sweep]
  repeat' first | rfl | (exfalso; omega) | split

/-- The rows i = -3,...,3 have lengths 4,5,6,7,6,5,4. -/
def patch : List (ℤ × ℤ) :=
  (List.range 7).flatMap fun t =>
    let i := (t:ℤ)-3
    (List.range (7-i.natAbs)).map fun k => (i, (2:ℤ)*k-6+|i|)

theorem patch_index : patch.length = 37 ∧ ∀ k : Fin 37,
    let p := patch[k.val]!
    (label ((p.1+p.2)/2) ((p.1-p.2)/2)).val = k.val := by decide +kernel

/-! ## Integer projection checks and global clearance

Each input column is stored as a base-4096 integer, least significant
digit first, with bias 1140. The scale on unpacking is 1/720. -/

def fields : Fin 80 → ℕ × ℕ :=
  ![(0x384384384474474474474474474744654654744654654654474744654654384474474744654384384474474474744474384384474474474474474384474474474474474474474474474, 0x474474474474474474474474474744744744744744744744474744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x41a41a41a4744744744744746ea79e79e5dc79e79e6905dc6ea79e5dc6904745286ea79e5dc41a41a4745286ea79e5dc41a41a4745286ea79e47441a474474474474474474474474474, 0x5284744744744744741fe3c047452879e6ea52879e6906ea47479e6366ea5283c05826366ea5285283c04746366ea5284744741fe2b24745284744742b2474474474474474474474474),
    (0x4744364364744744744744746366ea7604ea6ea7607284ea6366ea6747284744746366ea6745fe4364744746366ea6744364364744746366ea474436474474474474474474474474474, 0x7284ea47447447447447447447452876079e52876072879e4747606ea79e7284746366ea79e7285604744746ea79e7284ea4ea4744746747284b2474474474474474474474474474474),
    (0x4404404404744744744744747587f88225c67f88226665c67587f85c66664745dc7587f85c64404404745dc7587f85c64404404745dc758792474440474474474474474474474474474, 0x50a4744744744744741ec30c4745148226905148226666904748225f069050a3d45505f069050a50a30c4745f069050a4744741ec3544d050a474474354474474474474474474474474),
    (0x45e45e45e4744744744744746b279e79e5fe79e79e6ea5fe6b279e5fe6ea4745606b279e5fe45e45e4745286b279e5fe45e45e4745286b274047445e474474474474474474474474474, 0x54a47447447447447427e3c047456079e6ea56079e6ea6ea47479e5fe6ea54a3c05125fe6ea54a54a3c04745fe6ea54a47447427e3324bc54a474474332474474474474474474474474),
    (0x4744744744744744744744ec4ec79e7626ea79e7627266ea4ec79e7627264744ec4ec79e7624ec4744ec4ec4ec79e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744384384747267266ea7267267266ea4747267266ea4744744747266ea4744744384384386ea474474474438438474474474474438474474474474474474474474),
    (0x4744744744744744744745645647f872a6857f872a72a6855647f872a6854745645647f872a50e4745645645647f8474474474474474474474474474474474474474474474474474474, 0x47f4744744744744743fc3fc47470873569070872a73569047472a73569047f4744a17356904744743fc3fc3fc6904744744743fc3fc4744744744743fc474474474474474474474474),
    (0x47447447447447447447447472679e7f85fa79e7f86905fa72679e61869047452872679e61849247447452872679e61847447447452872667c474474474474474474474474474474474, 0x56447447447447447435c3c04744ec7f86ea4ec7f86906ea4747f86726ea5643fc5fa6726ea5645463c04746726ea56447447435c41060e564474474410474474474474474474474474),
    (0x47447447447447447447447451479e74455079e7446ea55051479e5e06ea47451451479e5e050447447447451479e5e047447447447451479e474474474474474474474474474474474, 0x60e4a24744744743842e43563565e07446ea5e07446ea6ea4747445e06ea60e3563565e06ea60e57e3563564606ea60e4a24a22e42e438460e4744742e4384474474474384474474474),
    (0x4744744744744744744744746277f87684ec7f87686e14ec5a07f87686e14746275a07f87686e14744746275a07f87684744744746185a07f8474474474474474474474474474474474, 0x6184744744744743c029430c4746457626906457627176904747627176906184744bf71769061847430c4bf4386906184744742944383c06184744743c03c04744744743c0474474474),
    (0x4744744744744744744744746547f87684ec7f87686f04ec5dc7f87686f04746545dc7f87686f04744746545dc7f87684744744746545dc7f8474474474474474474474474474474474, 0x6184744744744743fc29430c47461871c69061871c70869047471c7086906184744ec70869061847430c4ec4746906184744742944743fc6184744743fc3fc4744744743fc474474474),
    (0x1a41a41a44744744744744744b07447444747447447444744b07444747444744b04b07444741a41a44744744747444741a41a44744744744744741a4474474474474474474474474474, 0x4744744744744744741e01e01e04747447444747447447444747444747444741e01e04747444744741e01e04747444744744741e0474474474474474474474474474474474474474474),
    (0x1a41a41a44744744744744744ce7447444747447447444744ce7444747444744ce4ce7444741a41a44744744747444741a41a44744744744744741a4474474474474474474474474474, 0x4744744744744744741fe1fe1fe4747447444747447447444747444747444741fe1fe4747444744741fe1fe4747444744744741fe474474474474474474474474474474474474474474),
    (0x31e31e31e4744744744744744747445ee5ee7445ee5ee5ee4747445ee5ee31e4744747445ee31e31e47447447474447431e31e47447447447447431e474474474474474474474474474, 0x474474474474474474474474474744744744744744744744474744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x366366366474474474474474474744636636744636636636474744636636366474474744636366366474474474744474366366474474474474474366474474474474474474474474474, 0x474474474474474474474474474744744744744744744744474744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x3663663664744744744744746ea7f87f85827f87f86905826ea7f85826904745dc6ea7f85823663664745dc6ea7f85823663664745dc6ea677474366474474474474474474474474474, 0x47447447447447447427130c4745827f86905827f86906904747f858269047436647458269047447430c4745826904744744742713d94e74744744743d9474474474474474474474474),
    (0x41a41a41a4744744744744746d879e79e5dc79e79e6a25dc6d879e5dc6a247453a6d879e5dc41a41a4745286d879e5dc41a41a4745286d874847441a474474474474474474474474474, 0x5284744744744744742543c047453a79e6ea53a79e6a26ea47479e6246ea5283c055e6246ea5285283c04746246ea5284744742543084b8528474474308474474474474474474474474),
    (0x47447447447447447447447472679e7f85fa79e7f86905fa72679e61869047452872679e61849247447452872679e618474474474528726654474474474474474474474474474474474, 0x5644744744744744743843c04744ec7f86ea4ec7f86906ea4747f86726ea5643fc5fa6726ea5645463c04746726ea564474474384438636564474474438474474474474474474474474),
    (0x47447447447447447447447447474466c54c74466c66c54c47474466c66c47447447474466c59447447447447474466c47447447447447466c474474474474474474474474474474474, 0x66c47447447447447447447447474474474474474474474447474474474466c47447474474466c54c47447447474466c47447447447447466c474474474474474474474474474474474),
    (0x47447447447447447447447450a74474447474474474447450a744744744474474474744744744474474474474744744474474474474474744474474474474474474474474474474474, 0x7444744744744744744744744746ae7447446ae6ae7447444746ae744744744474474744744744474474474474744744474474474474474744474474474474474474474474474474474),
    (0x4744744744744744744744984ce79e70e47479e70e67e4744ce79e70e67e4744984bc79e70e67e4744984984bc79e70e4744744744984bc79e474474474474474474474474474474474, 0x70e47447447447442c3e43e447474477a6ea74474477a6ea47474477a6ea70e47449877a6ea70e5043e43e44086ea70e4744743e440842c70e47447440842c47447447442c474474474),
    (0x47447447447447447447447451279e7444ce79e7446ea4ce51279e7446ea4744ce4fb79e7446ea4744744ce4fb79e7444744744744ce4fb79e474474474474474474474474474474474, 0x6904744744744743ed3663c04747007446ea7007007446ea4747007446ea6904744a17446ea6904743c041a4476ea6904744743663c03ed6904744743c03ed4744744743ed474474474),
    (0x47447447447447447447447451279e7444ce79e7446ea4ce51279e7446ea4744ce50779e7446ea4744744ce50779e7444744744744ce50779e474474474474474474474474474474474, 0x6904744744744743f93663c04747007446ea7007007446ea4747007446ea6904744ad7446ea6904743c041a4536ea6904744743663c03f96904744743c03f94744744743f9474474474),
    (0x47447447447447447447447450a79e7004e879e7006ea4e850a79e6216ea47450a50a79e6215ad47447447450a79e62147447447447450a79e474474474474474474474474474474474, 0x6764ca4744744743e234c38d38d6217006ea6217006ea6ea46c7006216ea67638d38d6216ea67653d38d38d4566ea6764ca4ca34c34c3e267647447434c3e24744744743e2474474474),
    (0x47447447447447447447447450a79e7884ce79e7886ea4ce50a79e6366ea47450a50a79e6365dc47447447450a79e63647447447447450a79e474474474474474474474474474474474, 0x6904ce4744744743fc3663a23a26367886ea6367886ea6ea4747886366ea6903a23a26366ea6905283a23a24566ea6904ce4ce3663663fc6904744743663fc4744744743fc474474474),
    (0x47447447447447447447447451979e79e53a79e79e6ea53a51979e5dc6ea47451951979e5dc51647447447451979e5dc47447447447451979e474474474474474474474474474474474, 0x6244bc47447447439f2fa3573575dc79e6ea5dc79e6ea6ea47479e5dc6ea6243573575dc6ea6245823573574656ea6244bc4bc2fa2fa39f6244744742fa39f47447447439f474474474),
    (0x4744744744744744744744745707f879e5587f879e6905585707f85786904745705707f85784944744744745707f85784744744744745707f8474474474474474474474474474474474, 0x5ac4a84744744743242282f02f057879e69057879e69069047479e5786905ac2f02f05786905ac58c2f02f04086905ac4a84a82282283245ac474474228324474474474324474474474),
    (0x4744744744744744744744745827f87445077f87446905075827f87446904745285827f87446904744745285827f87444744744745285827f8474474474474474474474474474474474, 0x5fd47447447447438727930c4746ea7536906ea7537446904747537446905fd4744ce7446905fd47430c3c041a6905fd47447427932d3875fd47447432d387474474474387474474474),
    (0x4744744744744744744744745a07f87f85287f87f86905285a07f85a06904745645a07f85a04ec4744744b05a07f85a04744744744b05a07f8474474474474474474474474474474474, 0x5dc4b047447447438425830c3485a07f86905a07f86906904747f85a06905dc30c3485a06905dc56430c3484386905dc4b04b02582943845dc474474294384474474474384474474474),
    (0x45045045047447447447447479e79e6c160d79e6c16c160d79e79e6c160d45047447479e6c145045047447447479e474450450474474474474474450474474474474474474474474474, 0x52d4744744744744743c03c047447479e6ea47447479e6ea47447479e6ea52d47447479e6ea4794793c03c03c06ea4744744743c03c04744744744743c0474474474474474474474474),
    (0x474474474474474474474474504744744744744744744744504744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746b47447446b46b47447444746b4744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x47447447447447447447447452879e6ea63679e6ea6ea63652879e6ea63647447447479e6ea47447447447447479e474474474474474474474474474474474474474474474474474474, 0x5284744744744744743c03c04746ea79e6ea6ea6ea79e6ea4746ea79e6ea52847447479e6ea4744743c03c03c06ea4744744743c03c04744744744743c0474474474474474474474474),
    (0x4744744744744744744744dd52879e7396d479e7397396d452879e7396d44744dd4dd79e7394744744dd4dd4dd79e474474474474474474474474474474474474474474474474474474, 0x48a4744744744744744294294746ea74f6ea6ea6ea74f6ea4746ea74f6ea48a47448e74f6ea4744744294294296ea474474474429429474474474474429474474474474474474474474),
    (0x47447447447447447447452852879e7446ea79e7447446ea52879e7446ea47452852879e74447447452852852879e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746ea7446ea6ea6ea7446ea4746ea7446ea4744744ce7446ea4744744744744746ea474474474474474474474474474474474474474474474474474474),
    (0x47447447447447447447452852879e79e6ea79e79e79e6ea52879e79e79e47452852879e79e52847452852852879e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746ea6ea6ea6ea6ea6ea6ea4746ea6ea6ea4744744746ea6ea4744744744744746ea474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744745555557f86096097f86096096095557f86096094745555557f86094744745555555557f8474474474474474474474474474474474474474474474474474474, 0x4fb4744744744744743ed3ed3ed6906906906906906906903ed6906906904fb3ed3ed6906904fb4fb3ed3ed3ed6904744744743ed3ed4744744744743ed474474474474474474474474),
    (0x4744744744744744744744745377446cc4747446cc6cc4745377446cc6cc4744744747446cc6cc4744744744747446cc474474474474474744474474474474474474474474474474474, 0x7444ec4744744744744744744746817447446816817447444746817447447444744747447447444ec4744744747447444ec4ec474474474744474474474474474474474474474474474),
    (0x4744744744744744744744745127446d84747446d86d84745127446d86d84744744747446d86d84744744744747446d8474474474474474744474474474474474474474474474474474, 0x7444e04744744744744744744746a67447446a66a67447444746a67447447444744747447447444e04744744747447444e04e0474474474744474474474474474474474474474474474),
    (0x4744744744744744744744745a07f86094747f86096094745a07f86096094745a05a07f86096094744745a05a07f86094744744745a05a07f8474474474474474474474474474474474, 0x6904fb47447447443830c30c4386906906906906906906904386906906906904384386906906904fb30c4384386906904fb4fb30c438438690474474438438474474474438474474474),
    (0x4744744744744744744744745a07f86124747f86126124745a07f86126124745a05a07f86126124744745a05a07f86124744744745a05a07f8474474474474474474474474474474474, 0x6904f247447447443830c30c4386906906906906906906904386906906906904384386906906904f230c4384386906904f24f230c438438690474474438438474474474438474474474),
    (0x4744744744744744744744745a07f86204747f86206204745a07f86206204745a05a07f86206204744745a05a07f86204744744745a05a07f8474474474474474474474474474474474, 0x6904e447447447443830c30c4386906906906906906906904386906906906904384386906906904e430c4384386906904e44e430c438438690474474438438474474474438474474474),
    (0x4744744744744744744744755a57f86254747f86256254745a57f862062547459f5a57f862062147447559f5a57f862047447447459f5a57f8474474474474474474474474474474474, 0x6914e647447447443e30d30d43768a68a69068a68a68a69043768a68a69069143143768a6906914e630d43743d6906914e64e630d43843e69147447443843e47447447443e474474474),
    (0x4744744744744744744744745c07f86284747f86286284745c07f86206284745c05c07f86206204744745b75c07f86204744744745b75c07f8474474474474474474474474474474474, 0x6904e447447447445830c30c44f68768769068768768769044f68768769069044f44f6876906904e430c44f4586906904e44e430c44f45869047447444f458474474474458474474474),
    (0x4744744744744744744744746417f864c4b87f864c6084b85fd7f864c6084746415fd7f864c6084744746415fd7f864c4744744746415fd7f8474474474474474474474474474474474, 0x64c4744744744744512c830c47462b6d469062b66f6d469047466f6d469064c4744d96d469064c4b830c4d949569064c4744742c849545164c474474451451474474474451474474474),
    (0x47447447447447447447447466c7f87f84747f87f87f847466c7f87f87f847466c66c7f87f87f847447466c66c7f87f847447447466c66c7f8474474474474474474474474474474474, 0x69047447447447447430c30c47460069069060069069069047469069069069047450469069069047430c50450469069047447430c504504690474474474474474474474474474474474),
    (0x4744744744744744744744746767f87f84747f87f87f84746767f87f87f84746766767f87f87f84744746766767f87f84744744746766767f8474474474474474474474474474474474, 0x69047447447447447430c30c4745f66906905f669069069047469069069069047450e69069069047430c50e50e69069047447430c50e50e690474474474474474474474474474474474),
    (0x4744744744744744744744745af7f86904747f86366904745af7f86366904745555af7f86366364744745555af7f86364fb4744745555af7f8636474474474474474474474474474474, 0x6904ce47447447444730c30c3c761066a69061061066a6903c76106366906903933ed63669069055530c3ed4476906905554ce30c3ed4476905554743ed447474474474447474474474),
    (0x4744744744744744744744746cc7f872051b7f872064851b6cc7f87206484745be5827f87206484744745be5827f87205114744745825827f8720474474474474474474474474474474, 0x5e947447447447437326530c4745a07686905a05a07686904745a07686905e94744f27686905e951130c45641a6905e95114742653733735e9511474373373474474474373474474474),
    (0x2b22b22b24744744744744745287446ea5287446cc6ea5285287445286ea4745285287445282b22b24744744747444742b22b24744744744744742b2474474474474474474474474474, 0x4ce47447447447447430c30c30c5286ea7445286cc6ea7444746cc5287444ce30c30c5287444ce4ce30c30c47474447447447430c474474474474474474474474474474474474474474),
    (0x2d92d92d947447447447447452b7446f553e7446cc6f553e52b74453e6f547452b52b74453e2d92d94744744747444742d92d94744744744744742d9474474474474474474474474474, 0x4df47447447447447432532532553e6f574453e6cc6f57444746cc53e7444df32532553e7444df4df325325474744474474474325474474474474474474474474474474474474474474),
    (0x3d63d63d64744744744744744f27446a66a67446a66a66a64f27446a66a63d64744747446a63d63d64744744747444743d63d64744744744744743d6474474474474474474474474474, 0x4744744744744744744744744746c67447446c66c67447444746c6744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x3de3de3de4744744744744744f27446906907446906906904f27446906903de4744747446903de3de4744744747444743de3de4744744744744743de474474474474474474474474474, 0x4924744744744744744744744746c67447446c66c67447444746c6744744492474474744744492492474474474744474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744744744fb7447447447447447447444fb744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746bd7447446bd6bd7447444746bd744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x47447447447447447447447450a79e6ea63679e6ea6ea63650a79e6ea63647447447479e6ea47447447447447479e474474474474474474474474474474474474474474474474474474, 0x5284744744744744743c03c047470879e6ea70870879e6ea47470879e6ea52847447479e6ea4744743c03c03c06ea4744744743c03c04744744744743c0474474474474474474474474),
    (0x4744744744744744744744a151679e6f364879e6f36f364851679e6f36484744a14a179e6f34744744a14a14a179e474474474474474474474474474474474474474474474474474474, 0x5164744744744744743ed3ed4746fc7956ea6fc6fc7956ea4746fc7956ea5164744987956ea4744743ed3ed3ed6ea4744744743ed3ed4744744744743ed474474474474474474474474),
    (0x4744744744744744744744a551679e6ea64079e6ea6ea64051679e6ea6404744a54a579e6ea4744744a54a54a579e474474474474474474474474474474474474474474474474474474, 0x51e4744744744744743f13f14746fc7946ea6fc6fc7946ea4746fc7946ea51e47449b7946ea4744743f13f13f16ea4744744743f13f14744744744743f1474474474474474474474474),
    (0x47447447447447447447452853179e7956ea79e79578c6ea52879e79578c47453152879e79551f47452853152879e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746e16fc6ea6e16fc6fc6ea4746fc6f36ea47447447d6f36ea47447447447d4746ea474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744745dc5dc7f862e62e7f862e62e62e5dc7f862e62e4745dc5dc7f862e4744745dc5dc5dc7f8474474474474474474474474474474474474474474474474474474, 0x4d64744744744744744744744746906906906906906906904746906906904d64744746906904d64d6474474474690474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744745dc6547f87806907f87807086905dc7f87807084746545dc7f87804744745dc6545dc7f8474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746187446906187447086904747447086904744744ec7086904744744744ec474690474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744745dc6547f87806907f87807086905dc7f87807084746545dc7f87805644745dc6545dc7f8474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746187446906187447086904747447086904744744ec7086904744744744ec474690474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744744744e67446ae5287446906ae5284e67446906ae4744744747446905dc474474474474744690474474474474474690474474474474474474474474474474474, 0x6904744744744744744564564566b47267446b46b47267444566b4726744690456456726744690528456456474744690474474456474474690474474474474474474474474474474474),
    (0x47447447447447447447447467e74474453a7446ae74453a67e74467e74447453a67e74467e5b847447447467e74467e47447447447467e6c6474474474474474474474474474474474, 0x67e47447447447447442c47447453a74474453a6ae7447444746ae67e74467e4745b867e74467e53a47447467e74467e47447442c42c63667e47447442c474474474474474474474474),
    (0x4744744744744744744744746907446ea5647446ea6ea5646907446546ea4745286907446545644744744746907446544744744744746906ea474474474474474474474474474474474, 0x6544744744744744743de4744745286ea7445286ea6ea7444746ea6907446544745dc6907446545644744746907446544744743de3de5fa6544744743de474474474474474474474474),
    (0x4744744744744744744744745047446b44747446b46b44745047446b46b44744744747446b46b44744744744747446b4474474474474474744474474474474474474474474474474474, 0x7445044744744744744744744746b47447446b46b47447444746b4744744744474474744744744504474474474744744504504474474474744474474474474474474474474474474474),
    (0x47447447447447447447447450a7446b44747446b46b447450a7446b46b44744744747446b46b44744744744747446b4474474474474474744474474474474474474474474474474474, 0x7445044744744744744744744746ae7447446ae6ae7447444746ae744744744474474744744744504474474474744744504504474474474744474474474474474474474474474474474),
    (0x474474474474474474474474504744744474744744744474504744744744474474474744744744474474474474744744474474474474474744474474474474474474474474474474474, 0x7444744744744744744744744746b47447446b46b47447444746b4744744744474474744744744474474474474744744474474474474474744474474474474474474474474474474474),
    (0x4744744744744744744744746367446ea5a67446c66ea5a66367446126ea4745826367446124e0474474474636744612474474474474636744474474474474474474474474474474474, 0x6124744744744744743424744745826ea7445826c66ea7444746c66367446124745286367446125a6474474636744612474474342342504612474474342474474474474474474474474),
    (0x4744744744744744744744746907446ea5827446cc6ea5826907446366ea474528690744636528474474474690744636474474474474690744474474474474474474474474474474474, 0x6364744744744744743664744745286ea7445286cc6ea7444746cc6907446364745dc690744636582474474690744636474474366366582636474474366474474474474474474474474),
    (0x4744744744744744744744746cc79e72e5fa79e72e6905fa6cc79e6186904745466cc79e6184924744745286cc79e6184744744745286cc771474474474474474474474474474474474, 0x5644744744744744742673c047454672e6ea54672e6906ea47472e6186ea5643c05466186ea5645463c04746186ea56447447426731b4bf56447447431b474474474474474474474474),
    (0x4744744744744744744744746dd79e70e5e979e70e6bd5e96dd79e6296bd4745356dd79e6294b44744745286dd79e6294744744745286dd786474474474474474474474474474474474, 0x5754744744744744742633c047453570e6ea53570e6bd6ea47470e6296ea5753c05686296ea5755353c04746296ea5754744742633174cc575474474317474474474474474474474474),
    (0x47447447447447447447447451679e70251079e70266651051679e70266647448c4ec79e70266647447448c4ec79e70247447447448c4ec79e474474474474474474474474474474474, 0x64e47447447447439c3243c04746fc7866ea6fc6fc7866ea4746fc7866ea64e4744d47866ea64e4743c03d84386ea64e47447432433c39c64e47447433c39c47447447439c474474474),
    (0x47447447447447447447447451679e7264ec79e7266ae4ec51679e7266ae4744b04ec79e7266ae4744744b04ec79e7264744744744b04ec79e474474474474474474474474474474474, 0x6724744744744743c03483c04746fc7626ea6fc6fc7626ea4746fc7626ea6724744b07626ea6724743c03fc4386ea6724744743483843c06724744743843c04744744743c0474474474),
    (0x4744744744744744744744747717f87565e77f87566905e77717f86096904745dc7717f86094964744745dc7717f86094744744745dc7717a5474474474474474474474474474474474, 0x51d4744744744744741ec30c4744fb7566904fb75669069047475660969051d3ed58260969051d4fb30c47460969051d4744741ec3544e951d474474354474474474474474474474474),
    (0x4744744744744744744744747627f87715ee7f87716365ee7627f85fa6364745dc7627f85fa4804744745dc7627f85fa4744744745dc7627aa474474474474474474474474474474474, 0x5164744744744744741e030c47450a77169050a7716366904747715fa6905163de5645fa69051650a30c4745fa6905164744741e03484ce516474474348474474474474474474474474),
    (0x4744744744744744744744745557f86ea5557f86ea6365555557f86ea6094744fb5557f86ea6094744744fb5557f86ea4744744744fb5557f8474474474474474474474474474474474, 0x5af47447447447430c22b30c4747177716907177447716904747447716905af4744ce7716905af47430c3933ed6905af47447422b2b230c5af4744742b230c47447447430c474474474),
    (0x4744744744744744744744745827f875b5117f875b6955115827f875b6954745165827f87326954744745165827f87324744744745165827f8474474474474474474474474474474474, 0x5f347447447447437d26f30c4746ea7566906ea7447566904747447566905f34744e07566905f347430c3ae41a6905f347447426f31137d5f347447431137d47447447437d474474474),
    (0x4744744744744744744744745827f87655077f87656b15075827f87656b14745285827f87446b14744745285827f87444744744745285827f8474474474474474474474474474474474, 0x5fd47447447447438727930c4746ea7446906ea7447446904747447446905fd4744ce7446905fd47430c3c041a6905fd47447427932d3875fd47447432d387474474474387474474474),
    (0x47447447447447447447447458b7f87655077f87656b150758b7f87656b147452858b7f87446b147447452858b7f874447447447452858b7f8474474474474474474474474474474474, 0x5fd47447447447439027930c4746e17446906e17107446904747107446905fd4744d77446905fd47430c3c04236905fd47447427932d3905fd47447432d390474474474390474474474),
    (0x4744744744744744744744746c67f879e4ce7f879e7444ce66c7f879e7444746c666c7f879e7444744746c666c7f879e4744744746c666c7f8474474474474474474474474474474474, 0x6364744744744744742b230c4745a67446905a67446ea6904747446ea69063647455e6ea69063647430c55e5046906364744742b25044aa636474474474474474474474474474474474),
    (0x4744744744744744744744746ea7f879e4ce7f879e7444ce6907f879e7444746ea6907f879e7444744746ea6907f879e4744744746ea6907f8474474474474474474474474474474474, 0x6364744744744744742b230c4745827446905827446ea6904747446ea6906364745826ea69063647430c5825286906364744742b25284ce636474474474474474474474474474474474)]

def proj (n : ℕ) (h : Fin 49) : ℤ := ((n / 4096^h.val % 4096 : ℕ) : ℤ) - 1140

def bounds (p : ℕ × ℕ) (h : Fin 49) : Prop :=
  |proj p.1 h| ≤ 1140 ∧ |proj p.2 h| ≤ 1140 ∧ |proj p.1 h - proj p.2 h| ≤ 1140

def test (p : ℕ × ℕ) (a b : ℤ) : Prop :=
  proj p.1 (label a b) ≤ proj p.1 (label (a+1) b) ∧
  proj p.2 (label a b) ≤ proj p.2 (label a (b+1)) ∧
  proj p.1 (label a b) - proj p.2 (label a b) ≤
    proj p.1 (label (a+1) (b-1)) - proj p.2 (label (a+1) (b-1))

def Valid (p : ℕ × ℕ) : Prop :=
  (proj p.1 18 + proj p.2 18 = 1440 ∧ |proj p.1 18 - proj p.2 18| ≤ 360) ∧
  (∀ h, bounds p h) ∧ ∀ i j : Fin 13, test p (i.val-6 : ℤ) (j.val-6 : ℤ)

instance (p : ℕ × ℕ) (h : Fin 49) : Decidable (bounds p h) := by unfold bounds; infer_instance
instance (p : ℕ × ℕ) (a b : ℤ) : Decidable (test p a b) := by unfold test; infer_instance
instance (p : ℕ × ℕ) : Decidable (Valid p) := by unfold Valid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : ∀ e, Valid (fields e) := by decide +kernel

abbrev Motion := Fin 80

theorem edges (m : Motion) (a b : ℤ) : test (fields m) a b := by
  obtain ⟨A,B,hA,hB,_,e,f,g,k⟩ := edge_reduction a b
  rw [abs_le] at hA hB
  let i : Fin 13 := ⟨(A+6).toNat,by omega⟩
  let j : Fin 13 := ⟨(B+6).toNat,by omega⟩
  have h := (checked m).2.2 i j
  rw [show (i.val : ℤ)-6 = A by dsimp [i]; omega,
      show (j.val : ℤ)-6 = B by dsimp [j]; omega] at h
  unfold test at *
  rwa [e,f,g,k]

def flow (v w : ℝ) : ℂ := ⟨(v+w)/2, √3*(v-w)/2⟩
def uv (m : Motion) (h : Fin 49) :=
  flow (proj (fields m).1 h / 720) (proj (fields m).2 h / 720)
def velocity (m : Motion) (i j : ℤ) := uv m (label ((i+j)/2) ((i-j)/2))
def moved (m : Motion) (t : ℝ) (z : Node) :=
  basePt z.val.1 z.val.2 + t • velocity m z.val.1 z.val.2

theorem speed_bound {v w : ℝ} (h : |v| ≤ 19/12) (g : |w| ≤ 19/12)
    (f : |v-w| ≤ 19/12) : ‖flow v w‖ ≤ 19/12 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  have eq : ‖flow v w‖^2 = v^2-v*w+w^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,flow]
    linear_combination (v-w)^2/4 * root_sq
  rw [eq]
  have aux {x : ℝ} (h : |x| ≤ 19/12) : x^2 ≤ (19/12)^2 := by
    simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h
  rcases le_total 0 (v*w) with he | he
  · rcases le_total (v^2) (w^2) with h' | h'
    · have hv : v^2 ≤ v*w := by nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg v)]
      linarith [aux g]
    · have hw : w^2 ≤ v*w := by nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg w)]
      linarith [aux h]
  · linarith [aux f]

theorem speed (a : Motion) (i j : ℤ) : ‖velocity a i j‖ ≤ 19/12 := by
  let k := label ((i+j)/2) ((i-j)/2)
  obtain ⟨h,g,f⟩ := (checked a).2.1 k
  have aux (x : ℤ) (hx : |x| ≤ 1140) : |(x : ℝ)/720| ≤ 19/12 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<720)]
    have : |(x : ℝ)| ≤ 1140 := by exact_mod_cast hx
    linarith
  exact speed_bound (aux _ h) (aux _ g) (by rw [← sub_div,← Int.cast_sub]; exact aux _ f)

def Forward (i j k l : ℤ) :=
  (k = i+1 ∧ l = j+1) ∨ (k = i+1 ∧ l = j-1) ∨ (k = i ∧ l = j+2)

theorem neighbor_mono (m : Motion) {i j k l : ℤ} (he : Even (i+j)) (h : Forward i j k l) :
    dot (basePt k l - basePt i j) (velocity m i j) ≤
    dot (basePt k l - basePt i j) (velocity m k l) := by
  let a := (i+j)/2
  let b := (i-j)/2
  obtain ⟨h₁,h₂,h₃⟩ := edges m a b
  rw [Int.even_iff] at he
  have rep (x y : ℤ) : velocity m x y = uv m (label ((x+y)/2) ((x-y)/2)) := rfl
  rw [rep i j,rep k l]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hk,rfl⟩
  · have dot₁ (z) : dot (basePt (i+1) (j+1) - basePt i j) (uv m z) =
        √3/720 * proj (fields m).1 z := by simp [dot,basePt,uv,flow]; ring
    rw [dot₁,dot₁,show (i+1+(j+1))/2 = a+1 by unfold a; omega,
      show (i+1-(j+1))/2 = b by unfold b; omega]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr h₁) (by positivity)
  · have dot₂ (z) : dot (basePt (i+1) (j-1) - basePt i j) (uv m z) =
        √3/720 * proj (fields m).2 z := by simp [dot,basePt,uv,flow]; ring
    rw [dot₂,dot₂,show (i+1+(j-1))/2 = a by unfold a; omega,
      show (i+1-(j-1))/2 = b+1 by unfold b; omega]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr h₂) (by positivity)
  · subst k
    have dot₃ (z) : dot (basePt i (j+2) - basePt i j) (uv m z) =
        √3/720 * ((proj (fields m).1 z - proj (fields m).2 z : ℤ) : ℝ) := by
        simp [dot,basePt,uv,flow]; ring
    rw [dot₃,dot₃,show (i+(j+2))/2 = a+1 by unfold a; omega,
      show (i-(j+2))/2 = b-1 by unfold b; omega]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr h₃) (by positivity)

theorem step_sq (i j k l : ℤ) :
    ‖basePt k l - basePt i j‖^2 = ((3*(k-i)^2 + (l-j)^2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [basePt, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination ((k : ℝ)-i)^2 * root_sq

theorem neighbor_clearance (a : Motion) {t : ℝ} (ht : 0 ≤ t)
    {i j k l : ℤ} (he : Even (i+j)) (h : Forward i j k l) :
    4 ≤ ‖(basePt k l + t • velocity a k l) - (basePt i j + t • velocity a i j)‖^2 := by
  have len : ‖basePt k l - basePt i j‖^2 = 4 := by
    rw [step_sq]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> push_cast <;> ring
  have expand (z v w : ℂ) : ‖z + t • (v-w)‖^2 =
      ‖z‖^2 + 2*t*(dot z v - dot z w) + ‖t • (v-w)‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul,dot]
    ring
  rw [add_sub_add_comm,← smul_sub,expand,len]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (neighbor_mono a he h)))) (sq_nonneg _)

theorem next_shell {i j k l : ℤ} (h : Even (i+j)) (h' : Even (k+l))
    (hne : (i,j) ≠ (k,l)) (hf : ¬ Forward i j k l) (hr : ¬ Forward k l i j) :
    2 * √3 ≤ ‖basePt k l - basePt i j‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow,root_sq,step_sq]
  rw [Int.even_iff] at h h'
  have hn : i ≠ k ∨ j ≠ l := by by_contra! hh; exact hne (Prod.ext hh.1 hh.2)
  unfold Forward at hf hr
  have cases : 2 ≤ |k-i| ∨ (1 ≤ |k-i| ∧ 3 ≤ |l-j|) ∨ 4 ≤ |l-j| := by
    simp only [le_abs]; omega
  have hs : (12 : ℤ) ≤ 3*(k-i)^2 + (l-j)^2 := by
    rcases cases with ha | ⟨ha,hb⟩ | hb <;>
      nlinarith [sq_abs (k-i),sq_abs (l-j),sq_nonneg (k-i),sq_nonneg (l-j)]
  norm_num
  exact_mod_cast hs

theorem travel (a : Motion) {t : ℝ} (ht : 0 ≤ t) (z : Node) :
    dist (basePt z.val.1 z.val.2) (moved a t z) ≤ t * (19/12) := by
  rw [moved,dist_self_add_right,norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (speed _ _ _) ht

theorem noncontact {t : ℝ} (ht : 19*t/12 ≤ 7/10) : 2 < 2*√3 - 2*(19/12)*t := by
  have : 17/10 < √3 := by nlinarith [root_sq,root_bounds.1]
  linarith

theorem clearance (a : Motion) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (42/95))
    {z w : Node} (hne : z ≠ w) : 4 ≤ ‖moved a t w - moved a t z‖^2 := by
  by_cases hf : Forward z.val.1 z.val.2 w.val.1 w.val.2
  · exact neighbor_clearance a ht.1 z.property hf
  by_cases hr : Forward w.val.1 w.val.2 z.val.1 z.val.2
  · rw [norm_sub_rev]; exact neighbor_clearance a ht.1 w.property hr
  have far := next_shell z.property w.property (fun he => hne (Subtype.ext he)) hf hr
  rw [← dist_eq_norm] at far ⊢
  have gap : 2 < dist (moved a t w) (moved a t z) := by
    linarith [dist_triangle4_right (basePt w.val.1 w.val.2) (basePt z.val.1 z.val.2)
      (moved a t w) (moved a t z), travel a ht.1 w, travel a ht.1 z,
      noncontact (t := t) (by linarith [ht.2])]
  nlinarith

/-! ## Inward contact and strict open disks -/

def Served (a : Motion) (t : ℝ) (x : ℂ) := ∃ z, dist x (moved a t z) < 1

/-- A finite subset of the moved packing, with a witness site for
each retained disk. -/
def OccupiedCover (a : Motion) (t : ℝ) (p : Sites) :=
  ∃ c : Finset ℂ, c.card ≤ (univ.image p).card ∧
    (∀ x ∈ c, ∃ z : Node, x = moved a t z ∧ ∃ i, dist (p i) x < 1) ∧
    (∀ x ∈ c, ∀ y ∈ c, x ≠ y → 2 ≤ dist x y) ∧
    ∀ x ∈ univ.image p, ∃ y ∈ c, dist x y < 1

theorem OccupiedCover.coverable {a : Motion} {t : ℝ} {p : Sites} (h : OccupiedCover a t p) :
    Coverable (univ.image p) := by
  obtain ⟨c,hc,_,hs,hh⟩ := h
  exact (coverable_iff _).mpr ⟨c,hc,hs,hh⟩

theorem occupied (a : Motion) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (42/95)) (p : Sites)
    (h : ∀ i, Served a t (p i)) : OccupiedCover a t p := by
  choose c hc using h
  let f : ℂ → ℂ := fun x => moved a t (c (Function.invFun p x))
  have hf (x : ℂ) (hx : x ∈ univ.image p) : dist x (f x) < 1 := by
    have he := Function.invFun_eq (f := p) (show x ∈ Set.range p by simpa using hx)
    simpa only [he,f] using hc (Function.invFun p x)
  refine ⟨(univ.image p).image f,card_image_le,?_,?_,fun x hx =>
    ⟨f x,mem_image_of_mem _ hx,hf x hx⟩⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,rfl,Function.invFun p y,hc _⟩
  · intro x hx y hy hne
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    have hn : c (Function.invFun p w) ≠ c (Function.invFun p v) :=
      fun he => hne (congrArg (moved a t) he.symm)
    have hs : 4 ≤ ‖f v - f w‖^2 := clearance a ht hn
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (f v - f w)]

def originV (a : Motion) := uv a 18
theorem origin (a : Motion) (t : ℝ) : moved a t zeroNode = t • originV a := by
  have h : basePt 0 0 = 0 := by apply Complex.ext <;> simp [basePt]
  change basePt 0 0 + t • originV a = _
  rw [h,zero_add]

theorem origin_bounds (a : Motion) :
    (originV a).re = 1 ∧ |(originV a).im| ≤ √3/4 := by
  obtain ⟨h,g⟩ := (checked a).1
  have h' : (proj (fields a).1 18 : ℝ) + proj (fields a).2 18 = 1440 := by exact_mod_cast h
  have g' : |(proj (fields a).1 18 : ℝ) - proj (fields a).2 18| ≤ 360 := by exact_mod_cast g
  simp only [originV,uv,flow]
  constructor
  · linarith
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < √3),← sub_div,abs_div]
    norm_num
    linarith [mul_le_mul_of_nonneg_left g' (Real.sqrt_nonneg 3)]

def tau (a : Motion) (x : ℂ) :=
  let v := originV a
  let B := dot (swapXY x) v
  (B - √(B^2-‖v‖^2*(‖x‖^2-1))) / ‖v‖^2

theorem tau_meas (a : Motion) : Measurable (tau a) := by
  unfold tau dot swapXY; fun_prop

theorem contact_root {A B C : ℝ} (ha : 0 < A) (hc : 0 ≤ C) (hb : 0 < B)
    (hi : A*(11/25)^2 - 2*B*(11/25) + C < 0) :
    let t := (B - √(B^2-A*C))/A
    0 ≤ t ∧ t < 11/25 ∧ A*t^2-2*B*t+C = 0 ∧ 0 < B-A*t := by
  let s := √(B^2-A*C)
  have hl : (B-A*(11/25))^2 < B^2-A*C := by nlinarith [mul_neg_of_pos_of_neg ha hi]
  have hd : 0 < B^2-A*C := (sq_nonneg _).trans_lt hl
  have he : s^2 = B^2-A*C := Real.sq_sqrt hd.le
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hlt : B-A*(11/25) < s := by nlinarith
  dsimp only
  refine ⟨div_nonneg (sub_nonneg.mpr (show s ≤ B by nlinarith)) ha.le,
    (div_lt_iff₀ ha).mpr (by change B-s < _; linarith),?_,?_⟩
  · field_simp
    nlinarith [show (√(B^2-A*C))^2 = B^2-A*C from he]
  · rw [mul_div_cancel₀ _ ha.ne']
    rw [sub_sub_cancel]; exact hs

/-- The whole sector works for every validated origin velocity. At 11/25
the origin disk already contains the site strictly. -/
theorem contact {x : ℂ} (hx : x ∈ sector) (a : Motion) :
    0 ≤ tau a x ∧ tau a x < 42/95 ∧
    ‖swapXY x - tau a x • originV a‖^2 = 1 ∧
    0 < dot (swapXY x - tau a x • originV a) (originV a) := by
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
  obtain ⟨hn,ht,he,hp⟩ := contact_root (A := ‖v‖^2) (B := dot (swapXY x) v)
    (C := ‖x‖^2-1) (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  change ‖v‖^2 * tau a x ^ 2 - 2 * dot (swapXY x) v * tau a x + (‖x‖^2-1) = 0 at he
  change 0 < dot (swapXY x) v - ‖v‖^2 * tau a x at hp
  refine ⟨hn,ht.trans (by norm_num),?_,?_⟩
  · simp only [Complex.sq_norm,Complex.normSq_apply,dot,swapXY,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,v] at he ⊢
    linarith only [he]
  · simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,v] at hp ⊢
    linarith only [hp]

open scoped Topology in
theorem strict_repair (a : Motion) (p : Sites) (i : Site) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (42/95))
    (he : ‖p i - t • originV a‖^2 = 1) (hin : 0 < dot (p i - t • originV a) (originV a))
    (h : ∀ j, j ≠ i → Served a t (p j)) :
    ∃ ε > 0, t + ε < 42/95 ∧ OccupiedCover a (t+ε) p := by
  have keep : ∀ᶠ r in 𝓝 t, ∀ j, j ≠ i → Served a r (p j) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hne => (hne hj).elim
    obtain ⟨z,hz⟩ := h j hj
    have cont : Continuous (fun r => dist (p j) (moved a r z)) := by unfold moved; fun_prop
    filter_upwards [cont.continuousAt.eventually_lt continuousAt_const hz] with r hr _
    exact ⟨z,hr⟩

  let y := p i - t • originV a
  let v := originV a
  have inward : ∀ᶠ r in 𝓝 t, (r-t)*‖v‖^2 < 2*dot y v := by
    apply (show Continuous (fun r => (r-t)*‖v‖^2) by fun_prop).continuousAt.eventually_lt
      continuousAt_const
    simpa only [sub_self,zero_mul] using (mul_pos (by norm_num : (0:ℝ) < 2) hin)
  obtain ⟨r,hr,hr',hk,hi⟩ := ((show ∀ᶠ r in 𝓝[>] t, t < r from self_mem_nhdsWithin).and
    (((eventually_lt_nhds ht.2).and (keep.and inward)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r-t,sub_pos.mpr hr,?_⟩
  rw [add_sub_cancel]
  refine ⟨hr',occupied a ⟨ht.1.trans hr.le,hr'.le⟩ p fun j => ?_⟩
  by_cases hj : j = i
  · refine ⟨zeroNode,?_⟩
    rw [hj,origin,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
    have eq : ‖p i - r • originV a‖^2 = ‖p i - t • originV a‖^2 +
        (r-t)*((r-t)*‖v‖^2-2*dot y v) := by
      simp only [y,v,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
        Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,dot]
      ring
    rw [eq,he,one_pow]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hi))
  · exact hk _ hj

/-- The motion at time zero is exactly the original lattice after
reflection in the line X = y. -/
theorem lattice_swap (a : Motion) (x : ℂ) :
    x ∈ lattice ↔ ∃ z : Node, moved a 0 z = swapXY x := by
  constructor
  · intro hx
    obtain ⟨m,n,he⟩ := lattice_coords ⟨x,hx⟩
    refine ⟨⟨(n,2*m+n),by rw [Int.even_iff]; dsimp; omega⟩,?_⟩
    change x = _ at he
    rw [he]
    apply Complex.ext <;> simp [moved,basePt,swapXY,generators,zsmul_eq_mul] <;> ring
  · rintro ⟨⟨⟨i,j⟩,h⟩,he⟩
    change Even (i+j) at h
    obtain ⟨k,hk⟩ := h
    have hi : i = k+k-j := by omega
    have hx := congrArg swapXY he
    change swapXY _ = x at hx
    rw [← hx]
    convert column_mem j (j-k) using 1
    apply Complex.ext <;> simp [swapXY,moved,basePt,period,hi]; ring

theorem initial_hit (a : Motion) (x : ℂ) : H x = 0 ↔ Served a 0 (swapXY x) := by
  have hh : H x = 0 ↔ d x < 1 := by
    rw [H_eq]
    split <;> simp_all
  rw [hh]
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := nearest x
    obtain ⟨z,hz⟩ := (lattice_swap a _).mp g.property
    exact ⟨z,by rw [hz,swap_iso.dist_eq,dist_eq_norm,← hg]; exact hx⟩
  · rintro ⟨z,hz⟩
    have hm : swapXY (moved a 0 z) ∈ lattice := (lattice_swap a _).mpr ⟨z,rfl⟩
    refine (d_le x ⟨_,hm⟩).trans_lt ?_
    rw [← dist_eq_norm,← swap_iso.dist_eq]
    exact hz

/-! ## Folded weights

The minimum of the three unsigned projections is the short coordinate
in the chamber. Taking the infimum over nearest lattice points resolves
ties periodically. Bisectors have zero area. -/

abbrev Cell := Fin 16 × Fin 16
def b : ℝ := 1190401447 / 1000000000

def rTable : Fin 16 → Fin 16 → ℤ :=
  ![![-70357661, 75299547, 185903639, 227968913, 327217674, 355020009, 403788873, 439391893, 480180589, 532239181, 587900381, 613434698, 621620045, 621136975, 556623562, 469816211],
    ![-91289121, 42551211, 145294887, 195640619, 290207872, 319706661, 353415275, 392857955, 437275551, 489407736, 529822294, 560075638, 585206569, 617470911, 642045550, 662730779],
    ![-111970809, 17681735, 106310153, 199572162, 274246685, 328281061, 353534953, 378737656, 419156449, 467162438, 509816503, 540098362, 563334181, 587074261, 615461062, 644007388],
    ![-206855421, -94980294, -10250620, 66699301, 153468130, 222432206, 274650532, 322593632, 372724709, 423699628, 469895195, 504309265, 532482655, 558023377, 585898059, 616012917],
    ![-304032412, -205932856, -129361063, -59220113, 4336768, 63303144, 129978251, 191663695, 245969232, 293257724, 338837824, 378993586, 409098280, 431642183, 452799514, 483337159],
    ![-377987061, -292479651, -227896202, -169028527, -115973934, -67793275, -19809425, 30561213, 87364538, 137299630, 189314462, 230570353, 259310468, 287907282, 307447829, 326882019],
    ![-418747130, -350453723, -298287622, -250481575, -208643545, -169509963, -128321996, -85025764, -43159201, -3705815, 31636041, 69723350, 107184840, 144005580, 178960741, 204539198],
    ![-445653044, -387734421, -344920503, -305884116, -272623005, -239946954, -205009548, -169686057, -135728261, -104040116, -74996234, -48585119, -24621838, -2461597, 19025492, 40602466],
    ![-515791382, -466721644, -430759739, -398942025, -375350137, -351705322, -328585976, -303478419, -278709120, -252758088, -226512206, -200397531, -175522623, -152638347, -130035126, -108221263],
    ![-587414681, -548331895, -520848715, -497322078, -480221009, -464757753, -448806368, -432264279, -414957276, -397036855, -378556237, -359863328, -341776923, -324489536, -307166525, -290621688],
    ![-614032240, -581804964, -559820990, -541565404, -531161116, -521426182, -511628515, -502254853, -492861532, -483684350, -474548304, -465252648, -455844297, -446277586, -436745866, -427363811],
    ![-551796467, -526408756, -509066597, -495099244, -487501164, -480661928, -474248652, -467958537, -461443013, -455387075, -449460647, -443613195, -437807306, -432120679, -425263666, -419094221],
    ![-479537883, -459453701, -445657689, -434326666, -427769557, -422013453, -416651809, -411319372, -405483594, -400226926, -395293253, -390591055, -386297187, -382594892, -378692301, -374783935],
    ![-420175983, -405694202, -395706840, -387158998, -381871656, -377159824, -372959916, -369038377, -365359626, -361852348, -358499023, -355281173, -352612361, -349721356, -346914690, -344361848],
    ![-402612600, -393857649, -387940176, -383160128, -380458726, -378197552, -376092426, -374108869, -372222361, -370425423, -368705047, -367048950, -365452560, -363902688, -362395863, -360931035],
    ![-412464021, -408568575, -405979341, -403933297, -402817879, -401920488, -401092060, -400316373, -399583801, -398887334, -398221302, -397581567, -396964364, -396366260, -395788952, -395224640]]

def zTable : Fin 16 → Fin 16 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13252, 135489, 12208903, 108746394, 233305507],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 373, 80631, 599438, 267151],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41676, 142076, 3504090],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 330757, 5742112],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def rc (i : Cell) : ℝ := rTable i.1 i.2 / 1000000000
def zc (i : Cell) : ℝ := zTable i.1 i.2 / 1000000000
def wc (i : Cell) := (1-zc i) * (1-zc i + 2*(b-rc i))

theorem zc_bounds (i : Cell) : 0 ≤ zc i ∧ zc i ≤ 1 := by
  have bound : ∀ a b, zTable a b ≤ 1000000000 := by decide +kernel
  unfold zc
  refine ⟨by positivity, (div_le_iff₀ (by norm_num)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast bound i.1 i.2

def low (x : ℂ) := min |x.re| (min |(turn*x).re| |(turn*(turn*x)).re|)
def localCell (x : ℂ) := square ⟨low x,√(‖x‖^2-low x^2)⟩

theorem low_turn (x : ℂ) : low (turn*x) = low x := by
  have h : turn*(turn*(turn*x)) = -x := by
    rw [← mul_assoc,turn_sq,sub_mul,one_mul,← mul_assoc,turn_sq,sub_mul,one_mul]
    abel
  simp only [low,h,Complex.neg_re,abs_neg,min_left_comm,min_comm]

theorem low_conj (x : ℂ) : low (conj x) = low x := by
  have h : (turn * conj x).re = -(turn*(turn*x)).re := by
    rw [← mul_assoc,turn_sq,sub_mul,one_mul]; simp [turn]; ring
  have g : (turn*(turn*conj x)).re = -(turn*x).re := by
    rw [← mul_assoc,turn_sq,sub_mul,one_mul]; simp [turn]; ring
  simp only [low,h,g,Complex.conj_re,abs_neg,min_comm]

theorem local_eq {x : ℂ} (h : x ∈ sector) : localCell x = square x := by
  obtain ⟨hy,hl,_⟩ := (sector_iff _).mp h
  have he : 3*x.re ≤ √3*x.im := by
    have hb := mul_le_mul_of_nonneg_left ((chord_facts hy).2.2.1.trans hl) (Real.sqrt_nonneg 3)
    rwa [← mul_assoc,← sq,root_sq] at hb
  have hx : low x = x.re := by
    rw [low,abs_of_nonneg hy.1,min_eq_left]
    refine le_min ?_ ?_
    · apply le_trans _ (neg_le_abs _); simp [turn]; linarith
    · apply le_trans _ (neg_le_abs _)
      rw [← mul_assoc,turn_sq,sub_mul,one_mul]; simp [turn]; linarith [hy.1]
  rw [localCell,hx,Complex.sq_norm,Complex.normSq_apply,
    show x.re*x.re+x.im*x.im-x.re^2 = x.im^2 by ring,
    Real.sqrt_sq ((chord_bound _).1.trans hl)]

def short (x : ℂ) := ⨅ g : lattice, if d x = ‖x-g‖ then low (x-g) else 10
def cellAt (x : ℂ) := square ⟨short x,√(d x^2-short x^2)⟩

theorem cell_add (g : lattice) (x : ℂ) : cellAt (g+x) = cellAt x := by
  have hs : short (g+x) = short x := by
    unfold short
    rw [← (Equiv.addLeft g).iInf_comp]
    simp only [show ∀ y, Equiv.addLeft g y = g+y from fun _ => rfl,AddSubgroup.coe_add,add_sub_add_left_eq_sub,d_add]
  rw [cellAt,cellAt,hs,d_add]

theorem low_meas : Measurable low := by unfold low; fun_prop

theorem cell_meas : Measurable cellAt := by
  have hs : Measurable short := by
    refine Measurable.iInf fun g => Measurable.ite
      (measurableSet_eq_fun d_cont.measurable (by fun_prop)) (low_meas.comp (by fun_prop))
      measurable_const
  exact square_meas.comp (show Measurable fun x => (⟨short x,√(d x^2-short x^2)⟩ : ℂ) by
    have := d_cont; simp only [Complex.mk_eq_add_mul_I]; fun_prop)

theorem local_meas : Measurable localCell :=
  square_meas.comp (show Measurable fun x => (⟨low x,√(‖x‖^2-low x^2)⟩ : ℂ) by
    have := low_meas; simp only [Complex.mk_eq_add_mul_I]; fun_prop)

theorem cell_ae : ∀ᵐ x ∂inHoles, cellAt x = localCell x := by
  have hn : ∀ᵐ x : ℂ, ∀ g : lattice, g ≠ 0 → dist x g ≠ dist x 0 := by
    refine ae_all_iff.mpr fun g => ?_
    by_cases h : g = 0
    · simp [h]
    exact (bisectors_null (p := (g : ℂ)) (q := 0) (fun he => h (Subtype.ext he))).mono
      fun _ hx _ => hx
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem holes_meas] with x hx h
  have hd : d x = ‖x‖ := h.1
  have hl : low x ≤ 10 := by
    refine (min_le_left _ _).trans ?_
    have h₁ := V_re h.1
    have h₂ := V_re (show -x ∈ V by
      change d (-x) = ‖-x‖; rw [d_neg,hd,norm_neg])
    rw [Complex.neg_re] at h₂
    rw [abs_le]; constructor <;> linarith
  have hs : short x = low x := by
    let f := fun g : lattice => if d x = ‖x-g‖ then low (x-g) else 10
    have h0 : f 0 = low x := by simp [f,hd]
    have lb (g : lattice) : low x ≤ f g := by
      by_cases e : g = 0
      · rw [e,h0]
      have t : d x ≠ ‖x-g‖ := by
        rw [hd,← dist_eq_norm,← dist_zero_right x]; exact (hx g e).symm
      simpa only [f,ite_eq_right t] using hl
    exact le_antisymm ((ciInf_le (f := f) ⟨_,Set.forall_mem_range.mpr lb⟩ 0).trans h0.le)
      (le_ciInf lb)
  rw [cellAt,hs,hd,localCell]

def r (x : ℂ) := H x * rc (cellAt x)
def z (x : ℂ) := H x * zc (cellAt x)
def h (x : ℂ) := H x - z x
def omega (x : ℂ) := h x * (h x + 2*(b-r x))

theorem omega_eq (x : ℂ) : omega x = H x * wc (cellAt x) := by
  rcases H_binary x with e|e <;> simp [omega,h,z,r,wc,e]

theorem z_bounds (x : ℂ) : 0 ≤ z x ∧ z x ≤ H x := by
  rcases H_binary x with e|e <;> simp [z,e,zc_bounds]

def Z (f : ℂ → ℝ) (p : Sites) := ∑ i, f (p i)
def S (f : ℂ → ℝ) (p : Sites) := single p * Z f p
def U (p : Sites) := countMiss p - 2 + Z z p
def T (p : Sites) := U p + S h p
/-- Section 1's V. The unqualified V denotes the Voronoi cell. -/
def Vaux (p : Sites) := U p + 1 - (countMiss p - 1)/12
def C (p : Sites) := Z r p - b

theorem other_hits {p : Sites} (hm : countMiss p = 1) {i : Site} (hi : H (p i) = 1)
    {j : Site} (hj : j ≠ i) : H (p j) = 0 := by
  have e := sum_erase_add univ (fun j => H (p j)) (mem_univ i)
  change _ + H (p i) = countMiss p at e
  have l := single_le_sum (f := fun k => H (p k)) (fun _ _ => H_nonneg _)
    (mem_erase.mpr ⟨hj,mem_univ j⟩)
  linarith [H_nonneg (p j)]

theorem pointwise {p : Sites} (lo : 1 ≤ countMiss p) (hi : countMiss p ≤ 13) :
    0 ≤ T p ∧ Vaux p - T p = 1 - S h p - (countMiss p - 1)/12 ∧ 0 ≤ Vaux p - T p := by
  have hn : 0 ≤ Z z p := sum_nonneg fun i _ => (z_bounds _).1
  have hs : Z h p = countMiss p - Z z p := by simp only [Z,h,countMiss,sum_sub_distrib]
  have hc : countMiss p = 1 ∨ 2 ≤ countMiss p := by
    let s := univ.filter fun i => H (p i) = 1
    have e : countMiss p = (s.card : ℝ) := by
      rw [countMiss,← sum_boole]
      exact sum_congr rfl fun i _ => by rcases H_binary (p i) with h|h <;> simp [h]
    rw [e] at lo ⊢
    have h' : 1 ≤ s.card := by exact_mod_cast lo
    exact_mod_cast (show s.card = 1 ∨ 2 ≤ s.card by omega)
  unfold Vaux T U S single
  rw [hs]
  split <;> refine ⟨?_,?_,?_⟩ <;> grind

theorem pointwise_identity (p : Sites) :
    T p ^ 2 - 2 * T p * (C p + U p) = S omega p - U p ^ 2 - 2 * U p * C p := by
  have key : S h p ^ 2 - 2 * S h p * C p = S omega p := by
    by_cases hm : countMiss p = 1
    · obtain ⟨i,hi⟩ : ∃ i, H (p i) = 1 := by
        by_contra! h
        have he (i) : H (p i) = 0 := (H_binary _).resolve_right (h i)
        simp [countMiss,he] at hm
      have eq (f : ℂ → ℝ) (hf : ∀ x, H x = 0 → f x = 0) : Z f p = f (p i) := by
        exact sum_eq_single_of_mem i (mem_univ i) fun j _ hj => hf _ (other_hits hm hi hj)
      simp only [S,single,hm,ite_true,one_mul,C,eq h (by simp +contextual [h,z]),
        eq r (by simp +contextual [r]),eq omega (by simp +contextual [omega,h,z])]
      unfold omega; ring
    · simp [S,single,hm]
  unfold T
  linear_combination key

/-! ## The policy and the unconditioned repair cost -/

structure Blend where
  left : Motion
  right : Motion
  weight : ℝ
  unit : weight ∈ Set.Icc (0 : ℝ) 1

def useOne (i : Motion) : Blend := ⟨i,i,1,by simp⟩

def mix (i j : Motion) (n : Fin 1000000001) : Blend :=
  ⟨i,j,(n.val : ℝ)/1000000000,by
    have hn : (n.val : ℝ) ≤ 1000000000 := by exact_mod_cast (show n.val ≤ 1000000000 by omega)
    exact ⟨by positivity,by linarith⟩⟩

def policy : Fin 16 → Fin 16 → Blend :=
  ![![useOne 49, useOne 49, useOne 49, useOne 11, useOne 69, useOne 68, useOne 17, useOne 17, useOne 17, useOne 17, useOne 62, useOne 62, useOne 62, useOne 62, useOne 61, useOne 61],
    ![useOne 48, useOne 11, useOne 48, useOne 11, useOne 4, useOne 4, useOne 4, useOne 4, useOne 4, mix 7 66 841001590, useOne 7, useOne 7, useOne 7, useOne 67, useOne 62, useOne 62],
    ![mix 11 12 746849489, useOne 12, useOne 12, useOne 48, useOne 16, mix 1 16 624417849, useOne 3, useOne 15, useOne 15, useOne 3, useOne 3, useOne 3, useOne 3, useOne 73, useOne 72, useOne 72],
    ![useOne 14, useOne 0, useOne 14, useOne 13, useOne 18, useOne 18, useOne 18, useOne 18, useOne 18, useOne 18, useOne 60, useOne 63, useOne 64, useOne 64, useOne 64, useOne 2],
    ![useOne 50, useOne 50, useOne 50, useOne 51, useOne 37, useOne 36, useOne 8, useOne 25, useOne 25, useOne 23, useOne 25, useOne 24, useOne 23, useOne 23, useOne 23, useOne 24],
    ![useOne 53, mix 29 30 190342895, useOne 53, useOne 53, useOne 70, useOne 70, useOne 20, mix 20 71 977780786, useOne 20, useOne 26, useOne 28, useOne 26, useOne 26, useOne 28, useOne 28, useOne 28],
    ![mix 31 52 176649255, useOne 52, useOne 31, useOne 31, useOne 70, useOne 70, useOne 70, useOne 65, useOne 65, useOne 65, useOne 70, useOne 70, useOne 70, useOne 19, useOne 19, useOne 26],
    ![useOne 55, useOne 55, useOne 55, useOne 55, useOne 70, mix 70 71 48678698, useOne 70, useOne 70, useOne 70, useOne 70, useOne 70, useOne 70, useOne 70, useOne 71, useOne 71, useOne 71],
    ![useOne 32, useOne 32, useOne 54, useOne 54, useOne 47, mix 22 74 298301007, useOne 27, useOne 21, useOne 75, mix 21 75 620029763, useOne 75, useOne 75, useOne 75, mix 21 75 507039072, mix 21 75 711357418, useOne 21],
    ![mix 32 33 222621330, useOne 5, useOne 5, useOne 5, useOne 10, useOne 10, mix 10 76 700766781, useOne 77, useOne 77, useOne 10, useOne 10, useOne 10, useOne 9, mix 10 76 302129705, mix 76 77 172805616, useOne 76],
    ![useOne 33, useOne 56, useOne 56, useOne 34, useOne 78, useOne 78, useOne 10, useOne 78, useOne 79, useOne 78, useOne 78, useOne 78, useOne 78, useOne 78, useOne 78, useOne 79],
    ![useOne 59, useOne 59, useOne 58, useOne 79, useOne 79, useOne 79, useOne 79, useOne 79, useOne 44, useOne 44, useOne 45, useOne 45, useOne 45, mix 45 79 185278374, useOne 44, useOne 44],
    ![useOne 6, useOne 6, useOne 6, useOne 10, useOne 43, useOne 43, mix 10 43 120642340, useOne 10, useOne 10, mix 10 43 419462078, useOne 10, mix 10 43 595452947, useOne 10, useOne 10, useOne 10, useOne 10],
    ![useOne 35, useOne 35, useOne 35, useOne 40, useOne 43, useOne 43, useOne 40, useOne 40, useOne 40, useOne 40, useOne 40, useOne 40, useOne 43, useOne 43, useOne 43, useOne 43],
    ![useOne 35, useOne 35, useOne 35, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39, useOne 39],
    ![useOne 57, useOne 35, useOne 35, useOne 39, useOne 42, useOne 39, useOne 39, useOne 39, useOne 41, useOne 39, useOne 39, useOne 38, useOne 38, useOne 38, useOne 46, useOne 38]]

def charge (a : Motion) (x y : ℂ) : ℝ :=
  if H y = 0 ∧ ¬ Served a (tau a x) (swapXY y) then 1 else 0

def blend (c : Cell) (f : Motion → ℝ) :=
  let m := policy c.1 c.2
  wc c * (m.weight * f m.left + (1-m.weight) * f m.right)

def payoff (x y : ℂ) := blend (square x) (fun a => charge a x y)

theorem charge_meas (a : Motion) : Measurable fun p : ℂ × ℂ => charge a p.1 p.2 := by
  have hs : MeasurableSet {p : ℂ × ℂ | Served a (tau a p.1) (swapXY p.2)} := by
    unfold Served
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    apply measurableSet_lt _ measurable_const
    have hc := swap_iso.continuous
    have ht := tau_meas a
    unfold moved
    fun_prop
  exact Measurable.ite ((measurableSet_eq_fun (H_meas.comp measurable_snd)
    measurable_const).inter hs.compl) measurable_const measurable_const

theorem lookup_meas {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (k : X → ι) (hk : Measurable k) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => f (k x) x := by
  have h : Measurable fun p : X × ι => f p.2 p.1 := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hk)

theorem payoff_meas : Measurable fun p : ℂ × ℂ => payoff p.1 p.2 := by
  apply lookup_meas (fun p : ℂ × ℂ => square p.1) (square_meas.comp measurable_fst)
    (fun c p => blend c (fun a => charge a p.1 p.2))
  intro c
  exact measurable_const.mul ((measurable_const.mul (charge_meas _)).add
    (measurable_const.mul (charge_meas _)))

theorem charge_bound (a : Motion) (x y : ℂ) : ‖charge a x y‖ ≤ 1 := by
  rw [charge]; split <;> simp

def payBound := ∑ c : Cell, ‖wc c‖
theorem wc_le (c : Cell) : ‖wc c‖ ≤ payBound :=
  single_le_sum (f := fun c => ‖wc c‖) (fun _ _ => norm_nonneg _) (mem_univ _)

theorem payoff_bound (x y : ℂ) : ‖payoff x y‖ ≤ payBound := by
  let c := square x
  let m := policy c.1 c.2
  change ‖wc c * (m.weight * charge m.left x y + (1-m.weight) * charge m.right x y)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le _ _).trans ?_)).trans (wc_le c)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg m.unit.1,Real.norm_of_nonneg (sub_nonneg.mpr m.unit.2)]
  linarith [mul_le_of_le_one_right m.unit.1 (charge_bound m.left x y),
    mul_le_of_le_one_right (sub_nonneg.mpr m.unit.2) (charge_bound m.right x y)]

theorem repair_failure {p : Sites} (hp : Bad p) (i : Site) (hx : p i ∈ sector)
    (a : Motion) : ∃ j ∈ univ.erase i, ¬Served a (tau a (p i)) (swapXY (p j)) := by
  by_contra! h
  obtain ⟨hn,ht,he,hi⟩ := contact hx a
  obtain ⟨_,_,_,hc⟩ := strict_repair a (fun j => swapXY (p j)) i ⟨hn,ht⟩ he hi
    (fun j hj => h _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact hp.swap hc.coverable

theorem charge_row {p : Sites} (hp : Bad p) (i : Site) (hx : p i ∈ sector) (a : Motion) :
    row p i ≤ ∑ j ∈ univ.erase i, charge a (p i) (p j) := by
  have hi : H (p i) = 1 := by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hx.1.2)]
  have hnn (j : Site) (_ : j ∈ univ.erase i) : 0 ≤ charge a (p i) (p j) := by
    rw [charge]; split <;> norm_num
  rw [row,hi,one_mul,single]
  split
  · rename_i hs
    obtain ⟨j,hj,hl⟩ := repair_failure hp i hx a
    apply le_trans _ (single_le_sum hnn hj)
    rw [charge,ite_eq_left ⟨other_hits hs hi (mem_erase.mp hj).1,hl⟩]
  · exact sum_nonneg hnn

theorem policy_row (hw : ∀ c, 0 ≤ wc c) {p : Sites} (hp : Bad p) (i : Site) (hx : p i ∈ sector) :
    wc (localCell (p i)) * row p i ≤ ∑ j ∈ univ.erase i, payoff (p i) (p j) := by
  rw [local_eq hx]
  simp only [payoff,blend,sum_add_distrib,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  let m := policy (square (p i)).1 (square (p i)).2
  have hl := mul_le_mul_of_nonneg_left (charge_row hp i hx m.left) m.unit.1
  have hr := mul_le_mul_of_nonneg_left (charge_row hp i hx m.right) (sub_nonneg.mpr m.unit.2)
  linarith only [hl,hr]

/-! ## Changing the origin to one designated site -/

def pivot (p : Sites) (i : Site) (z : Pose) : Sites :=
  fun j => z.2 + u z.1 * (p j-p i)

def singletonMean (p : Sites) (i : Site) (x : ℂ) :=
  ∫ θ, row (pivot p i (θ,x)) i ∂rot

theorem pivot_self (p : Sites) (i : Site) (z : Pose) : pivot p i z i = z.2 := by
  simp [pivot]

theorem Bad.pivot_bad {p : Sites} (hp : Bad p) (i : Site) (z : Pose) : Bad (pivot p i z) := by
  unfold pivot
  simp only [sub_eq_neg_add]
  exact (((hp.add (-p i)).rotate z.1).add z.2)

theorem pivot_cont (p : Sites) (i j : Site) : Continuous fun z => pivot p i z j :=
  continuous_snd.add ((u_cont.comp continuous_fst).mul continuous_const)

theorem pivot_int (p : Sites) (i : Site) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Integrable (fun z => row (pivot p i z) i) (rot.prod ν) :=
  row_int (fun j => (pivot_cont p i j).measurable) _

theorem row_congr {p p' : Sites} (i : Site) (he : ∀ j, d (p j) = d (p' j)) :
    row p i = row p' i := by
  simp only [row,single,countMiss,H_eq,he]

theorem singleton_turn (p : Sites) (i : Site) (x : ℂ) :
    singletonMean p i (turn*x) = singletonMean p i x := by
  have hp : Function.Periodic (fun θ => row (pivot p i (θ,turn*x)) i) (2*π) := by
    intro θ
    apply row_congr
    intro j
    simp only [pivot,u,Real.sin_add_two_pi,Real.cos_add_two_pi]
  unfold singletonMean rot
  rw [integral_smul_measure,integral_smul_measure,angle_shift _ hp (π/3)]
  apply congrArg (fun r : ℝ => ((angles Set.univ)⁻¹).toReal • r)
  apply integral_congr_ae
  filter_upwards with θ
  apply row_congr
  intro j
  simp only [pivot,u_add,turn_u,mul_comm (u θ) turn,mul_assoc,← mul_add,d_turn]

def mirror (p : Sites) : Sites := fun j => conj (p j)

theorem Bad.mirror_bad {p : Sites} (hp : Bad p) : Bad (mirror p) :=
  hp.map Complex.conjLIE.isometry Complex.conjLIE.surjective

theorem angle_flip (f : ℝ → ℝ) : (∫ θ, f θ ∂angles) = ∫ θ, f (-θ) ∂angles := by
  have h : -π ≤ π := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo (f := fun θ => f (-θ)),
    ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_neg, neg_neg]

theorem singleton_conj (p : Sites) (i : Site) (x : ℂ) :
    singletonMean p i (conj x) = singletonMean (mirror p) i x := by
  unfold singletonMean rot
  rw [integral_smul_measure,integral_smul_measure,angle_flip]
  apply congrArg (fun r : ℝ => ((angles Set.univ)⁻¹).toReal • r)
  apply integral_congr_ae
  filter_upwards with θ
  apply row_congr
  intro j
  rw [← d_conj]
  simp only [pivot,mirror,u_neg,map_add,map_sub,map_mul,starRingEnd_self_apply]

def weighted (p : Sites) (i : Site) := wc (cellAt (p i)) * row p i
def folded (p : Sites) (i : Site) (x : ℂ) := wc (localCell x) * singletonMean p i x

theorem weighted_int (p : Sites) (i : Site) :
    Integrable (fun t => weighted (place p 0 t) i) law :=
  (row_int (fun j => (place_cont p 0 j).measurable) i).bdd_mul
    (((measurable_of_countable wc).comp (cell_meas.comp
      (place_cont p 0 i).measurable))).aestronglyMeasurable
    (Eventually.of_forall fun _ => wc_le _)

theorem folded_int (p : Sites) (i : Site) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Integrable (fun t : Pose => wc (localCell t.2) * row (pivot p i t) i) (rot.prod ν) :=
  (pivot_int p i ν).bdd_mul ((measurable_of_countable wc).comp
    (local_meas.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun _ => wc_le _)

theorem recenter (p : Sites) (i : Site) (θ : ℝ) :
    (∫ x, weighted (place p 0 (θ,x)) i ∂torus) =
      ∫ x, wc (localCell x) * row (pivot p i (θ,x)) i ∂inHoles := by
  rw [transport (-(u θ*p i)) (fun l x => by
    unfold weighted
    rw [row_congr (p' := place p 0 (θ,x)) i (by intro j; simp only [place,add_assoc,d_add])]
    simp only [place,add_assoc,cell_add])]
  trans ∫ x, wc (cellAt x) * row (pivot p i (θ,x)) i ∂inHoles
  · unfold inHoles holes
    rw [← setIntegral_indicator D_meas]
    apply integral_congr_ae
    filter_upwards with x
    have he : place p 0 (θ,-(u θ*p i)+x) = pivot p i (θ,x) := by
      funext j; simp only [place,pivot]; ring
    rw [he,weighted,pivot_self]
    by_cases h : x ∈ DiskCover.Loss.Geometry.D
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,row,pivot_self]
      simp only [H,mark_val,h,ite_false,zero_mul,mul_zero]
  · apply integral_congr_ae
    filter_upwards [cell_ae] with x hx
    rw [hx]

theorem mean_row (p : Sites) (i : Site) :
    (∫ z, weighted (place p 0 z) i ∂law) = (∫ x, folded p i x ∂inHoles) / area := by
  rw [integral_prod _ (weighted_int p i)]
  simp_rw [shiftLaw_integral,recenter]
  rw [integral_div,← integral_prod _ (folded_int p i inHoles),
    integral_prod_symm _ (folded_int p i inHoles)]
  simp only [integral_const_mul,folded,singletonMean]

theorem fold_row (p : Sites) (i : Site) :
    (∫ x, folded p i x ∂inHoles) =
      6*((∫ x, folded p i x ∂inSector) + ∫ x, folded (mirror p) i x ∂inSector) := by
  have hi : Integrable (folded p i) inHoles :=
    (pivot_int p i inHoles).integral_prod_right.bdd_mul
      ((measurable_of_countable wc).comp local_meas).aestronglyMeasurable
      (Eventually.of_forall fun _ => wc_le _)
  rw [fold_integral hi (by intro x; simp [folded,localCell,low_turn,singleton_turn,turn_norm])]
  simp only [folded,localCell,low_conj,Complex.norm_conj,singleton_conj]

/-! ## Radial cost of a failed repair

The direction is uniform in the original coordinates. Swapping the
axes in both arguments of the final hit test expresses the same trial
in the coordinates of the motion. -/

def directionCost (r : ℝ) (x : ℂ) := ∫ θ, payoff x (x + r • u θ) ∂rot
def sectorCost (r : ℝ) := ∫ x, directionCost r x ∂inSector
def D (r : ℝ) := 240 * (12/area) * sectorCost r

theorem payoff_int (v : ℂ) :
    Integrable (fun z : Pose => payoff z.2 (z.2 + u z.1 * v)) (rot.prod inSector) := by
  have hm : Measurable fun z : Pose => (z.2,z.2+u z.1*v) :=
    measurable_snd.prodMk (measurable_snd.add
      ((u_cont.measurable.comp measurable_fst).mul measurable_const))
  exact Integrable.of_bound (payoff_meas.comp hm).aestronglyMeasurable
    payBound (Eventually.of_forall fun _ => payoff_bound _ _)

theorem sector_cost_mean (v : ℂ) :
    (∫ z : Pose, payoff z.2 (z.2 + u z.1 * v) ∂rot.prod inSector) = sectorCost ‖v‖ := by
  rw [integral_prod_symm _ (payoff_int v)]
  apply integral_congr_ae
  filter_upwards with x
  exact shift_mean (fun y => payoff x (x+y)) v

theorem sector_cost_formula (r : ℝ) :
    D r = 240*(12/area) *
      ∫ y in Set.Icc (0 : ℝ) (1/2), widthAt y *
        ∫ s in Set.Icc (0 : ℝ) 1, directionCost r (point y s) := by
  have hm : Measurable fun z : Pose => (z.2,z.2 + r • u z.1) :=
    by have := u_cont; fun_prop
  have hi : Integrable (fun z : Pose => payoff z.2 (z.2 + r • u z.1)) (rot.prod inSector) :=
    Integrable.of_bound (payoff_meas.comp hm).aestronglyMeasurable
      payBound (Eventually.of_forall fun _ => payoff_bound _ _)
  rw [D,sectorCost,sector_integral (f := directionCost r) hi.integral_prod_right]

theorem sector_row (hw : ∀ c, 0 ≤ wc c) {p : Sites} (hp : Bad p) (i : Site) :
    (∫ x, folded p i x ∂inSector) ≤ ∑ j ∈ univ.erase i, sectorCost (radius p i j) := by
  simp only [folded,singletonMean,← integral_const_mul]
  rw [← integral_prod_symm _ (folded_int p i inSector)]
  unfold radius
  simp_rw [← sector_cost_mean]
  rw [← integral_finsetSum _ fun j _ => payoff_int (p j-p i)]
  refine integral_mono_ae (folded_int p i inSector)
    (integrable_finsetSum _ fun j _ => payoff_int (p j-p i)) ?_
  have hz : ∀ᵐ z ∂rot.prod inSector, z.2 ∈ sector :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd sector_meas)).mpr
      (Eventually.of_forall fun _ => ae_restrict_mem sector_meas)
  filter_upwards [hz] with z hx
  have hb := policy_row hw (hp.pivot_bad i z) i (by rw [pivot_self]; exact hx)
  rw [pivot_self] at hb
  exact hb

theorem row_bound (hw : ∀ c, 0 ≤ wc c) {p : Sites} (hp : Bad p) (i : Site) :
    (∫ z, weighted (place p 0 z) i ∂law) ≤ (∑ j ∈ univ.erase i, D (radius p i j)) / 240 := by
  have h₁ := sector_row hw hp i
  have h₂ := sector_row hw hp.mirror_bad i
  have he (j : Site) : radius (mirror p) i j = radius p i j := by
    simp only [radius,mirror,← map_sub,Complex.norm_conj]
  simp_rw [he] at h₂
  rw [mean_row,fold_row]
  simp only [D,← mul_sum]
  have := area_pos
  field_simp
  linarith only [h₁,h₂]

theorem weighted_sum (p : Sites) : S omega p = ∑ i, weighted p i := by
  simp only [S,Z,omega_eq,weighted,row,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem singleton_int (p : Sites) : Integrable (fun t => S omega (place p 0 t)) law := by
  simp_rw [weighted_sum]
  exact integrable_finsetSum _ fun i _ => weighted_int p i

theorem singleton_bound (hw : ∀ c, 0 ≤ wc c) {p : Sites} (hp : Bad p) :
    (∫ t, S omega (place p 0 t) ∂law) ≤ avg p D := by
  simp_rw [weighted_sum]
  rw [integral_finsetSum _ fun i _ => weighted_int p i,avg,pairTotal,pairs,sum_div]
  exact sum_le_sum fun i _ => row_bound hw hp i

/-! ## Identification with the directional fractions of Section 4 -/

def trial (x : ℂ) (r θ : ℝ) := swapXY x + r • u θ

theorem swap_mean (f : ℂ → ℝ) (x : ℂ) (r : ℝ) :
    (∫ θ, f (x + r • u θ) ∂rot) = ∫ θ, f (swapXY (trial x r θ)) ∂rot := by
  have he := shift_mean (fun v => f (x + r • v)) Complex.I
  simp only [Complex.norm_I,one_smul] at he
  rw [← he]
  unfold rot
  rw [integral_smul_measure,integral_smul_measure,angle_flip]
  apply congrArg (fun s : ℝ => ((angles Set.univ)⁻¹).toReal • s)
  apply integral_congr_ae
  filter_upwards with θ
  apply congrArg f
  apply Complex.ext <;> simp [trial,swapXY,u_neg]

def lossFraction (a : Motion) (x : ℂ) (r : ℝ) :=
  ∫ θ, (if Served a 0 (trial x r θ) ∧ ¬ Served a (tau a x) (trial x r θ)
    then (1 : ℝ) else 0) ∂rot

def weightedFraction (c : Cell) (x : ℂ) (r : ℝ) := blend c fun a => lossFraction a x r

theorem direction_eq (r : ℝ) (x : ℂ) :
    directionCost r x = weightedFraction (square x) x r := by
  have hm : Measurable (fun θ => (x,x + r • u θ)) := by have := u_cont; fun_prop
  have hi (a : Motion) : Integrable (fun θ => charge a x (x + r • u θ)) rot :=
    Integrable.of_bound ((charge_meas a).comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => charge_bound _ _ _)
  have eq (a : Motion) : (∫ θ, charge a x (x+r • u θ) ∂rot) = lossFraction a x r := by
    rw [swap_mean (charge a x)]
    simp only [charge,initial_hit a,lossFraction]
    rfl
  simp only [directionCost,payoff,weightedFraction,blend]
  rw [integral_const_mul,integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,eq,eq]

/-- The integration variables are v = 2 y and s, both in the unit interval.
The factor w vanishes on the collapsed edge, so no division by w is needed there. -/
theorem D_formula (r : ℝ) : D r = 240 *
    ∫ v in Set.Icc (0 : ℝ) 1, √3 * widthAt (v/2) *
      ∫ s in Set.Icc (0 : ℝ) 1,
        weightedFraction (bin v,bin s) (point (v/2) s) r := by
  let f := fun y => widthAt y * ∫ s in Set.Icc (0 : ℝ) 1, directionCost r (point y s)
  have scale : (∫ v in Set.Icc (0 : ℝ) 1, f (v/2)) =
      2 * ∫ y in Set.Icc (0 : ℝ) (1/2), f y := by
    have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f
      (by norm_num : (1/2 : ℝ) ≠ 0)
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    simpa only [one_div,inv_mul_eq_div,inv_inv,mul_zero,mul_one,smul_eq_mul] using he
  rw [sector_cost_formula]
  calc
    _ = 240 * ∫ v in Set.Icc (0 : ℝ) 1, √3 * f (v/2) := by
      rw [integral_const_mul,scale]
      have h : 12/area = √3 * 2 := by
        rw [area,div_eq_iff (by positivity)]; nlinarith [root_sq]
      rw [h]
      unfold f
      ring
    _ = _ := by
      apply congrArg (fun t : ℝ => 240 * t)
      apply integral_congr_ae
      filter_upwards with v
      unfold f
      by_cases hw : widthAt (v/2) = 0
      · simp [hw]
      rw [← mul_assoc]
      apply congrArg (fun t => √3 * widthAt (v/2) * t)
      apply integral_congr_ae
      filter_upwards with s
      have hb : square (point (v/2) s) = (bin v,bin s) := by
        simp only [square,point,timeAt,add_sub_cancel_left,mul_div_cancel_right₀ s hw]
        rw [show 2*(v/2) = v by ring]
      rw [direction_eq,hb]

/-! ## Fourier coordinates of the translation torus -/

open UnitAddTorus
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Tor := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ
local notation "Signal" => (Tor → ℝ)

def coord (x : ℂ) : Fin 2 → ℝ := ![(x.re-x.im/√3)/2,x.im/√3]
def wrap (x : ℂ) : Tor := fun i => coord x i
def decode (a : Fin 2 → ℝ) : ℂ := ⟨2*a 0 + a 1, √3*a 1⟩
def rep (y : Tor) := decode ((measurableEquivPiIoc 0 y).val)

theorem coord_decode (a : Fin 2 → ℝ) : coord (decode a) = a := by
  funext i; fin_cases i <;> simp [coord,decode]

theorem decode_coord (x : ℂ) : decode (coord x) = x := by
  apply Complex.ext <;> simp [coord,decode] <;> field_simp; ring

theorem wrap_meas : Measurable wrap := by
  refine Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ?_
  fin_cases i <;> simp [coord] <;> fun_prop

theorem rep_meas : Measurable rep := by
  have h : Measurable decode := by
    unfold decode; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  exact h.comp (measurable_subtypeVal.comp (measurableEquivPiIoc 0).measurable)

theorem wrap_rep (y : Tor) : wrap (rep y) = y := by
  funext i
  simp only [wrap,rep,coord_decode,coe_measurableEquivPiIoc_apply,AddCircle.coe_equivIoc]

theorem wrap_add (x y : ℂ) : wrap (x+y) = wrap x + wrap y := by
  funext i
  simp only [wrap,Pi.add_apply,← AddCircle.coe_add]
  congr 1
  fin_cases i <;> simp [coord] <;> ring

theorem wrap_lattice (g : lattice) : wrap g = 0 := by
  obtain ⟨m,n,hg⟩ := lattice_coords g
  have he : (g : ℂ) = decode ![(m : ℝ),n] := by
    rw [hg]; apply Complex.ext <;> simp [generators,decode,zsmul_eq_mul] <;> ring
  rw [he]
  funext i
  simp only [wrap,coord_decode,Pi.zero_apply,AddCircle.coe_eq_zero_iff]
  fin_cases i
  · exact ⟨m,by simp⟩
  · exact ⟨n,by simp⟩

theorem rep_wrap (x : ℂ) : ∃ g : lattice, rep (wrap x) = g+x := by
  have h (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = coord (rep (wrap x)) i - coord x i := by
    have he := congrFun (wrap_rep (wrap x)) i
    unfold wrap at he
    have hh := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      ((AddCircle.coe_sub 1 _ _).trans (sub_eq_zero.mpr he))
    obtain ⟨n,hn⟩ := hh
    rw [zsmul_eq_mul,mul_one] at hn
    exact ⟨n,hn⟩
  obtain ⟨m,hm⟩ := h 0
  obtain ⟨n,hn⟩ := h 1
  refine ⟨⟨_,column_mem (2*m+n) m⟩,?_⟩
  conv_lhs => rw [← decode_coord (rep (wrap x))]
  conv_rhs => rhs; rw [← decode_coord x]
  apply Complex.ext <;> simp only [decode,Complex.add_re,Complex.add_im,period] <;>
    push_cast <;> rw [hn] <;> rw [hm]
  all_goals ring

/-- The pushforward of normalized cell volume is Haar probability.
Average once in each variable, using the two translation invariances. -/
theorem wrap_law : Measure.map wrap shiftLaw = (volume : Measure Tor) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply wrap_meas hs,← ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _),← Measure.real_def,← Measure.real_def,
    ← integral_indicator_one (wrap_meas hs),← integral_indicator_one hs]
  let f : Signal := s.indicator 1
  change (∫ x, f (wrap x) ∂shiftLaw) = ∫ y, f y
  have left (y : Tor) : (∫ x, f (y+wrap x) ∂shiftLaw) = ∫ x, f (wrap x) ∂shiftLaw := by
    rw [shiftLaw_integral,shiftLaw_integral,transport 0 (fun g x => by
      simp only [wrap_add,wrap_lattice,zero_add]),transport (rep y) (fun g x => by
      simp only [wrap_add,wrap_lattice,zero_add])]
    simp only [zero_add,wrap_add,wrap_rep]
  have hi : Integrable (fun p : Tor × ℂ => f (p.1 + wrap p.2)) (volume.prod shiftLaw) := by
    refine Integrable.of_bound (((measurable_const.indicator hs : Measurable f).comp
      (measurable_fst.add (wrap_meas.comp measurable_snd))).aestronglyMeasurable) 1 ?_
    filter_upwards with p
    simp only [f,Set.indicator,Pi.one_apply]
    split <;> simp
  have sw := integral_integral_swap (f := fun y x => f (y+wrap x)) hi
  simpa only [left,integral_add_right_eq_self,integral_const,probReal_univ,one_smul] using sw

/-- Bounded measurable real functions. -/
structure BM {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

namespace BM
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f g : X → ℝ}

theorem int (hf : BM f) (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨C,h⟩ := hf.bd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall h)

theorem comp (hf : BM f) {t : Y → X} (ht : Measurable t) : BM (fun x => f (t x)) := by
  obtain ⟨C,h⟩ := hf.bd
  exact ⟨hf.meas.comp ht,C,fun _ => h _⟩

theorem const (c : ℝ) : BM (fun _ : X => c) := ⟨measurable_const,‖c‖,fun _ => le_rfl⟩
theorem add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := hf.bd
  obtain ⟨D,k⟩ := hg.bd
  exact ⟨hf.meas.add hg.meas,C+D,fun x => (norm_add_le _ _).trans (add_le_add (h x) (k x))⟩

theorem sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  obtain ⟨C,h⟩ := hf.bd
  obtain ⟨D,k⟩ := hg.bd
  exact ⟨hf.meas.sub hg.meas,C+D,fun x => (norm_sub_le _ _).trans (add_le_add (h x) (k x))⟩

theorem mul (hf : BM f) (hg : BM g) : BM (fun x => f x * g x) := by
  obtain ⟨C,h⟩ := hf.bd
  obtain ⟨D,k⟩ := hg.bd
  refine ⟨hf.meas.mul hg.meas,C*D,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h x) (k x) (norm_nonneg _) ((norm_nonneg _).trans (h x))

theorem sum {ι : Type} [Fintype ι] {F : ι → X → ℝ} (h : ∀ i, BM (F i)) :
    BM (fun x => ∑ i, F i x) := by
  choose C hc using fun i => (h i).bd
  exact ⟨Finset.measurable_sum _ fun i _ => (h i).meas,∑ i, C i,
    fun x => (norm_sum_le _ _).trans (sum_le_sum fun i _ => hc i x)⟩

theorem finite {ι : Type} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (v : ι → ℝ) : BM v := by
  obtain ⟨C,h⟩ := Finite.bddAbove_range fun i => ‖v i‖
  exact ⟨measurable_of_countable _,C,fun i => h ⟨i,rfl⟩⟩
end BM

def chi (k : Mode) (y : Tor) := mFourier k y
def hat (f : Signal) (k : Mode) := ∫ y, conj (chi k y) * (f y : ℂ)

theorem chi_add (k : Mode) (x y : Tor) : chi k (x+y) = chi k x * chi k y := by
  simp only [chi,mFourier,ContinuousMap.coe_mk,AddCircle.fourier_apply,Pi.add_apply,
    smul_add,AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem chi_norm (k : Mode) (x : Tor) : ‖chi k x‖ = 1 := by
  simp [chi,mFourier,AddCircle.fourier_apply]

theorem chi_neg (k : Mode) (x : Tor) : chi k (-x) = conj (chi k x) := by
  unfold chi; rw [← mFourier_neg]
  simp only [mFourier,ContinuousMap.coe_mk,AddCircle.fourier_apply,Pi.neg_apply,
    smul_neg,neg_smul]

theorem chi_cont (k : Mode) : Continuous (chi k) := (mFourier k).continuous

theorem hat_int {f : Signal} (hf : BM f) (k : Mode) :
    Integrable (fun x => conj (chi k x) * (f x : ℂ)) volume := by
  obtain ⟨C,h⟩ := hf.bd
  refine Integrable.of_bound (by have := chi_cont k; have := hf.meas; fun_prop) C ?_
  filter_upwards with x
  simpa only [norm_mul,Complex.norm_conj,chi_norm,one_mul,Complex.norm_real] using h x

theorem hat_add {f g : Signal} (hf : BM f) (hg : BM g) (k : Mode) :
    hat (fun x => f x + g x) k = hat f k + hat g k := by
  simp only [hat,Complex.ofReal_add,mul_add,integral_add (hat_int hf k) (hat_int hg k)]

theorem hat_sub {f g : Signal} (hf : BM f) (hg : BM g) (k : Mode) :
    hat (fun x => f x - g x) k = hat f k - hat g k := by
  simp only [hat,Complex.ofReal_sub,mul_sub,integral_sub (hat_int hf k) (hat_int hg k)]

def tr (f : Signal) (y : Tor) : Signal := fun x => f (x+y)

theorem BM.trn {f : Signal} (hf : BM f) (y : Tor) : BM (tr f y) :=
  hf.comp (measurable_id.add measurable_const)

theorem hat_tr (f : Signal) (y : Tor) (k : Mode) : hat (tr f y) k = chi k y * hat f k := by
  unfold hat tr
  rw [← integral_add_right_eq_self (fun x => conj (chi k x) * (f (x+y) : ℂ)) (-y)]
  simp only [neg_add_cancel_right,chi_add,chi_neg,map_mul,
    starRingEnd_self_apply,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem parseval {f g : Signal} (hf : BM f) (hg : BM g) :
    HasSum (fun k => (conj (hat f k) * hat g k).re) (∫ x, f x * g x) := by
  have aux {v : Signal} (hv : BM v) :
      ∃ F : Lp ℂ 2 (volume : Measure Tor), (∀ k, mFourierCoeff F k = hat v k) ∧
        ∀ᵐ x, F x = (v x : ℂ) := by
    obtain ⟨C,h⟩ := hv.bd
    have hi : MemLp (fun x => (v x : ℂ)) 2 (volume : Measure Tor) :=
      MemLp.of_bound (by have := hv.meas; fun_prop) C (Eventually.of_forall fun x => by
        simpa using h x)
    refine ⟨hi.toLp _,fun k => ?_,hi.coeFn_toLp⟩
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx,mFourier_neg,smul_eq_mul]; rfl
  obtain ⟨F,hF,eF⟩ := aux hf
  obtain ⟨G,hG,eG⟩ := aux hg
  have he : (∫ x, conj (F x) * G x) = ((∫ x, f x * g x : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x => f x * g x))
    apply integral_congr_ae
    filter_upwards [eF,eG] with x hx hy
    simp [hx,hy]
  have h := hasSum_prod_mFourierCoeff F G
  simp_rw [he,hF,hG] at h
  exact RCLike.hasSum_re ℂ h

theorem energy {f : Signal} (hf : BM f) :
    HasSum (fun k => ‖hat f k‖^2) (∫ x, f x * f x) := by
  apply (parseval hf hf).congr_fun
  intro k
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-! ## Symmetric positive translation averages -/

structure Kernel where
  density : Signal
  good : BM density
  nn : ∀ x, 0 ≤ density x
  symm : ∀ x, density (-x) = density x

namespace Kernel
def op (K : Kernel) (f : Signal) (x : Tor) := ∫ y, K.density (x-y) * f y
def mult (K : Kernel) (k : Mode) := (hat K.density k).re

theorem real_hat (K : Kernel) (k : Mode) : (K.mult k : ℂ) = hat K.density k := by
  apply Complex.conj_eq_iff_re.mp
  unfold hat
  rw [← integral_conj,← integral_neg_eq_self (fun x => conj (chi k x) * (K.density x : ℂ))]
  simp only [map_mul,chi_neg,K.symm,Complex.conj_ofReal,starRingEnd_self_apply]

theorem regular (K : Kernel) {f : Signal} (hf : BM f) : BM (K.op f) := by
  have h := (K.good.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  obtain ⟨B,hB⟩ := h.bd
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,B,fun x => ?_⟩
  simpa only [probReal_univ,mul_one] using! norm_integral_le_of_norm_le_const
    (μ := (volume : Measure Tor)) (f := fun y => K.density (x-y)*f y)
    (Eventually.of_forall fun y => hB (x,y))

theorem positive (K : Kernel) {f : Signal} (h : ∀ᵐ x, 0 ≤ f x) (x : Tor) : 0 ≤ K.op f x :=
  integral_nonneg_of_ae (h.mono fun _ hy => mul_nonneg (K.nn _) hy)

theorem multiplier (K : Kernel) {f : Signal} (hf : BM f) (k : Mode) :
    hat (K.op f) k = (K.mult k : ℂ) * hat f k := by
  let G := fun x y => conj (chi k x) * ((K.density (x-y) * f y : ℝ) : ℂ)
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h := (K.good.comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
    obtain ⟨B,hB⟩ := h.bd
    refine Integrable.of_bound (by
      exact (((show Continuous (fun x => conj (chi k x)) by have := chi_cont k; fun_prop).measurable.comp measurable_fst).mul
        (Complex.continuous_ofReal.measurable.comp h.meas)).aestronglyMeasurable) B ?_
    filter_upwards with p
    simpa only [Function.uncurry,G,norm_mul,Complex.norm_conj,chi_norm,one_mul,
      Complex.norm_real] using! hB p
  have left (x : Tor) : conj (chi k x) * (K.op f x : ℂ) = ∫ y, G x y := by
    unfold G op
    rw [integral_const_mul]
    exact congrArg (conj (chi k x) * ·) (integral_ofReal (𝕜 := ℂ)).symm
  have right (y : Tor) : (∫ x, G x y) = (K.mult k : ℂ) * (conj (chi k y) * f y) := by
    rw [K.real_hat,← integral_add_right_eq_self (fun x => G x y) y,hat,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G,add_sub_cancel_right,chi_add,map_mul,Complex.ofReal_mul]
    ring
  unfold hat
  simp_rw [left]
  rw [integral_integral_swap hi]
  simp_rw [right,integral_const_mul]

end Kernel

def ell (P Q : Kernel) (k : Mode) := 1 - P.mult k + 2 * Q.mult k
def B (Q : Kernel) (c u f v : Signal) : Signal := fun x => c x + u x + f x + Q.op v x

theorem B_good (Q : Kernel) {c u f v : Signal} (hc : BM c) (hu : BM u)
    (hf : BM f) (hv : BM v) : BM (B Q c u f v) :=
  ((hc.add hu).add hf).add (Q.regular hv)

theorem B_hat (Q : Kernel) {c u f v : Signal} (hc : BM c) (hu : BM u)
    (hf : BM f) (hv : BM v) (k : Mode) :
    hat (B Q c u f v) k = hat c k + hat u k + hat f k + Q.mult k * hat v k := by
  unfold B
  rw [hat_add ((hc.add hu).add hf) (Q.regular hv),hat_add (hc.add hu) hf,
    hat_add hc hu,Q.multiplier hv]

def spectral (P Q : Kernel) (c u f v : Signal) (k : Mode) :=
  ‖hat (B Q c u f v) k‖^2 / ell P Q k - ‖hat u k‖^2 - 2*(conj (hat u k) * hat c k).re

open scoped Topology in
theorem ell_limit (P Q : Kernel) : Tendsto (ell P Q) cofinite (𝓝 1) := by
  have aux (K : Kernel) : Tendsto K.mult cofinite (𝓝 0) := by
    have h := (energy K.good).summable.tendsto_cofinite_zero
    have ht : Tendsto (hat K.density) cofinite (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using h.sqrt
    simpa [Kernel.mult,Function.comp_def] using! Complex.continuous_re.continuousAt.tendsto.comp ht
  simpa only [sub_zero,mul_zero,add_zero] using!
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (aux P)).add ((aux Q).const_mul 2)

theorem inverse_energy (P Q : Kernel) {f : Signal} (hf : BM f) :
    Summable fun k => ‖hat f k‖^2 / ell P Q k := by
  apply Summable.of_norm_bounded_eventually ((energy hf).summable.mul_left 2)
  filter_upwards [(ell_limit P Q).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k hk
  change 1/2 < ell P Q k at hk
  have he : 0 < ell P Q k := by linarith
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ he]
  nlinarith [mul_le_mul_of_nonneg_left hk.le (sq_nonneg (‖hat f k‖))]

theorem spectral_sum (P Q : Kernel) {c u f v : Signal} (hc : BM c) (hu : BM u)
    (hf : BM f) (hv : BM v) : Summable (spectral P Q c u f v) :=
  ((inverse_energy P Q (B_good Q hc hu hf hv)).sub (energy hu).summable).sub
    ((parseval hu hc).summable.mul_left 2)

/-- Exact completion at a single frequency, including the zero mode. -/
theorem mode_square (p q : ℝ) (t c u f v w : ℂ) (hw : w = c + u + f + q*v)
    (he : 0 < 1-p+2*q) :
    ‖t‖^2 - 2*(conj t * (c+u)).re + ‖w‖^2/(1-p+2*q) -
      2*(conj t*f).re - (conj t*(p*t)).re - 2*(conj t*(q*(v-t))).re =
      (1-p+2*q)*‖t - w / ((1-p+2*q : ℝ) : ℂ)‖^2 := by
  have hn := he.ne'
  rw [div_eq_mul_inv,show w / ((1-p+2*q : ℝ) : ℂ) =
    w * (((1-p+2*q : ℝ)⁻¹ : ℝ) : ℂ) by rw [Complex.ofReal_inv,div_eq_mul_inv]]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,Complex.add_re,Complex.add_im]
  field_simp
  subst w
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def remainderSq (P Q : Kernel) (t w : Signal) (k : Mode) :=
  ell P Q k * ‖hat t k - hat w k / (ell P Q k : ℂ)‖^2

/-- The first term on the right is the Fourier quadratic form of
L = I - P + 2Q evaluated at T - L⁻¹B. No sign assumption on the
individual Fourier multipliers is needed. -/
theorem square_completion (P Q : Kernel) (he : ∀ k, 0 < ell P Q k)
    {t c u f v : Signal} (ht : BM t) (hc : BM c) (hu : BM u) (hf : BM f) (hv : BM v) :
    (∫ x, t x * t x) - 2*(∫ x, t x * (c x + u x)) +
        (∑' k, ‖hat (B Q c u f v) k‖^2 / ell P Q k) =
      (∑' k, remainderSq P Q t (B Q c u f v) k) +
        2*(∫ x, t x * f x) + (∫ x, t x * P.op t x) +
        2*(∫ x, t x * Q.op (fun y => v y - t y) x) := by
  have h₁ := (energy ht).sub ((parseval ht (hc.add hu)).mul_left 2)
  have h₂ := h₁.add (inverse_energy P Q (B_good Q hc hu hf hv)).hasSum
  have h₃ := (h₂.sub ((parseval ht hf).mul_left 2)).sub (parseval ht (P.regular ht))
  have h₄ := h₃.sub ((parseval ht (Q.regular (hv.sub ht))).mul_left 2)
  have eq : ∀ k, remainderSq P Q t (B Q c u f v) k =
      ‖hat t k‖^2 - 2*(conj (hat t k) * hat (fun x => c x + u x) k).re +
      ‖hat (B Q c u f v) k‖^2 / ell P Q k - 2*(conj (hat t k) * hat f k).re -
      (conj (hat t k) * hat (P.op t) k).re -
      2*(conj (hat t k) * hat (Q.op (fun x => v x - t x)) k).re := by
    intro k
    rw [hat_add hc hu,P.multiplier ht,Q.multiplier (hv.sub ht),hat_sub hv ht]
    exact (mode_square _ _ _ _ _ _ _ _ (B_hat Q hc hu hf hv k) (he k)).symm
  rw [(h₄.congr_fun eq).tsum_eq]
  ring

theorem spectral_value (P Q : Kernel) {c u f v : Signal} (hc : BM c) (hu : BM u)
    (hf : BM f) (hv : BM v) :
    (∑' k, spectral P Q c u f v k) =
      (∑' k, ‖hat (B Q c u f v) k‖^2 / ell P Q k) -
      (∫ x, u x * u x) - 2*(∫ x, u x * c x) :=
  (((inverse_energy P Q (B_good Q hc hu hf hv)).hasSum.sub (energy hu)).sub
    ((parseval hu hc).mul_left 2)).tsum_eq

/-- The translation inequality at fixed rotation. -/
theorem two_operator (P Q : Kernel) (he : ∀ k, 0 < ell P Q k)
    {s t c u f v : Signal} (ht : BM t) (hc : BM c) (hu : BM u) (hf : BM f) (hv : BM v)
    (ht0 : ∀ᵐ x, 0 ≤ t x) (hf0 : ∀ᵐ x, 0 ≤ f x) (hv0 : ∀ᵐ x, 0 ≤ v x - t x)
    (hid : ∀ x, t x^2 - 2*t x*(c x+u x) = s x - u x^2 - 2*u x*c x) :
    0 ≤ (∫ x, s x) + ∑' k, spectral P Q c u f v k := by
  have h : s = fun x => t x * t x - 2*(t x * (c x+u x)) + u x * u x + 2*(u x * c x) := by
    funext x; linarith only [hid x]
  have h₁ := (ht.mul ht).int volume
  have h₂ := ((ht.mul (hc.add hu)).int volume).const_mul 2
  have h₃ := (hu.mul hu).int volume
  have h₄ := ((hu.mul hc).int volume).const_mul 2
  have h₁₂ : Integrable (fun x => t x * t x - 2 * (t x * (c x+u x))) volume := h₁.sub h₂
  rw [spectral_value P Q hc hu hf hv,h,integral_add (h₁₂.fun_add h₃) h₄,
    integral_add h₁₂ h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul]
  have pos : 0 ≤ (∫ x, t x * t x) - 2*(∫ x, t x * (c x + u x)) +
      (∑' k, ‖hat (B Q c u f v) k‖^2 / ell P Q k) := by
    rw [square_completion P Q he ht hc hu hf hv]
    have nn {g : Signal} (hg : ∀ᵐ x, 0 ≤ g x) : 0 ≤ ∫ x, t x * g x :=
      integral_nonneg_of_ae ((ht0.and hg).mono fun _ hy => mul_nonneg hy.1 hy.2)
    exact add_nonneg (add_nonneg (add_nonneg
      (tsum_nonneg fun k => mul_nonneg (he k).le (sq_nonneg _))
      (mul_nonneg (by norm_num) (nn hf0))) (nn (Eventually.of_forall (P.positive ht0))))
      (mul_nonneg (by norm_num) (nn (Eventually.of_forall (Q.positive hv0))))
  linarith only [pos]

/-! ## The finite smoothing convolution

The three coordinate pairs are (X,Y), (Y,-X-Y), (-X-Y,X).
The six translations and their negatives realize the twelve symmetries.
Both uses of symmetry retain multiplicity on the axes. -/

def sineWeight (i : ℕ) := Real.sin ((π/76)*i)

def taper (x : UnitAddCircle) : ℝ :=
  2/76 * ‖∑ i ∈ range 76, (sineWeight i : ℂ) * AddCircle.fourier i x‖^2

def smooth (x : Tor) := (taper (x 0)*taper (x 1) +
    taper (x 1)*taper (-(x 0+x 1)) + taper (-(x 0+x 1))*taper (x 0))/3

structure Shift where
  i : ℕ
  j : ℕ
  alpha : ℕ
  beta : ℕ
  excess : ℕ
  core : ℕ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def shifts : Fin 325 → Shift :=
  ![⟨0,0,0,0,0,47274239⟩, ⟨1,0,0,0,0,114685167⟩, ⟨1,1,0,0,0,41281520⟩, ⟨2,0,0,0,0,61998845⟩,
    ⟨2,1,0,0,0,85768282⟩, ⟨2,2,0,0,0,194598502⟩, ⟨3,0,0,0,0,101438844⟩, ⟨3,1,0,0,0,236947097⟩,
    ⟨3,2,0,0,0,118188284⟩, ⟨3,3,0,0,0,161921897⟩, ⟨4,0,0,0,0,35896513⟩, ⟨4,1,0,0,0,49715179⟩,
    ⟨4,2,0,0,0,125988574⟩, ⟨4,3,0,0,0,109814892⟩, ⟨4,4,0,0,0,36868608⟩, ⟨5,0,0,0,0,17869364⟩,
    ⟨5,1,0,0,0,26127894⟩, ⟨5,2,0,0,0,42662596⟩, ⟨5,3,0,0,0,52107010⟩, ⟨5,4,0,0,0,46537014⟩,
    ⟨5,5,0,0,0,154180497⟩, ⟨6,0,0,0,0,121842986⟩, ⟨6,1,0,0,0,138014699⟩, ⟨6,2,0,0,0,173047258⟩,
    ⟨6,3,0,0,0,166840690⟩, ⟨6,4,0,0,0,270991602⟩, ⟨6,5,0,0,0,142407792⟩, ⟨6,6,0,0,0,33521902⟩,
    ⟨7,0,0,0,0,3500232⟩, ⟨7,1,0,0,0,3088226⟩, ⟨7,2,0,0,0,2491591⟩, ⟨7,3,0,0,0,425409⟩,
    ⟨7,4,0,0,0,834992⟩, ⟨7,5,0,0,0,0⟩, ⟨7,6,0,0,0,0⟩, ⟨7,7,0,0,0,0⟩,
    ⟨8,0,386,0,0,0⟩, ⟨8,1,392,0,0,0⟩, ⟨8,2,393,0,0,0⟩, ⟨8,3,359,0,0,0⟩,
    ⟨8,4,315,0,0,0⟩, ⟨8,5,339,0,0,0⟩, ⟨8,6,20,0,0,0⟩, ⟨8,7,285,0,0,0⟩,
    ⟨8,8,0,0,0,0⟩, ⟨9,0,76073,0,0,0⟩, ⟨9,1,69567,0,0,0⟩, ⟨9,2,66216,0,0,0⟩,
    ⟨9,3,14743,0,0,0⟩, ⟨9,4,5083,0,0,0⟩, ⟨9,5,5046,0,0,0⟩, ⟨9,6,533,0,0,0⟩,
    ⟨9,7,276,0,0,0⟩, ⟨9,8,0,0,0,0⟩, ⟨9,9,0,0,0,0⟩, ⟨10,0,63968562,0,0,0⟩,
    ⟨10,1,67526389,0,0,0⟩, ⟨10,2,48363012,0,0,0⟩, ⟨10,3,6102111,0,0,0⟩, ⟨10,4,2841321,0,0,0⟩,
    ⟨10,5,1006203,0,0,0⟩, ⟨10,6,7877,0,0,0⟩, ⟨10,7,53,0,0,0⟩, ⟨10,8,0,0,0,0⟩,
    ⟨10,9,0,0,0,0⟩, ⟨10,10,0,0,0,0⟩, ⟨11,0,6808828,0,0,0⟩, ⟨11,1,25417254,0,0,0⟩,
    ⟨11,2,49011443,0,0,0⟩, ⟨11,3,44731846,0,0,0⟩, ⟨11,4,35415483,0,0,0⟩, ⟨11,5,25008967,0,0,0⟩,
    ⟨11,6,1190824,0,0,0⟩, ⟨11,7,1671,0,0,0⟩, ⟨11,8,0,0,0,0⟩, ⟨11,9,0,0,0,0⟩,
    ⟨11,10,0,0,0,0⟩, ⟨11,11,0,0,0,0⟩, ⟨12,0,489697,5076,9074,0⟩, ⟨12,1,1282146,2590,888,0⟩,
    ⟨12,2,8260692,0,80,0⟩, ⟨12,3,36287863,0,0,0⟩, ⟨12,4,43668067,0,0,0⟩, ⟨12,5,72567316,0,0,0⟩,
    ⟨12,6,81149831,0,0,0⟩, ⟨12,7,9696867,0,0,0⟩, ⟨12,8,1433,0,0,0⟩, ⟨12,9,0,0,0,0⟩,
    ⟨12,10,0,0,0,0⟩, ⟨12,11,0,0,0,0⟩, ⟨12,12,0,0,0,0⟩, ⟨13,0,480482,14373234,5339567,0⟩,
    ⟨13,1,781440,3664105,2121443,0⟩, ⟨13,2,15559391,20465,55927,0⟩, ⟨13,3,62494506,0,135,0⟩, ⟨13,4,75943196,0,0,0⟩,
    ⟨13,5,54922702,0,0,0⟩, ⟨13,6,9113911,0,0,0⟩, ⟨13,7,17295,0,0,0⟩, ⟨13,8,0,0,0,0⟩,
    ⟨13,9,0,0,0,0⟩, ⟨13,10,0,0,0,0⟩, ⟨13,11,0,0,0,0⟩, ⟨13,12,0,0,0,0⟩,
    ⟨13,13,0,0,0,0⟩, ⟨14,0,21796684,20494406,122706064,0⟩, ⟨14,1,36204140,6503712,51660158,0⟩, ⟨14,2,52668894,98919,755223,0⟩,
    ⟨14,3,50525754,0,48,0⟩, ⟨14,4,12152873,0,0,0⟩, ⟨14,5,1148421,0,0,0⟩, ⟨14,6,112453,0,0,0⟩,
    ⟨14,7,2,0,0,0⟩, ⟨14,8,0,0,0,0⟩, ⟨14,9,0,0,0,0⟩, ⟨14,10,0,0,0,0⟩,
    ⟨14,11,0,0,0,0⟩, ⟨14,12,0,0,0,0⟩, ⟨14,13,0,0,0,0⟩, ⟨14,14,0,0,0,0⟩,
    ⟨15,0,34638782,148617,7877,0⟩, ⟨15,1,43265632,78805,12530,0⟩, ⟨15,2,45082702,69,7708,0⟩, ⟨15,3,36203443,0,125,0⟩,
    ⟨15,4,20889601,0,0,0⟩, ⟨15,5,16769086,0,0,0⟩, ⟨15,6,712431,0,0,0⟩, ⟨15,7,473,0,0,0⟩,
    ⟨15,8,40,0,0,0⟩, ⟨15,9,0,0,0,0⟩, ⟨15,10,0,0,0,0⟩, ⟨15,11,0,0,0,0⟩,
    ⟨15,12,0,0,0,0⟩, ⟨15,13,0,0,0,0⟩, ⟨15,14,0,0,0,0⟩, ⟨15,15,0,0,0,0⟩,
    ⟨16,0,11112518,113328,405163,0⟩, ⟨16,1,12777240,35560,393234,0⟩, ⟨16,2,10969673,23263,293587,0⟩, ⟨16,3,15644758,1291,17600,0⟩,
    ⟨16,4,28877125,0,337,0⟩, ⟨16,5,39409013,0,0,0⟩, ⟨16,6,49592884,0,0,0⟩, ⟨16,7,30679809,0,0,0⟩,
    ⟨16,8,1048564,0,0,0⟩, ⟨16,9,2164,0,0,0⟩, ⟨16,10,36,0,0,0⟩, ⟨16,11,0,0,0,0⟩,
    ⟨16,12,0,0,0,0⟩, ⟨16,13,0,0,0,0⟩, ⟨16,14,0,0,0,0⟩, ⟨16,15,0,0,0,12300⟩,
    ⟨16,16,0,0,0,23046064⟩, ⟨17,0,938733,11369461,5292133,0⟩, ⟨17,1,899262,12215599,15425271,0⟩, ⟨17,2,839441,12703713,37329995,0⟩,
    ⟨17,3,820316,4999458,9484830,0⟩, ⟨17,4,1189129,638993,589417,0⟩, ⟨17,5,944585,232,6,0⟩, ⟨17,6,1426270,0,0,0⟩,
    ⟨17,7,5368007,0,0,0⟩, ⟨17,8,1056226,0,0,0⟩, ⟨17,9,144782,0,0,0⟩, ⟨17,10,1268,0,0,0⟩,
    ⟨17,11,0,0,0,0⟩, ⟨17,12,0,0,0,0⟩, ⟨17,13,0,0,0,0⟩, ⟨17,14,0,0,0,591⟩,
    ⟨17,15,0,0,0,144272⟩, ⟨17,16,0,0,0,6224771⟩, ⟨17,17,0,0,0,271241⟩, ⟨18,0,301503,19496666,9691954,0⟩,
    ⟨18,1,477646,21352022,9401212,0⟩, ⟨18,2,297110,24133289,18778921,0⟩, ⟨18,3,316755,20465440,55729291,0⟩, ⟨18,4,498896,9524955,22058472,0⟩,
    ⟨18,5,422830,671622,556638,0⟩, ⟨18,6,523326,7624,0,0⟩, ⟨18,7,528790,0,0,0⟩, ⟨18,8,203009,0,0,4089289⟩,
    ⟨18,9,373614,0,0,7401205⟩, ⟨18,10,4762,0,0,0⟩, ⟨18,11,27,0,0,0⟩, ⟨18,12,0,0,0,0⟩,
    ⟨18,13,0,0,0,0⟩, ⟨18,14,0,0,0,0⟩, ⟨18,15,0,0,0,0⟩, ⟨18,16,0,0,0,0⟩,
    ⟨18,17,0,1197,0,0⟩, ⟨18,18,0,19615,0,0⟩, ⟨19,0,1036281,2234969,1392612,0⟩, ⟨19,1,459963,3698241,1502007,0⟩,
    ⟨19,2,179712,8677739,778481,0⟩, ⟨19,3,319892,12007128,8118132,0⟩, ⟨19,4,1830052,8982313,59607545,0⟩, ⟨19,5,5640538,1519957,4174756,0⟩,
    ⟨19,6,956119,56730,172874,0⟩, ⟨19,7,455739,1,0,410628⟩, ⟨19,8,559631,0,0,175628222⟩, ⟨19,9,215428,0,0,814432217⟩,
    ⟨19,10,583313,0,0,17638657⟩, ⟨19,11,71,0,0,1173434⟩, ⟨19,12,0,0,0,0⟩, ⟨19,13,0,0,0,0⟩,
    ⟨19,14,0,0,0,0⟩, ⟨19,15,0,0,0,0⟩, ⟨19,16,0,0,0,0⟩, ⟨19,17,0,3260,0,0⟩,
    ⟨19,18,0,281250,0,49700⟩, ⟨19,19,0,1434312,0,194616024⟩, ⟨20,0,2160462,354894,359400,0⟩, ⟨20,1,1810349,460889,790354,0⟩,
    ⟨20,2,577179,1422072,348548,0⟩, ⟨20,3,1128214,4673328,7259400,0⟩, ⟨20,4,18295450,4194875,68204358,0⟩, ⟨20,5,27367944,1373406,46304403,0⟩,
    ⟨20,6,11729861,274639,1866353,0⟩, ⟨20,7,968987,61850,330869,0⟩, ⟨20,8,1955925,19372,21298,0⟩, ⟨20,9,4291619,8269,6150,714646⟩,
    ⟨20,10,85738156,0,0,4553436⟩, ⟨20,11,1651949,0,0,290378⟩, ⟨20,12,0,0,0,206302⟩, ⟨20,13,0,0,0,60239⟩,
    ⟨20,14,0,0,0,0⟩, ⟨20,15,0,0,0,0⟩, ⟨20,16,0,0,0,65066⟩, ⟨20,17,0,0,0,20567⟩,
    ⟨20,18,0,76890,0,0⟩, ⟨20,19,0,3198904,0,0⟩, ⟨20,20,0,11204744,0,0⟩, ⟨21,0,579882,345791,3999500,0⟩,
    ⟨21,1,463634,297756,3042089,0⟩, ⟨21,2,382909,685735,1538388,0⟩, ⟨21,3,358511,1340746,3731670,0⟩, ⟨21,4,10273166,1321668,23978981,0⟩,
    ⟨21,5,22731421,1164291,56830008,0⟩, ⟨21,6,10561782,1587734,46244938,0⟩, ⟨21,7,473938,4682972,13158800,0⟩, ⟨21,8,687388,4387691,5514334,0⟩,
    ⟨21,9,1397035,149435,1342074,0⟩, ⟨21,10,113334312,0,30,0⟩, ⟨21,11,167684066,0,0,0⟩, ⟨21,12,11152,0,0,0⟩,
    ⟨21,13,0,0,0,0⟩, ⟨21,14,0,0,0,0⟩, ⟨21,15,0,0,0,0⟩, ⟨21,16,0,0,0,0⟩,
    ⟨21,17,0,0,0,0⟩, ⟨21,18,0,102253,0,0⟩, ⟨21,19,0,3501022,0,0⟩, ⟨21,20,0,17514519,0,0⟩,
    ⟨21,21,0,19803434,0,0⟩, ⟨22,0,22504,8568191,656987,0⟩, ⟨22,1,28637,7775953,677719,0⟩, ⟨22,2,38825,3260977,456462,0⟩,
    ⟨22,3,93158,537160,479886,0⟩, ⟨22,4,158536,562176,1182277,0⟩, ⟨22,5,577938,488475,5395685,0⟩, ⟨22,6,911152,7081602,56832266,0⟩,
    ⟨22,7,164122,28209897,133266936,0⟩, ⟨22,8,48825,43344954,46396268,0⟩, ⟨22,9,47367,1730925,831421,0⟩, ⟨22,10,66737621,257,134,0⟩,
    ⟨22,11,239944187,0,0,0⟩, ⟨22,12,479798,0,0,0⟩, ⟨22,13,0,0,0,0⟩, ⟨22,14,0,0,0,0⟩,
    ⟨22,15,0,0,0,0⟩, ⟨22,16,0,0,0,0⟩, ⟨22,17,0,0,0,0⟩, ⟨22,18,0,33938,0,0⟩,
    ⟨22,19,0,1111099,0,0⟩, ⟨22,20,0,8087705,0,0⟩, ⟨22,21,0,10315820,0,0⟩, ⟨22,22,0,9677897,0,0⟩,
    ⟨23,0,13997,11426798,25814,0⟩, ⟨23,1,31925,10751781,55284,0⟩, ⟨23,2,28376,8112458,29112,0⟩, ⟨23,3,240343,2659552,26367,0⟩,
    ⟨23,4,139488,411394,239075,0⟩, ⟨23,5,105336,457367,612414,0⟩, ⟨23,6,470991,3820629,6014575,0⟩, ⟨23,7,256746,34723445,69817108,0⟩,
    ⟨23,8,51661,59341710,133737210,0⟩, ⟨23,9,254482,21650720,2471162,0⟩, ⟨23,10,38766041,1220,716,0⟩, ⟨23,11,253761640,233,0,0⟩,
    ⟨23,12,2690774,0,0,0⟩, ⟨23,13,0,0,0,0⟩, ⟨23,14,0,0,0,0⟩, ⟨23,15,0,0,0,0⟩,
    ⟨23,16,0,0,0,0⟩, ⟨23,17,0,0,0,0⟩, ⟨23,18,0,7152,0,0⟩, ⟨23,19,0,471700,0,0⟩,
    ⟨23,20,0,11380652,0,0⟩, ⟨23,21,0,25724196,0,0⟩, ⟨23,22,0,21958010,0,0⟩, ⟨23,23,0,19600235,0,0⟩,
    ⟨24,0,32165,4608690,138626,0⟩, ⟨24,1,42202,6544841,74532,0⟩, ⟨24,2,68674,9038768,112840,0⟩, ⟨24,3,12317,5906040,33909,0⟩,
    ⟨24,4,10463,1138416,167486,0⟩, ⟨24,5,39225,739853,272956,0⟩, ⟨24,6,274110,1656110,1238112,0⟩, ⟨24,7,1230404,20915286,21777106,0⟩,
    ⟨24,8,1512080,48235452,69300290,0⟩, ⟨24,9,181208,25723935,2552052,0⟩, ⟨24,10,23461335,164743,546,0⟩, ⟨24,11,218095070,369,0,0⟩,
    ⟨24,12,3245879,0,0,0⟩, ⟨24,13,0,0,0,0⟩, ⟨24,14,0,0,0,0⟩, ⟨24,15,0,0,0,0⟩,
    ⟨24,16,0,0,0,0⟩, ⟨24,17,0,0,0,0⟩, ⟨24,18,0,5737,0,0⟩, ⟨24,19,0,404247,0,0⟩,
    ⟨24,20,0,14234912,0,0⟩, ⟨24,21,0,33511010,0,0⟩, ⟨24,22,0,28090364,0,0⟩, ⟨24,23,0,19111250,0,0⟩,
    ⟨24,24,0,17086207,0,0⟩]

def Shift.offset (s : Shift) : ℂ := ⟨s.i/24,s.j/(24*√3)⟩

def cycleTor (x : Tor) : Tor := ![x 1,-(x 0+x 1)]
def centers (s : Shift) (j : Fin 6) : Tor :=
  let a := wrap s.offset
  let b := wrap (conj s.offset)
  ![a,cycleTor a,cycleTor (cycleTor a),b,cycleTor b,cycleTor (cycleTor b)] j

def density (w : Shift → ℕ) (x : Tor) :=
  ∑ i, (w (shifts i) : ℝ) / 1000000000 *
    ((∑ j, (smooth (x - centers (shifts i) j) + smooth (-x - centers (shifts i) j))) / 12)

theorem taper_cont : Continuous taper := by
  unfold taper
  fun_prop

theorem smooth_cont : Continuous smooth := by
  unfold smooth
  have := taper_cont
  fun_prop

theorem smooth_nonneg (x : Tor) : 0 ≤ smooth x := by
  have h (t) : 0 ≤ taper t := by unfold taper; positivity
  unfold smooth
  exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))
    (mul_nonneg (h _) (h _))) (by norm_num)

theorem density_good (w : Shift → ℕ) : BM (density w) := by
  have hc : Continuous (density w) := by unfold density; have := smooth_cont; fun_prop
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  exact ⟨hc.measurable,_,fun _ => hx (Set.mem_univ _)⟩

def average (w : Shift → ℕ) : Kernel where
  density := density w
  good := density_good w
  nn x := by
    unfold density
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (div_nonneg
      (sum_nonneg fun _ _ => add_nonneg (smooth_nonneg _) (smooth_nonneg _)) (by norm_num))
  symm x := by
    unfold density
    simp only [neg_neg,add_comm]

def P := average Shift.alpha
def Q := average Shift.beta
def excessOp := average Shift.excess
def coreOp := average Shift.core
def F (n l : Signal) : Signal := fun x => excessOp.op n x + coreOp.op l x

theorem F_good {n l : Signal} (hn : BM n) (hl : BM l) : BM (F n l) :=
  (excessOp.regular hn).add (coreOp.regular hl)

theorem F_nonneg {n l : Signal} (hn : ∀ᵐ x, 0 ≤ n x) (hl : ∀ᵐ x, 0 ≤ l x) (x : Tor) :
    0 ≤ F n l x := add_nonneg (excessOp.positive hn x) (coreOp.positive hl x)

theorem F_hat {n l : Signal} (hn : BM n) (hl : BM l) (k : Mode) :
    hat (F n l) k = excessOp.mult k * hat n k + coreOp.mult k * hat l k := by
  unfold F
  rw [hat_add (excessOp.regular hn) (coreOp.regular hl),excessOp.multiplier hn,
    coreOp.multiplier hl]

/-! ## Site contributions

Splitting the constant terms equally among the 16 sites makes the
factorization by the character sum valid even at frequency zero. -/

def disk (x : ℂ) : ℝ := if d x < 1/12 then 1 else 0
def oneN (x : Tor) := H (rep x) - 1/16
def oneD (x : Tor) := disk (rep x)
def oneC (x : Tor) := r (rep x) - b/16
def oneU (x : Tor) := H (rep x) - 2/16 + z (rep x)
def oneV (x : Tor) := oneU x + 1/16 - oneN x * (1/12)

theorem bmH : BM H := ⟨H_meas,1,H_le⟩
theorem bmZ : BM z := bmH.mul ((BM.finite zc).comp cell_meas)
theorem bmR : BM r := bmH.mul ((BM.finite rc).comp cell_meas)
theorem bmN : BM oneN := (bmH.comp rep_meas).sub (BM.const _)
theorem bmC : BM oneC := (bmR.comp rep_meas).sub (BM.const _)
theorem bmU : BM oneU := ((bmH.comp rep_meas).sub (BM.const _)).add (bmZ.comp rep_meas)
theorem bmV : BM oneV := (bmU.add (BM.const _)).sub (bmN.mul (BM.const _))
theorem bmD : BM oneD := by
  have hd : BM disk := ⟨Measurable.ite (measurableSet_lt d_cont.measurable measurable_const)
    measurable_const measurable_const,1,fun x => by unfold disk; split <;> simp⟩
  exact hd.comp rep_meas

def family (p : Sites) (f : Signal) (x : Tor) := ∑ i, tr f (wrap (p i)) x
def phases (p : Sites) (k : Mode) := ∑ i, chi k (wrap (p i))

theorem BM.family_good (p : Sites) {f : Signal} (hf : BM f) : BM (family p f) :=
  BM.sum (F := fun i => tr f (wrap (p i))) (fun _ => hf.trn _)

theorem family_hat (p : Sites) {f : Signal} (hf : BM f) (k : Mode) :
    hat (family p f) k = phases p k * hat f k := by
  unfold hat family
  simp only [Complex.ofReal_sum,mul_sum]
  rw [integral_finsetSum _ fun i _ => hat_int (hf.trn (wrap (p i))) k]
  change (∑ i, hat (tr f (wrap (p i))) k) = _
  simp_rw [hat_tr,← sum_mul]
  rfl

def poses (p : Sites) (x : Tor) : Sites := fun i => rep x + p i

theorem family_values (p : Sites) (x : Tor) :
    family p oneN x = countMiss (poses p x) - 1 ∧
    family p oneC x = C (poses p x) ∧ family p oneU x = U (poses p x) ∧
    family p oneV x = Vaux (poses p x) := by
  have eq (i : Site) : ∃ g : lattice, rep (x+wrap (p i)) = g + poses p x i := by
    have h := rep_wrap (rep x+p i)
    rwa [wrap_add,wrap_rep] at h
  choose g hg using eq
  simp only [family,tr,oneN,oneC,oneU,oneV,hg,r,z,H_add,cell_add,C,U,Vaux,countMiss,Z,
    sum_sub_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    Site,nsmul_eq_mul,Nat.cast_ofNat]
  constructor
  · ring
  refine ⟨?_,?_,?_⟩ <;> ring

theorem poses_wrap (p : Sites) (x : ℂ) :
    countMiss (poses p (wrap x)) = countMiss (fun i => x+p i) ∧
    S omega (poses p (wrap x)) = S omega (fun i => x+p i) := by
  obtain ⟨g,hg⟩ := rep_wrap x
  simp only [poses,hg,S,omega_eq,single,countMiss,Z,add_assoc,H_add,cell_add,and_self]

theorem poses_meas (p : Sites) (i : Site) : Measurable (fun x => poses p x i) :=
  rep_meas.add measurable_const

theorem poses_upper {p : Sites} (hp : Bad p) : ∀ᵐ x, countMiss (poses p x) ≤ 13 := by
  rw [← wrap_law]
  apply (ae_map_iff wrap_meas.aemeasurable
    (measurableSet_le (count_meas (poses_meas p)) measurable_const)).mpr
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  filter_upwards [hp.upper] with x hx
  rw [(poses_wrap p x).1]
  exact hx

theorem T_good (p : Sites) : BM (fun x => T (poses p x)) := by
  have hu : BM (fun x => U (poses p x)) := by
    simpa only [funext fun x => (family_values p x).2.2.1] using bmU.family_good p
  have hs : BM (fun x => single (poses p x)) :=
    ⟨single_meas (poses_meas p),1,fun x => by unfold single; split <;> simp⟩
  exact hu.add (hs.mul (BM.sum (F := fun i x => h (poses p x i))
    fun i => (bmH.sub bmZ).comp (poses_meas p i)))

theorem S_meas (p : Sites) : Measurable fun x => S omega (poses p x) :=
  by
    unfold S Z
    simp_rw [omega_eq]
    exact (single_meas (poses_meas p)).mul (Finset.measurable_sum _ fun i _ =>
      (H_meas.comp (poses_meas p i)).mul
        ((measurable_of_countable wc).comp (cell_meas.comp (poses_meas p i))))

def coeff := spectral P Q oneC oneU (F oneN oneD) oneV

theorem coeff_summable : Summable coeff := spectral_sum P Q bmC bmU (F_good bmN bmD) bmV

/-! ## Radial reduction -/

theorem factor (p : Sites) (k : Mode) :
    spectral P Q (family p oneC) (family p oneU)
      (F (family p oneN) (family p oneD)) (family p oneV) k = coeff k * ‖phases p k‖^2 := by
  have hb : hat (B Q (family p oneC) (family p oneU)
      (F (family p oneN) (family p oneD)) (family p oneV)) k =
      phases p k * hat (B Q oneC oneU (F oneN oneD) oneV) k := by
    rw [B_hat Q (bmC.family_good p) (bmU.family_good p)
          (F_good (bmN.family_good p) (bmD.family_good p)) (bmV.family_good p),
        B_hat Q bmC bmU (F_good bmN bmD) bmV,F_hat (bmN.family_good p) (bmD.family_good p),
        F_hat bmN bmD,family_hat p bmN,family_hat p bmD,family_hat p bmV,
        family_hat p bmU,family_hat p bmC]
    ring
  have aux (a b c : ℂ) : (conj (a*b)*(a*c)).re = ‖a‖^2*(conj b*c).re := by
    rw [map_mul,show conj a*conj b*(a*c) = a*conj a*(conj b*c) by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]
  unfold coeff spectral
  rw [hb,family_hat p bmC,family_hat p bmU,aux,norm_mul,norm_mul]
  ring

theorem fixed_rotation (he : ∀ k, 0 < ell P Q k) {p : Sites} (hp : Bad p) :
    0 ≤ (∫ x, S omega (fun i => x+p i) ∂shiftLaw) + ∑' k, coeff k * ‖phases p k‖^2 := by
  have lo (x) : 1 ≤ countMiss (poses p x) := (hp.add (rep x)).lower
  have ht := (poses_upper hp).mono fun x hx => (pointwise (lo x) hx).1
  have hv : ∀ᵐ x, 0 ≤ family p oneV x - T (poses p x) := by
    filter_upwards [poses_upper hp] with x hx
    rw [(family_values p x).2.2.2]
    exact (pointwise (lo x) hx).2.2
  have hn : ∀ᵐ x, 0 ≤ family p oneN x := Eventually.of_forall fun x => by
    rw [(family_values p x).1]; exact sub_nonneg.mpr (lo x)
  have hl : ∀ᵐ x, 0 ≤ family p oneD x := Eventually.of_forall fun x => by
    unfold family tr oneD disk
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have h := two_operator P Q he (s := fun x => S omega (poses p x)) (T_good p)
    (bmC.family_good p) (bmU.family_good p) (F_good (bmN.family_good p) (bmD.family_good p))
    (bmV.family_good p) ht (Eventually.of_forall (F_nonneg hn hl)) hv (fun x => by
      rw [(family_values p x).2.1,(family_values p x).2.2.1]; exact pointwise_identity _)
  have eq : (∫ x, S omega (poses p x)) = ∫ x, S omega (fun i => x+p i) ∂shiftLaw := by
    rw [← wrap_law,integral_map wrap_meas.aemeasurable (S_meas p).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => (poses_wrap p x).2)
  simp_rw [factor,eq] at h
  exact h

/-- Complex conjugate of the Cartesian reciprocal vector, so evaluation
of its real pairing with x is just the real part of the product. -/
def dual (k : Mode) : ℂ := ⟨π*k 0,-π*(2*k 1-k 0)/√3⟩

theorem character (k : Mode) (x : ℂ) :
    chi k (wrap x) = Complex.exp (((dual k*x).re : ℂ)*Complex.I) := by
  simp only [chi,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,wrap,
    AddCircle.fourier_coe_apply,← Complex.exp_add]
  congr 1
  simp [coord,dual]
  ring

def rotated (p : Sites) (θ : ℝ) : Sites := fun i => u θ * p i

theorem phases_sq (p : Sites) (θ : ℝ) (k : Mode) :
    ‖phases (rotated p θ) k‖^2 =
      ∑ i, ∑ j, Real.cos (u θ * (dual k * (p j-p i))).re := by
  simp only [phases,rotated,character]
  rw [plane_wave (fun i => (dual k*(u θ*p i)).re)]
  simp only [mul_sub,Complex.sub_re,mul_left_comm (dual k) (u θ)]

theorem phases_bound (p : Sites) (k : Mode) : ‖phases p k‖ ≤ 16 := by
  unfold phases
  refine (norm_sum_le _ _).trans ?_
  simp [chi_norm,Site]

def radialMode (k : Mode) (d : ℝ) := coeff k * (16 + 240 * wave (‖dual k‖*d))

theorem mean_phases (p : Sites) (k : Mode) :
    (∫ θ, coeff k * ‖phases (rotated p θ) k‖^2 ∂rot) = avg p (radialMode k) := by
  have hc (i j : Site) : Integrable
      (fun θ => Real.cos (u θ * (dual k * (p j-p i))).re) rot := by
    apply Integrable.of_bound (by have := u_cont; fun_prop) 1
    exact Eventually.of_forall fun _ => Real.abs_cos_le_one _
  have hw (x : ℂ) : (∫ θ, Real.cos (u θ*x).re ∂rot) = wave ‖x‖ := by
    simpa only [one_mul] using wave_mean 1 x
  simp_rw [phases_sq]
  rw [integral_const_mul,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hc i j]
  simp_rw [integral_finsetSum _ fun j _ => hc _ j,hw,norm_mul]
  rw [split_pairs]
  have hz : wave 0 = 1 := by simp [wave]
  simp only [sub_self,norm_zero,mul_zero,hz,sum_const,card_univ,Fintype.card_fin,
    Site,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  have eq : radialMode k = fun d => 16*coeff k + (240*coeff k)*wave (‖dual k‖*d) := by
    funext d; unfold radialMode; ring
  rw [eq,avg_affine p _ _ (fun d => wave (‖dual k‖*d)),avg,pairTotal]
  unfold radius
  ring

def waves : Fin 4 → ℕ × ℕ :=
  ![(101,479017223),(102,57900872),(226,2490183),(227,142082737)]
def planeWeight (i : Fin 4) : ℝ := (waves i).2/1000000000
def waveTerm (f d : ℝ) := 1/15 + wave (f*d)
def W (d : ℝ) := ∑ i, planeWeight i * waveTerm ((waves i).1/20) d
def R (d : ℝ) := (∑' k, radialMode k d) + W d

theorem wave_avg (p : Sites) (f : ℝ) : 0 ≤ avg p (waveTerm f) := by
  rw [show waveTerm f = fun r => 1/15 + 1*wave (f*r) by funext r; simp [waveTerm],
    avg_affine p _ _ (fun r => wave (f*r)),one_mul]
  exact wave_positive p f

theorem W_positive (p : Sites) : 0 ≤ avg p W :=
  avg_weighted p planeWeight (fun i => waveTerm ((waves i).1/20))
    (by intro i; unfold planeWeight; positivity) (fun i => wave_avg p _)

theorem wave_bound (x : ℝ) : ‖wave x‖ ≤ 1 := by
  unfold wave
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := rot) (f := fun θ => Real.cos (x * Real.cos θ))
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

theorem radial_summable (d : ℝ) : Summable (fun k => radialMode k d) := by
  apply Summable.of_norm_bounded (coeff_summable.norm.mul_right 256)
  intro k
  rw [radialMode,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := wave_bound (‖dual k‖*d)
  rw [Real.norm_eq_abs,abs_le] at h ⊢
  constructor <;> linarith

theorem sum_avg (p : Sites) :
    HasSum (fun k => avg p (radialMode k)) (avg p (fun d => ∑' k, radialMode k d)) := by
  unfold avg pairTotal pairs
  simp only [div_eq_mul_inv]
  exact (hasSum_sum fun i _ => hasSum_sum fun j _ =>
    (radial_summable (radius p i j)).hasSum).mul_right _

def series (p : Sites) (θ : ℝ) := ∑' k, coeff k * ‖phases (rotated p θ) k‖^2

theorem average_series (p : Sites) :
    Integrable (series p) rot ∧
      (∫ θ, series p θ ∂rot) = avg p (fun d => ∑' k, radialMode k d) := by
  let f := fun k θ => coeff k * ‖phases (rotated p θ) k‖^2
  let g := fun k => ‖coeff k‖*256
  have hg : Summable g := coeff_summable.norm.mul_right _
  have hm (k) : Measurable (f k) := by
    unfold f
    simp_rw [phases_sq]
    have := u_cont
    fun_prop
  have hb (k θ) : ‖f k θ‖ ≤ g k := by
    unfold f g
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [phases_bound (rotated p θ) k,norm_nonneg (phases (rotated p θ) k)]
  have hs (θ) : Summable (fun k => f k θ) := .of_norm_bounded hg fun k => hb k θ
  constructor
  · apply Integrable.of_bound (Measurable.tsum hm).aestronglyMeasurable (∑' k, g k)
    exact Eventually.of_forall fun θ => (norm_tsum_le_tsum_norm (hs θ).norm).trans
      ((hs θ).norm.tsum_le_tsum (fun k => hb k θ) hg)
  · have ha : HasSum (fun k => ∫ θ, f k θ ∂rot) (∫ θ, series p θ ∂rot) :=
      hasSum_integral_of_dominated_convergence (fun k _ => g k)
        (fun k => (hm k).aestronglyMeasurable) (fun k => Eventually.of_forall (hb k))
        (Eventually.of_forall fun _ => hg) (integrable_const _)
        (Eventually.of_forall fun θ => (hs θ).hasSum)
    exact ha.unique ((sum_avg p).congr_fun (mean_phases p))

/-! ## Identification of the finite multipliers with the verifier

The zero term in the defining sine sum vanishes. Multiplication by the
conjugate leaves an autocorrelation on the remaining 75 terms. -/

def taperCoef (n : ℤ) :=
  let a := π/76
  let j := (|n| : ℤ)
  if j < 76 then ((76-j)*Real.cos (a*j) + Real.sin (a*j)*Real.cos a / Real.sin a)/76
  else 0

theorem taper_even (n : ℤ) : taperCoef (-n) = taperCoef n := by simp [taperCoef]

theorem sine_progression (n : ℕ) :
    (2/76 : ℝ) * ∑ i ∈ range (76-n), sineWeight (i+n)*sineWeight i = taperCoef n := by
  let a := π/76
  have ha : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by unfold a; positivity)
    (by unfold a; linarith [Real.pi_pos])
  by_cases h : n < 76
  · let f := fun i : ℕ => Real.sin (a*(2*(i:ℝ)-1+n))
    have e (i : ℕ) : 2*Real.sin a*(sineWeight (i+n)*sineWeight i) =
        Real.sin a*Real.cos (a*n) - (f (i+1) - f i)/2 := by
      have g := Real.sin_sub_sin (a*(2*((i:ℝ)+1)-1+n)) (a*(2*(i:ℝ)-1+n))
      rw [show (a*(2*((i:ℝ)+1)-1+n)-a*(2*(i:ℝ)-1+n))/2 = a by ring,
        show (a*(2*((i:ℝ)+1)-1+n)+a*(2*(i:ℝ)-1+n))/2 = a*(i+n)+a*i by ring] at g
      have t := Real.cos_sub_cos (a*(i+n)+a*i) (a*n)
      rw [show (a*(i+n)+a*i+a*n)/2 = a*(i+n) by ring,
        show (a*(i+n)+a*i-a*n)/2 = a*i by ring] at t
      unfold f sineWeight
      push_cast
      change 2*Real.sin a*(Real.sin (a*(i+n))*Real.sin (a*i)) = _
      linear_combination g/2 + Real.sin a * t
    have z := sum_congr (s₁ := range (76-n)) rfl (fun i _ => e i)
    rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div,
      sum_range_sub] at z
    have eq : f (76-n) - f 0 = -2*Real.sin (a*n)*Real.cos a := by
      unfold f
      rw [Nat.cast_sub h.le]
      push_cast
      rw [show a*(2*(76-(n:ℝ))-1+n) = 2*π-(a*n+a) by unfold a; ring,
        Real.sin_two_pi_sub, show a*(2*0-1+n) = a*n-a by ring,Real.sin_add,Real.sin_sub]
      ring
    rw [eq,Nat.cast_sub h.le] at z
    push_cast at z
    unfold taperCoef
    simp only [Int.abs_natCast,show (n : ℤ) < 76 by omega,ite_true,Int.cast_natCast]
    change _ = ((76-(n:ℝ))*Real.cos (a*n) + Real.sin (a*n)*Real.cos a / Real.sin a)/76
    field_simp
    rw [mul_comm a (n:ℝ)] at z
    linarith only [z]
  · have e : 76-n = 0 := by omega
    have he : ¬ (n:ℤ) < 76 := by omega
    simp [e,taperCoef,he]

theorem compact_int {X E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {f : X → E}
    (μ : Measure X) [IsFiniteMeasure μ] (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

def tapHat (n : ℤ) := ∫ x : UnitAddCircle, conj (AddCircle.fourier n x) * (taper x : ℂ)

theorem tapHat_nat (n : ℕ) : tapHat n = (taperCoef n : ℂ) := by
  let e := fun (j i : ℕ) (x : UnitAddCircle) => (sineWeight i : ℂ) * sineWeight j *
    (conj (AddCircle.fourier (n : ℤ) x) * AddCircle.fourier ((i:ℤ)-j) x)
  have hi (j i : ℕ) : Integrable (e j i) volume := compact_int _ (by unfold e; fun_prop)
  have int (j i : ℕ) : (∫ x, e j i x) =
      if i = j+n then ((sineWeight i * sineWeight j : ℝ) : ℂ) else 0 := by
    have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) ((i:ℤ)-j)) (n : ℤ)
    simp only [AddCircle.fourierCoeff,AddCircle.fourier_neg,smul_eq_mul,Pi.single_apply] at h
    unfold e
    rw [integral_const_mul]
    have z : (∫ x : UnitAddCircle, conj (AddCircle.fourier (n : ℤ) x) *
        AddCircle.fourier ((i:ℤ)-j) x) = if i = j+n then (1:ℂ) else 0 := by
      simp only [← show ((n:ℤ) = (i:ℤ)-j) ↔ i = j+n by omega]
      exact h
    rw [z]
    split <;> simp
  have ex (x : UnitAddCircle) : conj (AddCircle.fourier (n:ℤ) x)*(taper x : ℂ) =
      ((2/76 : ℝ) : ℂ) * ∑ j ∈ range 76, ∑ i ∈ range 76, e j i x := by
    rw [taper,Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum,sum_mul]
    simp only [mul_sum,e,map_mul,Complex.conj_ofReal,sub_eq_add_neg,AddCircle.fourier_add,
      AddCircle.fourier_neg]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  have row (j : ℕ) : (∑ i ∈ range 76, ∫ x, e j i x) =
      if j < 76-n then ((sineWeight (j+n) * sineWeight j : ℝ) : ℂ) else 0 := by
    simp_rw [int]
    simp only [sum_ite_eq',mem_range,show j+n < 76 ↔ j < 76-n by omega]
  unfold tapHat
  simp_rw [ex]
  rw [integral_const_mul,integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i]
  simp_rw [integral_finsetSum _ fun i _ => hi _ i,row]
  rw [← sum_filter,show (range 76).filter (fun j => j < 76-n) = range (76-n) by
    ext; simp; omega,← sine_progression,Complex.ofReal_mul,Complex.ofReal_sum]

theorem tapHat_eq (n : ℤ) : tapHat n = (taperCoef n : ℂ) := by
  rcases le_total 0 n with h | h
  · simpa [Int.toNat_of_nonneg h] using tapHat_nat n.toNat
  · have e : tapHat (-n) = (taperCoef n : ℂ) := by
      simpa [Int.toNat_of_nonneg (neg_nonneg.mpr h),taper_even] using tapHat_nat (-n).toNat
    have t := congrArg (starRingEnd ℂ) e
    simp only [tapHat,← integral_conj,AddCircle.fourier_neg,starRingEnd_self_apply,map_mul,
      Complex.conj_ofReal] at t
    exact t

def nextK (k : Mode) : Mode := ![-k 1,k 0-k 1]
def cycleHom : Tor →+ Tor where
  toFun := cycleTor
  map_zero' := by funext i; fin_cases i <;> simp [cycleTor]
  map_add' x y := by funext i; fin_cases i <;> simp [cycleTor]; abel

theorem cycle_cont : Continuous cycleTor := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cycleTor] <;> fun_prop

theorem next_three (k : Mode) : nextK (nextK (nextK k)) = k := by
  funext i; fin_cases i <;> simp [nextK]; ring

theorem cycle_law : MeasurePreserving cycleTor volume volume := by
  apply AddMonoidHom.measurePreserving (f := cycleHom) cycle_cont _ rfl
  intro x
  refine ⟨cycleTor (cycleTor x),?_⟩
  change cycleTor _ = _
  funext i; fin_cases i <;> simp [cycleTor]

theorem chi_cycle (k : Mode) (x : Tor) : chi k (cycleTor x) = chi (nextK k) x := by
  simp [chi,mFourier,nextK,cycleTor,Fin.prod_univ_two,sub_eq_add_neg,
    AddCircle.fourier_apply,smul_neg,neg_smul,add_smul,smul_add,AddCircle.toCircle_add]
  ring

theorem hat_cycle {f : Signal} (hf : Continuous f) (k : Mode) :
    hat (fun x => f (cycleTor x)) (nextK k) = hat f k := by
  unfold hat
  have hm : Measurable (fun x => conj (chi k x) * (f x : ℂ)) := by have := chi_cont k; fun_prop
  have h := integral_map (μ := volume) cycle_law.measurable.aemeasurable hm.aestronglyMeasurable
  rw [cycle_law.map_eq] at h
  simp_rw [chi_cycle] at h
  exact h.symm

def productTaper (x : Tor) := taper (x 0) * taper (x 1)

theorem product_hat (k : Mode) :
    hat productTaper k = ((taperCoef (k 0)*taperCoef (k 1) : ℝ) : ℂ) := by
  have h := integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 => UnitAddCircle)
    (fun i x => conj (AddCircle.fourier (k i) x) * (taper x : ℂ))
  simp only [Fin.prod_univ_two] at h
  rw [Complex.ofReal_mul,← tapHat_eq,← tapHat_eq]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  simp only [chi,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,
    productTaper,Complex.ofReal_mul,map_mul]
  ring

theorem cont_good {f : Signal} (hf : Continuous f) : BM f := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  exact ⟨hf.measurable,_,fun _ => hx (Set.mem_univ _)⟩

theorem hat_scale (f : Signal) (a : ℝ) (k : Mode) :
    hat (fun x => a * f x) k = a * hat f k := by
  unfold hat
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Complex.ofReal_mul]; ring)

def smoothing (k : Mode) : ℝ :=
  let i := k 0
  let j := k 1
  (taperCoef i * taperCoef j + taperCoef i * taperCoef (i-j) +
    taperCoef j * taperCoef (i-j))/3

theorem smooth_hat (k : Mode) : hat smooth k = (smoothing k : ℂ) := by
  let f := productTaper
  let g := fun x => f (cycleTor x)
  let t := fun x => g (cycleTor x)
  have hf : Continuous f := by unfold f productTaper; have := taper_cont; fun_prop
  have hg : Continuous g := hf.comp cycle_cont
  have ht : Continuous t := hg.comp cycle_cont
  have e : smooth = fun x => (1/3)*(f x+g x+t x) := by
    funext x
    simp [smooth,t,g,f,productTaper,cycleTor]
    ring
  have h₁ : hat g k = hat f (nextK (nextK k)) := by
    simpa only [next_three] using hat_cycle hf (nextK (nextK k))
  have h₂ : hat t k = hat f (nextK k) := by
    have h := hat_cycle hg (nextK (nextK k))
    rw [next_three,hat_cycle hf] at h
    exact h
  rw [e,hat_scale,hat_add ((cont_good hf).add (cont_good hg)) (cont_good ht),
    hat_add (cont_good hf) (cont_good hg),h₁,h₂]
  have flip : taperCoef (k 1-k 0) = taperCoef (k 0-k 1) := by
    simpa using taper_even (k 0-k 1)
  simp [f,product_hat,nextK,smoothing,taper_even,flip,show -k 1-(k 0-k 1) = -k 0 by ring]
  ring

theorem hat_sum {ι : Type} [Fintype ι] (f : ι → Signal) (hf : ∀ i, BM (f i)) (k : Mode) :
    hat (fun x => ∑ i, f i x) k = ∑ i, hat (f i) k := by
  simp only [hat,Complex.ofReal_sum,mul_sum,integral_finsetSum _ fun i _ => hat_int (hf i) k]

theorem hat_reflect (f : Signal) (k : Mode) :
    hat (fun x => f (-x)) k = conj (hat f k) := by
  unfold hat
  rw [← integral_conj,← integral_neg_eq_self (fun x => conj (conj (chi k x)*(f x : ℂ)))]
  simp only [chi_neg,starRingEnd_self_apply,map_mul,Complex.conj_ofReal]

def symShift (y : Tor) (x : Tor) := smooth (x-y) + smooth (-x-y)

theorem sym_good (y : Tor) : BM (symShift y) := by
  apply cont_good
  have := smooth_cont
  unfold symShift; fun_prop

theorem sym_hat (y : Tor) (k : Mode) :
    hat (symShift y) k = ((2*smoothing k*(chi k y).re : ℝ) : ℂ) := by
  let f := tr smooth (-y)
  have hf := (cont_good smooth_cont).trn (-y)
  rw [show symShift y = fun x => f x + f (-x) by funext x; simp only [symShift,f,tr,sub_eq_add_neg]]
  rw [hat_add hf (hf.comp measurable_neg),hat_reflect,hat_tr,smooth_hat,chi_neg]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring

def shiftCoef (s : Shift) (k : Mode) :=
  smoothing k * (∑ j, (chi k (centers s j)).re)/6

theorem multiplier_formula (w : Shift → ℕ) (k : Mode) :
    (average w).mult k =
      ∑ i, (w (shifts i) : ℝ)/1000000000 * shiftCoef (shifts i) k := by
  let t := fun i j => symShift (centers (shifts i) j)
  let f := fun i (x : Tor) => (w (shifts i) : ℝ)/1000000000 * ((1/12)*∑ j, t i j x)
  have hf (i) : BM (f i) := (BM.const _).mul ((BM.const _).mul
    (BM.sum (F := t i) (fun _ => sym_good _)))
  have e : (average w).density = fun x => ∑ i, f i x := by
    funext x
    change density w x = _
    simp only [density,f,t,symShift,div_eq_inv_mul,mul_one]
  unfold Kernel.mult
  rw [e,hat_sum f hf,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [hat_scale,hat_scale,hat_sum (t i) fun _ => sym_good _]
  simp only [t,sym_hat,Complex.re_ofReal_mul,Complex.re_sum,Complex.ofReal_re,
    shiftCoef,← mul_sum]
  ring

def cosinePair (s : Shift) (k : Mode) :=
  Real.cos (π*k 0*s.i/24) * Real.cos (π*(2*k 1-k 0)*s.j/72)

theorem reflected_shifts (s : Shift) (k : Mode) :
    (chi k (wrap s.offset)).re + (chi k (wrap (conj s.offset))).re = 2*cosinePair s k := by
  rw [character,character,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]
  have h : (dual k*s.offset).re = π*k 0*s.i/24 + π*(2*k 1-k 0)*s.j/72 := by
    simp [dual,Shift.offset]
    field_simp
    ring_nf
    rw [root_sq]; ring
  have g : (dual k*conj s.offset).re = π*k 0*s.i/24 - π*(2*k 1-k 0)*s.j/72 := by
    simp [dual,Shift.offset]
    field_simp
    ring_nf
    rw [root_sq]; ring
  rw [h,g,Real.cos_add,Real.cos_sub,cosinePair]; ring

theorem shift_formula (s : Shift) (k : Mode) :
    shiftCoef s k = smoothing k *
      (cosinePair s k + cosinePair s (nextK k) + cosinePair s (nextK (nextK k)))/3 := by
  have h (l : Mode) : cosinePair s l =
      ((chi l (wrap s.offset)).re + (chi l (wrap (conj s.offset))).re)/2 := by
    rw [reflected_shifts]; ring
  simp [shiftCoef,Fin.sum_univ_succ,centers,chi_cycle,h]
  ring

theorem mass (w : Shift → ℕ) :
    (average w).mult 0 = ∑ i, (w (shifts i) : ℝ)/1000000000 := by
  rw [multiplier_formula]
  have h (s : Shift) : shiftCoef s 0 = 1 := by
    norm_num [shiftCoef,chi,mFourier_zero,smoothing,taperCoef]
  simp only [h,mul_one]

theorem dual_sq (k : Mode) :
    ‖dual k‖^2 = 4*π^2*((k 0:ℝ)^2-k 0*k 1+(k 1:ℝ)^2)/3 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [dual]
  field_simp
  ring_nf
  rw [root_sq]; ring

theorem smoothing_support (k : Mode) (hk : 2*π*76 < ‖dual k‖) : smoothing k = 0 := by
  let a : ℝ := k 0
  let b : ℝ := k 1
  have hv : 3*76^2 < a^2-a*b+b^2 := by
    have ht := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hk
    rw [dual_sq] at ht
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ π^2 by positivity)
    unfold a b; linarith
  have bound {n : ℤ} (h : taperCoef n ≠ 0) : (n:ℝ)^2 ≤ 76^2 := by
    have e : |n| < 76 := by
      by_contra e
      exact h (by simp [taperCoef,e])
    have t : |(n:ℝ)| < 76 := by exact_mod_cast e
    nlinarith [abs_nonneg (n:ℝ),sq_abs (n:ℝ)]
  have aux {x y : ℝ} (hx : x^2 ≤ 76^2) (hy : y^2 ≤ 76^2) :
      x^2-x*y+y^2 ≤ 3*76^2 := by nlinarith [sq_nonneg (x+y)]
  unfold smoothing
  dsimp only
  by_cases ha : taperCoef (k 0) = 0
  · by_cases hb : taperCoef (k 1) = 0
    · simp [ha,hb]
    by_cases hc : taperCoef (k 0-k 1) = 0
    · simp [ha,hc]
    have e := bound hc
    rw [Int.cast_sub] at e
    have hh := aux (bound hb) (show (-((k 0:ℝ)-k 1))^2 ≤ 76^2 by rwa [neg_sq])
    unfold a b at hv
    linarith
  by_cases hb : taperCoef (k 1) = 0
  · by_cases hc : taperCoef (k 0-k 1) = 0
    · simp [hb,hc]
    have e := bound hc
    rw [Int.cast_sub] at e
    unfold a b at hv
    linarith [aux (bound ha) e]
  exact (hv.not_ge (aux (bound ha) (bound hb))).elim

theorem high_mode (w : Shift → ℕ) (k : Mode) (hk : 2*π*76 < ‖dual k‖) :
    (average w).mult k = 0 := by simp [multiplier_formula,shiftCoef,smoothing_support k hk]

theorem tail_formula (k : Mode) (hk : 2*π*76 < ‖dual k‖) :
    ell P Q k = 1 ∧ coeff k = ‖hat oneC k‖^2 := by
  have e : ell P Q k = 1 := by simp [ell,P,Q,high_mode _ k hk]
  refine ⟨e,?_⟩
  unfold coeff spectral
  rw [e,B_hat Q bmC bmU (F_good bmN bmD) bmV,F_hat bmN bmD]
  simp only [Q,coreOp,excessOp,high_mode _ k hk,Complex.ofReal_zero,zero_mul,add_zero,div_one,
    Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

/-! ## The disk coefficients

The angular definition of J₀ is `wave`. Differentiate under the
probability integral and integrate a periodic derivative in the angle. -/

def J1 (x : ℝ) := ∫ t, Real.sin (x*Real.cos t)*Real.cos t ∂rot

private theorem mul_unit {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    x*y ≤ 1 := (mul_le_of_le_one_left hy hx).trans hy'

theorem wave_deriv (x : ℝ) : HasDerivAt wave (-J1 x) x := by
  let f := fun x t => Real.cos (x*Real.cos t)
  let g := fun x t => -(Real.sin (x*Real.cos t)*Real.cos t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := rot) (bound := fun _ => 1) (F := f) (F' := g) (x₀ := x) (s := Set.univ)
    univ_mem (Eventually.of_forall fun y => by unfold f; fun_prop)
    (Integrable.of_bound (by unfold f; fun_prop) 1 (Eventually.of_forall fun _ =>
      Real.abs_cos_le_one _)) (by unfold g; fun_prop)
    (Eventually.of_forall fun t y _ => by
      unfold g; rw [norm_neg,norm_mul]
      exact mul_unit (Real.abs_sin_le_one _) (norm_nonneg _) (Real.abs_cos_le_one _))
    (integrable_const _) (Eventually.of_forall fun t y _ => by
      simpa only [f,g,one_mul,neg_mul] using ((hasDerivAt_id' y).mul_const (Real.cos t)).cos)
  simpa only [f,g,integral_neg,J1,wave] using! h.2

theorem J1_deriv (x : ℝ) : HasDerivAt J1
    (∫ t, Real.cos (x*Real.cos t)*Real.cos t*Real.cos t ∂rot) x := by
  let f := fun x t => Real.sin (x*Real.cos t)*Real.cos t
  let g := fun x t => Real.cos (x*Real.cos t)*Real.cos t*Real.cos t
  have hf (y t) : ‖f y t‖ ≤ 1 := by
    unfold f; rw [norm_mul]
    exact mul_unit (Real.abs_sin_le_one _) (norm_nonneg _) (Real.abs_cos_le_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := rot) (bound := fun _ => 1) (F := f) (F' := g) (x₀ := x) (s := Set.univ)
    univ_mem (Eventually.of_forall fun y => by unfold f; fun_prop)
    (Integrable.of_bound (by unfold f; fun_prop) 1 (Eventually.of_forall (hf x)))
    (by unfold g; fun_prop) (Eventually.of_forall fun t y _ => by
      unfold g; rw [norm_mul,norm_mul]
      exact mul_unit (mul_unit (Real.abs_cos_le_one _) (norm_nonneg _)
        (Real.abs_cos_le_one _)) (norm_nonneg _) (Real.abs_cos_le_one _))
    (integrable_const _) (Eventually.of_forall fun t y _ => by
      simpa only [f,g,one_mul] using
        (((hasDerivAt_id' y).mul_const (Real.cos t)).sin.mul_const (Real.cos t)))).2

theorem rot_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f rot := by
  have hn : angles Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  exact Integrable.smul_measure ((h.continuousOn.integrableOn_compact (isCompact_Icc (a := -π) (b := π))).mono_set
    Set.Ioo_subset_Icc_self) (ENNReal.inv_ne_top.mpr hn)

theorem bessel_deriv (x : ℝ) :
    HasDerivAt (fun y => y * J1 y) (x * wave x) x := by
  let g := fun t => Real.sin (x*Real.cos t)*Real.cos t
  let h := fun t => Real.cos (x*Real.cos t)*Real.cos t*Real.cos t
  let f := fun t => Real.cos (x*Real.cos t)
  let D := fun t => g t + x*h t - x*f t
  have hd (t) : HasDerivAt (fun y => Real.sin y * Real.sin (x*Real.cos y)) (D t) t := by
    convert (Real.hasDerivAt_sin t).mul (((Real.hasDerivAt_cos t).const_mul x).sin) using 1
    unfold D g h f
    linear_combination x * Real.cos (x*Real.cos t) * Real.sin_sq_add_cos_sq t
  have iz : (∫ t, D t ∂rot) = 0 := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
      (f' := D) (fun t _ => hd t)
      ((show Continuous D by unfold D g h f; fun_prop).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at e
    simp only [Real.sin_neg,Real.sin_pi,neg_zero,zero_mul,sub_self] at e
    rw [rot,integral_smul_measure]
    change _ • (∫ t in Set.Ioo (-π) π, D t) = _
    rw [e,smul_zero]
  have ig := rot_int (f := g) (by unfold g; fun_prop)
  have ih := (rot_int (f := h) (by unfold h; fun_prop)).const_mul x
  have fi := (rot_int (f := f) (by unfold f; fun_prop)).const_mul x
  unfold D at iz
  rw [integral_sub (ig.fun_add ih) fi,integral_add ig ih,integral_const_mul,integral_const_mul] at iz
  convert (hasDerivAt_id' x).mul (J1_deriv x) using 1
  change x * (∫ t, f t ∂rot) = 1 * (∫ t, g t ∂rot) + x * (∫ t, h t ∂rot)
  linarith

theorem disk_radial {a f : ℝ} (ha : 0 ≤ a) (hf : 0 < f) :
    (∫ r in Set.Ioo 0 a, r * wave (r*f)) = a * J1 (a*f)/f := by
  have hw : Continuous wave := continuous_iff_continuousAt.mpr fun x => (wave_deriv x).continuousAt
  have hd (r : ℝ) : HasDerivAt (fun t => (t*f * J1 (t*f))/f^2) (r * wave (r*f)) r := by
    convert ((bessel_deriv (r*f)).comp r ((hasDerivAt_id' r).mul_const f)).div_const (f^2) using 1
    · rfl
    · field_simp
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((show Continuous (fun r => r * wave (r*f)) by fun_prop).intervalIntegrable _ _)]
  rw [zero_mul,zero_mul,zero_div,sub_zero]
  field_simp

theorem angle_cos (v : ℂ) (r : ℝ) :
    (∫ t, Real.cos (v*(r • u t)).re ∂angles) = 2*π * wave (r*‖v‖) := by
  have he := wave_mean r v
  unfold rot at he
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,Measure.restrict_apply_univ,
    Real.volume_Ioo,show π - -π = 2*π by ring,ENNReal.toReal_ofReal (by positivity)] at he
  rw [← he,mul_inv_cancel_left₀ (by positivity)]
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_smul_comm,mul_comm v,Complex.smul_re,smul_eq_mul]

theorem polar_disk (v : ℂ) (a : ℝ) :
    (∫ x : ℂ, if ‖x‖ < a then Real.cos (v*x).re else 0) =
      2*π * ∫ r in Set.Ioo 0 a, r * wave (r*‖v‖) := by
  let G := fun p : ℝ × ℝ => p.1 * Real.cos (v*(p.1 • u p.2)).re
  let box := Set.Ioo 0 a ×ˢ Set.Ioo (-π) π
  have hm : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo
  have hi : IntegrableOn G box := by
    refine ((show Continuous G by have := u_cont; unfold G; fun_prop).continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := a)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set ?_
    exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  trans ∫ p in box, G p
  · rw [← integral_indicator hm,← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards with p
    have e : (Complex.polarCoord.symm p : ℂ) = p.1 • u p.2 := by
      simp only [Complex.polarCoord_symm_apply,u,Complex.real_smul]
    rw [Set.indicator,Set.indicator]
    simp only [box,Set.mem_prod,Set.mem_Ioo,Set.mem_Ioi,e,norm_smul,u_norm,mul_one,
      Real.norm_eq_abs,smul_eq_mul,G]
    by_cases h : 0 < p.1
    · simp only [abs_of_pos h,h,true_and]; split_ifs <;> grind
    · simp [h]
  · unfold box at hi ⊢
    unfold IntegrableOn at hi
    rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi ⊢
    rw [integral_prod _ hi]
    change (∫ r in Set.Ioo 0 a, ∫ t, r * Real.cos (v*(r • u t)).re ∂angles) = _
    simp_rw [integral_const_mul,angle_cos,mul_left_comm _ (2*π)]
    rw [integral_const_mul]

/-- Fourier coefficients in the physical Voronoi cell. -/
theorem spatial {f : Signal} (hf : BM f) (k : Mode) :
    (hat f k).re = (∫ x in V, Real.cos (dual k*x).re * f (wrap x))/area := by
  let g := fun y => (conj (chi k y) * (f y : ℂ)).re
  have hg : Measurable g := by unfold g; have := chi_cont k; have := hf.meas; fun_prop
  have h : (hat f k).re = ∫ y, g y := (integral_re (hat_int hf k)).symm
  rw [h,← wrap_law,integral_map wrap_meas.aemeasurable hg.aestronglyMeasurable,shiftLaw_integral,
    transport 0 (fun l x => by rw [wrap_add,wrap_lattice,zero_add])]
  simp only [g,zero_add,character,Complex.mul_re,Complex.conj_re,Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem hat_even {f : Signal} (h : ∀ y, f (-y) = f y) (k : Mode) :
    hat f k = ((hat f k).re : ℂ) := by
  symm
  rw [← Complex.conj_eq_iff_re,← hat_reflect]
  simp only [h]

theorem wrap_neg (x : ℂ) : wrap (-x) = -wrap x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← wrap_add,neg_add_cancel]
  simpa using wrap_lattice 0

theorem even_lift {f : Signal} (h : ∀ x : ℂ, f (wrap (-x)) = f (wrap x)) (y : Tor) :
    f (-y) = f y := by simpa only [wrap_neg,wrap_rep] using h (rep y)

def smallDisk (a : ℝ) (y : Tor) : ℝ := if d (rep y) < a then 1 else 0
theorem small_good (a : ℝ) : BM (smallDisk a) :=
  ⟨Measurable.ite (measurableSet_lt (d_cont.measurable.comp rep_meas) measurable_const)
    measurable_const measurable_const,1,fun _ => by unfold smallDisk; split <;> simp⟩

theorem small_wrap (a : ℝ) (x : ℂ) : smallDisk a (wrap x) = if d x < a then 1 else 0 := by
  obtain ⟨g,hg⟩ := rep_wrap x
  rw [smallDisk,hg,d_add]

theorem small_even (a : ℝ) (y : Tor) : smallDisk a (-y) = smallDisk a y :=
  even_lift (fun x => by rw [small_wrap,small_wrap,d_neg]) y

theorem ball_in_cell {x : ℂ} (hx : ‖x‖ < 1) : x ∈ V := by
  obtain ⟨g,hg⟩ := nearest x
  change d x = ‖x‖
  by_cases he : g = 0
  · simp [hg,he]
  have h := norm_sub_le x (x-(g:ℂ))
  rw [sub_sub_cancel] at h
  linarith [lattice_norm g he,d_norm x]

theorem small_spatial {a : ℝ} (ha : a ≤ 1) (k : Mode) :
    (hat (smallDisk a) k).re =
      (∫ x : ℂ, if ‖x‖ < a then Real.cos (dual k*x).re else 0)/area := by
  rw [spatial (small_good a)]
  apply congrArg (· / area)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    (f := fun x : ℂ => if ‖x‖ < a then Real.cos (dual k*x).re else 0)
    (fun x hx => ite_eq_right fun h => hx (ball_in_cell (h.trans_le ha)))]
  apply setIntegral_congr_fun V_meas
  intro x hx
  simp only [small_wrap,show d x = ‖x‖ from hx]
  split <;> simp

theorem dual_pos {k : Mode} (hk : k ≠ 0) : 0 < ‖dual k‖ := by
  apply norm_pos_iff.mpr
  intro h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp [dual,Real.pi_ne_zero] at h₁ h₂
  apply hk
  funext i; fin_cases i
  · exact h₁
  · have : k 1 = 0 := by
      have h : (k 1 : ℝ) = 0 := by
        rw [h₁] at h₂; push_cast at h₂; linarith
      exact_mod_cast h
    exact this

theorem disk_transform {k : Mode} (hk : k ≠ 0) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    hat (smallDisk a) k = ((π*a*J1 (a*‖dual k‖)/(√3*‖dual k‖) : ℝ) : ℂ) := by
  rw [hat_even (small_even a),small_spatial hb,polar_disk,disk_radial ha (dual_pos hk),area]
  push_cast
  ring

theorem disk_mean {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    hat (smallDisk a) 0 = ((π*a^2/area : ℝ) : ℂ) := by
  rw [hat_even (small_even a),small_spatial hb]
  have h : (∫ x : ℂ, if ‖x‖ < a then Real.cos (dual 0*x).re else 0) = π*a^2 := by
    have hz : dual 0 = 0 := by apply Complex.ext <;> simp [dual]
    have e := integral_indicator_one (μ := (volume : Measure ℂ))
      (s := ball 0 a) measurableSet_ball
    rw [Measure.real_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ha,ENNReal.coe_toReal] at e
    rw [mul_comm]
    simpa only [hz,zero_mul,Complex.zero_re,Real.cos_zero,Set.indicator,Pi.one_apply,
      mem_ball,dist_zero_right] using! e
  rw [h]

theorem constant_hat (a : ℝ) (k : Mode) :
    hat (fun _ => a) k = if k = 0 then (a:ℂ) else 0 := by
  have e := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) k 0
  simp only [MeasureTheory.ContinuousMap.inner_toLp,mFourier_zero,one_apply,one_mul] at e
  unfold hat chi
  rw [integral_mul_const,e]
  split <;> simp

theorem miss_hat (k : Mode) :
    hat (fun y => H (rep y)) k = (if k = 0 then (1:ℂ) else 0) - hat (smallDisk 1) k := by
  have h : (fun y => H (rep y)) = fun y => 1 - smallDisk 1 y := by
    funext y; rw [H_eq,smallDisk]; split_ifs <;> norm_num <;> linarith
  rw [h,hat_sub (BM.const 1) (small_good 1),constant_hat,Complex.ofReal_one]

theorem nonzero_disks {k : Mode} (hk : k ≠ 0) :
    hat (fun y => H (rep y)) k = ((-π*J1 ‖dual k‖/(√3*‖dual k‖) : ℝ) : ℂ) ∧
    hat oneD k = ((π*J1 (‖dual k‖/12)/(12*√3*‖dual k‖) : ℝ) : ℂ) := by
  change _ ∧ hat (smallDisk (1/12)) k = _
  rw [miss_hat,ite_eq_right hk,disk_transform hk zero_le_one le_rfl,
    disk_transform hk (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num),one_mul,mul_one,
    one_div,inv_mul_eq_div]
  constructor <;> push_cast <;> ring

/-! ## Real coefficients and the constant mode in (2) -/

def tile (w : Cell → ℝ) (y : Tor) := H (rep y) * w (cellAt (rep y))
def moment (w : Cell → ℝ) (k : Mode) := (hat (tile w) k).re

theorem cell_neg (x : ℂ) : cellAt (-x) = cellAt x := by
  have e : short (-x) = short x := by
    unfold short
    rw [← (Equiv.neg lattice).iInf_comp]
    simp only [Equiv.neg_apply,AddSubgroup.coe_neg,neg_sub_neg,← neg_sub x,norm_neg,
      d_neg,low,mul_neg,Complex.neg_re,abs_neg]
  rw [cellAt,cellAt,e,d_neg]

theorem tile_wrap (w : Cell → ℝ) (x : ℂ) : tile w (wrap x) = H x * w (cellAt x) := by
  obtain ⟨g,hg⟩ := rep_wrap x
  rw [tile,hg,H_add,cell_add]

theorem tile_hat (w : Cell → ℝ) (k : Mode) : hat (tile w) k = (moment w k : ℂ) := by
  apply hat_even
  apply even_lift
  intro x
  rw [tile_wrap,tile_wrap,cell_neg,H_eq,H_eq,d_neg]

theorem moment_formula (w : Cell → ℝ) (k : Mode) : moment w k =
    (∫ x, Real.cos (dual k*x).re * w (localCell x) ∂inHoles)/area := by
  have h : BM (tile w) := (bmH.mul ((BM.finite w).comp cell_meas)).comp rep_meas
  rw [moment,spatial h]
  apply congrArg (· / area)
  trans ∫ x, Real.cos (dual k*x).re * w (cellAt x) ∂inHoles
  · unfold inHoles holes
    rw [← setIntegral_indicator D_meas]
    apply integral_congr_ae
    filter_upwards with x
    simp only [tile_wrap,H,mark_val,Set.indicator]
    split <;> simp
  · apply integral_congr_ae
    filter_upwards [cell_ae] with x hx
    rw [hx]

def realCoeff (k : Mode) (c u n d v : ℝ) :=
  let f := excessOp.mult k * n + coreOp.mult k * d
  (c + u + f + Q.mult k * v)^2/ell P Q k - u^2 - 2*u*c

theorem coeff_eval (k : Mode) (c u n d v : ℝ)
    (hc : hat oneC k = c) (hu : hat oneU k = u) (hn : hat oneN k = n)
    (hd : hat oneD k = d) (hv : hat oneV k = v) :
    coeff k = realCoeff k c u n d v := by
  unfold coeff spectral
  rw [B_hat Q bmC bmU (F_good bmN bmD) bmV,F_hat bmN bmD,hc,hu,hn,hd,hv]
  simp only [realCoeff,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.conj_ofReal,Complex.ofReal_re]
  ring

theorem hat_right (f : Signal) (a : ℝ) (k : Mode) :
    hat (fun x => f x*a) k = hat f k*a := by
  unfold hat
  simp only [Complex.ofReal_mul,← mul_assoc,integral_mul_const]

theorem inputs (k : Mode) :
    let one := if k = 0 then (1:ℂ) else 0
    let Hk := one - hat (smallDisk 1) k
    hat oneC k = moment rc k - b/16*one ∧
    hat oneU k = Hk - 2/16*one + moment zc k ∧
    hat oneN k = Hk - 1/16*one ∧
    hat oneV k = hat oneU k + 1/16*one - hat oneN k*(1/12) := by
  have e (a : ℝ) : hat (fun _ => a) k = a * (if k = 0 then (1:ℂ) else 0) := by
    rw [constant_hat]; split <;> simp
  have hr : hat (fun x => r (rep x)) k = (moment rc k : ℂ) := tile_hat _ _
  have hz : hat (fun x => z (rep x)) k = (moment zc k : ℂ) := tile_hat _ _
  have hv : hat oneV k = hat oneU k + 1/16*(if k = 0 then (1:ℂ) else 0) -
      hat oneN k*(1/12) := by
    unfold oneV
    rw [hat_sub (bmU.add (BM.const _)) (bmN.mul (BM.const _)),hat_add bmU (BM.const _),
      hat_right,e]
    push_cast; rfl
  refine ⟨?_,?_,?_,hv⟩
  · unfold oneC
    rw [hat_sub (bmR.comp rep_meas) (BM.const _),hr,e]
    push_cast; rfl
  · unfold oneU
    rw [hat_add ((bmH.comp rep_meas).sub (BM.const _)) (bmZ.comp rep_meas),hz,
      hat_sub (bmH.comp rep_meas) (BM.const _),miss_hat,e]
    push_cast; rfl
  · unfold oneN
    rw [hat_sub (bmH.comp rep_meas) (BM.const _),miss_hat,e]
    push_cast; rfl

def nonconstant (k : Mode) :=
  let f := ‖dual k‖
  let Hk := -π * J1 f / (√3*f)
  let Dk := π * J1 (f/12) / (12*√3*f)
  let Uk := Hk + moment zc k
  realCoeff k (moment rc k) Uk Hk Dk (Uk-Hk/12)

theorem coeff_nonzero {k : Mode} (hk : k ≠ 0) : coeff k = nonconstant k := by
  obtain ⟨hc,hu,hn,hv⟩ := inputs k
  obtain ⟨hH,hD⟩ := nonzero_disks hk
  rw [miss_hat,ite_eq_right hk] at hH
  simp only [ite_eq_right hk,hH,mul_zero,sub_zero] at hc hu hn hv
  rw [hu,hn] at hv
  unfold nonconstant
  apply coeff_eval
  · exact hc
  · rw [hu]; push_cast; rfl
  · exact hn
  · exact hD
  · rw [hv]; push_cast; ring

def constantMode :=
  let c := 16*moment rc 0 - b
  let u := mu - 2 + 16*moment zc 0
  let m := mu - 1
  realCoeff 0 c u m (16*π/(144*area)) (u+1-m/12)

theorem coeff_zero : 256*coeff 0 = constantMode := by
  obtain ⟨hc,hu,hn,hv⟩ := inputs 0
  have hd : hat oneD 0 = ((π*(1/12)^2/area : ℝ) : ℂ) :=
    disk_mean (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num)
  simp only [ite_true,disk_mean zero_le_one le_rfl,one_pow,mul_one] at hc hu hn hv
  rw [hu,hn] at hv
  let c := moment rc 0-b/16
  let u := q-2/16+moment zc 0
  let n := q-1/16
  let d := π*(1/12)^2/area
  let v := u+1/16-n/12
  have e : coeff 0 = realCoeff 0 c u n d v := by
    apply coeff_eval
    · rw [hc]; unfold c; push_cast; rfl
    · rw [hu]; unfold u q; push_cast; rfl
    · rw [hn]; unfold n q; push_cast; rfl
    · exact hd
    · rw [hv]; unfold v u n q; push_cast; ring
  have scale (k : Mode) (c u n d v : ℝ) :
      256*realCoeff k c u n d v = realCoeff k (16*c) (16*u) (16*n) (16*d) (16*v) := by
    unfold realCoeff; ring
  rw [e,scale]
  unfold constantMode
  dsimp only
  congr 1
  · unfold c; ring
  · unfold u mu; ring
  · unfold n mu; ring
  · unfold d; ring
  · unfold v u n mu; ring

theorem R_formula (d : ℝ) :
    R d = constantMode + W d +
      ∑' k : Mode, if k = 0 then 0 else nonconstant k * (16+240*wave (‖dual k‖*d)) := by
  rw [R,(radial_summable d).tsum_eq_add_tsum_ite 0]
  have hz : dual 0 = 0 := by apply Complex.ext <;> simp [dual]
  have e : radialMode 0 d = constantMode := by
    rw [radialMode,hz,norm_zero,zero_mul,show wave 0 = 1 by simp [wave],← coeff_zero]
    ring
  rw [e,add_right_comm]
  apply congrArg (constantMode + W d + ·)
  apply tsum_congr
  intro k
  split
  · rfl
  · rename_i hk; rw [radialMode,coeff_nonzero hk]

theorem rotation_bound (he : ∀ k, 0 < ell P Q k) {p : Sites} (hp : Bad p) :
    0 ≤ (∫ t, S omega (place p 0 t) ∂law) + avg p R := by
  have hi := singleton_int p
  have ha := average_series p
  have h : 0 ≤ ∫ θ, (∫ x, S omega (place p 0 (θ,x)) ∂shiftLaw) + series p θ ∂rot := by
    apply integral_nonneg
    intro θ
    have eq (x : ℂ) : place p 0 (θ,x) = fun i => x + rotated p θ i := by
      funext i; simp only [place,rotated,zero_add]
    simp_rw [eq]
    exact fixed_rotation he (p := rotated p θ) (hp.rotate θ)
  rw [integral_add hi.integral_prod_left ha.1,ha.2,← integral_prod _ hi] at h
  unfold R
  rw [avg_add]
  linarith only [h,W_positive p]

theorem obstruction (he : ∀ k, 0 < ell P Q k) (hw : ∀ c, 0 ≤ wc c)
    {p : Sites} (hp : Bad p) : 0 ≤ avg p (fun d => D d + R d) := by
  rw [avg_add]
  exact (rotation_bound he hp).trans (add_le_add (singleton_bound hw hp) le_rfl)

theorem avg_le {p : Sites} (hd : ∀ i j, dist (p i) (p j) ≤ 60)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ r ∈ Set.Icc (0 : ℝ) 60, f r < c) :
    avg p f ≤ c := by
  rw [avg,div_le_iff₀ (by norm_num : (0 : ℝ) < 240),mul_comm,← pairs_const]
  unfold pairTotal pairs
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hf (radius p i j)
    ⟨norm_nonneg _,by rw [radius,← dist_eq_norm]; exact hd j i⟩).le

/-- Only the finitely many modes tested by the interval verifier are needed. -/
theorem ell_of_cutoff (he : ∀ k, ‖dual k‖ ≤ 176*π → 0 < ell P Q k) (k : Mode) :
    0 < ell P Q k := by
  rcases le_or_gt ‖dual k‖ (176*π) with h|h
  · exact he k h
  rw [(tail_formula k (by linarith [Real.pi_pos])).1]
  exact zero_lt_one

end Sixteen

/-- Conditional on the verifier's denominator, cell and radial estimates. -/
theorem sixteen_coverable
    (H_ell : ∀ k, 0 < Sixteen.ell Sixteen.P Sixteen.Q k)
    (H_omega : ∀ c, 0 < Sixteen.wc c)
    (H_cert : ∀ d ∈ Set.Icc (0 : ℝ) 60, Sixteen.D d + Sixteen.R d < -3/64) :
    DiskCover.Universal 16 := by
  intro s hs
  by_contra bad
  obtain ⟨t,ht,hm⟩ := exists_minimalBad_subset bad
  obtain ⟨p,hp,hd⟩ := Sixteen.pad hm ((card_le_card ht).trans hs)
  have h := (Sixteen.obstruction H_ell (fun c => (H_omega c).le) hp).trans (Sixteen.avg_le hd H_cert)
  linarith only [h]

#print axioms sixteen_coverable
