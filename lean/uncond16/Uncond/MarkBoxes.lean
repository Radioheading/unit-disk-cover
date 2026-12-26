import Uncond.Boxes
import Uncond.MarkArcs

/-!
# The directed cost of a marked pair as a sum of box integrals

`c` is the radius of the moved site, `e` the one of its partner.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Sixteen.Mark

/-! ## Definitions, in the form of `Sixteen.D` -/

def missC (e : ℝ) (y : ℂ) : ℝ := if e ≤ d y then 1 else 0
def chargeC (c e : ℝ) (a : Motion) (x y : ℂ) : ℝ :=
  if missC e y = 0 ∧ ¬ ServedC e a (tauC c a x) (swapXY y) then 1 else 0
def payoffC (c e : ℝ) (x y : ℂ) := blend (square x) (fun a => chargeC c e a x y)
def directionC (c e : ℝ) (r : ℝ) (x : ℂ) := ∫ θ, payoffC c e x (x + r • u θ) ∂rot
def sectorC (c e : ℝ) (r : ℝ) := ∫ x, directionC c e r x ∂inSector
def DC (c e : ℝ) (r : ℝ) := 240 * (12/area) * sectorC c e r

/-! ## Measurability -/

theorem servedC_meas (c e : ℝ) (a : Motion) : MeasurableSet {p : ℂ × ℂ | ServedC e a (tauC c a p.1) p.2} := by
  unfold ServedC
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply measurableSet_lt _ measurable_const
  have ht := tauC_meas c a
  unfold moved
  fun_prop

theorem missC_meas (e : ℝ) : Measurable (missC e) :=
  Measurable.ite (measurableSet_le measurable_const d_cont.measurable) measurable_const measurable_const

theorem chargeC_meas (c e : ℝ) (a : Motion) : Measurable fun p : ℂ × ℂ => chargeC c e a p.1 p.2 := by
  have hs : MeasurableSet {p : ℂ × ℂ | ServedC e a (tauC c a p.1) (swapXY p.2)} := by
    have := swap_iso.continuous
    exact (by fun_prop : Measurable fun p : ℂ × ℂ => (p.1,swapXY p.2)) (servedC_meas c e a)
  exact Measurable.ite ((measurableSet_eq_fun ((missC_meas e).comp measurable_snd)
    measurable_const).inter hs.compl) measurable_const measurable_const

theorem payoffC_meas (c e : ℝ) : Measurable fun p : ℂ × ℂ => payoffC c e p.1 p.2 := by
  apply lookup_meas (fun p : ℂ × ℂ => square p.1) (square_meas.comp measurable_fst)
    (fun k p => blend k (fun a => chargeC c e a p.1 p.2))
  intro k
  exact measurable_const.mul ((measurable_const.mul (chargeC_meas c e _)).add
    (measurable_const.mul (chargeC_meas c e _)))

theorem chargeC_bound (c e : ℝ) (a : Motion) (x y : ℂ) : ‖chargeC c e a x y‖ ≤ 1 := by
  rw [chargeC]; split <;> simp

theorem payoffC_bound (c e : ℝ) (x y : ℂ) : ‖payoffC c e x y‖ ≤ payBound := by
  let k := square x
  let m := policy k.1 k.2
  change ‖wc k * (m.weight * chargeC c e m.left x y + (1-m.weight) * chargeC c e m.right x y)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le _ _).trans ?_)).trans (wc_le k)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg m.unit.1,Real.norm_of_nonneg (sub_nonneg.mpr m.unit.2)]
  linarith [mul_le_of_le_one_right m.unit.1 (chargeC_bound c e m.left x y),
    mul_le_of_le_one_right (sub_nonneg.mpr m.unit.2) (chargeC_bound c e m.right x y)]

/-! ## Loss of a motion -/

theorem initial_hitC (e : ℝ) (a : Motion) (x : ℂ) : missC e x = 0 ↔ ServedC e a 0 (swapXY x) := by
  have h : missC e x = 0 ↔ d x < e := by unfold missC; split <;> simp_all
  rw [h]
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := nearest x
    obtain ⟨i,hi⟩ := (lattice_swap a _).mp g.property
    exact ⟨i,by rw [hi,swap_iso.dist_eq,dist_eq_norm,← hg]; exact hx⟩
  · rintro ⟨i,hi⟩
    have hm : swapXY (moved a 0 i) ∈ lattice := (lattice_swap a _).mpr ⟨i,rfl⟩
    refine (d_le x ⟨_,hm⟩).trans_lt ?_
    rw [← dist_eq_norm,← swap_iso.dist_eq]
    exact hi

def fractionC (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) :=
  ∫ θ, (if ServedC e a 0 (trial x r θ) ∧ ¬ ServedC e a (tauC c a x) (trial x r θ)
    then (1 : ℝ) else 0) ∂rot

def weightedC (c e : ℝ) (k : Cell) (x : ℂ) (r : ℝ) := blend k fun a => fractionC c e a x r

theorem directionC_eq (c e r : ℝ) (x : ℂ) : directionC c e r x = weightedC c e (square x) x r := by
  have hm : Measurable (fun θ => (x,x + r • u θ)) := by have := u_cont; fun_prop
  have hi (a : Motion) : Integrable (fun θ => chargeC c e a x (x + r • u θ)) rot :=
    Integrable.of_bound ((chargeC_meas c e a).comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => chargeC_bound _ _ _ _ _)
  have eq (a : Motion) : (∫ θ, chargeC c e a x (x+r • u θ) ∂rot) = fractionC c e a x r := by
    rw [swap_mean (chargeC c e a x)]
    simp only [chargeC,initial_hitC e a,fractionC]
    rfl
  simp only [directionC,payoffC,weightedC,blend]
  rw [integral_const_mul,integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,eq,eq]

/-- The integrand in the coordinates (v,s). -/
def cellC (c e r v s : ℝ) : ℝ := weightedC c e (bin v,bin s) (point (v/2) s) r

theorem DC_box (c e r : ℝ) : DC c e r = 240*√3*boxInt (cellC c e r) 0 1 0 1 := by
  have hm : Measurable fun z : Pose => (z.2,z.2 + r • u z.1) :=
    by have := u_cont; fun_prop
  have hi : Integrable (fun z : Pose => payoffC c e z.2 (z.2 + r • u z.1)) (rot.prod inSector) :=
    Integrable.of_bound ((payoffC_meas c e).comp hm).aestronglyMeasurable
      payBound (Eventually.of_forall fun _ => payoffC_bound c e _ _)
  rw [DC,sectorC,sector_integral (f := directionC c e r) hi.integral_prod_right]
  let f := fun y => widthAt y * ∫ s in Set.Icc (0 : ℝ) 1, directionC c e r (point y s)
  have scale : (∫ v in Set.Icc (0 : ℝ) 1, f (v/2)) =
      2 * ∫ y in Set.Icc (0 : ℝ) (1/2), f y := by
    have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f
      (by norm_num : (1/2 : ℝ) ≠ 0)
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
    simpa only [one_div,inv_mul_eq_div,inv_inv,mul_zero,mul_one,smul_eq_mul] using he
  have h : 12/area = √3 * 2 := by
    rw [area,div_eq_iff (by positivity)]; nlinarith [root_sq]
  have e1 : boxInt (cellC c e r) 0 1 0 1 = ∫ v in Set.Icc (0 : ℝ) 1, f (v/2) := by
    unfold boxInt f
    apply integral_congr_ae
    filter_upwards with v
    by_cases hw : widthAt (v/2) = 0
    · simp [hw]
    apply congrArg (fun t => widthAt (v/2) * t)
    apply integral_congr_ae
    filter_upwards with s
    have hb : square (point (v/2) s) = (bin v,bin s) := by
      simp only [square,point,timeAt,add_sub_cancel_left,mul_div_cancel_right₀ s hw]
      rw [show 2*(v/2) = v by ring]
    rw [directionC_eq,hb]; rfl
  rw [e1,scale,h]
  ring

/-! ## Loss of one node -/

def nodeC (c e : ℝ) (a : Motion) (i : Node) (v s r : ℝ) : ℝ := shareC c e a (point (v/2) s) r i

def lostC (c e : ℝ) (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : ℝ :=
  if dist (trial x r θ) (moved a 0 i) < e ∧ ¬ ServedC e a (tauC c a x) (trial x r θ) then 1 else 0

theorem lostC_nonneg (c e : ℝ) (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : 0 ≤ lostC c e a i x r θ := by
  unfold lostC; split <;> norm_num
theorem lostC_le (c e : ℝ) (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : lostC c e a i x r θ ≤ 1 := by
  unfold lostC; split <;> norm_num

theorem shareC_eq (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) (i : Node) :
    shareC c e a x r i = ∫ θ, lostC c e a i x r θ ∂rot := by
  unfold shareC Arc.share lostC
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [Arc.trial_dist]
  congr

theorem lostC_meas (c e : ℝ) (a : Motion) (i : Node) (r : ℝ) :
    Measurable (fun p : ℂ × ℝ => lostC c e a i p.1 r p.2) := by
  have ht := trial_meas r
  have h1 : MeasurableSet {p : ℂ × ℝ | dist (trial p.1 r p.2) (moved a 0 i) < e} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h2 : MeasurableSet {p : ℂ × ℝ | ServedC e a (tauC c a p.1) (trial p.1 r p.2)} :=
    (measurable_fst.prodMk ht) (servedC_meas c e a)
  exact Measurable.ite (h1.inter h2.compl) measurable_const measurable_const

theorem lostC_int (c e : ℝ) (a : Motion) (i : Node) (x : ℂ) (r : ℝ) : Integrable (lostC c e a i x r) rot :=
  Integrable.of_bound ((lostC_meas c e a i r).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (lostC_nonneg _ _ _ _ _ _ _)]; exact lostC_le _ _ _ _ _ _ _)

theorem nodeC_nonneg (c e : ℝ) (a : Motion) (i : Node) (v s r : ℝ) : 0 ≤ nodeC c e a i v s r :=
  Arc.share_nonneg _
theorem nodeC_le (c e : ℝ) (a : Motion) (i : Node) (v s r : ℝ) : nodeC c e a i v s r ≤ 1 :=
  Arc.share_le_one _

theorem nodeC_good (c e : ℝ) (a : Motion) (i : Node) (r : ℝ) : Good2 (fun v s => nodeC c e a i v s r) := by
  refine ⟨?_,1,fun p => ?_⟩
  · have hp : Measurable fun q : (ℝ × ℝ) × ℝ => (point (q.1.1/2) q.1.2,q.2) :=
      (point_meas.comp measurable_fst).prodMk measurable_snd
    have h := (lostC_meas c e a i r).comp hp
    have := (h.stronglyMeasurable.integral_prod_right' (ν := rot)).measurable
    simp only [nodeC,shareC_eq]
    exact this
  · rw [Real.norm_of_nonneg (nodeC_nonneg _ _ _ _ _ _ _)]
    exact nodeC_le _ _ _ _ _ _ _

theorem nodeC_still {c e : ℝ} {a : Motion} {i : Node} (h : nodeVel a i = 0) (v s r : ℝ) :
    nodeC c e a i v s r = 0 := by
  refine Arc.share_zero fun θ hh => hh.2 ((servedC_iff _ _ _ _ _ _).mpr ⟨i,?_⟩)
  rw [Arc.relative_rest h]; exact hh.1

theorem fractionC_hit (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) :
    Measurable (fun θ => (if ServedC e a 0 (trial x r θ) ∧ ¬ ServedC e a (tauC c a x) (trial x r θ)
      then (1 : ℝ) else 0)) :=
  Measurable.ite ((served_openC e a 0 x r).measurableSet.inter
    (served_openC e a (tauC c a x) x r).measurableSet.compl) measurable_const measurable_const

theorem fractionC_le {c e : ℝ} (he : e ≤ 1) {a : Motion} {v s r : ℝ} (hr : 0 ≤ r) (N : Finset Node)
    (hN : ∀ i, nodeVel a i ≠ 0 → |‖nodePt i - swapXY (point (v/2) s)‖ - r| < 1 → i ∈ N) :
    fractionC c e a (point (v/2) s) r ≤ ∑ i ∈ N, nodeC c e a i v s r := by
  let x := point (v/2) s
  simp only [nodeC,shareC_eq]
  unfold fractionC
  rw [← integral_finsetSum _ fun i _ => lostC_int c e a i x r]
  refine integral_mono (Integrable.of_bound (fractionC_hit c e a x r).aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by split <;> simp))
    (integrable_finsetSum _ fun i _ => lostC_int c e a i x r) fun θ => ?_
  dsimp only
  split
  · rename_i h
    obtain ⟨⟨i,hi⟩,hn⟩ := h
    have one : lostC c e a i x r θ = 1 := by unfold lostC; rw [ite_eq_left ⟨hi,hn⟩]
    have hv : nodeVel a i ≠ 0 := fun hz => by
      apply hn
      refine ⟨i,?_⟩
      have e1 : moved a (tauC c a x) i = moved a 0 i := by
        change basePt _ _ + tauC c a x • nodeVel a i = basePt _ _ + (0:ℝ) • nodeVel a i
        rw [hz,smul_zero,smul_zero]
      change dist (trial x r θ) (moved a (tauC c a x) i) < e
      rw [e1]; exact hi
    have hd : |‖nodePt i - swapXY x‖ - r| < 1 := by
      rw [moved_zero] at hi
      exact (trial_dist x (nodePt i) hr θ).trans_lt (hi.trans_le he)
    rw [← one]
    exact single_le_sum (f := fun i => lostC c e a i x r θ) (fun i _ => lostC_nonneg _ _ _ _ _ _ _)
      (hN i hv hd)
  · exact sum_nonneg fun i _ => lostC_nonneg _ _ _ _ _ _ _

theorem fractionC_nonneg (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) : 0 ≤ fractionC c e a x r :=
  integral_nonneg fun _ => by dsimp only; split <;> norm_num
theorem fractionC_one (c e : ℝ) (a : Motion) (x : ℂ) (r : ℝ) : fractionC c e a x r ≤ 1 := by
  have h := integral_mono (Integrable.of_bound (fractionC_hit c e a x r).aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by split <;> simp)) (integrable_const (μ := rot) (1:ℝ))
    (fun θ => by dsimp only; split <;> norm_num)
  rwa [integral_const,probReal_univ,one_smul] at h

theorem fractionC_good (c e : ℝ) (a : Motion) (r : ℝ) :
    Good2 (fun v s => fractionC c e a (point (v/2) s) r) := by
  refine ⟨?_,1,fun p => ?_⟩
  · have hp : Measurable fun q : (ℝ × ℝ) × ℝ => (point (q.1.1/2) q.1.2,q.2) :=
      (point_meas.comp measurable_fst).prodMk measurable_snd
    have h0 : MeasurableSet {y : ℂ | ServedC e a 0 y} := by
      simp only [ServedC,moved_zero,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) measurable_const
    have h1 : MeasurableSet {p : ℂ × ℝ | ServedC e a 0 (trial p.1 r p.2)} := by
      have h := (trial_meas r) h0
      exact h
    have h2 : MeasurableSet {p : ℂ × ℝ | ServedC e a (tauC c a p.1) (trial p.1 r p.2)} := by
      have h := (measurable_fst.prodMk (trial_meas r)) (servedC_meas c e a)
      exact h
    have hm : Measurable fun p : ℂ × ℝ => (if ServedC e a 0 (trial p.1 r p.2) ∧
        ¬ ServedC e a (tauC c a p.1) (trial p.1 r p.2) then (1 : ℝ) else 0) :=
      Measurable.ite (h1.inter h2.compl) measurable_const measurable_const
    have h := hm.comp hp
    exact (h.stronglyMeasurable.integral_prod_right' (ν := rot)).measurable
  · rw [Real.norm_of_nonneg (fractionC_nonneg _ _ _ _ _)]
    exact fractionC_one _ _ _ _ _

attribute [local irreducible] fractionC nodeC

theorem weightedC_range (c e : ℝ) (k : Cell) (x : ℂ) (r : ℝ) :
    0 ≤ weightedC c e k x r ∧ weightedC c e k x r ≤ 8 := by
  let m := policy k.1 k.2
  have hl := fractionC_nonneg c e m.left x r
  have hr := fractionC_nonneg c e m.right x r
  have hl' := fractionC_one c e m.left x r
  have hr' := fractionC_one c e m.right x r
  obtain ⟨h0,h1⟩ := m.unit
  obtain ⟨w0,w1⟩ := wc_range k
  have lo : 0 ≤ m.weight * fractionC c e m.left x r + (1-m.weight) * fractionC c e m.right x r :=
    add_nonneg (mul_nonneg h0 hl) (mul_nonneg (sub_nonneg.mpr h1) hr)
  have hi : m.weight * fractionC c e m.left x r + (1-m.weight) * fractionC c e m.right x r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hl' h0
    have := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr h1)
    linarith
  change 0 ≤ wc k * _ ∧ wc k * _ ≤ 8
  refine ⟨mul_nonneg w0 lo,(mul_le_mul w1 hi lo (by norm_num)).trans (by norm_num)⟩

theorem cellC_good (c e r : ℝ) : Good2 (cellC c e r) := by
  refine ⟨?_,8,fun p => ?_⟩
  · have hk : Measurable fun p : ℝ × ℝ => (bin p.1,bin p.2) :=
      (bin_meas.comp measurable_fst).prodMk (bin_meas.comp measurable_snd)
    exact lookup_meas (fun p : ℝ × ℝ => (bin p.1,bin p.2)) hk
      (fun k p => weightedC c e k (point (p.1/2) p.2) r) fun k =>
        measurable_const.mul ((measurable_const.mul (fractionC_good c e _ r).meas).add
          (measurable_const.mul (fractionC_good c e _ r).meas))
  · obtain ⟨h,g⟩ := weightedC_range c e (bin p.1,bin p.2) (point (p.1/2) p.2) r
    exact (Real.norm_of_nonneg h).trans_le g

theorem DC_nonneg (c e r : ℝ) : 0 ≤ DC c e r := by
  rw [DC_box]
  exact mul_nonneg (by positivity) (boxInt_nonneg le_rfl le_rfl fun v s => (weightedC_range _ _ _ _ _).1)

theorem DC_le_boxes {c e : ℝ} (he : e ≤ 1) {r : ℝ} (hr : 0 ≤ r) (N : Finset Node)
    (hN : ∀ i, ∀ v ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1,
        |‖nodePt i - swapXY (point (v/2) s)‖ - r| < 1 → i ∈ N) :
    DC c e r ≤ ∑ a : Fin 16, ∑ b : Fin 16, 240*√3*wc (a,b) *
      ((policy a b).weight * ∑ i ∈ N,
          boxInt (fun v s => nodeC c e (policy a b).left i v s r)
            (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16) +
        (1-(policy a b).weight) * ∑ i ∈ N,
          boxInt (fun v s => nodeC c e (policy a b).right i v s r)
            (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16)) := by
  have grid := boxInt_grid (cellC_good c e r) 16 16 (by norm_num) (by norm_num)
  rw [Finset.sum_range] at grid
  simp_rw [Finset.sum_range] at grid
  push_cast at grid
  rw [DC_box,grid,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_assoc (240*√3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let m := policy a b
  let v0 : ℝ := a.val/16
  let v1 : ℝ := (a.val+1)/16
  let s0 : ℝ := b.val/16
  let s1 : ℝ := (b.val+1)/16
  have ha : (a.val:ℝ)+1 ≤ 16 := by exact_mod_cast a.isLt
  have hb : (b.val:ℝ)+1 ≤ 16 := by exact_mod_cast b.isLt
  have h0 : 0 ≤ v0 := by unfold v0; positivity
  have h1 : v1 ≤ 1 := by unfold v1; linarith
  have k0 : 0 ≤ s0 := by unfold s0; positivity
  have k1 : s1 ≤ 1 := by unfold s1; linarith
  have sumGood (g : Motion) (t : Finset Node) :
      Good2 (fun v s => ∑ i ∈ t, nodeC c e g i v s r) := Good2.sum fun i => nodeC_good c e g i r
  have hG : Good2 (fun v s => wc (a,b) *
      (m.weight * (∑ i ∈ N, nodeC c e m.left i v s r) +
      (1-m.weight) * ∑ i ∈ N, nodeC c e m.right i v s r)) :=
    (((sumGood _ _).cmul _).add ((sumGood _ _).cmul _)).cmul _
  have key := boxInt_mono (s0 := s0) (s1 := s1) (cellC_good c e r) hG h0 h1 (fun v hv s hs => by
    have hc : cellC c e r v s = wc (a,b) * (m.weight * fractionC c e m.left (point (v/2) s) r +
        (1-m.weight) * fractionC c e m.right (point (v/2) s) r) := by
      rw [cellC,box_bin_eq a hv,box_bin_eq b hs]; rfl
    rw [hc]
    have hv' : v ∈ Set.Icc (0:ℝ) 1 := ⟨h0.trans hv.1.le,hv.2.le.trans h1⟩
    have hs' : s ∈ Set.Icc (0:ℝ) 1 := ⟨k0.trans hs.1.le,hs.2.le.trans k1⟩
    apply mul_le_mul_of_nonneg_left _ (wc_range _).1
    exact add_le_add
      (mul_le_mul_of_nonneg_left (fractionC_le he hr _ fun i _ hd => hN i v hv' s hs' hd) m.unit.1)
      (mul_le_mul_of_nonneg_left (fractionC_le he hr _ fun i _ hd => hN i v hv' s hs' hd)
        (sub_nonneg.mpr m.unit.2)))
  rw [boxInt_cmul,boxInt_add ((sumGood _ _).cmul _) ((sumGood _ _).cmul _),boxInt_cmul,boxInt_cmul,
    boxInt_sum (fun i => nodeC_good c e _ i r),boxInt_sum (fun i => nodeC_good c e _ i r)] at key
  exact key

/-- The elementary estimate for short distances. -/
theorem DC_small {c e : ℝ} (he : e ≤ 1) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/500)) : DC c e r ≤ 4000*r := by
  let h := fun v s : ℝ => 8 * (if s*widthAt (v/2) ≤ 6/5*r then (1:ℝ) else 0)
  have hκ : 0 ≤ 6/5*r := mul_nonneg (by norm_num) hr.1
  have hh : Good2 h := by
    apply Good2.cmul
    refine ⟨Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const,
      1,fun p => by dsimp only; split <;> simp⟩
    exact measurable_snd.mul (width_cont.measurable.comp measurable_fst)
  have hle := boxInt_mono (s0 := 0) (s1 := 1) (cellC_good c e r) hh le_rfl le_rfl
    (fun v hv s hs => by
      have hv' := Set.Ioo_subset_Icc_self hv
      have hs' := Set.Ioo_subset_Icc_self hs
      dsimp only [h]
      split
      · rw [mul_one]; exact (weightedC_range _ _ _ _ _).2
      · rename_i hn
        have z (a : Motion) : fractionC c e a (point (v/2) s) r = 0 := by
          unfold fractionC
          have e1 (θ : ℝ) : ¬ ServedC e a 0 (trial (point (v/2) s) r θ) := by
            rintro ⟨i,hi⟩
            exact hn (served_near hv' hs' hr ⟨i,hi.trans_le he⟩)
          simp only [e1,false_and,ite_false,integral_zero]
        simp [cellC,weightedC,blend,z])
  have hb : boxInt h 0 1 0 1 ≤ 8*(6/5*r) := by
    have hone : BM (fun _ : ℝ => 8*(6/5*r)) := BM.const _
    have hm := setIntegral_mono_on (hh.on_v 0 1 0 1) (hone.int (volume.restrict (Set.Icc (0:ℝ) 1)))
      measurableSet_Icc (fun v hv => by
        dsimp only [h]
        rw [integral_const_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (strip (width_nonneg hv) hκ) (by norm_num))
    refine hm.trans (le_of_eq ?_)
    simp
  have h3 : √3 ≤ 1733/1000 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [DC_box]
  calc _ ≤ 240*√3*(8*(6/5*r)) := mul_le_mul_of_nonneg_left (hle.trans hb) (by positivity)
    _ ≤ 240*(1733/1000)*(8*(6/5*r)) := by gcongr
    _ ≤ 4000*r := by nlinarith [hr.1]

end Sixteen.Mark
