import Sixteen

/-!
# Reduction of `D` to weighted box integrals

`boxInt` is the iterated integral over a rectangle in the normalized
coordinates (v,s), weighted by the width. `D_le_boxes` bounds `D` by box
integrals of the loss of single nodes, `boxInt_corner` bounds such an
integral by corner values of affine majorants, and `D_small` is the
elementary estimate close to zero.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Sixteen

/-! ## Box integrals -/

/-- Jointly measurable and bounded functions of the two box coordinates. -/
def Good2 (g : ℝ → ℝ → ℝ) : Prop := BM (fun p : ℝ × ℝ => g p.1 p.2)

def boxInt (g : ℝ → ℝ → ℝ) (v0 v1 s0 s1 : ℝ) : ℝ :=
  ∫ v in Set.Icc v0 v1, widthAt (v/2) * ∫ s in Set.Icc s0 s1, g v s

theorem width_cont : Continuous (fun v : ℝ => widthAt (v/2)) := by
  unfold widthAt edge chord; fun_prop

theorem width_nonneg {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) : 0 ≤ widthAt (v/2) :=
  (chord_facts (y := v/2) ⟨by linarith [hv.1],by linarith [hv.2]⟩).2.2.2.1

namespace Good2
variable {g h : ℝ → ℝ → ℝ}

theorem slice (hg : Good2 g) (v : ℝ) : BM (g v) :=
  ⟨hg.meas.comp measurable_prodMk_left,by obtain ⟨C,hC⟩ := hg.bd; exact ⟨C,fun s => hC (v,s)⟩⟩

theorem on_s (hg : Good2 g) (v s0 s1 : ℝ) : IntegrableOn (g v) (Set.Icc s0 s1) :=
  (hg.slice v).int _

theorem inner (hg : Good2 g) (s0 s1 : ℝ) :
    BM (fun v => ∫ s in Set.Icc s0 s1, g v s) := by
  refine ⟨(hg.meas.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Icc s0 s1))).measurable,?_⟩
  obtain ⟨C,hC⟩ := hg.bd
  refine ⟨C * (volume.restrict (Set.Icc s0 s1)).real Set.univ,fun v => ?_⟩
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun s => hC (v,s))

/-- The only integrability statement needed for the outer variable. -/
theorem on_v (hg : Good2 g) (v0 v1 s0 s1 : ℝ) :
    IntegrableOn (fun v => widthAt (v/2) * ∫ s in Set.Icc s0 s1, g v s) (Set.Icc v0 v1) := by
  obtain ⟨C,hC⟩ := (hg.inner s0 s1).bd
  exact (width_cont.continuousOn.integrableOn_compact isCompact_Icc).mul_bdd
    (hg.inner s0 s1).meas.aestronglyMeasurable (Eventually.of_forall hC)

theorem const (c : ℝ) : Good2 (fun _ _ => c) := BM.const c
theorem add (hg : Good2 g) (hh : Good2 h) : Good2 (fun v s => g v s + h v s) := BM.add hg hh
theorem mul (hg : Good2 g) (hh : Good2 h) : Good2 (fun v s => g v s * h v s) := BM.mul hg hh
theorem cmul (c : ℝ) (hg : Good2 g) : Good2 (fun v s => c * g v s) := (const c).mul hg

theorem sum {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ → ℝ} (hf : ∀ i, Good2 (f i)) :
    Good2 (fun v s => ∑ i ∈ t, f i v s) := by
  induction t using Finset.induction_on with
  | empty => simpa using const 0
  | insert i t hi ih => simpa only [sum_insert hi] using (hf i).add ih
end Good2

section box
variable {g h : ℝ → ℝ → ℝ}

theorem boxInt_mono (hg : Good2 g) (hh : Good2 h) {v0 v1 s0 s1 : ℝ} (h0 : 0 ≤ v0) (h1 : v1 ≤ 1)
    (hle : ∀ v ∈ Set.Ioo v0 v1, ∀ s ∈ Set.Ioo s0 s1, g v s ≤ h v s) :
    boxInt g v0 v1 s0 s1 ≤ boxInt h v0 v1 s0 s1 := by
  unfold boxInt
  have ig := hg.on_v v0 v1 s0 s1
  have ih := hh.on_v v0 v1 s0 s1
  rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  refine setIntegral_mono_on (ig.mono_set Set.Ioo_subset_Icc_self)
    (ih.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo fun v hv => ?_
  apply mul_le_mul_of_nonneg_left _ (width_nonneg ⟨h0.trans hv.1.le,hv.2.le.trans h1⟩)
  rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  exact setIntegral_mono_on ((hg.on_s v s0 s1).mono_set Set.Ioo_subset_Icc_self)
    ((hh.on_s v s0 s1).mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo (hle v hv)

theorem boxInt_nonneg {v0 v1 s0 s1 : ℝ} (h0 : 0 ≤ v0) (h1 : v1 ≤ 1)
    (hg : ∀ v s, 0 ≤ g v s) : 0 ≤ boxInt g v0 v1 s0 s1 :=
  setIntegral_nonneg measurableSet_Icc fun _ hv =>
    mul_nonneg (width_nonneg ⟨h0.trans hv.1,hv.2.trans h1⟩) (integral_nonneg fun s => hg _ s)

theorem boxInt_add (hg : Good2 g) (hh : Good2 h) (v0 v1 s0 s1 : ℝ) :
    boxInt (fun v s => g v s + h v s) v0 v1 s0 s1 = boxInt g v0 v1 s0 s1 + boxInt h v0 v1 s0 s1 := by
  unfold boxInt
  rw [← integral_add (hg.on_v v0 v1 s0 s1) (hh.on_v v0 v1 s0 s1)]
  apply integral_congr_ae
  filter_upwards with v
  rw [integral_add (hg.on_s v s0 s1) (hh.on_s v s0 s1),mul_add]

theorem boxInt_cmul (c : ℝ) (g : ℝ → ℝ → ℝ) (v0 v1 s0 s1 : ℝ) :
    boxInt (fun v s => c * g v s) v0 v1 s0 s1 = c * boxInt g v0 v1 s0 s1 := by
  unfold boxInt
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [integral_const_mul]; ring

theorem boxInt_zero (v0 v1 s0 s1 : ℝ) : boxInt (fun _ _ => 0) v0 v1 s0 s1 = 0 := by simp [boxInt]

theorem boxInt_sum {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ → ℝ} (hf : ∀ i, Good2 (f i))
    (v0 v1 s0 s1 : ℝ) : boxInt (fun v s => ∑ i ∈ t, f i v s) v0 v1 s0 s1 =
      ∑ i ∈ t, boxInt (f i) v0 v1 s0 s1 := by
  induction t using Finset.induction_on with
  | empty => simpa using boxInt_zero v0 v1 s0 s1
  | insert i t hi ih =>
    simp only [sum_insert hi]
    rw [boxInt_add (hf i) (Good2.sum hf),ih]

theorem boxInt_congr {v0 v1 s0 s1 : ℝ}
    (he : ∀ v ∈ Set.Ioo v0 v1, ∀ s ∈ Set.Ioo s0 s1, g v s = h v s) :
    boxInt g v0 v1 s0 s1 = boxInt h v0 v1 s0 s1 := by
  unfold boxInt
  rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (he v hv)]

/-- The same integral with oriented interval integrals. -/
theorem boxInt_interval {v0 v1 s0 s1 : ℝ} (hv : v0 ≤ v1) (hs : s0 ≤ s1) :
    boxInt g v0 v1 s0 s1 = ∫ v in v0..v1, widthAt (v/2) * ∫ s in s0..s1, g v s := by
  unfold boxInt
  simp only [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_of_le hs]

theorem Good2.interval_s (hg : Good2 g) (v s0 s1 : ℝ) :
    IntervalIntegrable (g v) volume s0 s1 :=
  ⟨(hg.on_s v s0 s1).mono_set Set.Ioc_subset_Icc_self,(hg.on_s v s1 s0).mono_set Set.Ioc_subset_Icc_self⟩

theorem Good2.interval_v (hg : Good2 g) (v0 v1 s0 s1 : ℝ) (hs : s0 ≤ s1) :
    IntervalIntegrable (fun v => widthAt (v/2) * ∫ s in s0..s1, g v s) volume v0 v1 := by
  simp only [intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc]
  exact ⟨(hg.on_v v0 v1 s0 s1).mono_set Set.Ioc_subset_Icc_self,
    (hg.on_v v1 v0 s0 s1).mono_set Set.Ioc_subset_Icc_self⟩

theorem boxInt_split_v (hg : Good2 g) {v0 v1 s0 s1 m : ℝ} (hs : s0 ≤ s1)
    (h0 : v0 ≤ m) (h1 : m ≤ v1) :
    boxInt g v0 v1 s0 s1 = boxInt g v0 m s0 s1 + boxInt g m v1 s0 s1 := by
  rw [boxInt_interval (h0.trans h1) hs,boxInt_interval h0 hs,boxInt_interval h1 hs]
  exact (intervalIntegral.integral_add_adjacent_intervals (hg.interval_v _ _ _ _ hs)
    (hg.interval_v _ _ _ _ hs)).symm

theorem boxInt_split_s (hg : Good2 g) {v0 v1 s0 s1 m : ℝ} (hv : v0 ≤ v1)
    (h0 : s0 ≤ m) (h1 : m ≤ s1) :
    boxInt g v0 v1 s0 s1 = boxInt g v0 v1 s0 m + boxInt g v0 v1 m s1 := by
  rw [boxInt_interval hv (h0.trans h1),boxInt_interval hv h0,boxInt_interval hv h1,
    ← intervalIntegral.integral_add (hg.interval_v _ _ _ _ h0) (hg.interval_v _ _ _ _ h1)]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals (hg.interval_s _ _ _)
    (hg.interval_s _ _ _)]

/-- Subdivision used by the adaptive checker. -/
theorem boxInt_split (hg : Good2 g) {v0 v1 s0 s1 : ℝ} (vm sm : ℝ)
    (h0 : v0 ≤ vm) (h1 : vm ≤ v1) (k0 : s0 ≤ sm) (k1 : sm ≤ s1) :
    boxInt g v0 v1 s0 s1 =
      (boxInt g v0 vm s0 sm + boxInt g v0 vm sm s1) +
      (boxInt g vm v1 s0 sm + boxInt g vm v1 sm s1) := by
  rw [boxInt_split_v hg (k0.trans k1) h0 h1,boxInt_split_s hg h0 k0 k1,
    boxInt_split_s hg h1 k0 k1]

/-- The regular grid of n × m boxes on the unit square. -/
theorem boxInt_grid (hg : Good2 g) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    boxInt g 0 1 0 1 = ∑ a ∈ range n, ∑ b ∈ range m,
      boxInt g (a/n) ((a+1)/n) (b/m) ((b+1)/m) := by
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have stepv (k : ℕ) : boxInt g 0 (k/n) 0 1 =
      ∑ a ∈ range k, boxInt g (a/n) ((a+1)/n) 0 1 := by
    induction k with
    | zero => simp [boxInt]
    | succ k ih =>
      rw [sum_range_succ,← ih]
      push_cast
      exact boxInt_split_v hg zero_le_one (by positivity) (by gcongr; linarith)
  have steps (v0 v1 : ℝ) (hv : v0 ≤ v1) (k : ℕ) : boxInt g v0 v1 0 (k/m) =
      ∑ b ∈ range k, boxInt g v0 v1 (b/m) ((b+1)/m) := by
    induction k with
    | zero => simp [boxInt]
    | succ k ih =>
      rw [sum_range_succ,← ih]
      push_cast
      exact boxInt_split_s hg hv (by positivity) (by gcongr; linarith)
  have hv := stepv n
  rw [div_self hN.ne'] at hv
  rw [hv]
  refine sum_congr rfl fun a _ => ?_
  have h := steps (a/n) ((a+1)/n) (by gcongr; linarith) m
  rwa [div_self hM.ne'] at h

end box

/-! ## Loss of one node -/

theorem point_meas : Measurable (fun p : ℝ × ℝ => point (p.1/2) p.2) := by
  have e : (fun p : ℝ × ℝ => point (p.1/2) p.2) = fun p : ℝ × ℝ => ((p.1/2 : ℝ) : ℂ) +
      ((chord (p.1/2) + p.2 * widthAt (p.1/2) : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [point]
  rw [e]
  apply Continuous.measurable
  unfold widthAt edge chord
  fun_prop

theorem served_meas (a : Motion) : MeasurableSet {p : ℂ × ℂ | Served a (tau a p.1) p.2} := by
  unfold Served
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply measurableSet_lt _ measurable_const
  have ht := tau_meas a
  unfold moved
  fun_prop

/-- The trial hits the initial disk of node `i` and no moved disk. -/
def lost (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : ℝ :=
  if dist (trial x r θ) (moved a 0 i) < 1 ∧ ¬ Served a (tau a x) (trial x r θ) then 1 else 0

def nodeLoss (a : Motion) (i : Node) (v s r : ℝ) : ℝ :=
  ∫ θ, lost a i (point (v/2) s) r θ ∂rot

theorem lost_nonneg (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : 0 ≤ lost a i x r θ := by
  unfold lost; split <;> norm_num
theorem lost_le (a : Motion) (i : Node) (x : ℂ) (r θ : ℝ) : lost a i x r θ ≤ 1 := by
  unfold lost; split <;> norm_num

theorem lost_one {a : Motion} {i : Node} {x : ℂ} {r θ : ℝ}
    (h : dist (trial x r θ) (moved a 0 i) < 1) (hn : ¬ Served a (tau a x) (trial x r θ)) :
    lost a i x r θ = 1 := by unfold lost; rw [ite_eq_left ⟨h,hn⟩]

theorem trial_meas (r : ℝ) : Measurable (fun p : ℂ × ℝ => trial p.1 r p.2) := by
  have := u_cont
  have := swap_iso.continuous
  unfold trial; fun_prop

theorem lost_meas (a : Motion) (i : Node) (r : ℝ) :
    Measurable (fun p : ℂ × ℝ => lost a i p.1 r p.2) := by
  have ht := trial_meas r
  have h1 : MeasurableSet {p : ℂ × ℝ | dist (trial p.1 r p.2) (moved a 0 i) < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h2 : MeasurableSet {p : ℂ × ℝ | Served a (tau a p.1) (trial p.1 r p.2)} :=
    (measurable_fst.prodMk ht) (served_meas a)
  exact Measurable.ite (h1.inter h2.compl) measurable_const measurable_const

theorem lost_int (a : Motion) (i : Node) (x : ℂ) (r : ℝ) : Integrable (lost a i x r) rot :=
  Integrable.of_bound ((lost_meas a i r).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (lost_nonneg _ _ _ _ _)]; exact lost_le _ _ _ _ _)

attribute [local irreducible] lost

theorem nodeLoss_nonneg (a : Motion) (i : Node) (v s r : ℝ) : 0 ≤ nodeLoss a i v s r :=
  integral_nonneg fun _ => lost_nonneg _ _ _ _ _

theorem nodeLoss_le (a : Motion) (i : Node) (v s r : ℝ) : nodeLoss a i v s r ≤ 1 := by
  have h := integral_mono (lost_int a i (point (v/2) s) r) (integrable_const (1:ℝ))
    (fun _ => lost_le a i (point (v/2) s) r _)
  rwa [integral_const,probReal_univ,one_smul] at h

theorem nodeLoss_good (a : Motion) (i : Node) (r : ℝ) : Good2 (fun v s => nodeLoss a i v s r) := by
  refine ⟨?_,1,fun p => ?_⟩
  · have hp : Measurable fun q : (ℝ × ℝ) × ℝ => (point (q.1.1/2) q.1.2,q.2) :=
      (point_meas.comp measurable_fst).prodMk measurable_snd
    have h := (lost_meas a i r).comp hp
    exact (h.stronglyMeasurable.integral_prod_right' (ν := rot)).measurable
  · rw [Real.norm_of_nonneg (nodeLoss_nonneg _ _ _ _ _)]
    exact nodeLoss_le _ _ _ _ _

def nodeVel (a : Motion) (i : Node) : ℂ := velocity a i.val.1 i.val.2
def nodePt (i : Node) : ℂ := basePt i.val.1 i.val.2

theorem moved_zero (a : Motion) (i : Node) : moved a 0 i = nodePt i := by
  simp [moved,nodePt]

/-- The distance of the trial from a point differs from that of the center by at most r. -/
theorem trial_dist (x z : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |‖z - swapXY x‖ - r| ≤ dist (trial x r θ) z := by
  have h := abs_norm_sub_norm_le (z - swapXY x) (r • u θ)
  rw [norm_smul,u_norm,mul_one,Real.norm_of_nonneg hr] at h
  rwa [dist_eq_norm,norm_sub_rev _ z,trial,← sub_sub]

theorem lost_zero_of_still {a : Motion} {i : Node} (h : nodeVel a i = 0) (x : ℂ) (r θ : ℝ) :
    lost a i x r θ = 0 := by
  unfold lost
  rw [ite_eq_right]
  rintro ⟨h1,h2⟩
  apply h2
  refine ⟨i,?_⟩
  rw [moved_zero] at h1
  have e : moved a (tau a x) i = nodePt i := by
    change basePt _ _ + tau a x • nodeVel a i = _
    rw [h,smul_zero,add_zero]; rfl
  rwa [e]

theorem lost_zero_of_far (a : Motion) {i : Node} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : 1 ≤ |‖nodePt i - swapXY x‖ - r|) (θ : ℝ) : lost a i x r θ = 0 := by
  unfold lost
  rw [ite_eq_right]
  rintro ⟨h1,_⟩
  rw [moved_zero] at h1
  linarith [trial_dist x (nodePt i) hr θ]

theorem nodeLoss_still {a : Motion} {i : Node} (h : nodeVel a i = 0) (v s r : ℝ) :
    nodeLoss a i v s r = 0 := by simp [nodeLoss,lost_zero_of_still h]

theorem nodeLoss_far (a : Motion) {i : Node} {v s r : ℝ} (hr : 0 ≤ r)
    (h : 1 ≤ |‖nodePt i - swapXY (point (v/2) s)‖ - r|) : nodeLoss a i v s r = 0 := by
  simp [nodeLoss,lost_zero_of_far a hr h]

theorem hit_meas (a : Motion) (x : ℂ) (r : ℝ) :
    Measurable (fun θ => (if Served a 0 (trial x r θ) ∧ ¬ Served a (tau a x) (trial x r θ)
      then (1 : ℝ) else 0)) := by
  have ht : Measurable (trial x r) := by
    have h := (trial_meas r).comp (measurable_prodMk_left (x := x))
    exact h
  have h0 : MeasurableSet {y : ℂ | Served a 0 y} := by
    simp only [Served,moved_zero,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) measurable_const
  have hp : Measurable fun θ => (x,trial x r θ) := measurable_const.prodMk ht
  have h1 : MeasurableSet {θ | Served a 0 (trial x r θ)} := ht h0
  have h2 : MeasurableSet {θ | Served a (tau a x) (trial x r θ)} := by
    have h := hp (served_meas a)
    exact h
  exact Measurable.ite (h1.inter h2.compl) measurable_const measurable_const

theorem lossFraction_le {a : Motion} {v s r : ℝ} (hr : 0 ≤ r) (N : Finset Node)
    (hN : ∀ i, nodeVel a i ≠ 0 → |‖nodePt i - swapXY (point (v/2) s)‖ - r| < 1 → i ∈ N) :
    lossFraction a (point (v/2) s) r ≤ ∑ i ∈ N, nodeLoss a i v s r := by
  let x := point (v/2) s
  have hs : Integrable (fun θ => ∑ i ∈ N, lost a i x r θ) rot :=
    integrable_finsetSum _ fun i _ => lost_int a i x r
  unfold nodeLoss lossFraction
  rw [← integral_finsetSum _ fun i _ => lost_int a i x r]
  refine integral_mono (Integrable.of_bound (hit_meas a x r).aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by split <;> simp)) hs fun θ => ?_
  dsimp only
  split
  · rename_i h
    obtain ⟨⟨i,hi⟩,hn⟩ := h
    have one : lost a i x r θ = 1 := lost_one hi hn
    have hv : nodeVel a i ≠ 0 := fun he => by
      rw [lost_zero_of_still he] at one; norm_num at one
    have hd : |‖nodePt i - swapXY x‖ - r| < 1 := by
      by_contra! he
      rw [lost_zero_of_far a hr he] at one; norm_num at one
    rw [← one]
    exact single_le_sum (f := fun i => lost a i x r θ) (fun i _ => lost_nonneg _ _ _ _ _)
      (hN i hv hd)
  · exact sum_nonneg fun i _ => lost_nonneg _ _ _ _ _

/-! ## Cells of the policy -/

private def omegaNum (i j : Fin 16) : ℤ :=
  (1000000000 - zTable i j) * (1000000000 - zTable i j + 2*(1190401447 - rTable i j))
private theorem omegaNum_bounds : ∀ i j, 0 ≤ omegaNum i j ∧ omegaNum i j ≤ 8*10^18 := by
  decide +kernel

theorem wc_range (c : Cell) : 0 ≤ wc c ∧ wc c ≤ 8 := by
  have e : wc c = omegaNum c.1 c.2 / 10^18 := by
    simp only [wc,zc,rc,b,omegaNum]; push_cast; ring
  obtain ⟨h,g⟩ := omegaNum_bounds c.1 c.2
  rw [e]
  refine ⟨div_nonneg (by exact_mod_cast h) (by norm_num),(div_le_iff₀ (by norm_num)).mpr ?_⟩
  exact_mod_cast g

theorem box_bin_eq (a : Fin 16) {x : ℝ} (hx : x ∈ Set.Ioo ((a.val:ℝ)/16) ((a.val+1)/16)) :
    bin x = a := by
  have h : ⌊16*x⌋₊ = a.val := by
    have h1 := hx.1
    have h2 := hx.2
    rw [Nat.floor_eq_iff (by have : (0:ℝ) ≤ a.val := by positivity
                             linarith)]
    constructor <;> linarith
  apply Fin.ext
  simp only [bin,h]
  have := a.isLt
  omega

theorem loss_nonneg (a : Motion) (x : ℂ) (r : ℝ) : 0 ≤ lossFraction a x r :=
  integral_nonneg fun _ => by dsimp only; split <;> norm_num

theorem loss_le (a : Motion) (x : ℂ) (r : ℝ) : lossFraction a x r ≤ 1 := by
  have h := integral_mono (Integrable.of_bound (hit_meas a x r).aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by split <;> simp)) (integrable_const (μ := rot) (1:ℝ))
    (fun θ => by dsimp only; split <;> norm_num)
  rwa [integral_const,probReal_univ,one_smul] at h

theorem loss_good (a : Motion) (r : ℝ) : Good2 (fun v s => lossFraction a (point (v/2) s) r) := by
  refine ⟨?_,1,fun p => ?_⟩
  · have hp : Measurable fun q : (ℝ × ℝ) × ℝ => (point (q.1.1/2) q.1.2,q.2) :=
      (point_meas.comp measurable_fst).prodMk measurable_snd
    have h0 : MeasurableSet {y : ℂ | Served a 0 y} := by
      simp only [Served,moved_zero,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) measurable_const
    have h1 : MeasurableSet {p : ℂ × ℝ | Served a 0 (trial p.1 r p.2)} := by
      have h := (trial_meas r) h0
      exact h
    have h2 : MeasurableSet {p : ℂ × ℝ | Served a (tau a p.1) (trial p.1 r p.2)} := by
      have h := (measurable_fst.prodMk (trial_meas r)) (served_meas a)
      exact h
    have hm : Measurable fun p : ℂ × ℝ => (if Served a 0 (trial p.1 r p.2) ∧
        ¬ Served a (tau a p.1) (trial p.1 r p.2) then (1 : ℝ) else 0) :=
      Measurable.ite (h1.inter h2.compl) measurable_const measurable_const
    have h := hm.comp hp
    exact (h.stronglyMeasurable.integral_prod_right' (ν := rot)).measurable
  · rw [Real.norm_of_nonneg (loss_nonneg _ _ _)]
    exact loss_le _ _ _

attribute [local irreducible] lossFraction nodeLoss

/-- The integrand of `D_formula` in the coordinates (v,s). -/
def cellLoss (r v s : ℝ) : ℝ := weightedFraction (bin v,bin s) (point (v/2) s) r

theorem fraction_range (c : Cell) (x : ℂ) (r : ℝ) :
    0 ≤ weightedFraction c x r ∧ weightedFraction c x r ≤ 8 := by
  let m := policy c.1 c.2
  have hl := loss_nonneg m.left x r
  have hr := loss_nonneg m.right x r
  have hl' := loss_le m.left x r
  have hr' := loss_le m.right x r
  obtain ⟨h0,h1⟩ := m.unit
  obtain ⟨w0,w1⟩ := wc_range c
  have lo : 0 ≤ m.weight * lossFraction m.left x r + (1-m.weight) * lossFraction m.right x r :=
    add_nonneg (mul_nonneg h0 hl) (mul_nonneg (sub_nonneg.mpr h1) hr)
  have hi : m.weight * lossFraction m.left x r + (1-m.weight) * lossFraction m.right x r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hl' h0
    have := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr h1)
    linarith
  change 0 ≤ wc c * _ ∧ wc c * _ ≤ 8
  refine ⟨mul_nonneg w0 lo,(mul_le_mul w1 hi lo (by norm_num)).trans (by norm_num)⟩

theorem cellLoss_good (r : ℝ) : Good2 (cellLoss r) := by
  refine ⟨?_,8,fun p => ?_⟩
  · have hk : Measurable fun p : ℝ × ℝ => (bin p.1,bin p.2) :=
      (bin_meas.comp measurable_fst).prodMk (bin_meas.comp measurable_snd)
    exact lookup_meas (fun p : ℝ × ℝ => (bin p.1,bin p.2)) hk
      (fun c p => weightedFraction c (point (p.1/2) p.2) r) fun c =>
        measurable_const.mul ((measurable_const.mul (loss_good _ r).meas).add
          (measurable_const.mul (loss_good _ r).meas))
  · obtain ⟨h,g⟩ := fraction_range (bin p.1,bin p.2) (point (p.1/2) p.2) r
    exact (Real.norm_of_nonneg h).trans_le g

theorem D_box (r : ℝ) : D r = 240*√3*boxInt (cellLoss r) 0 1 0 1 := by
  rw [D_formula,boxInt]
  simp_rw [mul_assoc (√3)]
  rw [integral_const_mul,mul_assoc]
  rfl

/-- Reduction of the radial cost to the losses of single nodes on the policy cells.
`N a b m` may be any finite set containing the nodes that can contribute. -/
theorem D_le_boxes {r : ℝ} (hr : 0 ≤ r) (N : Fin 16 → Fin 16 → Motion → Finset Node)
    (hN : ∀ a b m, m = (policy a b).left ∨ m = (policy a b).right → ∀ i, nodeVel m i ≠ 0 →
      ∀ v ∈ Set.Icc ((a.val:ℝ)/16) ((a.val+1)/16), ∀ s ∈ Set.Icc ((b.val:ℝ)/16) ((b.val+1)/16),
        |‖nodePt i - swapXY (point (v/2) s)‖ - r| < 1 → i ∈ N a b m) :
    D r ≤ ∑ a : Fin 16, ∑ b : Fin 16, 240*√3*wc (a,b) *
      ((policy a b).weight * ∑ i ∈ N a b (policy a b).left,
          boxInt (fun v s => nodeLoss (policy a b).left i v s r)
            (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16) +
        (1-(policy a b).weight) * ∑ i ∈ N a b (policy a b).right,
          boxInt (fun v s => nodeLoss (policy a b).right i v s r)
            (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16)) := by
  have grid := boxInt_grid (cellLoss_good r) 16 16 (by norm_num) (by norm_num)
  rw [Finset.sum_range] at grid
  simp_rw [Finset.sum_range] at grid
  push_cast at grid
  rw [D_box,grid,mul_sum]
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
  have h0 : 0 ≤ v0 := by unfold v0; positivity
  have h1 : v1 ≤ 1 := by unfold v1; linarith
  have sumGood (e : Motion) (t : Finset Node) :
      Good2 (fun v s => ∑ i ∈ t, nodeLoss e i v s r) := Good2.sum fun i => nodeLoss_good e i r
  have hG : Good2 (fun v s => wc (a,b) *
      (m.weight * (∑ i ∈ N a b m.left, nodeLoss m.left i v s r) +
      (1-m.weight) * ∑ i ∈ N a b m.right, nodeLoss m.right i v s r)) :=
    (((sumGood _ _).cmul _).add ((sumGood _ _).cmul _)).cmul _
  have key := boxInt_mono (s0 := s0) (s1 := s1) (cellLoss_good r) hG h0 h1 (fun v hv s hs => by
    have hc : cellLoss r v s = wc (a,b) * (m.weight * lossFraction m.left (point (v/2) s) r +
        (1-m.weight) * lossFraction m.right (point (v/2) s) r) := by
      rw [cellLoss,box_bin_eq a hv,box_bin_eq b hs]; rfl
    rw [hc]
    have hv' := Set.Ioo_subset_Icc_self hv
    have hs' := Set.Ioo_subset_Icc_self hs
    apply mul_le_mul_of_nonneg_left _ (wc_range _).1
    exact add_le_add
      (mul_le_mul_of_nonneg_left (lossFraction_le hr _ fun i hi hd =>
        hN a b _ (Or.inl rfl) i hi v hv' s hs' hd) m.unit.1)
      (mul_le_mul_of_nonneg_left (lossFraction_le hr _ fun i hi hd =>
        hN a b _ (Or.inr rfl) i hi v hv' s hs' hd) (sub_nonneg.mpr m.unit.2)))
  rw [boxInt_cmul,boxInt_add ((sumGood _ _).cmul _) ((sumGood _ _).cmul _),boxInt_cmul,boxInt_cmul,
    boxInt_sum (fun i => nodeLoss_good _ i r),boxInt_sum (fun i => nodeLoss_good _ i r)] at key
  exact key

/-! ## Corner bound

`corner3 F` interpolates the eight corner values of `F` on [-1,1]^3. -/

def corner3 (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (1-z)/2 * ((1-x)/2 * ((1-y)/2 * F (-1) (-1) (-1) + (1+y)/2 * F (-1) 1 (-1)) +
    (1+x)/2 * ((1-y)/2 * F 1 (-1) (-1) + (1+y)/2 * F 1 1 (-1))) +
  (1+z)/2 * ((1-x)/2 * ((1-y)/2 * F (-1) (-1) 1 + (1+y)/2 * F (-1) 1 1) +
    (1+x)/2 * ((1-y)/2 * F 1 (-1) 1 + (1+y)/2 * F 1 1 1))

/-- `F` is nonnegative and lies below the interpolation of its corner values. -/
structure CornerBound (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  nn : ∀ x y z, 0 ≤ F x y z
  le : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, ∀ z ∈ Set.Icc (-1:ℝ) 1,
    F x y z ≤ corner3 F x y z

theorem corner3_mono {F G : ℝ → ℝ → ℝ → ℝ} (h : ∀ x y z, F x y z ≤ G x y z) {x y z : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hy : y ∈ Set.Icc (-1:ℝ) 1) (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    corner3 F x y z ≤ corner3 G x y z := by
  have x0 : 0 ≤ (1-x)/2 := by linarith [hx.2]
  have x1 : 0 ≤ (1+x)/2 := by linarith [hx.1]
  have y0 : 0 ≤ (1-y)/2 := by linarith [hy.2]
  have y1 : 0 ≤ (1+y)/2 := by linarith [hy.1]
  have z0 : 0 ≤ (1-z)/2 := by linarith [hz.2]
  have z1 : 0 ≤ (1+z)/2 := by linarith [hz.1]
  unfold corner3
  gcongr <;> apply h

theorem CornerBound.pos (c a b e : ℝ) :
    CornerBound (fun x y z => max 0 (c + a*x + b*y + e*z)) := by
  refine ⟨fun _ _ _ => le_max_left _ _,fun x hx y hy z hz => max_le ?_ ?_⟩
  · refine le_trans (le_of_eq ?_) (corner3_mono (F := fun _ _ _ => 0)
      (fun _ _ _ => le_max_left _ _) hx hy hz)
    simp [corner3]
  · refine le_trans (le_of_eq ?_) (corner3_mono (F := fun x y z => c + a*x + b*y + e*z)
      (fun _ _ _ => le_max_right _ _) hx hy hz)
    unfold corner3; ring

theorem CornerBound.zero : CornerBound (fun _ _ _ => 0) :=
  ⟨fun _ _ _ => le_rfl,fun _ _ _ _ _ _ => by simp [corner3]⟩

theorem CornerBound.const {c : ℝ} (hc : 0 ≤ c) : CornerBound (fun _ _ _ => c) :=
  ⟨fun _ _ _ => hc,fun _ _ _ _ _ _ => by unfold corner3; linarith⟩

theorem CornerBound.add {F G : ℝ → ℝ → ℝ → ℝ} (hF : CornerBound F) (hG : CornerBound G) :
    CornerBound (fun x y z => F x y z + G x y z) := by
  refine ⟨fun _ _ _ => add_nonneg (hF.nn _ _ _) (hG.nn _ _ _),fun x hx y hy z hz => ?_⟩
  refine (add_le_add (hF.le x hx y hy z hz) (hG.le x hx y hy z hz)).trans (le_of_eq ?_)
  unfold corner3; ring

theorem CornerBound.finset {ι : Type} (t : Finset ι) {F : ι → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ i, CornerBound (F i)) : CornerBound (fun x y z => ∑ i ∈ t, F i x y z) := by
  induction t using Finset.induction_on with
  | empty => simpa using CornerBound.zero
  | insert i t hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem CornerBound.list {ι : Type} (l : List ι) {F : ι → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ i, CornerBound (F i)) :
    CornerBound (fun x y z => (l.map fun i => F i x y z).sum) := by
  induction l with
  | nil => simpa using CornerBound.zero
  | cons i l ih => simpa only [List.map_cons,List.sum_cons] using (h i).add ih

/-- Contribution of one face in the radial direction. `L` and `R` bound the width
at the two ends of the v-interval. -/
def face (F : ℝ → ℝ → ℝ → ℝ) (L R z : ℝ) : ℝ :=
  (2*L+R)/12 * (F (-1) (-1) z + F (-1) 1 z) + (L+2*R)/12 * (F 1 (-1) z + F 1 1 z)

theorem chord_concave {a b t : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*chord a + t*chord b ≤ chord ((1-t)*a + t*b) := by
  have h1 := chord_sq ha
  have h2 := chord_sq hb
  apply Real.le_sqrt_of_sq_le
  have h := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have key : ((1-t)*chord a + t*chord b)^2 + t*(1-t)*((chord a - chord b)^2 + (a-b)^2) =
      1 - ((1-t)*a + t*b)^2 := by
    linear_combination ((1-t)^2 + t*(1-t))*h1 + (t^2 + t*(1-t))*h2
  rw [← key]
  exact le_add_of_nonneg_right (mul_nonneg h (by positivity))

theorem width_secant {v0 v1 t : ℝ} (h0 : 0 ≤ v0) (h1 : v0 ≤ v1) (h2 : v1 ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    widthAt ((v0 + (v1-v0)*t)/2) ≤ (1-t)*widthAt (v0/2) + t*widthAt (v1/2) := by
  have h := chord_concave (a := v0/2) (b := v1/2) ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ ht
  rw [show (v0 + (v1-v0)*t)/2 = (1-t)*(v0/2) + t*(v1/2) by ring]
  unfold widthAt edge
  have e : (2 - ((1-t)*(v0/2) + t*(v1/2)))/√3 =
      (1-t)*((2-v0/2)/√3) + t*((2-v1/2)/√3) := by ring
  rw [e]
  linarith only [h]

theorem quad_integral (a b c : ℝ) :
    (∫ t in (0:ℝ)..1, (a + b*t + c*t^2)) = a + b/2 + c/3 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => a*t + b*t^2/2 + c*t^3/3) (a + b*t + c*t^2) t := by
    have h := (((hasDerivAt_id' t).const_mul a).add
      (((hasDerivAt_pow 2 t).const_mul b).div_const 2)).add
      (((hasDerivAt_pow 3 t).const_mul c).div_const 3)
    convert h using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => a + b*t + c*t^2).intervalIntegrable _ _)]
  norm_num

/-- A box integral on the unit square. -/
theorem boxInt_unit (g : ℝ → ℝ → ℝ) {v0 v1 s0 s1 : ℝ} (hv : v0 ≤ v1) (hs : s0 ≤ s1) :
    boxInt g v0 v1 s0 s1 = (v1-v0)*(s1-s0) * ∫ t in (0:ℝ)..1, widthAt ((v0+(v1-v0)*t)/2) *
      ∫ u in (0:ℝ)..1, g (v0+(v1-v0)*t) (s0+(s1-s0)*u) := by
  have hi (v : ℝ) : (∫ s in s0..s1, g v s) = (s1-s0) * ∫ u in (0:ℝ)..1, g v (s0+(s1-s0)*u) := by
    rw [intervalIntegral.mul_integral_comp_add_mul]
    congr 1 <;> ring
  have ho := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1)
    (f := fun v => widthAt (v/2) * ∫ u in (0:ℝ)..1, g v (s0+(s1-s0)*u)) (v1-v0) v0
  rw [show v0+(v1-v0)*0 = v0 by ring,show v0+(v1-v0)*1 = v1 by ring] at ho
  rw [boxInt_interval hv hs]
  simp_rw [hi,mul_left_comm (widthAt _)]
  rw [intervalIntegral.integral_const_mul,← ho]
  ring

/-- The box estimate of the checker. The bound is affine in the radial coordinate `z`. -/
theorem boxInt_corner {g : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {v0 v1 s0 s1 L R z : ℝ}
    (hg : Good2 g) (hF : CornerBound F) (h0 : 0 ≤ v0) (hv : v0 ≤ v1) (h1 : v1 ≤ 1) (hs : s0 ≤ s1)
    (hL : widthAt (v0/2) ≤ L) (hR : widthAt (v1/2) ≤ R) (hz : z ∈ Set.Icc (-1:ℝ) 1)
    (hle : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1,
      g ((v0+v1)/2 + (v1-v0)/2*x) ((s0+s1)/2 + (s1-s0)/2*y) ≤ F x y z) :
    boxInt g v0 v1 s0 s1 ≤
      (v1-v0)*(s1-s0)*((1-z)/2 * face F L R (-1) + (1+z)/2 * face F L R 1) := by
  have L0 : 0 ≤ L := (width_nonneg ⟨h0,hv.trans h1⟩).trans hL
  have R0 : 0 ≤ R := (width_nonneg ⟨h0.trans hv,h1⟩).trans hR
  have z0 : 0 ≤ (1-z)/2 := by linarith [hz.2]
  have z1 : 0 ≤ (1+z)/2 := by linarith [hz.1]
  -- radial interpolation at the four vertical edges
  let e := fun x y : ℝ => (1-z)/2 * F x y (-1) + (1+z)/2 * F x y 1
  have he (x y) : 0 ≤ e x y := add_nonneg (mul_nonneg z0 (hF.nn _ _ _)) (mul_nonneg z1 (hF.nn _ _ _))
  let A := fun t : ℝ => (1-t) * e (-1) (-1) + t * e 1 (-1)
  let B := fun t : ℝ => (1-t) * e (-1) 1 + t * e 1 1
  have hg' : Good2 (fun t u => g (v0+(v1-v0)*t) (s0+(s1-s0)*u)) :=
    BM.comp hg (t := fun p : ℝ × ℝ => (v0+(v1-v0)*p.1,s0+(s1-s0)*p.2)) (by fun_prop)
  have hunit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 2*t-1 ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have inner (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (∫ u in (0:ℝ)..1, g (v0+(v1-v0)*t) (s0+(s1-s0)*u)) ≤ (A t + B t)/2 := by
    have hq := quad_integral (A t) (B t - A t) 0
    have hle' := intervalIntegral.integral_mono_on zero_le_one (hg'.interval_s t 0 1)
      ((by fun_prop : Continuous fun u : ℝ => A t + (B t - A t)*u + 0*u^2).intervalIntegrable 0 1)
      (fun u hu => by
        have h := (hle _ (hunit ht) _ (hunit hu)).trans (hF.le _ (hunit ht) _ (hunit hu) z hz)
        rw [show (v0+v1)/2 + (v1-v0)/2*(2*t-1) = v0+(v1-v0)*t by ring,
          show (s0+s1)/2 + (s1-s0)/2*(2*u-1) = s0+(s1-s0)*u by ring] at h
        refine h.trans (le_of_eq ?_)
        simp only [corner3,A,B,e]; ring)
    rw [hq] at hle'
    linarith only [hle']
  have hAB (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ (A t + B t)/2 := by
    have := sub_nonneg.mpr ht.2
    have := ht.1
    have h1 := he (-1) (-1)
    have h2 := he 1 (-1)
    have h3 := he (-1) 1
    have h4 := he 1 1
    simp only [A,B]
    positivity
  let p := (e (-1) (-1) + e (-1) 1)/2
  let q := (e 1 (-1) + e 1 1)/2
  have outer : (∫ t in (0:ℝ)..1, widthAt ((v0+(v1-v0)*t)/2) *
      ∫ u in (0:ℝ)..1, g (v0+(v1-v0)*t) (s0+(s1-s0)*u)) ≤
      L*p + (L*(q-p)+(R-L)*p)/2 + (R-L)*(q-p)/3 := by
    rw [← quad_integral]
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ => L*p + (L*(q-p)+(R-L)*p)*t +
        (R-L)*(q-p)*t^2).intervalIntegrable 0 1) fun t ht => ?_
    · obtain ⟨C,hC⟩ := (hg'.inner 0 1).bd
      have hm := (hg'.inner 0 1).meas
      have hc : Continuous fun t : ℝ => widthAt ((v0+(v1-v0)*t)/2) :=
        width_cont.comp (by fun_prop : Continuous fun t : ℝ => v0+(v1-v0)*t)
      simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ)),← integral_Icc_eq_integral_Ioc]
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mul_bdd
        hm.aestronglyMeasurable (Eventually.of_forall hC)
    · have mt := sub_nonneg.mpr ht.2
      have hw := (width_secant h0 hv h1 ht).trans (add_le_add
        (mul_le_mul_of_nonneg_left hL mt) (mul_le_mul_of_nonneg_left hR ht.1))
      have hw0 : 0 ≤ widthAt ((v0+(v1-v0)*t)/2) := width_nonneg
        ⟨add_nonneg h0 (mul_nonneg (sub_nonneg.mpr hv) ht.1),by
          have := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hv); linarith⟩
      refine (mul_le_mul_of_nonneg_left (inner t ht) hw0).trans
        ((mul_le_mul_of_nonneg_right hw (hAB t ht)).trans (le_of_eq ?_))
      simp only [A,B,p,q]; ring
  rw [boxInt_unit g hv hs]
  refine (mul_le_mul_of_nonneg_left outer
    (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hs))).trans (le_of_eq ?_)
  simp only [p,q,e,face]; ring

/-! ## Small distances -/

theorem served_near {a : Motion} {v s r : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) (1/500)) {θ : ℝ} (h : Served a 0 (trial (point (v/2) s) r θ)) :
    s*widthAt (v/2) ≤ 6/5*r := by
  let x := point (v/2) s
  have hy : v/2 ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨hc,hl,_,hw,_⟩ := chord_facts hy
  have hx : x ∈ sector := (coordinates _ _ hy hs).1
  let w := swapXY (trial x r θ)
  have hw' : swapXY w = trial x r θ := rfl
  have hd : d w < 1 := by
    have e := (initial_hit a w).mpr (by rw [hw']; exact h)
    rw [H_eq] at e
    by_contra! g
    rw [ite_eq_left g] at e; norm_num at e
  have hdist : dist x w = r := by
    have e : dist (swapXY x) (trial x r θ) = r := by
      rw [trial,dist_self_add_right,norm_smul,u_norm,mul_one,Real.norm_of_nonneg hr.1]
    rwa [← hw',swap_iso.dist_eq] at e
  have hlt : ‖x‖ < 1+r := by
    have e : d x ≤ d w + dist x w := infDist_le_infDist_add_dist
    rw [show d x = ‖x‖ from hx.1.1,hdist] at e
    linarith
  have hn : ‖x‖^2 = (v/2)^2 + (chord (v/2) + s*widthAt (v/2))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]; rfl
  have hq : ‖x‖^2 < (1+r)^2 := by
    have := norm_nonneg x
    nlinarith
  have k := mul_nonneg hs.1 hw
  have h3 := root_bounds.1
  have h4 : 173/100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h5 : √3 * (s*widthAt (v/2)) ≤ 2*chord (v/2)*(s*widthAt (v/2)) :=
    mul_le_mul_of_nonneg_right (by linarith) k
  have h6 : 173/100*(s*widthAt (v/2)) ≤ √3*(s*widthAt (v/2)) := mul_le_mul_of_nonneg_right h4 k
  have h7 : r*r ≤ r*(1/500) := mul_le_mul_of_nonneg_left hr.2 hr.1
  nlinarith [sq_nonneg (s*widthAt (v/2))]

theorem strip {w κ : ℝ} (hw : 0 ≤ w) (hκ : 0 ≤ κ) :
    w * (∫ s in Set.Icc (0:ℝ) 1, if s*w ≤ κ then (1:ℝ) else 0) ≤ κ := by
  rcases hw.eq_or_lt with h | h
  · rw [← h,zero_mul]; exact hκ
  have e : (fun s : ℝ => if s*w ≤ κ then (1:ℝ) else 0) = (Set.Iic (κ/w)).indicator 1 := by
    funext s
    simp only [Set.indicator,Set.mem_Iic,le_div_iff₀ h,Pi.one_apply]
  rw [e,integral_indicator_one measurableSet_Iic,measureReal_restrict_apply measurableSet_Iic]
  have hle : volume.real (Set.Iic (κ/w) ∩ Set.Icc 0 1) ≤ volume.real (Set.Icc 0 (κ/w)) :=
    measureReal_mono (fun s hs => ⟨hs.2.1,hs.1⟩) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc_of_le (div_nonneg hκ hw),sub_zero] at hle
  calc _ ≤ w*(κ/w) := mul_le_mul_of_nonneg_left hle hw
    _ = κ := mul_div_cancel₀ _ h.ne'

/-- The elementary estimate for short distances. -/
theorem D_small {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/500)) : D r ≤ 4000*r := by
  let h := fun v s : ℝ => 8 * (if s*widthAt (v/2) ≤ 6/5*r then (1:ℝ) else 0)
  have hκ : 0 ≤ 6/5*r := mul_nonneg (by norm_num) hr.1
  have hh : Good2 h := by
    apply Good2.cmul
    refine ⟨Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const,
      1,fun p => by dsimp only; split <;> simp⟩
    exact measurable_snd.mul (width_cont.measurable.comp measurable_fst)
  have hle := boxInt_mono (s0 := 0) (s1 := 1) (cellLoss_good r) hh le_rfl le_rfl
    (fun v hv s hs => by
      have hv' := Set.Ioo_subset_Icc_self hv
      have hs' := Set.Ioo_subset_Icc_self hs
      dsimp only [h]
      split
      · rw [mul_one]; exact (fraction_range _ _ _).2
      · rename_i hn
        have z (a : Motion) : lossFraction a (point (v/2) s) r = 0 := by
          unfold lossFraction
          have e (θ : ℝ) : ¬ Served a 0 (trial (point (v/2) s) r θ) :=
            fun hS => hn (served_near hv' hs' hr hS)
          simp only [e,false_and,ite_false,integral_zero]
        simp [cellLoss,weightedFraction,blend,z])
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
  rw [D_box]
  calc _ ≤ 240*√3*(8*(6/5*r)) := mul_le_mul_of_nonneg_left (hle.trans hb) (by positivity)
    _ ≤ 240*(1733/1000)*(8*(6/5*r)) := by gcongr
    _ ≤ 4000*r := by nlinarith [hr.1]

end Sixteen
