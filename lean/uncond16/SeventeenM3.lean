import Universal
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Seventeen sites and disjoint open unit disks

Complex coordinates have the original orientation except in the moving packing,
where the axes are interchanged. Strict hits and weak separation are used throughout.
The external inputs to the reduction are listed at the end of this file.

* `Marked.cover`, `sixteen` and `minimal17` reduce to seventeen distinct sites.
* `Projection.diameter` and `marked_midpoint` give both strict distance cuts.
* `checked` and `edges` verify the 110 fields on the entire lattice.
* `operator_bound` combines the two Fourier inequalities.
* `pose_I`, `expectation_I` and `triangle_II` give the base triangle profile.
* `star_identity`, `anchor_nonneg` and `placements` justify the two additions.
* `obstruction` and `negative` give incompatible signs for the same average.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Seventeen

/-! ## Localization and indexed configurations -/

abbrev Site := Fin 17
abbrev Sites := Site → ℂ

def Bad (p : Sites) := ¬ Coverable (univ.image p)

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
def H (x : ℂ) := mark DiskCover.Loss.Geometry.D x
theorem H_eq (x : ℂ) : H x = if 1 ≤ d x then 1 else 0 := by
  rw [H,mark_val]; rfl

theorem H_add (g : lattice) (x : ℂ) : H (g+x) = H x := by rw [H_eq,H_eq,d_add]

def countMiss (p : Sites) : ℝ := ∑ i, H (p i)

theorem H_binary (x : ℂ) : H x = 0 ∨ H x = 1 := by rw [H_eq]; split <;> simp

theorem H_nonneg (x : ℂ) : 0 ≤ H x := mark_nn _ _

theorem Bad.lower {p : Sites} (hp : Bad p) : 1 ≤ countMiss p := by
  obtain ⟨i,hi⟩ := hp.miss
  have he : H (p i) = 1 := by rw [H_eq,ite_eq_left hi]
  exact he.ge.trans (single_le_sum (f := fun j => H (p j)) (fun _ _ => H_nonneg _) (mem_univ i))

/-! ## The one-site translation test (cap.txt)

The scalar tile bound concerns a single point. Summing it does not assume
independence, and every translated configuration still misses a site. -/

set_option maxRecDepth 4096 in
def tiles : Fin 362 → ℕ × ℕ × ℕ :=
  ![(28, 0, 1333422), (28, 2, 573251), (29, 1, 2821586), (30, 0, 1994860), (30, 2, 1490943),
    (31, 1, 1292302), (34, 0, 342979), (42, 0, 1002034), (42, 2, 374451), (43, 1, 827156),
    (44, 0, 534966), (44, 2, 1029761), (45, 1, 4468133), (45, 3, 1154980), (46, 0, 497848),
    (46, 2, 1111140), (47, 1, 888324), (47, 3, 957545), (48, 0, 1728989), (48, 2, 6168544),
    (48, 4, 1370004), (49, 1, 3112116), (49, 3, 1848527), (50, 0, 4212748), (50, 2, 3713231),
    (50, 4, 1374323), (51, 1, 8679736), (51, 3, 2464785), (52, 0, 2387350), (52, 2, 9362205),
    (52, 4, 1570929), (53, 1, 14002088), (53, 3, 11988997), (53, 5, 1248307), (54, 0, 3897094),
    (54, 2, 5986347), (54, 4, 505642), (54, 8, 816351), (55, 1, 5100762), (55, 3, 2616276),
    (55, 5, 566982), (55, 7, 2361629), (55, 9, 675303), (56, 0, 491536), (56, 2, 2867589),
    (56, 8, 1319125), (57, 1, 5154213), (57, 3, 4169298), (57, 7, 927911), (57, 11, 1205257),
    (58, 2, 4200266), (58, 6, 67027), (58, 12, 2679416), (58, 14, 2897495), (59, 1, 5449740),
    (59, 3, 2234153), (59, 7, 3603112), (59, 9, 5402801), (59, 11, 281598), (59, 13, 2073723),
    (59, 15, 515970), (60, 0, 2200278), (60, 2, 4486724), (60, 4, 4860841), (60, 8, 93669),
    (60, 14, 3425778), (60, 16, 1540670), (61, 1, 4364103), (61, 3, 1952097), (61, 5, 1096684),
    (61, 9, 44252), (61, 11, 5869866), (61, 13, 2688994), (61, 15, 534901), (61, 21, 2254035),
    (62, 2, 4193208), (62, 4, 3753927), (62, 6, 2163325), (62, 10, 1279191), (62, 12, 3452148),
    (62, 14, 2396944), (62, 18, 2260434), (62, 20, 929220), (62, 22, 1627743), (63, 1, 3456765),
    (63, 3, 4746413), (63, 5, 2779420), (63, 11, 4004313), (63, 13, 818808), (63, 15, 1875638),
    (63, 17, 2932173), (63, 19, 2155255), (63, 21, 1683354), (63, 23, 1962848), (63, 25, 1574414),
    (64, 0, 1251324), (64, 4, 2809908), (64, 6, 3743977), (64, 10, 1154572), (64, 12, 2558379),
    (64, 14, 1121489), (64, 16, 3076574), (64, 18, 5200430), (64, 20, 1313826), (64, 22, 3535996),
    (64, 24, 3469020), (64, 26, 1819603), (64, 28, 865352), (65, 1, 1805866), (65, 3, 3148889),
    (65, 5, 4563394), (65, 7, 2851233), (65, 9, 3151721), (65, 11, 2462582), (65, 13, 1681728),
    (65, 15, 4604411), (65, 17, 2778707), (65, 19, 5355246), (65, 21, 2849328), (65, 23, 5863177),
    (65, 25, 3651770), (65, 27, 3816345), (66, 0, 243786), (66, 2, 684969), (66, 4, 1300073),
    (66, 6, 4227541), (66, 8, 3169358), (66, 10, 3340798), (66, 12, 2301255), (66, 14, 4063094),
    (66, 16, 4115817), (66, 18, 3217023), (66, 20, 1648060), (66, 22, 5282993), (66, 24, 4089559),
    (66, 26, 2154950), (67, 1, 2366977), (67, 3, 2501914), (67, 5, 3994728), (67, 7, 3792469),
    (67, 9, 3467172), (67, 11, 1812642), (67, 13, 680830), (67, 19, 5146151), (67, 21, 4067607),
    (67, 23, 6270029), (67, 25, 1166136), (67, 27, 1242650), (68, 0, 1313362), (68, 4, 3632767),
    (68, 6, 3734387), (68, 8, 2675186), (68, 10, 1531292), (68, 12, 537153), (68, 14, 2131916),
    (68, 20, 4599370), (68, 22, 3554045), (68, 24, 4757386), (68, 26, 1343024), (68, 28, 648881),
    (68, 54, 496447), (68, 56, 580893), (68, 64, 764918), (68, 68, 602075), (69, 3, 2640830),
    (69, 7, 5604343), (69, 9, 6961230), (69, 11, 3542761), (69, 13, 4568878), (69, 19, 3388732),
    (69, 21, 2733974), (69, 23, 3776755), (69, 27, 44252), (69, 57, 739208), (69, 59, 1205822),
    (69, 61, 1928442), (69, 63, 1215730), (69, 65, 1187713), (69, 67, 1099246), (69, 69, 1060573),
    (70, 0, 521175), (70, 6, 2503831), (70, 8, 4620123), (70, 10, 1825693), (70, 12, 5532350),
    (70, 14, 3472011), (70, 20, 3284474), (70, 22, 2663357), (70, 24, 3261941), (70, 26, 2399507),
    (70, 28, 90443), (70, 50, 1958486), (70, 52, 1508670), (70, 56, 2331808), (70, 58, 2600473),
    (70, 60, 1851318), (70, 62, 1705086), (70, 64, 2837912), (70, 66, 844110), (70, 68, 658024),
    (71, 1, 2376022), (71, 3, 24029), (71, 9, 419314), (71, 11, 495346), (71, 13, 3254641),
    (71, 15, 1490794), (71, 21, 2641327), (71, 25, 4558454), (71, 27, 2861004), (71, 33, 412380),
    (71, 49, 1525782), (71, 53, 479049), (71, 55, 1490040), (71, 57, 1113231), (71, 59, 2357797),
    (71, 63, 2782463), (71, 65, 1713027), (71, 67, 1128863), (71, 71, 100972), (72, 2, 1578208),
    (72, 4, 5139678), (72, 6, 577299), (72, 8, 3918197), (72, 10, 3646435), (72, 12, 4528986),
    (72, 14, 6486236), (72, 22, 399800), (72, 24, 5769244), (72, 26, 6786227), (72, 48, 2180928),
    (72, 50, 820192), (72, 52, 1690769), (72, 56, 1330309), (72, 58, 1381701), (72, 60, 432833),
    (72, 62, 1258330), (72, 64, 128037), (72, 66, 926658), (72, 68, 1757755), (72, 72, 1069415),
    (73, 1, 2378543), (73, 3, 8308540), (73, 5, 2115010), (73, 7, 1887739), (73, 9, 6039459),
    (73, 13, 3614864), (73, 15, 1106055), (73, 17, 101366), (73, 19, 1336895), (73, 25, 4826509),
    (73, 27, 4259684), (73, 43, 385330), (73, 47, 2300286), (73, 49, 144766), (73, 51, 656101),
    (73, 53, 1497736), (73, 55, 1668601), (73, 57, 591325), (73, 65, 234914), (73, 71, 1081522),
    (73, 73, 43379), (74, 0, 2118109), (74, 2, 3084130), (74, 4, 3169921), (74, 8, 4797585),
    (74, 10, 2337741), (74, 12, 1134216), (74, 14, 2693002), (74, 16, 4938564), (74, 18, 2048584),
    (74, 26, 1400665), (74, 42, 594780), (74, 44, 1760235), (74, 46, 923402), (74, 48, 787945),
    (74, 52, 820731), (74, 54, 1295632), (74, 64, 889828), (74, 66, 1949732), (74, 70, 652307),
    (75, 1, 2747593), (75, 3, 2819579), (75, 7, 3436496), (75, 11, 4274818), (75, 13, 3967868),
    (75, 15, 4412873), (75, 17, 5158197), (75, 27, 510716), (75, 33, 1044426), (75, 35, 1318694),
    (75, 39, 323273), (75, 43, 2060433), (75, 45, 1287333), (75, 49, 1593450), (75, 51, 493165),
    (75, 55, 221495), (75, 59, 1299641), (75, 61, 852780), (75, 67, 204863), (75, 69, 385907),
    (75, 71, 1125767), (75, 73, 775154), (76, 0, 2718830), (76, 8, 3815351), (76, 10, 3045761),
    (76, 12, 3410793), (76, 14, 4309034), (76, 16, 2494674), (76, 18, 3080594), (76, 26, 404847),
    (76, 30, 1351782), (76, 34, 912456), (76, 36, 2159222), (76, 38, 1617494), (76, 40, 2464676),
    (76, 42, 3097928), (76, 44, 446346), (76, 46, 2404778), (76, 50, 1794781), (76, 54, 709756),
    (76, 56, 1494805), (76, 66, 507640), (76, 70, 1992472), (77, 1, 4740830), (77, 3, 2561908),
    (77, 5, 5541130), (77, 11, 2198739), (77, 13, 841833), (77, 15, 4205894), (77, 17, 3603112),
    (77, 21, 192443), (77, 31, 2842521), (77, 33, 3748449), (77, 35, 3397280), (77, 37, 1776803),
    (77, 39, 2929687), (77, 41, 1299636), (77, 43, 2162421), (77, 47, 1272562), (77, 51, 993394),
    (77, 53, 1318278), (77, 71, 1319213), (77, 75, 1931381), (78, 0, 1518185), (78, 2, 1737679),
    (78, 6, 1103709), (78, 16, 2336840), (78, 18, 355585), (78, 20, 409669), (78, 22, 472065),
    (78, 24, 207084), (78, 26, 606462), (78, 28, 680322), (78, 30, 668909), (78, 32, 2112612),
    (78, 34, 600452), (78, 36, 564432), (78, 38, 1463696), (78, 40, 1260409), (78, 44, 598810),
    (78, 48, 833475), (78, 60, 998225)]

def capOffset (i : Fin 362) (j : Fin 6) (flip : Bool) : ℂ :=
  let t := tiles i
  turn^j.val * (⟨t.1/78, (if flip then -1 else 1) * t.2.1/(78*√3)⟩ : ℂ)

abbrev Tile := Fin 362 × Fin 6 × Bool
def offset (t : Tile) := capOffset t.1 t.2.1 t.2.2
def massTick (t : Tile) : ℝ := (tiles t.1).2.2
def tileSum (f : ℂ → ℝ) := ∑ t : Tile, massTick t * (f (offset t) - 1/17)

def TileBound := ∀ x : ℂ,
  1200000000 * H x + tileSum (fun y => H (y+x)) ≤ 16799054509/17

theorem binary_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ n : ℕ, (∑ i ∈ s, f i) = n := by
  refine ⟨(s.filter (fun i => f i = 1)).card, ?_⟩
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by rcases h i with h|h <;> simp [h]

theorem Bad.upper (ht : TileBound) {p : Sites} (hp : Bad p) : countMiss p ≤ 13 := by
  have aux : 0 ≤ ∑ i, tileSum (fun y => H (y+p i)) := by
    unfold tileSum
    rw [sum_comm]
    apply sum_nonneg
    intro t _
    rw [← mul_sum,sum_sub_distrib]
    apply mul_nonneg (by unfold massTick; positivity)
    simpa [countMiss,Site] using (hp.add (offset t)).lower
  have hi := sum_le_sum (s := univ) (fun i _ => ht (p i))
  rw [sum_add_distrib,← mul_sum] at hi
  have h : countMiss p < 14 := by
    simp only [sum_const,card_univ,Fintype.card_fin,Site,nsmul_eq_mul,Nat.cast_ofNat] at hi
    unfold countMiss
    linarith only [hi,aux]
  obtain ⟨n,hn⟩ := binary_sum univ (fun i => H (p i)) (fun _ => H_binary _)
  unfold countMiss at *
  rw [hn] at h ⊢
  exact_mod_cast (Nat.le_of_lt_succ (show n < 14 by exact_mod_cast h))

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
def mu : ℝ := 17*q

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

/-- Ordered pairs, with all seventeen diagonal terms removed. -/
def pairs (f : Site → Site → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem split_pairs (f : Site → Site → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + pairs f := by
  rw [pairs,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase univ (f i) (mem_univ i)).symm

theorem pairs_const (r : ℝ) : pairs (fun _ _ => r) = 272*r := by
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

def avg (p : Sites) (f : ℝ → ℝ) := pairTotal p f / 272

theorem avg_add (p : Sites) (f g : ℝ → ℝ) :
    avg p (fun r => f r + g r) = avg p f + avg p g := by
  simp only [avg,pairTotal,pairs,sum_add_distrib,add_div]

theorem avg_affine (p : Sites) (a b : ℝ) (f : ℝ → ℝ) :
    avg p (fun r => a + b*f r) = a + b*avg p f := by
  have h := pairs_linear (fun _ _ => a) (fun i j => f (radius p i j)) 1 b
  simp only [one_mul,pairs_const] at h
  rw [avg,pairTotal,h,avg,pairTotal]; ring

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

/-- Sorted zero-based indices in moves.txt, one per distinct active row. -/
def sourceIndex : Fin 110 → ℕ :=
  ![228, 234, 239, 513, 533, 539, 552, 559, 575, 590, 635, 640,
    661, 662, 665, 695, 696, 697, 715, 727, 731, 749, 778, 788,
    811, 815, 880, 906, 908, 910, 913, 915, 916, 918, 920, 943,
    944, 946, 952, 953, 959, 960, 961, 988, 1027, 1044, 1048, 1049,
    1050, 1055, 1056, 1057, 1060, 1061, 1068, 1069, 1092, 1112, 1116, 1123,
    1124, 1136, 1137, 1138, 1139, 1140, 1146, 1147, 1151, 1183, 1216, 1249,
    1310, 1313, 1332, 1333, 1334, 1342, 1344, 1355, 1360, 1362, 1363, 1375,
    1443, 1446, 1449, 1485, 1493, 1494, 1495, 1498, 1511, 1513, 1514, 1519,
    1522, 1526, 1527, 1529, 1563, 1564, 1567, 1572, 1576, 1577, 1578, 1580,
    1594, 1595]

def fields : Fin 110 → ℕ × ℕ :=
  ![(0x474474474474474474474474654834654654834654654654654834654654474654654834654474474474654654834474474474474474474474474474474474474474474474474474474, 0x474474474474474474294294294654654654474654654654474654654654474474474654654474474294474474654474474474474474474474474474474474474474474474474474474),
    (0x474474474474474474474654654834654474834654654474654834654654474654654834654474474654654654834474474474474474474474474474474474474474474474474474474, 0x654474474474474474474474474654654654654654654654474654654654474474474654654474474474474474654474474474474474474474474474474474474474474474474474474),
    (0x474474474474474474474654834834654654834654654654654834654654474654654834654474474654654654834474474474474474474474474474474474474474474474474474474, 0x474474474474474474474474474474654654474654654654474654654654474474474654654474474474474474654474474474474474474474474474474474474474474474474474474),
    (0x384384384474474474474474474744654654744654654654474744654654384474474744654384384474474474744474384384474474474474474384474474474474474474474474474, 0x474474474474474474474474474744744744744744744744474744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x4404404404744744744744747587f88225c67f88226665c67587f85c66664745dc7587f85c64404404745dc7587f85c64404404745dc758792474440474474474474474474474474474, 0x50a4744744744744741ec30c4745148226905148226666904748225f069050a3d45505f069050a50a30c4745f069050a4744741ec3544d050a474474354474474474474474474474474),
    (0x45e45e45e4744744744744746b279e79e5fe79e79e6ea5fe6b279e5fe6ea4745606b279e5fe45e45e4745286b279e5fe45e45e4745286b274047445e474474474474474474474474474, 0x54a47447447447447427e3c047456079e6ea56079e6ea6ea47479e5fe6ea54a3c05125fe6ea54a54a3c04745fe6ea54a47447427e3324bc54a474474332474474474474474474474474),
    (0x4744744744744744744744ec4ec79e7626ea79e7627266ea4ec79e7627264744ec4ec79e7624ec4744ec4ec4ec79e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744384384747267266ea7267267266ea4747267266ea4744744747266ea4744744384384386ea474474474438438474474474474438474474474474474474474474),
    (0x4744744744744744744745645647f872a6857f872a72a6855647f872a6854745645647f872a50e4745645645647f8474474474474474474474474474474474474474474474474474474, 0x47f4744744744744743fc3fc47470873569070872a73569047472a73569047f4744a17356904744743fc3fc3fc6904744744743fc3fc4744744744743fc474474474474474474474474),
    (0x47447447447447447447447472679e7f85fa79e7f86905fa72679e61869047452872679e61849247447452872679e61847447447452872667c474474474474474474474474474474474, 0x56447447447447447435c3c04744ec7f86ea4ec7f86906ea4747f86726ea5643fc5fa6726ea5645463c04746726ea56447447435c41060e564474474410474474474474474474474474),
    (0x4744744744744744744744747807f88225ee7f88226665ee7807f85ee6664745dc7807f85ee4744744745dc7807f85ee4744744745dc780696474474474474474474474474474474474, 0x5164744744744744742f430c4744ec8226904ec8226666904748226186905163fc5a061869051651630c4746186905164744742f445c60051647447445c474474474474474474474474),
    (0x4744744744744744744744744ec79e70347479e7036684744ec79e70366847448d4b079e70366847447448d4b079e70347447447448d4b079e474474474474474474474474474474474, 0x6ea4744744744743fc3c03c04747267856ea7267267856ea4747267856ea6ea4744977856ea6ea4f63c03d93fc6ea6ea4744743c03d93fc6ea4744743d93fc4744744743fc474474474),
    (0x47447447447447447447447451479e74455079e7446ea55051479e5e06ea47451451479e5e050447447447451479e5e047447447447451479e474474474474474474474474474474474, 0x60e4a24744744743842e43563565e07446ea5e07446ea6ea4747445e06ea60e3563565e06ea60e57e3563564606ea60e4a24a22e42e438460e4744742e4384474474474384474474474),
    (0x4744744744744744744744746277f87684ec7f87686e14ec5a07f87686e14746275a07f87686e14744746275a07f87684744744746185a07f8474474474474474474474474474474474, 0x6184744744744743c029430c4746457626906457627176904747627176906184744bf71769061847430c4bf4386906184744742944383c06184744743c03c04744744743c0474474474),
    (0x4744744744744744744744746277f87774ec7f87776f04ec5a07f87776f04746275a07f87686f04744746275a07f87684744744746185a07f8474474474474474474474474474474474, 0x6184744744744743c029430c4746457776906457777176904747767176906184744bf71769061847430c4bf4386906184744742944383c06184744743c03c04744744743c0474474474),
    (0x4744744744744744744744746547f87684ec7f87686f04ec5dc7f87686f04746545dc7f87686f04744746545dc7f87684744744746545dc7f8474474474474474474474474474474474, 0x6184744744744743fc29430c47461871c69061871c70869047471c7086906184744ec70869061847430c4ec4746906184744742944743fc6184744743fc3fc4744744743fc474474474),
    (0x1a41a41a44744744744744744b07447444747447447444744b07444747444744b04b07444741a41a44744744747444741a41a44744744744744741a4474474474474474474474474474, 0x4744744744744744741e01e01e04747447444747447447444747444747444741e01e04747444744741e01e04747444744744741e0474474474474474474474474474474474474474474),
    (0x1a41a41a44744744744744744ce7447444747447447444744ce7444747444744ce4ce7444741a41a44744744747444741a41a44744744744744741a4474474474474474474474474474, 0x4744744744744744741fe1fe1fe4747447444747447447444747444747444741fe1fe4747444744741fe1fe4747444744744741fe474474474474474474474474474474474474474474),
    (0x1d71d71d74744744744744744747447444a77447447444a74747444a77444744744747444a71d71d74744744747444741d71d74744744744744741d7474474474474474474474474474, 0x4744744744744744741d71d71d74a77447444a77447447444747444a77444741d71d74a77444744741d71d74747444744744741d7474474474474474474474474474474474474474474),
    (0x31e31e31e4744744744744744747445ee5ee7445ee5ee5ee4747445ee5ee31e4744747445ee31e31e47447447474447431e31e47447447447447431e474474474474474474474474474, 0x474474474474474474474474474744744744744744744744474744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x3663663664744744744744746ea7f87f85827f87f86905826ea7f85826904745dc6ea7f85823663664745dc6ea7f85823663664745dc6ea677474366474474474474474474474474474, 0x47447447447447447427130c4745827f86905827f86906904747f858269047436647458269047447430c4745826904744744742713d94e74744744743d9474474474474474474474474),
    (0x3b33b33b347447447447447463679e7775a979e7777115a963679e5a97114745dc63679e5a93b33b34744ce63679e5a93b33b34744ce6366654743b3474474474474474474474474474, 0x4f54744744744744743043c041a5827776ea5827777116ea4747775826ea4f53c041a5826ea4f54f53c041a5826ea4f547447430435e4c64f547447435e474474474474474474474474),
    (0x41a41a41a4744744744744746d879e79e5dc79e79e6a25dc6d879e5dc6a247453a6d879e5dc41a41a4745286d879e5dc41a41a4745286d874847441a474474474474474474474474474, 0x5284744744744744742543c047453a79e6ea53a79e6a26ea47479e6246ea5283c055e6246ea5285283c04746246ea5284744742543084b8528474474308474474474474474474474474),
    (0x47447447447447447447451651679e78c6ea79e78c77a6ea51679e78c77a47451651679e78c47447451651651679e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744624624746fc70e6ea6fc70e6fc6ea47470e6fc6ea4744744746fc6ea4744744624624626ea474474474462462474474474474462474474474474474474474474),
    (0x4744744744744744744745645647f87806907f87807086905647f87807084745645647f87804744745645645647f8474474474474474474474474474474474474474474474474474474, 0x4744744744744744743fc3fc4747087806907087807086904747627086904744744747086904744743fc3fc3fc6904744744743fc3fc4744744744743fc474474474474474474474474),
    (0x47447447447447447447447472679e7f85fa79e7f86905fa72679e61869047452872679e61849247447452872679e618474474474528726654474474474474474474474474474474474, 0x5644744744744744743843c04744ec7f86ea4ec7f86906ea4747f86726ea5643fc5fa6726ea5645463c04746726ea564474474384438636564474474438474474474474474474474474),
    (0x47447447447447447447447447474466c54c74466c66c54c47474466c66c47447447474466c59447447447447474466c47447447447447466c474474474474474474474474474474474, 0x66c47447447447447447447447474474474474474474474447474474474466c47447474474466c54c47447447474466c47447447447447466c474474474474474474474474474474474),
    (0x47447447447447447447447450a74474447474474474447450a744744744474474474744744744474474474474744744474474474474474744474474474474474474474474474474474, 0x7444744744744744744744744746ae7447446ae6ae7447444746ae744744744474474744744744474474474474744744474474474474474744474474474474474474474474474474474),
    (0x4744744744744744744744984ce79e70e47479e70e67e4744ce79e70e67e4744984bc79e70e67e4744984984bc79e70e4744744744984bc79e474474474474474474474474474474474, 0x70e47447447447442c3e43e447474477a6ea74474477a6ea47474477a6ea70e47449877a6ea70e5043e43e44086ea70e4744743e440842c70e47447440842c47447447442c474474474),
    (0x47447447447447447447447451279e7444ce79e7446ea4ce51279e7446ea4744ce4ec79e7446ea4744744ce4ec79e7444744744744ce4ec79e474474474474474474474474474474474, 0x6904744744744743de3663c04747007446ea7007007446ea4747007446ea6904744927446ea6904743c041a4386ea6904744743663c03de6904744743c03de4744744743de474474474),
    (0x47447447447447447447447451279e7444ce79e7446ea4ce51279e7446ea4744ce4fb79e7446ea4744744ce4fb79e7444744744744ce4fb79e474474474474474474474474474474474, 0x6904744744744743ed3663c04747007446ea7007007446ea4747007446ea6904744a17446ea6904743c041a4476ea6904744743663c03ed6904744743c03ed4744744743ed474474474),
    (0x47447447447447447447447451279e7444ce79e7446ea4ce51279e7446ea4744ce50779e7446ea4744744ce50779e7444744744744ce50779e474474474474474474474474474474474, 0x6904744744744743f93663c04747007446ea7007007446ea4747007446ea6904744ad7446ea6904743c041a4536ea6904744743663c03f96904744743c03f94744744743f9474474474),
    (0x47447447447447447447447450a79e7004e879e7006ea4e850a79e6216ea47450a50a79e6215ad47447447450a79e62147447447447450a79e474474474474474474474474474474474, 0x6764ca4744744743e234c38d38d6217006ea6217006ea6ea46c7006216ea67638d38d6216ea67653d38d38d4566ea6764ca4ca34c34c3e267647447434c3e24744744743e2474474474),
    (0x47447447447447447447447450a79e7884ce79e7886ea4ce50a79e6366ea47450a50a79e6365dc47447447450a79e63647447447447450a79e474474474474474474474474474474474, 0x6904ce4744744743fc3663a23a26367886ea6367886ea6ea4747886366ea6903a23a26366ea6905283a23a24566ea6904ce4ce3663663fc6904744743663fc4744744743fc474474474),
    (0x47447447447447447447447451979e79e53a79e79e6ea53a51979e5dc6ea47451951979e5dc51647447447451979e5dc47447447447451979e474474474474474474474474474474474, 0x6244bc47447447439f2fa3573575dc79e6ea5dc79e6ea6ea47479e5dc6ea6243573575dc6ea6245823573574656ea6244bc4bc2fa2fa39f6244744742fa39f47447447439f474474474),
    (0x47447447447447447447447452879e74456479e7446ea56452879e5b96ea47452852879e5b94c947447447452879e5b947447447447452879e474474474474474474474474474474474, 0x5fa4b54744744743842d03433435b97446ea5b97446ea6ea4747445b96ea5fa3433435b96ea5fa5a53433434746ea5fa4b54b52d02d03845fa4744742d0384474474474384474474474),
    (0x47447447447447447447447456c7f879e54c7f879e69054c56c7f858269047456c56c7f85824aa47447447456c7f858247447447447456c7f8474474474474474474474474474474474, 0x5b84aa47447447432c2342f62f658279e69058279e69069047479e5826905b82f62f65826905b85822f62f64046905b84aa4aa23423432c5b847447423432c47447447432c474474474),
    (0x4744744744744744744744745707f879e5587f879e6905585707f85786904745705707f85784944744744745707f85784744744744745707f8474474474474474474474474474474474, 0x5ac4a84744744743242282f02f057879e69057879e69069047479e5786905ac2f02f05786905ac58c2f02f04086905ac4a84a82282283245ac474474228324474474474324474474474),
    (0x4744744744744744744744745827f87445077f87446905075827f87446904745285827f87446904744745285827f87444744744745285827f8474474474474474474474474474474474, 0x5fd47447447447438727930c4746ea7536906ea7537446904747537446905fd4744ce7446905fd47430c3c041a6905fd47447427932d3875fd47447432d387474474474387474474474),
    (0x4744744744744744744744745a07f87f85287f87f86905285a07f85a06904745645a07f85a04ec4744744b05a07f85a04744744744b05a07f8474474474474474474474474474474474, 0x5dc4b047447447438425830c3485a07f86905a07f86906904747f85a06905dc30c3485a06905dc56430c3484386905dc4b04b02582943845dc474474294384474474474384474474474),
    (0x4744744744744744744744745a07f87534e07f87536904e05a07f85dc6904745285a07f85dc5704744744ec5a07f85dc4744744744ec5a07f8474474474474474474474474474474474, 0x6244bc4744744743cc2a030c3845dc7536905dc7536906904747535dc69062430c3845dc69062452830c3844386906244bc4bc2a03183cc6244744743183cc4744744743cc474474474),
    (0x4744744744744744744744746247f87f84747f87f87f84746247f87f87f84746246247f87f87f84744746246247f87f84744744746246247f8474474474474474474474474474474474, 0x69047447447447447430c30c4746486906906486906906904746906906906904744bc69069069047430c4bc4bc69069047447430c4bc4bc690474474474474474474474474474474474),
    (0x4744744744744744744744746367f87e64867f87e67d44866247f87e67d44746366247f87e67d44744746366247f87e64744744746366247f8474474474474474474474474474474474, 0x67e4744744744744742fa30c4746366b46906366b46a26904746b46a269067e4744ce6a269067e47430c4ce4bc69067e4744742fa4bc4aa67e474474474474474474474474474474474),
    (0x4744744744744744744744746427f87da4927f87da7bc4926247f87da7bc4746426247f87da7bc4744746426247f87da4744744746426247f8474474474474474474474474474474474, 0x6724744744744744742ee30c47462a6cc69062a6cc6ae6904746cc6ae6906724744da6ae69067247430c4da4bc6906724744742ee4bc49e672474474474474474474474474474474474),
    (0x44d44d44d4744014014015695dc7f86435d07f86436435d05697f86435d044d5dc5697f864344d44d5695dc5697f847444d44d47440147447447444d401401474474474401401474474, 0x50d47447447440140140140147469070369069070370369047470370369050d47447470369049b49b401474401690474474474474401474474474474401401474474474401401474474),
    (0x3ed3ed3ed4744744744744745047446bd6bd7446bd6bd6bd5047446bd6bd3ed4744747446bd3ed3ed4744744747444743ed3ed4744744744744743ed474474474474474474474474474, 0x4744744744744744744744744746b47447446b46b47447444746b4744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x45045045047447447447447479e79e6c160d79e6c16c160d79e79e6c160d45047447479e6c145045047447447479e474450450474474474474474450474474474474474474474474474, 0x52d4744744744744743c03c047447479e6ea47447479e6ea47447479e6ea52d47447479e6ea4794793c03c03c06ea4744744743c03c04744744744743c0474474474474474474474474),
    (0x4744744744744744744744744e07446d86d87446d86d86d84e07446d86d84744744747446d8474474474474474744474474474474474474474474474474474474474474474474474474, 0x4e04744744744744744744744746d87447446d86d87447444746d87447444e04744747447444e04e0474474474744474474474474474474474474474474474474474474474474474474),
    (0x474474474474474474474474504744744744744744744744504744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746b47447446b46b47447444746b4744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x474474474474474474474474512744744744744744744744512744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746a67447446a66a67447444746a6744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x47447447447447447447447452879e6ea63679e6ea6ea63652879e6ea63647447447479e6ea47447447447447479e474474474474474474474474474474474474474474474474474474, 0x5284744744744744743c03c04746ea79e6ea6ea6ea79e6ea4746ea79e6ea52847447479e6ea4744743c03c03c06ea4744744743c03c04744744744743c0474474474474474474474474),
    (0x47447447447447447447449278479e6ea63a79e6ea6ea63a78479e6ea63a47452849279e6ea47447449252849279e474474474474474474474474474474474474474474474474474474, 0x5244744744744744743de3de47448e79a6ea48e48e79a6ea47448e79a6ea52447448e79a6ea4744743de4743de6ea4744744743de3de4744744744743de474474474474474474474474),
    (0x4744744744744744744744dd52879e7396d479e7397396d452879e7396d44744dd4dd79e7394744744dd4dd4dd79e474474474474474474474474474474474474474474474474474474, 0x48a4744744744744744294294746ea74f6ea6ea6ea74f6ea4746ea74f6ea48a47448e74f6ea4744744294294296ea474474474429429474474474474429474474474474474474474474),
    (0x47447447447447447447452852879e7446ea79e7447446ea52879e7446ea47452852879e74447447452852852879e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746ea7446ea6ea6ea7446ea4746ea7446ea4744744ce7446ea4744744744744746ea474474474474474474474474474474474474474474474474474474),
    (0x47447447447447447447452852879e79e6ea79e79e79e6ea52879e79e79e47452852879e79e52847452852852879e474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746ea6ea6ea6ea6ea6ea6ea4746ea6ea6ea4744744746ea6ea4744744744744746ea474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744745555557f86096097f86096096095557f86096094745555557f86094744745555555557f8474474474474474474474474474474474474474474474474474474, 0x4fb4744744744744743ed3ed3ed6906906906906906906903ed6906906904fb3ed3ed6906904fb4fb3ed3ed3ed6904744744743ed3ed4744744744743ed474474474474474474474474),
    (0x4744744744744744744745dc5dc7f86436437f86436436435dc7f86436434745dc5dc7f86434744745dc5dc5dc7f8474474474474474474474474474474474474474474474474474474, 0x4c14744744744744744744744746906906906906906906904746906906904c14744746906904c14c1474474474690474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744744746097446905287446906905286097446906904744744747446905dc474474474474744690474474474474474690474474474474474474474474474474474, 0x6904744744744744744744744745af7447445af5af7447444745af744744690474474744744690528474474474744690474474474474474690474474474474474474474474474474474),
    (0x4744744744744744744744745377446cc4747446cc6cc4745377446cc6cc4744744747446cc6cc4744744744747446cc474474474474474744474474474474474474474474474474474, 0x7444ec4744744744744744744746817447446816817447444746817447447444744747447447444ec4744744747447444ec4ec474474474744474474474474474474474474474474474),
    (0x4744744744744744744744745167446d84747446d86d84745167446d86d84744744747446d86d84744744744747446d8474474474474474744474474474474474474474474474474474, 0x7444e04744744744744744744746a27447446a26a27447444746a27447447444744747447447444e04744744747447444e04e0474474474744474474474474474474474474474474474),
    (0x47447447447447447447447452379e66a47479e65066a47452379e64c66a47450552379e64c64c47447450552379e64c47447447450552379e474474474474474474474474474474474, 0x6ea51247447447446f3c03c04376b26cc6ea6b26b26cc6ea4376b26cc6ea6ea4334516cc6ea6ea5123c045146f6ea6ea5125123c045146f6ea47447445146f47447447446f474474474),
    (0x47447447447447447447447452379e66a47479e65066a47452379e64c66a47450952379e64c64c47447450552379e64c47447447450552379e474474474474474474474474474474474, 0x6ea51247447447446f3c03c04376b26cc6ea6b26b26cc6ea4376b26cc6ea6ea4374516cc6ea6ea5123c045146f6ea6ea5125123c045146f6ea47447445146f47447447446f474474474),
    (0x4744744744744744744744745a07f86124747f86126124745a07f86126124745a05a07f86126124744745a05a07f86124744744745a05a07f8474474474474474474474474474474474, 0x6904f247447447443830c30c4386906906906906906906904386906906906904384386906906904f230c4384386906904f24f230c438438690474474438438474474474438474474474),
    (0x4744744744744744744744745a07f86204747f86206204745a07f86206204745a05a07f86206204744745a05a07f86204744744745a05a07f8474474474474474474474474474474474, 0x6904e447447447443830c30c4386906906906906906906904386906906906904384386906906904e430c4384386906904e44e430c438438690474474438438474474474438474474474),
    (0x4744744744744744744744755a57f86254747f86256254745a57f862062547459f5a57f862062147447559f5a57f862047447447459f5a57f8474474474474474474474474474474474, 0x6914e647447447443e30d30d43768a68a69068a68a68a69043768a68a69069143143768a6906914e630d43743d6906914e64e630d43843e69147447443843e47447447443e474474474),
    (0x4744744744744744744744745c07f86284747f86286284745c07f86206284745c05c07f86206204744745b75c07f86204744744745b75c07f8474474474474474474474474474474474, 0x6904e447447447445830c30c44f68768769068768768769044f68768769069044f44f6876906904e430c44f4586906904e44e430c44f45869047447444f458474474474458474474474),
    (0x4744744744744744744744746417f864c4b87f864c6084b85fd7f864c6084746415fd7f864c6084744746415fd7f864c4744744746415fd7f8474474474474474474474474474474474, 0x64c4744744744744512c830c47462b6d469062b66f6d469047466f6d469064c4744d96d469064c4b830c4d949569064c4744742c849545164c474474451451474474474451474474474),
    (0x47447447447447447447447466c7f87f84747f87f87f847466c7f87f87f847466c66c7f87f87f847447466c66c7f87f847447447466c66c7f8474474474474474474474474474474474, 0x69047447447447447430c30c47460069069060069069069047469069069069047450469069069047430c50450469069047447430c504504690474474474474474474474474474474474),
    (0x4744744744744744744744746767f87f84747f87f87f84746767f87f87f84746766767f87f87f84744746766767f87f84744744746766767f8474474474474474474474474474474474, 0x69047447447447447430c30c4745f66906905f669069069047469069069069047450e69069069047430c50e50e69069047447430c50e50e690474474474474474474474474474474474),
    (0x47447447447447447447447469074469054c74466c69054c69074466c6904745dc69074466c5944744745dc69074466c4744744745dc6906ea4f2474474474474474474474474474474, 0x66c4744744744744743f647447452869074452866c69074447466c69074466c4745dc69074466c54c4745dc69074466c4744743f655e61266c474474474474474474474474474474474),
    (0x4744744744744744744744746727447445467446727445466727446727444745a06727446725a04744745a06727446725a04744745a06726ae5dc474474474474474474474474474474, 0x6724744744744744744384744745466727445465a06727444745a06727446724745a06727446725a04745a06727446725a04744385646366725a0474474474474474474474474474474),
    (0x4744744744744744744744745af7f86904747f86366904745af7f86366904745555af7f86366364744745555af7f86364fb4744745555af7f8636474474474474474474474474474474, 0x6904ce47447447444730c30c3c761066a69061061066a6903c76106366906903933ed63669069055530c3ed4476906905554ce30c3ed4476905554743ed447474474474447474474474),
    (0x4744744744744744744744746cc7f872051b7f872064851b6cc7f87206484745be5827f87206484744745be5827f87205114744745825827f8720474474474474474474474474474474, 0x5e947447447447437326530c4745a07686905a05a07686904745a07686905e94744f27686905e951130c45641a6905e95114742653733735e9511474373373474474474373474474474),
    (0x2b22b22b24744744744744745287446ea5287446cc6ea5285287445286ea4745285287445282b22b24744744747444742b22b24744744744744742b2474474474474474474474474474, 0x4ce47447447447447430c30c30c5286ea7445286cc6ea7444746cc5287444ce30c30c5287444ce4ce30c30c47474447447447430c474474474474474474474474474474474474474474),
    (0x3013013014744744744744745117446ea5557446d86ea5555117445556ea474511511744555301301474474474744474301301474474474474474301474474474474474474474474474, 0x4f04744744744744742f52f52f55286ea7445286d86ea7444746d85287444f02f52f55287444f04f02f52f54747444744744742f5474474474474474474474474474474474474474474),
    (0x3c03c03c047447447447447466379e70e5af79e70e6bd5af66379e5af6bd4745af66379e5af3c03c047452866379e5af3c03c04745286636904743c0474474474474474474474474474, 0x4fb4744744744744742df3c04745af70e6ea5af70e6bd6ea47470e5af6ea4fb3c04745af6ea4fb4fb3c04745af6ea4fb4744742df3934ce4fb474474393474474474474474474474474),
    (0x3d63d63d64744744744744744f27446a66a67446a66a66a64f27446a66a63d64744747446a63d63d64744744747444743d63d64744744744744743d6474474474474474474474474474, 0x4744744744744744744744744746c67447446c66c67447444746c6744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x3de3de3de4744744744744744f27446906907446906906904f27446906903de4744747446903de3de4744744747444743de3de4744744744744743de474474474474474474474474474, 0x4924744744744744744744744746c67447446c66c67447444746c6744744492474474744744492492474474474744474474474474474474474474474474474474474474474474474474),
    (0x47441a41a4744744744744745036ea79e4ce6ea69079e4ce5036ea69079e4744ce4ce6ea69063641a4744744ce6ea69041a41a4744744ce6ea47441a474474474474474474474474474, 0x7444ce47447447447447447447465b76a79e65b65b76a79e47465b69079e74447447469079e74452847447458279e7444ce4ce4744745287444ce474474474474474474474474474474),
    (0x47441a41a4744744744744746126ea7444ce6ea7207444ce6126ea6907444744986126ea69063641a4744746126ea69041a41a4744746126ea47441a474474474474474474474474474, 0x7444ce47447447447447447447454c74479e54c72074479e4747206c679e7444745ee6c679e7445284744746c679e7444ce4ce47447466c7444ce474474474474474474474474474474),
    (0x4744744744744744744744744fb7447447447447447447444fb744744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746bd7447446bd6bd7447444746bd744744474474474744744474474474474474744474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744744a151679e6f364879e6f36f364851679e6f36484744a14a179e6f34744744a14a14a179e474474474474474474474474474474474474474474474474474474, 0x5164744744744744743ed3ed4746fc7956ea6fc6fc7956ea4746fc7956ea5164744987956ea4744743ed3ed3ed6ea4744744743ed3ed4744744744743ed474474474474474474474474),
    (0x4744744744744744744744a551679e6ea64079e6ea6ea64051679e6ea6404744a54a579e6ea4744744a54a54a579e474474474474474474474474474474474474474474474474474474, 0x51e4744744744744743f13f14746fc7946ea6fc6fc7946ea4746fc7946ea51e47449b7946ea4744743f13f13f16ea4744744743f13f14744744744743f1474474474474474474474474),
    (0x4744744744744744744744b051679e6ea63e79e6ea6ea63e51679e6ea63e4744b04b079e6ea4744744b04b04b079e474474474474474474474474474474474474474474474474474474, 0x5204744744744744743fc3fc4746fc7966ea6fc6fc7966ea4746fc7966ea5204744a87966ea4744743fc3fc3fc6ea4744744743fc3fc4744744744743fc474474474474474474474474),
    (0x4744744744744744744745dc6547f87806907f87807086905dc7f87807084746545dc7f87804744745dc6545dc7f8474474474474474474474474474474474474474474474474474474, 0x4744744744744744744744744746187446906187447086904747447086904744744ec7086904744744744ec474690474474474474474474474474474474474474474474474474474474),
    (0x4744744744744744744744744e67446ae5287446906ae5284e67446906ae4744744747446905dc474474474474744690474474474474474690474474474474474474474474474474474, 0x6904744744744744744564564566b47267446b46b47267444566b4726744690456456726744690528456456474744690474474456474474690474474474474474474474474474474474),
    (0x4744744744744744744744746907447445287446ae7445286907446907444745286907446905dc474474474690744690474474474474690690474474474474474474474474474474474, 0x6904744744744744744744744745287447445286ae7447444746ae6907446904745dc690744690528474474690744690474474474474690690474474474474474474474474474474474),
    (0x47447447447447447447447467e74474453a7446ae74453a67e74467e74447453a67e74467e5b847447447467e74467e47447447447467e6c6474474474474474474474474474474474, 0x67e47447447447447442c47447453a74474453a6ae7447444746ae67e74467e4745b867e74467e53a47447467e74467e47447442c42c63667e47447442c474474474474474474474474),
    (0x4744744744744744744744746907446ea5647446ea6ea5646907446546ea4745286907446545644744744746907446544744744744746906ea474474474474474474474474474474474, 0x6544744744744744743de4744745286ea7445286ea6ea7444746ea6907446544745dc6907446545644744746907446544744743de3de5fa6544744743de474474474474474474474474),
    (0x4744744744744744744744744fb7446b44747446b46b44744fb7446b46b44744744747446b46b44744744744747446b4474474474474474744474474474474474474474474474474474, 0x7445044744744744744744744746bd7447446bd6bd7447444746bd744744744474474744744744504474474474744744504504474474474744474474474474474474474474474474474),
    (0x4744744744744744744744745047446b44747446b46b44745047446b46b44744744747446b46b44744744744747446b4474474474474474744474474474474474474474474474474474, 0x7445044744744744744744744746b47447446b46b47447444746b4744744744474474744744744504474474474744744504504474474474744474474474474474474474474474474474),
    (0x47447447447447447447447450a7446b44747446b46b447450a7446b46b44744744747446b46b44744744744747446b4474474474474474744474474474474474474474474474474474, 0x7445044744744744744744744746ae7447446ae6ae7447444746ae744744744474474744744744504474474474744744504504474474474744474474474474474474474474474474474),
    (0x474474474474474474474474504744744474744744744474504744744744474474474744744744474474474474744744474474474474474744474474474474474474474474474474474, 0x7444744744744744744744744746b47447446b46b47447444746b4744744744474474744744744474474474474744744474474474474474744474474474474474474474474474474474),
    (0x4744744744744744744744746367446ea5a67446c66ea5a66367446126ea4745826367446124e0474474474636744612474474474474636744474474474474474474474474474474474, 0x6124744744744744743424744745826ea7445826c66ea7444746c66367446124745286367446125a6474474636744612474474342342504612474474342474474474474474474474474),
    (0x4744744744744744744744746367447445827446db744582636744636744474582636744636528474474474636744636474474474474636744474474474474474474474474474474474, 0x6364744744744744743664744745827447445826db7447444746db636744636474528636744636582474474636744636474474366366528636474474366474474474474474474474474),
    (0x4744744744744744744744746907446ea5827446cc6ea5826907446366ea474528690744636528474474474690744636474474474474690744474474474474474474474474474474474, 0x6364744744744744743664744745286ea7445286cc6ea7444746cc6907446364745dc690744636582474474690744636474474366366582636474474366474474474474474474474474),
    (0x4744744744744744744744746cc79e72e5fa79e72e6905fa6cc79e6186904745466cc79e6184924744745286cc79e6184744744745286cc771474474474474474474474474474474474, 0x5644744744744744742673c047454672e6ea54672e6906ea47472e6186ea5643c05466186ea5645463c04746186ea56447447426731b4bf56447447431b474474474474474474474474),
    (0x4744744744744744744744746dd79e70e5e979e70e6bd5e96dd79e6296bd4745356dd79e6294b44744745286dd79e6294744744745286dd786474474474474474474474474474474474, 0x5754744744744744742633c047453570e6ea53570e6bd6ea47470e6296ea5753c05686296ea5755353c04746296ea5754744742633174cc575474474317474474474474474474474474),
    (0x47447447447447447447447451679e70251079e70266651051679e70266647448c4ec79e70266647447448c4ec79e70247447447448c4ec79e474474474474474474474474474474474, 0x64e47447447447439c3243c04746fc7866ea6fc6fc7866ea4746fc7866ea64e4744d47866ea64e4743c03d84386ea64e47447432433c39c64e47447433c39c47447447439c474474474),
    (0x47447447447447447447447456079e6fe51479e6fe66851456079e6fe6684744924ec79e6fe65e4744744924ec79e6fe4744744744924ec79e474474474474474474474474474474474, 0x64a4744744744743983203c04746b27806ea6b26b27806ea4746b27806ea64a4744ce7806ea64a4743c03de4386ea64a47447432033e39864a47447433e398474474474398474474474),
    (0x47447447447447447447447451679e7264ec79e7266ae4ec51679e7266ae4744b04ec79e7266ae4744744b04ec79e7264744744744b04ec79e474474474474474474474474474474474, 0x6724744744744743c03483c04746fc7626ea6fc6fc7626ea4746fc7626ea6724744b07626ea6724743c03fc4386ea6724744743483843c06724744743843c04744744743c0474474474),
    (0x4744744744744744744744747717f87565e77f87566905e77717f86096904745dc7717f86094964744745dc7717f86094744744745dc7717a5474474474474474474474474474474474, 0x51d4744744744744741ec30c4744fb7566904fb75669069047475660969051d3ed58260969051d4fb30c47460969051d4744741ec3544e951d474474354474474474474474474474474),
    (0x4744744744744744744744747627f87715ee7f87716365ee7627f85fa6364745dc7627f85fa4804744745dc7627f85fa4744744745dc7627aa474474474474474474474474474474474, 0x5164744744744744741e030c47450a77169050a7716366904747715fa6905163de5645fa69051650a30c4745fa6905164744741e03484ce516474474348474474474474474474474474),
    (0x4744744744744744744744747807f87565e77f87566635e77807f86096634745dc7807f86094964744745dc7807f86094744744745dc7807cf474474474474474474474474474474474, 0x51d4744744744744741c230c4744ec7566904ec75666369047475661869051d3fc5a061869051d4fb30c47461869051d4744741c232a4ce51d47447432a474474474474474474474474),
    (0x4744744744744744744744745557f86ea5557f86ea6365555557f86ea6094744fb5557f86ea6094744744fb5557f86ea4744744744fb5557f8474474474474474474474474474474474, 0x5af47447447447430c22b30c4747177716907177447716904747447716905af4744ce7716905af47430c3933ed6905af47447422b2b230c5af4744742b230c47447447430c474474474),
    (0x4744744744744744744744745827f875b5117f875b6955115827f875b6954745165827f87326954744745165827f87324744744745165827f8474474474474474474474474474474474, 0x5f347447447447437d26f30c4746ea7566906ea7447566904747447566905f34744e07566905f347430c3ae41a6905f347447426f31137d5f347447431137d47447447437d474474474),
    (0x4744744744744744744744745827f87655077f87656b15075827f87656b14745285827f87446b14744745285827f87444744744745285827f8474474474474474474474474474474474, 0x5fd47447447447438727930c4746ea7446906ea7007446904747007446905fd4744ce7446905fd47430c3c041a6905fd47447427932d3875fd47447432d387474474474387474474474),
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
  (proj p.1 18 + proj p.2 18 = 1440 ∧ |proj p.1 18 - proj p.2 18| ≤ 480 ∧
    -180 ≤ proj p.1 18 - proj p.2 18) ∧
  (∀ h, bounds p h) ∧ ∀ i j : Fin 13, test p (i.val-6 : ℤ) (j.val-6 : ℤ)

instance (p : ℕ × ℕ) (h : Fin 49) : Decidable (bounds p h) := by unfold bounds; infer_instance
instance (p : ℕ × ℕ) (a b : ℤ) : Decidable (test p a b) := by unfold test; infer_instance
instance (p : ℕ × ℕ) : Decidable (Valid p) := by unfold Valid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem checked : ∀ e, Valid (fields e) := by decide +kernel

abbrev Motion := Fin 110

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
    (originV a).re = 1 ∧ |(originV a).im| ≤ √3/3 ∧ -√3/8 ≤ (originV a).im := by
  obtain ⟨h,g,l⟩ := (checked a).1
  have h' : (proj (fields a).1 18 : ℝ) + proj (fields a).2 18 = 1440 := by exact_mod_cast h
  have g' : |(proj (fields a).1 18 : ℝ) - proj (fields a).2 18| ≤ 480 := by exact_mod_cast g
  have l' : -180 ≤ (proj (fields a).1 18 : ℝ) - proj (fields a).2 18 := by exact_mod_cast l
  simp only [originV,uv,flow]
  refine ⟨?_,?_,?_⟩
  · linarith
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < √3),← sub_div,abs_div]
    norm_num
    linarith [mul_le_mul_of_nonneg_left g' (Real.sqrt_nonneg 3)]
  · linarith [mul_le_mul_of_nonneg_left l' (Real.sqrt_nonneg 3)]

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
  have v₂ : |v.im| ≤ √3/3 := (origin_bounds a).2.1
  have vn : ‖v‖^2 = 1 + v.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,v₁]; ring
  have vn' : ‖v‖^2 ≤ 4/3 := by nlinarith [sq_abs v.im,abs_nonneg v.im,root_sq]
  have xn : ‖x‖^2 ≤ 4/3 := by
    have t := (le_div_iff₀ (by positivity : 0 < √3)).mp hu
    have r := mul_self_le_mul_self (mul_nonneg ((chord_bound _).1.trans hl) (Real.sqrt_nonneg _)) t
    rw [← sq,mul_pow,root_sq] at r
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [hy.1,hy.2]
  have lo : 7/10 < dot (swapXY x) v := by
    simp only [dot,swapXY,v₁]
    have : 43/25 < √3 := by nlinarith [root_sq,root_bounds.1]
    linarith [mul_le_mul_of_nonneg_left (origin_bounds a).2.2 hy.1,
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

abbrev Cell := Fin 16 × Fin 16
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

def Z (f : ℂ → ℝ) (p : Sites) := ∑ i, f (p i)
def S (f : ℂ → ℝ) (p : Sites) := single p * Z f p
theorem other_hits {p : Sites} (hm : countMiss p = 1) {i : Site} (hi : H (p i) = 1)
    {j : Site} (hj : j ≠ i) : H (p j) = 0 := by
  have e := sum_erase_add univ (fun j => H (p j)) (mem_univ i)
  change _ + H (p i) = countMiss p at e
  have l := single_le_sum (f := fun k => H (p k)) (fun _ _ => H_nonneg _)
    (mem_erase.mpr ⟨hj,mem_univ j⟩)
  linarith [H_nonneg (p j)]

def charge (a : Motion) (x y : ℂ) : ℝ :=
  if H y = 0 ∧ ¬ Served a (tau a x) (swapXY y) then 1 else 0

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

theorem repair_failure {p : Sites} (hp : Bad p) (i : Site) (hx : p i ∈ sector)
    (a : Motion) : ∃ j ∈ univ.erase i, ¬Served a (tau a (p i)) (swapXY (p j)) := by
  by_contra! h
  obtain ⟨hn,ht,he,hi⟩ := contact hx a
  obtain ⟨_,_,_,hc⟩ := strict_repair a (fun j => swapXY (p j)) i ⟨hn,ht⟩ he hi
    (fun j hj => h _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact hp.swap hc.coverable

def pivot (p : Sites) (i : Site) (z : Pose) : Sites :=
  fun j => z.2 + u z.1 * (p j-p i)

theorem pivot_self (p : Sites) (i : Site) (z : Pose) : pivot p i z i = z.2 := by
  simp [pivot]

theorem Bad.pivot_bad {p : Sites} (hp : Bad p) (i : Site) (z : Pose) : Bad (pivot p i z) := by
  unfold pivot
  simp only [sub_eq_neg_add]
  exact (((hp.add (-p i)).rotate z.1).add z.2)

theorem pivot_cont (p : Sites) (i j : Site) : Continuous fun z => pivot p i z j :=
  continuous_snd.add ((u_cont.comp continuous_fst).mul continuous_const)

def mirror (p : Sites) : Sites := fun j => conj (p j)

theorem Bad.mirror_bad {p : Sites} (hp : Bad p) : Bad (mirror p) :=
  hp.map Complex.conjLIE.isometry Complex.conjLIE.surjective

theorem angle_flip (f : ℝ → ℝ) : (∫ θ, f θ ∂angles) = ∫ θ, f (-θ) ∂angles := by
  have h : -π ≤ π := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo (f := fun θ => f (-θ)),
    ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_neg, neg_neg]

/-- The inward crossing proved in contact is the first one, even for
a root on the unit circle at time zero. -/
theorem before_contact {x : ℂ} (hx : x ∈ sector) (a : Motion) {t : ℝ} (ht : t < tau a x) :
    1 < ‖swapXY x - t • originV a‖^2 := by
  obtain ⟨_,_,he,hi⟩ := contact hx a
  let v := originV a
  let y := swapXY x - tau a x • v
  have e : ‖swapXY x - t • v‖^2 =
      ‖y‖^2 + (tau a x-t)^2*‖v‖^2 + 2*(tau a x-t)*dot y v := by
    simp only [y,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul,dot]
    ring
  change ‖y‖^2 = 1 at he
  change 0 < dot y v at hi
  change 1 < ‖swapXY x - t • v‖^2
  rw [e,he]
  linarith only [mul_nonneg (sq_nonneg (tau a x-t)) (sq_nonneg ‖v‖),mul_pos (sub_pos.mpr ht) hi]

/-! ## Ordered triples and their marginals -/

abbrev Tri := Site → Site → Site → ℝ
abbrev rest (i j : Site) := (univ.erase i).erase j

def triples (f : Tri) := ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ rest i j, f i j k
def avg3 (f : Tri) := triples f / 4080
def cycleAvg (f : Tri) : Tri := fun i j k => (f i j k + f j k i + f k i j)/3

theorem rest_card {i j : Site} (hj : j ∈ univ.erase i) : (rest i j).card = 15 := by
  rw [rest,card_erase_of_mem hj,card_erase_of_mem (mem_univ i)]
  rfl

theorem swap_sum {α : Type} [DecidableEq α] (s : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, f j i = ∑ i ∈ s, ∑ j ∈ s.erase i, f i j := by
  classical
  have eq (g : α → α → ℝ) :
      ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = (∑ i ∈ s, ∑ j ∈ s, g i j) - ∑ i ∈ s, g i i := by
    rw [eq_sub_iff_add_eq,← sum_add_distrib]
    exact sum_congr rfl fun i hi => sum_erase_add s (g i) hi
  rw [eq (fun i j => f j i),eq f,sum_comm]

theorem triples_swap (f : Tri) : triples (fun i j k => f j i k) = triples f := by
  unfold triples
  simpa only [rest,erase_right_comm] using
    swap_sum univ (fun i j => ∑ k ∈ rest i j, f i j k)

theorem triples_flip (f : Tri) : triples (fun i j k => f i k j) = triples f :=
  sum_congr rfl fun i _ => swap_sum (univ.erase i) (f i)

theorem triples_rotate (f : Tri) : triples (fun i j k => f j k i) = triples f := by
  rw [triples_swap (fun i j k => f i k j),triples_flip]

theorem triples_pair (f : Site → Site → ℝ) :
    triples (fun i j _ => f i j) = 15 * pairs f := by
  unfold triples pairs
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  simp [rest_card hj]

theorem triples_const (x : ℝ) : triples (fun _ _ _ => x) = 4080*x := by
  rw [triples_pair,pairs_const]; ring

theorem triples_add (f g : Tri) :
    triples (fun i j k => f i j k + g i j k) = triples f + triples g := by
  simp only [triples,sum_add_distrib]

theorem triples_sub (f g : Tri) :
    triples (fun i j k => f i j k - g i j k) = triples f - triples g := by
  simp only [triples,sum_sub_distrib]

theorem triples_mul (c : ℝ) (f : Tri) :
    triples (fun i j k => c * f i j k) = c * triples f := by
  simp only [triples,mul_sum]

theorem triples_div (f : Tri) (c : ℝ) :
    triples (fun i j k => f i j k / c) = triples f / c := by
  simp only [triples,sum_div]

theorem triples_cycle (f : Tri) : triples (cycleAvg f) = triples f := by
  unfold cycleAvg
  rw [triples_div,triples_add,triples_add,triples_rotate f,
    triples_rotate (fun i j k => f j k i), triples_rotate f]
  ring

theorem triples_congr {f g : Tri}
    (h : ∀ i j k, j ≠ i → k ≠ i → k ≠ j → f i j k = g i j k) :
    triples f = triples g := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  simp only [rest,mem_erase] at hj hk
  exact h i j k hj.1 hk.2.1 hk.1

theorem radius_symm (p : Sites) (i j : Site) : radius p j i = radius p i j :=
  norm_sub_rev _ _

theorem radius_dist (p : Sites) (i j : Site) : radius p i j = dist (p i) (p j) := by
  rw [radius,← dist_eq_norm, dist_comm]

theorem off_diag {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℝ) :
    ∑ j ∈ s, ∑ k ∈ s.erase j, f j * g k =
      (∑ j ∈ s, f j) * (∑ k ∈ s, g k) - ∑ j ∈ s, f j * g j := by
  rw [eq_sub_iff_add_eq,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum,← mul_add,sum_erase_add _ _ hj]

/-! ## Star squares

The angle is a difference of arguments. This convention also defines the
identity at repeated sites. Only the passage to side lengths needs positivity. -/

def phase (p : Sites) (o : ℕ) (i j : Site) : ℝ := o * (p j - p i).arg

def starSquare (p : Sites) (f : ℝ → ℝ) (o : ℕ) (ρ : ℝ) :=
  (ρ / 272) * ∑ i, ‖∑ j ∈ univ.erase i, (f (radius p i j) : ℂ) *
    Complex.exp (Complex.I * o * (p j - p i).arg)‖^2

def cross (p : Sites) (f : ℝ → ℝ) (o : ℕ) : Tri := fun i j k =>
  f (radius p i j) * f (radius p i k) *
    Real.cos (o * ((p k-p i).arg - (p j-p i).arg))

def starRow (p : Sites) (f : ℝ → ℝ) (o : ℕ) (ρ : ℝ) : Tri := fun i j k =>
  ρ * f (radius p i j)^2 + 15 * ρ * cross p f o i j k

theorem star_expand (s : Finset Site) (v w : Site → ℝ) :
    ‖∑ j ∈ s, (w j : ℂ) * Complex.exp ((v j : ℂ) * Complex.I)‖^2 =
    ∑ j ∈ s, w j ^ 2 + ∑ j ∈ s, ∑ k ∈ s.erase j,
      w j * w k * Real.cos (v k - v j) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← add_sum_erase _ _ hj]
  congr 1
  · linear_combination (w j)^2 * Real.sin_sq_add_cos_sq (v j)
  · refine sum_congr rfl fun k _ => ?_
    rw [Real.cos_sub]; ring

theorem star_identity (p : Sites) (f : ℝ → ℝ) (o : ℕ) (ρ : ℝ) :
    starSquare p f o ρ = avg3 (cycleAvg (starRow p f o ρ)) := by
  have e (i j : Site) : Complex.I * o * (p j-p i).arg =
      (phase p o i j : ℂ) * Complex.I := by unfold phase; push_cast; ring
  unfold starSquare avg3
  simp_rw [e, star_expand]
  rw [sum_add_distrib,triples_cycle]
  unfold starRow
  rw [triples_add,triples_mul,triples_mul,triples_pair]
  simp only [phase,cross,mul_sub,triples,rest,pairs]
  ring

theorem star_nonneg (p : Sites) (f : ℝ → ℝ) (o : ℕ) {ρ : ℝ} (h : 0 ≤ ρ) :
    0 ≤ starSquare p f o ρ ∧ 0 ≤ avg3 (cycleAvg (starRow p f o ρ)) := by
  rw [← star_identity,and_self]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem star_triangle (p : Sites) (f : ℝ → ℝ) (o : ℕ) (ρ : ℝ) (i j k : Site) :
    cycleAvg (starRow p f o ρ) i j k =
      ρ/3 * (f (radius p i j)^2 + f (radius p j k)^2 + f (radius p k i)^2) +
      5*ρ * (cross p f o i j k + cross p f o j k i + cross p f o k i j) := by
  unfold cycleAvg starRow
  ring

/-! ## Coordinates along an ordered base -/

def align (v : ℂ) := u (-v.arg)
def foot (a b c : ℝ) := (a^2+b^2-c^2)/(2*a)
def tip (a b c : ℝ) : ℂ := ⟨foot a b c, √(b^2 - foot a b c ^ 2)⟩

theorem align_unit (v : ℂ) : ‖align v‖ = 1 := u_norm _

theorem align_self (v : ℂ) : align v * v = ‖v‖ := by
  have e : (‖v‖ : ℂ) * u v.arg = v := by simp [u]
  calc
    _ = (‖v‖ : ℂ) * (u (-v.arg) * u v.arg) := by rw [mul_left_comm, e]; rfl
    _ = _ := by rw [← u_add, neg_add_cancel]; simp [u]

theorem along_base {v w : ℂ} (hv : 0 < ‖v‖) :
    let t := tip ‖v‖ ‖w‖ ‖w-v‖
    align v * w = t ∨ align v * w = conj t := by
  let z := align v * w
  have e : ‖z‖ = ‖w‖ := by rw [show z = _ from rfl,norm_mul,align_unit,one_mul]
  have d : ‖z - (‖v‖ : ℂ)‖ = ‖w-v‖ := by
    rw [← align_self v,show z = align v*w from rfl,← mul_sub,norm_mul,align_unit,one_mul]
  have h : z.re^2 + z.im^2 = ‖w‖^2 := by
    rw [← e,Complex.sq_norm,Complex.normSq_apply]; ring
  have hd := congrArg (fun x : ℝ => x^2) d
  rw [Complex.sq_norm,Complex.normSq_apply] at hd
  simp only [Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im,sub_zero] at hd
  have re : z.re = foot ‖v‖ ‖w‖ ‖w-v‖ := by
    unfold foot
    apply (eq_div_iff (by positivity)).mpr
    linarith
  have im : √(‖w‖^2-foot ‖v‖ ‖w‖ ‖w-v‖ ^ 2) = |z.im| := by
    rw [← re,← h,add_sub_cancel_left,Real.sqrt_sq_eq_abs]
  dsimp only [tip]
  rw [im,← re]
  rcases le_total 0 z.im with h|h
  · left; rw [abs_of_nonneg h]
  · right; rw [abs_of_nonpos h]; exact Complex.ext rfl (by simp [z])

theorem reflect_avg (F : ℂ → ℝ) {v w : ℂ} (hv : 0 < ‖v‖) :
    (F (align v * w) + F (conj (align v * w)))/2 =
      (F (tip ‖v‖ ‖w‖ ‖w-v‖) + F (conj (tip ‖v‖ ‖w‖ ‖w-v‖)))/2 := by
  rcases along_base (w := w) hv with h|h
  · rw [h]
  · rw [h,starRingEnd_self_apply,add_comm]

/-! ## Disk-smoothed anchors -/

structure Anchor where
  lo : ℝ
  hi : ℝ
  rad : ℝ
  atBase : ℝ → ℂ
  axis : ℝ → ℂ

def Anchor.atPoint (A : Anchor) (a : ℝ) (z : ℂ) := A.atBase a + A.axis a * z

def Anchor.Valid (A : Anchor) := 0 < A.rad ∧ ∀ a ∈ Set.Ico A.lo A.hi,
  ‖A.axis a‖ = 1 ∧ d (A.atBase a) < 1 - A.rad ∧ d (A.atPoint a a) < 1 - A.rad

def blur (r : ℝ) (x : ℂ) := ⨍ t in ball (0 : ℂ) r, H (t+x)

theorem Bad.mul_unit {p : Sites} (hp : Bad p) {v : ℂ} (hv : ‖v‖ = 1) :
    Bad (fun i => v * p i) := by
  intro h
  apply hp
  apply Coverable.of_unit_mul hv
  rwa [image_image]

theorem still_hit {x t : ℂ} {r : ℝ} (h : d x < 1-r) (ht : t ∈ ball (0 : ℂ) r) :
    H (t+x) = 0 := by
  rw [mem_ball,dist_zero_right] at ht
  obtain ⟨g,hg⟩ := nearest x
  have ha := d_le (t+x) g
  rw [add_sub_assoc] at ha
  rw [H_eq,ite_eq_right]
  linarith [norm_add_le t (x-(g : ℂ))]

theorem disk_base {p : Sites} (hp : Bad p) {i j : Site} (hj : j ∈ univ.erase i)
    {r : ℝ} (hr : 0 < r) (hi : d (p i) < 1-r) (hj' : d (p j) < 1-r) :
    1 ≤ ∑ k ∈ rest i j, blur r (p k) := by
  let s := ball (0 : ℂ) r
  have hz : volume s ≠ 0 := (measure_ball_pos volume _ hr).ne'
  have hf : volume s ≠ ∞ := measure_ball_ne_top
  let : IsFiniteMeasure (volume.restrict s) := ⟨by simp [Measure.restrict_apply,hf.lt_top]⟩
  have h k : IntegrableOn (fun t => H (t+p k)) s :=
    Integrable.of_bound (H_meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => H_le _)
  have hh : (∫ _t in s, (1 : ℝ)) ≤ ∫ t in s, ∑ k ∈ rest i j, H (t+p k) := by
    refine integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun k _ => h k) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet s from measurableSet_ball)] with t ht
    have e := (hp.add t).lower
    unfold countMiss at e
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj,
      still_hit hi ht,still_hit hj' ht,add_zero,add_zero] at e
    exact e
  rw [integral_finsetSum _ fun k _ => h k] at hh
  calc
    1 = ⨍ _t in s, (1 : ℝ) := (setAverage_const hz hf _).symm
    _ ≤ _ := by
      simp only [blur,setAverage_eq,smul_eq_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

abbrev Profile := ℝ → ℝ → ℝ → ℝ
def evaluate (p : Sites) (F : Profile) : Tri :=
  fun i j k => F (radius p i j) (radius p i k) (radius p j k)

def mean3 (F : Profile) : Profile :=
  fun a b c => (F a b c + F c a b + F b c a)/3

theorem eval_cycle (p : Sites) (F : Profile) :
    evaluate p (mean3 F) = cycleAvg (evaluate p F) := by
  funext i j k
  simp only [evaluate,mean3,cycleAvg]
  rw [radius_symm p i j,radius_symm p i k,radius_symm p j k]

def reflected (A : Anchor) (a b c : ℝ) :=
  (blur A.rad (A.atPoint a (tip a b c)) + blur A.rad (A.atPoint a (conj (tip a b c))))/2

def hbar (A : Anchor) (a b c : ℝ) := (reflected A a b c + reflected A a c b)/2

def halfAnchor (A : Anchor) (ρ : ℝ) : Profile := fun a b c =>
  if a ∈ Set.Ico A.lo A.hi then ρ * (15 * reflected A a b c - 1) else 0

def anchorTerm (A : Anchor) (ρ : ℝ) : Profile := mean3 fun a b c =>
  if a ∈ Set.Ico A.lo A.hi then ρ * (15 * hbar A a b c - 1) else 0

theorem base_sum {p : Sites} (inj : Function.Injective p) (hp : Bad p) {i j : Site} (hj : j ∈ univ.erase i)
    {A : Anchor} (ha : A.Valid) (he : radius p i j ∈ Set.Ico A.lo A.hi) :
    1 ≤ ∑ k ∈ rest i j, evaluate p (reflected A) i j k := by
  let a := radius p i j
  let q : Sites := fun k => align (p j-p i) * (p k-p i)
  have hb : Bad q := by
    simp only [q,sub_eq_neg_add]
    exact (hp.add (-p i)).mul_unit (align_unit _)
  have qi : q i = 0 := by simp [q]
  have qj : q j = a := align_self _
  obtain ⟨hu,h1,h2⟩ := ha.2 _ he
  let F := fun z => blur A.rad (A.atPoint a z)
  have h (s : Sites) (bs : Bad s) (si : s i = 0) (sj : s j = a) :
      1 ≤ ∑ k ∈ rest i j, F (s k) := by
    exact disk_base ((bs.mul_unit hu).add (A.atBase a)) hj ha.1
      (by simpa only [si,mul_zero,add_zero] using h1)
      (by rw [sj]; exact h2)
  have pos : 0 < ‖p j-p i‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact (mem_erase.mp hj).1 (inj (sub_eq_zero.mp hz))
  have t := h (mirror q) hb.mirror_bad (by simp [mirror,qi]) (by simp [mirror,qj])
  have eq (k : Site) : evaluate p (reflected A) i j k = (F (q k) + F (mirror q k))/2 := by
    have e := reflect_avg F (w := p k-p i) pos
    rw [sub_sub_sub_cancel_right] at e
    exact e.symm
  simp_rw [eq]
  rw [← sum_div,sum_add_distrib]
  linarith only [h q hb qi qj,t]

theorem anchor_nonneg {p : Sites} (inj : Function.Injective p) (hp : Bad p) {A : Anchor} (ha : A.Valid)
    {ρ : ℝ} (hw : 0 ≤ ρ) : 0 ≤ avg3 (evaluate p (anchorTerm A ρ)) := by
  let f := evaluate p (halfAnchor A ρ)
  have h : 0 ≤ triples f := by
    refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
    by_cases e : radius p i j ∈ Set.Ico A.lo A.hi
    · simp only [f,evaluate,halfAnchor,ite_eq_left e,← mul_sum,sum_sub_distrib,sum_const,
        rest_card hj,nsmul_eq_mul,Nat.cast_ofNat]
      apply mul_nonneg hw
      have t := base_sum inj hp hj ha e
      unfold evaluate at t
      linarith
    · simp [f,evaluate,halfAnchor,e]
  have e : evaluate p (anchorTerm A ρ) = cycleAvg (fun i j k => (f i j k + f j i k)/2) := by
    rw [anchorTerm,eval_cycle]
    apply congrArg cycleAvg
    funext i j k
    simp only [f,evaluate,halfAnchor,hbar]
    rw [radius_symm p i j]
    split <;> ring
  rw [avg3,e,triples_cycle,triples_div,triples_add,triples_swap f]
  exact div_nonneg (div_nonneg (add_nonneg h h) (by norm_num)) (by norm_num)

theorem tip_coords (a b c : ℝ) (ha : 0 < a) :
    (tip a b c).re = a/2 + (b^2-c^2)/(2*a) ∧
    (tip a b c).im = √((a+b+c)*(b+c-a)*(a+b-c)*(a+c-b))/(2*a) := by
  simp only [tip,foot]
  constructor
  · field_simp; ring
  · have eq : b^2 - ((a^2+b^2-c^2)/(2*a))^2 =
        (a+b+c)*(b+c-a)*(a+b-c)*(a+c-b)/(2*a)^2 := by field_simp; ring
    rw [eq,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]

/-! ## Side representation of a star -/

def starTerm (f : ℝ → ℝ) (o : ℕ) (ρ : ℝ) : Profile :=
  mean3 fun a b c => ρ * f a^2 + 15*ρ * (f a * f b * Real.cos (o * (tip a b c).arg))

theorem harmonic (o : ℕ) (x : ℝ) : u (o*x) = (u x)^o := by
  induction o with
  | zero => simp [u]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,u_add,ih,pow_succ]

theorem side_angle {v w : ℂ} (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (o : ℕ) :
    Real.cos (o * (tip ‖v‖ ‖w‖ ‖w-v‖).arg) = Real.cos (o * (w.arg - v.arg)) := by
  let z := tip ‖v‖ ‖w‖ ‖w-v‖
  have e : (‖w‖ : ℂ) * u (w.arg - v.arg) = align v * w := by
    rw [sub_eq_neg_add,u_add,mul_left_comm,show (‖w‖ : ℂ)*u w.arg = w by simp [u]]; rfl
  have h : u (w.arg - v.arg) = u z.arg ∨ u (w.arg - v.arg) = conj (u z.arg) := by
    have hn : ‖align v * w‖ = ‖w‖ := by rw [norm_mul,align_unit,one_mul]
    have hz : (‖z‖ : ℂ) * u z.arg = z := by simp [u]
    have pos : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    rcases along_base (w := w) hv with h|h
    · left
      rw [h] at hn e
      apply mul_left_cancel₀ pos
      rw [e]; change ‖z‖ = ‖w‖ at hn; rw [hn] at hz; exact hz.symm
    · right
      rw [h,Complex.norm_conj] at hn
      apply mul_left_cancel₀ pos
      rw [e,h]; change ‖z‖ = ‖w‖ at hn; rw [hn] at hz
      simpa only [map_mul,Complex.conj_ofReal] using (congrArg conj hz).symm
  have re (x : ℝ) : Real.cos (o*x) = ((u x)^o).re := by rw [← harmonic]; simp [u,-Complex.ofReal_cos,-Complex.ofReal_sin]
  rw [re,re]
  rcases h with h|h
  · rw [h]
  · rw [h,← map_pow,Complex.conj_re]

theorem distinct_pos {p : Sites} (hi : Function.Injective p) {i j : Site} (h : j ≠ i) :
    0 < ‖p j-p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne h))

theorem star_side_nonneg {p : Sites} (hi : Function.Injective p)
    (f : ℝ → ℝ) (o : ℕ) {ρ : ℝ} (hw : 0 ≤ ρ) :
    0 ≤ avg3 (evaluate p (starTerm f o ρ)) := by
  have h := (star_nonneg p f o hw).2
  rw [avg3,triples_cycle] at h
  rw [starTerm,eval_cycle,avg3,triples_cycle]
  refine le_of_le_of_eq h (congrArg (· / (4080 : ℝ)) (triples_congr ?_))
  intro i j k hj hk _
  have e := side_angle (distinct_pos hi hj) (distinct_pos hi hk) o
  rw [sub_sub_sub_cancel_right] at e
  simp only [starRow,cross,evaluate,radius,e]

/-! ## Projection cap (Appendix C)

Cap areas use ordinary planar volume. To move two caps to one end,
translate the second cap towards zero into the unused part of the first.
This gives the convexity comparison directly, including truncated caps. -/

namespace Projection
open scoped Pointwise

def capSet (x : ℝ) := ball (0 : ℂ) 1 ∩ {z : ℂ | x ≤ z.re}
def cap (x : ℝ) := volume.real (capSet x)
def slack (k : ℕ) : ℝ := (112*k-100)/1000

/-- Eight scalar area inequalities. In the notation of radial17.cpp,
cap u / area is the normalized circular segment C(u). -/
def CapBounds := ∀ k : ℕ, 2 ≤ k → k ≤ 9 →
  (k+1 : ℝ)*(area-π) + cap (slack k) + cap (slack k+388/1000) < area

theorem cap_meas (x) : MeasurableSet (capSet x) :=
  measurableSet_ball.inter (measurableSet_le measurable_const Complex.continuous_re.measurable)

theorem cap_fin (x) : volume (capSet x) ≠ ∞ :=
  measure_ne_top_of_subset Set.inter_subset_left measure_ball_ne_top

theorem cap_anti {x y : ℝ} (h : x ≤ y) : cap y ≤ cap x :=
  measureReal_mono (fun _ hz => ⟨hz.1,h.trans hz.2⟩) (cap_fin _)

theorem cap_zero {x : ℝ} (h : 1 ≤ x) : cap x = 0 := by
  have e : capSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    exact (not_le.mpr (show ‖z‖ < 1 by simpa using hz.1))
      ((h.trans hz.2).trans ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  simp [cap,e]

theorem cap_pair {b r s : ℝ} (hb : 0 < b) (hr : r ≤ 1) (hs : s ≤ 1)
    (h : 1+b ≤ r+s) {u : ℝ} (hu : 0 ≤ u) :
    cap (r+u) + cap (s+u) ≤ cap (b+u) := by
  by_cases e : 1 ≤ r+u
  · rw [cap_zero e,zero_add]
    exact cap_anti (by linarith)
  let t : ℂ := ↑(r+u-1)
  let a := (fun z => z + (-t)) ⁻¹' capSet (s+u)
  have ha (z : ℂ) (hz : z ∈ a) : z ∈ capSet (b+u) ∧ z.re < r+u := by
    obtain ⟨h₁,h₂⟩ := show z + -t ∈ capSet (s+u) from hz
    have hn : ‖z + -t‖ < 1 := by simpa using h₁
    have hm : (z + -t).re < 1 :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt hn
    change s+u ≤ (z + -t).re at h₂
    simp only [t,Complex.add_re,Complex.neg_re,Complex.ofReal_re] at hm h₂
    refine ⟨⟨?_,show b+u ≤ z.re by linarith⟩,by linarith⟩
    rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one] at hn
    simp only [Complex.sq_norm,Complex.normSq_apply,t,Complex.add_re,Complex.neg_re,
      Complex.ofReal_re,Complex.add_im,Complex.neg_im,Complex.ofReal_im] at hn ⊢
    nlinarith
  have hd : Disjoint a (capSet (r+u)) :=
    Set.disjoint_left.mpr fun z hz hz' => (ha z hz).2.not_ge hz'.2
  have he : volume a = volume (capSet (s+u)) := measure_preimage_add_right _ _ _
  have m : a ∪ capSet (r+u) ⊆ capSet (b+u) := by
    rintro z (hz|hz)
    · exact (ha z hz).1
    · exact ⟨hz.1,le_trans (by linarith : b+u ≤ r+u) hz.2⟩
  have t' := measureReal_mono m (cap_fin _)
  rw [measureReal_union hd (cap_meas _) (he.trans_ne (cap_fin _)) (cap_fin _),
    measureReal_def,he,add_comm] at t'
  exact t'

/-- Unfolding an arbitrary retained part of a unit disk. -/
def event (s : Set ℂ) := ⋃ g : lattice, ((g : ℂ) +ᵥ s)

theorem event_volume {p : ℂ} {s : Set ℂ} (hs : MeasurableSet s) (hp : s ⊆ ball p 1) :
    torus.real (event s) = volume.real s := by
  have hm (g : lattice) : MeasurableSet ((g : ℂ) +ᵥ s) := hs.const_vadd _
  unfold Measure.real event
  rw [Measure.restrict_apply (MeasurableSet.iUnion hm),Set.iUnion_inter,measure_iUnion]
  · exact congrArg ENNReal.toReal (cell_fd.measure_eq_tsum s).symm
  · intro g h hne
    have sub (a : lattice) : ((a : ℂ) +ᵥ s) ∩ cell ⊆ ball ((a : ℂ) + p) 1 := by
      rw [← show (a : ℂ) +ᵥ ball p 1 = ball ((a : ℂ)+p) 1 by rw [Metric.vadd_ball]; rfl]
      intro z hz
      obtain ⟨y,hy,he⟩ := Set.mem_vadd_set.mp hz.1
      exact Set.mem_vadd_set.mpr ⟨y,hp hy,he⟩
    have he : Disjoint (ball ((g : ℂ)+p) 1) (ball ((h : ℂ)+p) 1) :=
      ball_disjoint_ball (by rw [dist_add_right]; linarith [lattice_sep hne])
    exact he.mono (sub g) (sub h)
  · exact fun g => (hm g).inter (ZSpan.fundamentalDomain_measurableSet basis)

def strip (l r : ℝ) := {z : ℂ | l < z.re ∧ z.re < r}
def good (l r : ℝ) (p : ℂ) := ball p 1 ∩ strip l r

theorem good_meas (l r : ℝ) (p : ℂ) : MeasurableSet (good l r p) :=
  measurableSet_ball.inter ((measurableSet_lt measurable_const Complex.continuous_re.measurable).inter
    (measurableSet_lt Complex.continuous_re.measurable measurable_const))

theorem lost_area (l r : ℝ) (p : ℂ) :
    torus.real (event (good l r p))ᶜ ≤ area - π + cap (p.re-l) + cap (r-p.re) := by
  have hm : MeasurableSet (event (good l r p)) :=
    MeasurableSet.iUnion fun _ => (good_meas _ _ _).const_vadd _
  rw [measureReal_compl hm,event_volume (good_meas _ _ _) (p := p) Set.inter_subset_left]
  have vol : torus.real Set.univ = area := by
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,cell_real]; rfl
  let a := (fun z => z + -p) ⁻¹' (Neg.neg ⁻¹' capSet (p.re-l))
  let b := (fun z => z + -p) ⁻¹' capSet (r-p.re)
  have ha : volume.real a = cap (p.re-l) := by
    rw [measureReal_def,show volume a = _ from measure_preimage_add_right _ _ _,
      Measure.measure_preimage_neg]; rfl
  have hb : volume.real b = cap (r-p.re) := by
    rw [measureReal_def,show volume b = _ from measure_preimage_add_right _ _ _]; rfl
  have sub : ball p 1 \ good l r p ⊆ a ∪ b := by
    rintro z ⟨hz,hn⟩
    have h : ‖z + -p‖ < 1 := by simpa [dist_eq_norm,sub_eq_add_neg] using hz
    by_cases e : z.re ≤ l
    · left
      exact ⟨by rw [mem_ball,dist_zero_right,norm_neg]; exact h,show p.re-l ≤ (-(z + -p)).re by simp; linarith⟩
    · right
      have he : r ≤ z.re := le_of_not_gt fun h => hn ⟨hz,lt_of_not_ge e,h⟩
      exact ⟨by simpa using h,show r-p.re ≤ (z + -p).re by simp; linarith⟩
  have f : volume (a ∪ b) ≠ ∞ := by
    apply measure_union_ne_top
    · unfold a; rw [measure_preimage_add_right,Measure.measure_preimage_neg]; exact cap_fin _
    · unfold b; rw [measure_preimage_add_right]; exact cap_fin _
  have h := (measureReal_mono sub f).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff (show good l r p ⊆ ball p 1 from Set.inter_subset_left) (good_meas _ _ _) measure_ball_ne_top,ha,hb] at h
  have he : volume.real (ball p 1) = π := by
    rw [measureReal_def,Complex.volume_ball]; simp
  linarith

abbrev Line := ℕ → ℂ

def Compatible (u v : ℂ) := u = v ∨ 2 ≤ dist u v

theorem Compatible.symm {u v : ℂ} (h : Compatible u v) : Compatible v u := by
  simpa only [Compatible,dist_comm,eq_comm] using h

theorem apart {u v : ℂ} (h : u.re + 2 ≤ v.re) : Compatible u v := by
  right
  rw [dist_comm,dist_eq_norm]
  exact le_trans (by simp; linarith : (2:ℝ) ≤ (v-u).re)
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

def Pack (x : Line) (i j : ℕ) (P : ℂ → Prop) :=
  ∃ f : Line, (∀ n, i ≤ n → n < j → dist (x n) (f n) < 1 ∧ P (f n)) ∧
    ∀ n, i ≤ n → n < j → ∀ m, i ≤ m → m < j → Compatible (f n) (f m)

def Free (_ : ℂ) := True
def Blocked (x : Line) := ¬Pack x 0 17 Free
def Sorted (x : Line) := ∀ i j, i ≤ j → j ≤ 16 → (x i).re ≤ (x j).re

theorem combine {x : Line} {i j k : ℕ} {P Q R : ℂ → Prop}
    (h : Pack x i j P) (g : Pack x j k Q)
    (hp : ∀ z, P z → R z) (hq : ∀ z, Q z → R z)
    (sep : ∀ z w, P z → Q w → z.re + 2 ≤ w.re) : Pack x i k R := by
  obtain ⟨f,hf,af⟩ := h
  obtain ⟨b,hb,ab⟩ := g
  refine ⟨fun n => if n < j then f n else b n,?_,?_⟩
  · intro n a c
    dsimp only
    split
    · rename_i e; exact ⟨(hf n a e).1,hp _ (hf n a e).2⟩
    · exact ⟨(hb n (by omega) c).1,hq _ (hb n (by omega) c).2⟩
  · intro n a c m d e
    dsimp only
    split <;> split
    · exact af _ a (by omega) _ d (by omega)
    · exact apart (sep _ _ (hf n a (by omega)).2 (hb m (by omega) e).2)
    · exact (apart (sep _ _ (hf m d (by omega)).2 (hb n (by omega) c).2)).symm
    · exact ab _ (by omega) c _ (by omega) e

theorem ordinary (h : DiskCover.Universal 16) (x : Line) (i j : ℕ) (n : j-i ≤ 16) :
    Pack x i j Free := by
  obtain ⟨f,hf,af⟩ := h ((Ico i j).image x) (card_image_le.trans ((Nat.card_Ico i j).le.trans n))
  have e k (a : i ≤ k) (b : k < j) := mem_image_of_mem x (mem_Ico.mpr ⟨a,b⟩)
  exact ⟨fun k => f (x k),fun k a b => ⟨hf _ (e k a b),trivial⟩,
    fun k a b m c d => af _ (e k a b) _ (e m c d)⟩

theorem project_hit {z w : ℂ} (h : dist z w < 1) : z.re-1 < w.re ∧ w.re < z.re+1 := by
  rw [dist_eq_norm] at h
  have a := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re] at a
  constructor <;> linarith

def Front (x : Line) (i : ℕ) :=
  ∀ ε : ℝ, 0 < ε → Pack x 0 i (fun z => z.re ≤ (x 0).re + 2*i - 3 + ε)

theorem prefix_bound (h : DiskCover.Universal 16) {x : Line} (hx : Sorted x) (hb : Blocked x)
    (i : ℕ) (hi : i ≤ 16) : Front x i ∧ (x i).re ≤ (x 0).re + 2*i := by
  have step (n : ℕ) (hn : n ≤ 16) (hf : Front x n) : (x n).re ≤ (x 0).re + 2*n := by
    by_contra! e
    have hn' : 0 < n := by
      by_contra! t
      have : n = 0 := by omega
      simp [this] at e
    let ε := (x n).re - ((x 0).re + 2*n)
    have hp := hf ε (sub_pos.mpr e)
    obtain ⟨f,g,a⟩ := ordinary h x n 17 (by omega)
    have hq : Pack x n 17 (fun z => (x n).re-1 < z.re) := by
      refine ⟨f,?_,a⟩
      intro j b c
      exact ⟨(g _ b c).1,by linarith [hx n j b (by omega), (project_hit (g _ b c).1).1]⟩
    exact hb (combine hp hq (fun _ _ => trivial) (fun _ _ => trivial)
      (fun z w hz hw => by dsimp [ε] at hz; linarith))
  suffices Front x i from ⟨this,step _ hi this⟩
  induction i with
  | zero => exact fun _ _ => ⟨x,by simp,by simp⟩
  | succ n ih =>
    have hf := ih (by omega)
    have ub := step n (by omega) hf
    intro ε he
    by_cases c : (x n).re ≤ (x 0).re + 2*n - 2
    · obtain ⟨f,g,a⟩ := ordinary h x 0 (n+1) (by omega)
      refine ⟨f,?_,a⟩
      intro j b d
      refine ⟨(g j b d).1,?_⟩
      push_cast
      linarith [hx j n (by omega) (by omega),(project_hit (g j b d).1).2]
    · let δ := min ε (((x n).re - ((x 0).re+2*n-2))/2)
      have hd : 0 < δ := lt_min he (by linarith)
      let t := (x 0).re + 2*n - 1 + δ
      let z : ℂ := ⟨t,(x n).im⟩
      have hit : dist (x n) z < 1 := by
        rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,
          Complex.normSq_apply]
        simp only [z,t,Complex.sub_re,Complex.sub_im,sub_self,zero_mul,add_zero]
        have dl : δ ≤ ((x n).re - ((x 0).re+2*n-2))/2 := min_le_right _ _
        have ha : -1 < (x n).re - ((x 0).re+2*n-1+δ) := by linarith
        have ha' : (x n).re - ((x 0).re+2*n-1+δ) < 1 := by linarith
        nlinarith
      have hp : Pack x n (n+1) (fun w => w.re = t) :=
        ⟨fun _ => z,fun j a b => by rw [show j = n by omega]; exact ⟨hit,rfl⟩,
          fun _ _ _ _ _ _ => Or.inl rfl⟩
      have de : δ ≤ ε := min_le_left _ _
      exact combine (hf _ hd) hp (fun _ g => by push_cast; linarith)
        (fun _ g => by unfold t at g; push_cast; linarith)
        (fun _ _ g e => by unfold t at e; linarith)

def backwards (x : Line) : Line := fun n => -x (16-n)

theorem reverse_line {x : Line} (hx : Sorted x) (hb : Blocked x) :
    Sorted (backwards x) ∧ Blocked (backwards x) := by
  constructor
  · intro i j hij _
    simp only [backwards,Complex.neg_re,neg_le_neg_iff]
    exact hx _ _ (by omega) (by omega)
  · rintro ⟨f,g,a⟩
    refine hb ⟨fun n => -f (16-n),?_,?_⟩
    · intro n _ hn
      have e := (g (16-n) (by omega) (by omega)).1
      simp only [backwards,show 16-(16-n) = n by omega] at e
      exact ⟨by rw [← dist_neg_neg,neg_neg]; exact e,trivial⟩
    · intro n _ _ m _ _
      simpa only [Compatible,neg_inj,dist_neg_neg] using
        a (16-n) (by omega) (by omega) (16-m) (by omega) (by omega)

def select (x : Line) : ℕ → ℂ
  | 0 => ⟨(x 0).re-3/4,(x 0).im⟩
  | n+1 =>
    let z := select x n
    ⟨max ((x (n+1)).re-3/4) (z.re+1888/1000),
      if z.im ≤ (x (n+1)).im then (x (n+1)).im+661/1000 else (x (n+1)).im-661/1000⟩

theorem select_gap (x : Line) (i : ℕ) :
    (select x i).re + 1888/1000 ≤ (select x (i+1)).re ∧
    2 ≤ dist (select x i) (select x (i+1)) := by
  have h : (select x i).re + 1888/1000 ≤ (select x (i+1)).re := by
    rw [select]; exact le_max_right _ _
  have v : (select x i).im + 661/1000 ≤ (select x (i+1)).im ∨
      (select x (i+1)).im + 661/1000 ≤ (select x i).im := by
    rw [select]
    dsimp only
    split <;> [left;right] <;> linarith
  refine ⟨h,?_⟩
  rw [dist_eq_norm,← sq_le_sq₀ (by norm_num) (norm_nonneg _),Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  rcases v with v|v <;> nlinarith

def Break (x : Line) (i j : ℕ) :=
  i < j ∧ j ≤ 16 ∧ (x j).re - (x i).re ≤ 1888/1000*((j:ℝ)-i)-3/2

theorem break_exists {x : Line} (hb : Blocked x) : ∃ i j, Break x i j := by
  by_contra! hn
  have e (n : ℕ) : ∃ i ≤ n, (select x n).re = (x i).re-3/4+1888/1000*((n:ℝ)-i) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp [select]⟩
    | succ n ih =>
      obtain ⟨i,hi,he⟩ := ih
      rw [select]
      dsimp only
      rcases max_choice ((x (n+1)).re-3/4) ((select x n).re+1888/1000) with h|h
      · exact ⟨n+1,le_rfl,by rw [h]; ring⟩
      · exact ⟨i,by omega,by rw [h,he]; push_cast; ring⟩
  have mono : Monotone (fun i => (select x i).re) :=
    monotone_nat_of_le_succ fun i => by linarith [(select_gap x i).1]
  have sep (i j : ℕ) (h : i ≤ j) : Compatible (select x i) (select x j) := by
    by_cases a : j = i
    · rw [a]; exact Or.inl rfl
    by_cases b : j = i+1
    · rw [b]; exact Or.inr (select_gap x i).2
    have t : (select x (i+2)).re ≤ (select x j).re := mono (by omega : i+2 ≤ j)
    exact apart (by linarith [(select_gap x i).1,(select_gap x (i+1)).1])
  refine hb ⟨select x,?_,fun n _ _ m _ _ => (le_total n m).elim (sep _ _) (fun h => (sep _ _ h).symm)⟩
  intro n _ hn'
  obtain ⟨i,hi,he⟩ := e n
  have a : (x n).re-3/4 ≤ (select x n).re := by
    cases n with
    | zero => simp [select]
    | succ n => rw [select]; exact le_max_left _ _
  have b : (select x n).re ≤ (x n).re+3/4 := by
    rcases hi.eq_or_lt with rfl|h
    · linarith
    · linarith [lt_of_not_ge (fun t => hn i n ⟨h,by omega,t⟩)]
  have c : ((x n).im-(select x n).im)^2 ≤ (661/1000)^2 := by
    cases n with
    | zero => norm_num [select]
    | succ n => rw [select]; dsimp only; split <;> linarith
  refine ⟨?_,trivial⟩
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith

theorem side_loss {i j : ℕ} (d : ℝ) (f : ℕ → ℝ)
    (a b : ℕ) (ha : a ∈ Ico i (j+1)) (hb : b ∈ Ico i (j+1))
    (h : ∀ n, i ≤ n → n ≤ j → d ≤ f n ∧
      (n ≠ a → d+388/1000 ≤ f n) ∧ (n ≠ a → n ≠ b → 1 ≤ f n)) :
    ∑ n ∈ Ico i (j+1), cap (f n) ≤ cap d + cap (d+388/1000) := by
  let s := Ico i (j+1)
  have e := sum_ite_eq_of_mem s a (fun _ => cap d) ha
  have g := sum_ite_eq_of_mem s b (fun _ => cap (d+388/1000)) hb
  rw [← e,← g,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨l,r⟩ := mem_Ico.mp hn
  obtain ⟨v,w,t⟩ := h n l (by omega)
  by_cases c : a = n
  · rw [ite_eq_left c]
    exact (cap_anti v).trans (le_add_of_nonneg_right (by split; exact measureReal_nonneg; exact le_rfl))
  rw [ite_eq_right c,zero_add]
  split
  · exact cap_anti (w (Ne.symm c))
  · rename_i hn'; rw [cap_zero (t (Ne.symm c) (Ne.symm hn'))]

theorem strip_pack {x : Line} {i j : ℕ} (hij : i+2 ≤ j) (hk : j-i ≤ 9)
    (hc : CapBounds) (l r : ℝ)
    (hl : (x i).re-l ≤ 1) (hr : r-(x j).re ≤ 1)
    (hs : 1+slack (j-i) ≤ (x i).re-l + (r-(x j).re))
    (left : ∀ n, i ≤ n → n ≤ j → (x i).re ≤ (x n).re ∧
      (n ≠ i → (x i).re+388/1000 ≤ (x n).re) ∧
      (n ≠ i → n ≠ i+1 → (x i).re+1 ≤ (x n).re))
    (right : ∀ n, i ≤ n → n ≤ j → (x n).re ≤ (x j).re ∧
      (n ≠ j → (x n).re+388/1000 ≤ (x j).re) ∧
      (n ≠ j → n ≠ j-1 → (x n).re+1 ≤ (x j).re)) :
    Pack x i (j+1) (fun z => z ∈ strip l r) := by
  let s := Ico i (j+1)
  have k : 2 ≤ j-i := by omega
  have hb : 0 < slack (j-i) := by
    unfold slack
    have : (2 : ℝ) ≤ (↑(j-i : ℕ) : ℝ) := by exact_mod_cast k
    linarith
  have a : 0 < (x i).re-l := by linarith
  have b : 0 < r-(x j).re := by linarith
  have L := side_loss (i := i) (j := j) ((x i).re-l) (fun n => (x n).re-l) i (i+1)
    (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega)) (by
      intro n u v
      obtain ⟨g,f,t⟩ := left n u v
      exact ⟨by linarith,fun z => by linarith [f z],fun z w => by linarith [t z w]⟩)
  have R := side_loss (i := i) (j := j) (r-(x j).re) (fun n => r-(x n).re) j (j-1)
    (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega)) (by
      intro n u v
      obtain ⟨g,f,t⟩ := right n u v
      exact ⟨by linarith,fun z => by linarith [f z],fun z w => by linarith [t z w]⟩)
  let E := fun n => event (good l r (x n))
  have e : torus.real (⋃ n ∈ s, (E n)ᶜ) < area := by
    apply lt_of_le_of_lt ((measureReal_biUnion_finset_le s fun n => (E n)ᶜ).trans
      (sum_le_sum fun n _ => lost_area l r (x n)))
    unfold s
    rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,
      show j+1-i = (j-i)+1 by omega,Nat.cast_add,Nat.cast_one]
    have e₁ := cap_pair hb hl hr hs (u := 0) le_rfl
    simp only [add_zero] at e₁
    have e₂ := cap_pair hb hl hr hs (u := 388/1000) (by norm_num)
    linarith only [hc _ k hk,L,R,e₁,e₂]
  obtain ⟨y,hy⟩ : ∃ y, ∀ n ∈ s, y ∈ E n := by
    by_contra! h
    have eq : (⋃ n ∈ s, (E n)ᶜ) = Set.univ := Set.eq_univ_of_forall fun y => by
      obtain ⟨n,hn,e⟩ := h y
      exact Set.mem_iUnion₂.mpr ⟨n,hn,e⟩
    rw [eq,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,cell_real] at e
    exact (lt_irrefl area) e
  have witness n (hn : n ∈ s) : ∃ g : lattice, y-g ∈ good l r (x n) := by
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hy n hn)
    obtain ⟨z,hz,e⟩ := Set.mem_vadd_set.mp hg
    refine ⟨g,?_⟩
    change (g : ℂ)+z = y at e
    rw [← e,add_sub_cancel_left]
    exact hz
  let g (n : ℕ) := if hn : n ∈ s then (witness n hn).choose else 0
  refine ⟨fun n => y - g n,?_,?_⟩
  · intro n u v
    have hn := show n ∈ s from mem_Ico.mpr ⟨u,v⟩
    have h : y - g n ∈ good l r (x n) := by
      simp only [g,dite_eq_left hn]; exact (witness n hn).choose_spec
    exact ⟨by rw [dist_comm]; exact h.1,h.2⟩
  · intro n _ _ m _ _
    dsimp only
    by_cases h : g n = g m
    · left; rw [h]
    · right; rw [dist_sub_left]; exact lattice_sep h

/-- For a short two-site block the column needs at most two centers.
The transverse offsets are chosen deterministically. -/
theorem column {x : Line} {i : ℕ} {l r : ℝ} (a : l < (x i).re) (b : (x i).re < r)
    (h : (x i).re ≤ (x (i+1)).re) (g : (x (i+1)).re - (x i).re ≤ 388/1000) :
    Pack x i (i+1+1) (fun z => z ∈ strip l r) := by
  let p := x i
  let q := x (i+1)
  let y := (p.im+q.im)/2
  let f := fun t : ℝ => (⟨p.re,t⟩ : ℂ)
  have ok (z : ℂ) (hz : z = p ∨ z = q) (t : ℝ) (e : z.im-9/10 ≤ t) (d : t ≤ z.im+9/10) :
      dist z (f t) < 1 ∧ f t ∈ strip l r := by
    refine ⟨?_,a,b⟩
    have w : (z.re-p.re)^2 ≤ (388/1000)^2 := by
      rcases hz with rfl|rfl
      · norm_num
      · unfold p q; nlinarith
    rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
    simp only [f,Complex.sub_re,Complex.sub_im]; nlinarith
  have sep (u v : ℝ) (hu : u+2 ≤ v) : Compatible (f u) (f v) := by
    right
    rw [dist_comm,dist_eq_norm]
    apply le_trans _ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp only [Complex.sub_im,f]; linarith
  obtain ⟨s,t,hs,ht,hd⟩ : ∃ s t, (dist p (f s) < 1 ∧ f s ∈ strip l r) ∧
      (dist q (f t) < 1 ∧ f t ∈ strip l r) ∧ Compatible (f s) (f t) := by
    rcases le_or_gt (p.im+1) q.im with e|e
    · exact ⟨p.im-1/2,q.im+1/2,ok p (.inl rfl) _ (by linarith) (by linarith),
        ok q (.inr rfl) _ (by linarith) (by linarith),sep _ _ (by linarith)⟩
    rcases le_or_gt (q.im+1) p.im with d|d
    · exact ⟨p.im+1/2,q.im-1/2,ok p (.inl rfl) _ (by linarith) (by linarith),
        ok q (.inr rfl) _ (by linarith) (by linarith),(sep _ _ (by linarith)).symm⟩
    exact ⟨y,y,ok p (.inl rfl) _ (by unfold y; linarith) (by unfold y; linarith),
      ok q (.inr rfl) _ (by unfold y; linarith) (by unfold y; linarith),Or.inl rfl⟩
  refine ⟨fun n => if n = i then f s else f t,?_,?_⟩
  · intro n u v
    dsimp only
    split
    · rw [show n = i by omega]; exact hs
    · rw [show n = i+1 by omega]; exact ht
  · intro n _ _ m _ _
    dsimp only
    split <;> split <;> first | exact Or.inl rfl | exact hd | exact hd.symm

theorem splice (h : DiskCover.Universal 16) {x : Line} (hx : Sorted x) (hb : Blocked x)
    {i j : ℕ} (ij : i < j) (hj : j ≤ 16)
    (mid : Pack x i (j+1) (fun z => z ∈ strip ((x 0).re+2*i-1)
      ((x 16).re-2*(16-(j:ℝ))+1))) : False := by
  let l := (x 0).re+2*i-1
  let r := (x 16).re-2*(16-(j:ℝ))+1
  obtain ⟨f,g,a⟩ := mid
  let w (n : ℕ) := min ((f n).re-l) (r-(f n).re)
  obtain ⟨k,hk,hw⟩ := exists_min_image (Ico i (j+1)) w ⟨i,mem_Ico.mpr (by omega)⟩
  have b := (g k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).2
  have pos : 0 < w k := lt_min (sub_pos.mpr b.1) (sub_pos.mpr b.2)
  have front := (prefix_bound h hx hb i (by omega)).1 (w k) pos
  obtain ⟨rh,rb⟩ := reverse_line hx hb
  obtain ⟨t,ht,st⟩ := (prefix_bound h rh rb (16-j) (by omega)).1 (w k) pos
  have back : Pack x (j+1) 17 (fun z => r+2-w k ≤ z.re) := by
    refine ⟨fun n => -t (16-n),?_,?_⟩
    · intro n d e
      obtain ⟨u,v⟩ := ht (16-n) (by omega) (by omega)
      simp only [backwards,show 16-(16-n) = n by omega] at u
      simp only [backwards,Nat.sub_zero,Complex.neg_re,Nat.cast_sub hj] at v
      push_cast at v
      exact ⟨by rw [← dist_neg_neg,neg_neg]; exact u,by simp only [Complex.neg_re]; unfold r; linarith⟩
    · intro n d _ m e _
      simpa only [Compatible,neg_inj,dist_neg_neg] using
        st (16-n) (by omega) (by omega) (16-m) (by omega) (by omega)
  have core : Pack x i (j+1) (fun z => l+w k ≤ z.re ∧ z.re ≤ r-w k) := by
    refine ⟨f,?_,a⟩
    intro n u v
    have e := le_min_iff.mp (hw n (mem_Ico.mpr ⟨u,v⟩))
    exact ⟨(g n u v).1,by linarith [e.1],by linarith [e.2]⟩
  have lr : l+w k ≤ r-w k := by
    have e := le_min_iff.mp (le_refl (w k))
    linarith [e.1,e.2]
  have joined : Pack x 0 (j+1) (fun z => z.re ≤ r-w k) :=
    combine front core (fun z e => by unfold l at lr; linarith)
      (fun _ e => e.2) (fun _ _ u v => by unfold l at v; linarith [v.1])
  exact hb (combine joined back (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ u v => by linarith))

set_option maxHeartbeats 800000 in
theorem span (h : DiskCover.Universal 16) (hc : CapBounds)
    {x : Line} (hx : Sorted x) (hb : Blocked x) : (x 16).re - (x 0).re < 147/5 := by
  by_contra! large
  obtain ⟨rh,rb⟩ := reverse_line hx hb
  have upper (n : ℕ) (hn : n ≤ 16) := (prefix_bound h hx hb n hn).2
  have lower (n : ℕ) (hn : n ≤ 16) : (x 16).re-2*(16-(n:ℝ)) ≤ (x n).re := by
    have e := (prefix_bound h rh rb (16-n) (by omega)).2
    simp only [backwards,show 16-(16-n) = n by omega,Complex.neg_re,Nat.sub_zero,
      Nat.cast_sub hn] at e
    push_cast at e; linarith
  have gap (i j : ℕ) (hij : i+2 ≤ j) (hj : j ≤ 16) : (x i).re+1 ≤ (x j).re := by
    have t : (i:ℝ)+2 ≤ j := by exact_mod_cast hij
    linarith [upper i (by omega),lower j hj]
  have ex : ∃ k : ℕ, ∃ i j, Break x i j ∧ j-i = k := by
    obtain ⟨i,j,e⟩ := break_exists hb
    exact ⟨j-i,i,j,e,rfl⟩
  obtain ⟨i,j,⟨ij,hj,e⟩,eq⟩ := Nat.find_spec ex
  have k : j-i ≤ 9 := by
    by_contra! hn
    have t : (i:ℝ)+10 ≤ j := by exact_mod_cast (show i+10 ≤ j by omega)
    linarith [upper i (by omega),lower j hj]
  let l := (x 0).re+2*i-1
  let r := (x 16).re-2*(16-(j:ℝ))+1
  have hl : (x i).re-l ≤ 1 := by unfold l; linarith [upper i (by omega)]
  have hr : r-(x j).re ≤ 1 := by unfold r; linarith [lower j hj]
  have hs : 1+slack (j-i) ≤ (x i).re-l+(r-(x j).re) := by
    unfold slack l r; rw [Nat.cast_sub ij.le]; linarith
  apply splice h hx hb ij hj
  by_cases one : j = i+1
  · have pos : 0 < slack (j-i) := by rw [show j-i = 1 by omega]; norm_num [slack]
    have lt : l < (x i).re := by linarith
    have rt : (x i).re < r := by linarith [hx i j ij.le hj]
    rw [one] at e ⊢
    push_cast at e
    exact column lt (by rw [← one]; exact rt) (hx _ _ (by omega) (by omega)) (by linarith)
  have near (n : ℕ) (hn : n+1 ≤ 16) :
      (x n).re+388/1000 ≤ (x (n+1)).re := by
    by_contra! t
    have b : Break x n (n+1) := ⟨by omega,hn,by push_cast; linarith⟩
    exact Nat.find_min ex (show n+1-n < Nat.find ex by omega) ⟨n,n+1,b,rfl⟩
  refine strip_pack (by omega) k hc l r hl hr hs ?_ ?_
  · intro n u v
    exact ⟨hx _ _ u (by omega),fun ne => le_trans (near i (by omega))
      (hx _ _ (by omega) (by omega)),fun _ _ => gap _ _ (by omega) (by omega)⟩
  · intro n u v
    exact ⟨hx _ _ v hj,fun ne => le_trans (near n (by omega))
      (hx _ _ (by omega) hj),fun _ _ => gap _ _ (by omega) hj⟩

theorem line_bound (h : DiskCover.Universal 16) (hc : CapBounds) {p : Sites}
    (hp : Bad p) (i j : Site) : (p j).re - (p i).re < 147/5 := by
  let f := fun i => (p i).re
  let e := Tuple.sort f
  let x : Line := fun i => p (e ⟨min i 16,by omega⟩)
  have hx : Sorted x := by
    intro a b ab _
    exact Tuple.monotone_sort f (show (⟨min a 16,by omega⟩ : Site) ≤ ⟨min b 16,by omega⟩
      from Fin.mk_le_mk.mpr (by omega))
  have on (k : Site) : x k.val = p (e k) := by
    unfold x; congr 2; exact Fin.ext (min_eq_left (by omega))
  have ex (z : ℂ) (hz : z ∈ univ.image p) : ∃ n : ℕ, n < 17 ∧ x n = z := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact ⟨(e.symm k).val,(e.symm k).isLt,by rw [on,Equiv.apply_symm_apply]⟩
  have hb : Blocked x := by
    rintro ⟨g,hg,ag⟩
    let idx (z : ℂ) := if hz : z ∈ univ.image p then (ex z hz).choose else 0
    have ok z (hz : z ∈ univ.image p) : idx z < 17 ∧ x (idx z) = z := by
      simp only [idx,dite_eq_left hz]; exact (ex z hz).choose_spec
    refine hp ⟨fun z => g (idx z),?_,?_⟩
    · intro z hz
      have u := (hg (idx z) (by omega) (ok z hz).1).1
      rwa [(ok z hz).2] at u
    · intro z hz w hw
      exact ag _ (by omega) (ok z hz).1 _ (by omega) (ok w hw).1
  have a := hx 0 (e.symm i).val (by omega) (by omega)
  have b := hx (e.symm j).val 16 (by omega) le_rfl
  rw [on,Equiv.apply_symm_apply] at a b
  linarith [span h hc hx hb]

theorem diameter (h : DiskCover.Universal 16) (hc : CapBounds) {p : Sites}
    (hp : Bad p) (i j : Site) : radius p i j < 147/5 := by
  have e := line_bound h hc (hp.mul_unit (align_unit (p j-p i))) i j
  simp only [← Complex.sub_re,← mul_sub,align_self,Complex.ofReal_re] at e
  exact e

end Projection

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

/-- A single list of positive translation averages and two folded scalar signals. -/
class Data (o : outParam (Fin 2)) where
  bias : ℤ
  rTable : Fin 16 → Fin 16 → ℤ
  zTable : Fin 16 → Fin 16 → ℕ
  le : ∀ a b, zTable a b ≤ 1000000000
  taps : Fin 325 → Shift

section Operator
variable {o : Fin 2} [Data o]

def shifts := Data.taps
def b : ℝ := Data.bias / 1000000000
def rc (i : Cell) : ℝ := Data.rTable i.1 i.2 / 1000000000
def zc (i : Cell) : ℝ := Data.zTable i.1 i.2 / 1000000000
def wc (i : Cell) := (1-zc i) * (1-zc i + 2*(b-rc i))

theorem zc_bounds (i : Cell) : 0 ≤ zc i ∧ zc i ≤ 1 := by
  unfold zc
  refine ⟨by positivity, (div_le_iff₀ (by norm_num)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast Data.le i.1 i.2

def r (x : ℂ) := H x * rc (cellAt x)
def z (x : ℂ) := H x * zc (cellAt x)
def h (x : ℂ) := H x - z x
def omega (x : ℂ) := h x * (h x + 2*(b-r x))

theorem omega_eq (x : ℂ) : omega x = H x * wc (cellAt x) := by
  rcases H_binary x with e|e <;> simp [omega,h,z,r,wc,e]

theorem z_bounds (x : ℂ) : 0 ≤ z x ∧ z x ≤ H x := by
  rcases H_binary x with e|e <;> simp [z,e,zc_bounds]

def U (p : Sites) := countMiss p - 2 + Z z p
def T (p : Sites) := U p + S h p
/-- Section 1's V. The unqualified V denotes the Voronoi cell. -/
def Vaux (p : Sites) := U p + 1 - (countMiss p - 1)/12
def C (p : Sites) := Z r p - b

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

def payBound := ∑ c : Cell, ‖wc c‖
theorem wc_le (c : Cell) : ‖wc c‖ ≤ payBound :=
  single_le_sum (f := fun c => ‖wc c‖) (fun _ _ => norm_nonneg _) (mem_univ _)

def weighted (p : Sites) (i : Site) := wc (cellAt (p i)) * row p i
theorem weighted_int (p : Sites) (i : Site) :
    Integrable (fun t => weighted (place p 0 t) i) law :=
  (row_int (fun j => (place_cont p 0 j).measurable) i).bdd_mul
    (((measurable_of_countable wc).comp (cell_meas.comp
      (place_cont p 0 i).measurable))).aestronglyMeasurable
    (Eventually.of_forall fun _ => wc_le _)

theorem weighted_sum (p : Sites) : S omega p = ∑ i, weighted p i := by
  simp only [S,Z,omega_eq,weighted,row,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem singleton_int (p : Sites) : Integrable (fun t => S omega (place p 0 t)) law := by
  simp_rw [weighted_sum]
  exact integrable_finsetSum _ fun i _ => weighted_int p i
def Shift.offset (s : Shift) : ℂ := ⟨s.i/24,s.j/(24*√3)⟩

def cycleTor (x : Tor) : Tor := ![x 1,-(x 0+x 1)]
def centers (s : Shift) (j : Fin 6) : Tor :=
  let a := wrap s.offset
  let b := wrap (conj s.offset)
  ![a,cycleTor a,cycleTor (cycleTor a),b,cycleTor b,cycleTor (cycleTor b)] j

def density (w : Shift → ℕ) (x : Tor) :=
  ∑ i, (w (shifts i) : ℝ) / 1000000000 *
    ((∑ j, (smooth (x - centers (shifts i) j) + smooth (-x - centers (shifts i) j))) / 12)

omit [Data o] in
section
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

end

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

Splitting the constant terms equally among the 17 sites makes the
factorization by the character sum valid even at frequency zero. -/

def disk (x : ℂ) : ℝ := if d x < 1/12 then 1 else 0
def oneN (x : Tor) := H (rep x) - 1/17
def oneD (x : Tor) := disk (rep x)
def oneC (x : Tor) := r (rep x) - b/17
def oneU (x : Tor) := H (rep x) - 2/17 + z (rep x)
def oneV (x : Tor) := oneU x + 1/17 - oneN x * (1/12)

omit [Data o] in
section
theorem bmH : BM H := ⟨H_meas,1,H_le⟩
end

theorem bmZ : BM z := bmH.mul ((BM.finite zc).comp cell_meas)
theorem bmR : BM r := bmH.mul ((BM.finite rc).comp cell_meas)
omit [Data o] in
section
theorem bmN : BM oneN := (bmH.comp rep_meas).sub (BM.const _)
end

theorem bmC : BM oneC := (bmR.comp rep_meas).sub (BM.const _)
theorem bmU : BM oneU := ((bmH.comp rep_meas).sub (BM.const _)).add (bmZ.comp rep_meas)
theorem bmV : BM oneV := (bmU.add (BM.const _)).sub (bmN.mul (BM.const _))
omit [Data o] in
section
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

end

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

omit [Data o] in
section
theorem poses_meas (p : Sites) (i : Site) : Measurable (fun x => poses p x i) :=
  rep_meas.add measurable_const

theorem poses_upper (ht : TileBound) {p : Sites} (hp : Bad p) :
    ∀ᵐ x, countMiss (poses p x) ≤ 13 :=
  Eventually.of_forall fun x => Bad.upper ht (hp.add (rep x))

end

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

theorem fixed_rotation (hcap : TileBound) (he : ∀ k, 0 < ell P Q k) {p : Sites} (hp : Bad p) :
    0 ≤ (∫ x, S omega (fun i => x+p i) ∂shiftLaw) + ∑' k, coeff k * ‖phases p k‖^2 := by
  have lo (x) : 1 ≤ countMiss (poses p x) := (hp.add (rep x)).lower
  have ht := (poses_upper hcap hp).mono fun x hx => (pointwise (lo x) hx).1
  have hv : ∀ᵐ x, 0 ≤ family p oneV x - T (poses p x) := by
    filter_upwards [poses_upper hcap hp] with x hx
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

omit [Data o] in
section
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

theorem phases_bound (p : Sites) (k : Mode) : ‖phases p k‖ ≤ 17 := by
  unfold phases
  refine (norm_sum_le _ _).trans ?_
  simp [chi_norm,Site]

end

def radialMode (k : Mode) (d : ℝ) := coeff k * (17 + 272 * wave (‖dual k‖*d))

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
  have eq : radialMode k = fun d => 17*coeff k + (272*coeff k)*wave (‖dual k‖*d) := by
    funext d; unfold radialMode; ring
  rw [eq,avg_affine p _ _ (fun d => wave (‖dual k‖*d)),avg,pairTotal]
  unfold radius
  ring

def R (d : ℝ) := ∑' k, radialMode k d

omit [Data o] in
section
theorem wave_bound (x : ℝ) : ‖wave x‖ ≤ 1 := by
  unfold wave
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := rot) (f := fun θ => Real.cos (x * Real.cos θ))
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

end

theorem radial_summable (d : ℝ) : Summable (fun k => radialMode k d) := by
  apply Summable.of_norm_bounded (coeff_summable.norm.mul_right 289)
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
  let g := fun k => ‖coeff k‖*289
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

omit [Data o] in
section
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

end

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

omit [Data o] in
section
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

end

theorem mass (w : Shift → ℕ) :
    (average w).mult 0 = ∑ i, (w (shifts i) : ℝ)/1000000000 := by
  rw [multiplier_formula]
  have h (s : Shift) : shiftCoef s 0 = 1 := by
    norm_num [shiftCoef,chi,mFourier_zero,smoothing,taperCoef]
  simp only [h,mul_one]

omit [Data o] in
section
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

end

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

omit [Data o] in
section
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

end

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

omit [Data o] in
section
theorem hat_right (f : Signal) (a : ℝ) (k : Mode) :
    hat (fun x => f x*a) k = hat f k*a := by
  unfold hat
  simp only [Complex.ofReal_mul,← mul_assoc,integral_mul_const]

end

theorem inputs (k : Mode) :
    let one := if k = 0 then (1:ℂ) else 0
    let Hk := one - hat (smallDisk 1) k
    hat oneC k = moment rc k - b/17*one ∧
    hat oneU k = Hk - 2/17*one + moment zc k ∧
    hat oneN k = Hk - 1/17*one ∧
    hat oneV k = hat oneU k + 1/17*one - hat oneN k*(1/12) := by
  have e (a : ℝ) : hat (fun _ => a) k = a * (if k = 0 then (1:ℂ) else 0) := by
    rw [constant_hat]; split <;> simp
  have hr : hat (fun x => r (rep x)) k = (moment rc k : ℂ) := tile_hat _ _
  have hz : hat (fun x => z (rep x)) k = (moment zc k : ℂ) := tile_hat _ _
  have hv : hat oneV k = hat oneU k + 1/17*(if k = 0 then (1:ℂ) else 0) -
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
  let c := 17*moment rc 0 - b
  let u := mu - 2 + 17*moment zc 0
  let m := mu - 1
  realCoeff 0 c u m (17*π/(144*area)) (u+1-m/12)

theorem coeff_zero : 289*coeff 0 = constantMode := by
  obtain ⟨hc,hu,hn,hv⟩ := inputs 0
  have hd : hat oneD 0 = ((π*(1/12)^2/area : ℝ) : ℂ) :=
    disk_mean (by norm_num : (0:ℝ) ≤ 1/12) (by norm_num)
  simp only [ite_true,disk_mean zero_le_one le_rfl,one_pow,mul_one] at hc hu hn hv
  rw [hu,hn] at hv
  let c := moment rc 0-b/17
  let u := q-2/17+moment zc 0
  let n := q-1/17
  let d := π*(1/12)^2/area
  let v := u+1/17-n/12
  have e : coeff 0 = realCoeff 0 c u n d v := by
    apply coeff_eval
    · rw [hc]; unfold c; push_cast; rfl
    · rw [hu]; unfold u q; push_cast; rfl
    · rw [hn]; unfold n q; push_cast; rfl
    · exact hd
    · rw [hv]; unfold v u n q; push_cast; ring
  have scale (k : Mode) (c u n d v : ℝ) :
      289*realCoeff k c u n d v = realCoeff k (17*c) (17*u) (17*n) (17*d) (17*v) := by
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
    R d = constantMode +
      ∑' k : Mode, if k = 0 then 0 else nonconstant k * (17+272*wave (‖dual k‖*d)) := by
  rw [R,(radial_summable d).tsum_eq_add_tsum_ite 0]
  have hz : dual 0 = 0 := by apply Complex.ext <;> simp [dual]
  have e : radialMode 0 d = constantMode := by
    rw [radialMode,hz,norm_zero,zero_mul,show wave 0 = 1 by simp [wave],← coeff_zero]
    ring
  rw [e]
  apply congrArg (constantMode + ·)
  apply tsum_congr
  intro k
  split
  · rfl
  · rename_i hk; rw [radialMode,coeff_nonzero hk]

theorem rotation_bound (hcap : TileBound) (he : ∀ k, 0 < ell P Q k) {p : Sites} (hp : Bad p) :
    0 ≤ (∫ t, S omega (place p 0 t) ∂law) + avg p R := by
  have hi := singleton_int p
  have ha := average_series p
  have h : 0 ≤ ∫ θ, (∫ x, S omega (place p 0 (θ,x)) ∂shiftLaw) + series p θ ∂rot := by
    apply integral_nonneg
    intro θ
    have eq (x : ℂ) : place p 0 (θ,x) = fun i => x + rotated p θ i := by
      funext i; simp only [place,rotated,zero_add]
    simp_rw [eq]
    exact fixed_rotation hcap he (p := rotated p θ) (hp.rotate θ)
  rw [integral_add hi.integral_prod_left ha.1,ha.2,← integral_prod _ hi] at h
  exact h

/-- Only the finitely many modes tested by the interval verifier are needed. -/
theorem ell_of_cutoff (he : ∀ k, ‖dual k‖ ≤ 176*π → 0 < ell P Q k) (k : Mode) :
    0 < ell P Q k := by
  rcases le_or_gt ‖dual k‖ (176*π) with h|h
  · exact he k h
  rw [(tail_formula k (by linarith [Real.pi_pos])).1]
  exact zero_lt_one

theorem exact_tail (k : Mode) (hk : 176*π < ‖dual k‖) :
    ell P Q k = 1 ∧ coeff k = (moment rc k)^2 := by
  have h : k ≠ 0 := by
    rintro rfl
    rw [show dual 0 = 0 by apply Complex.ext <;> simp [dual], norm_zero] at hk
    linarith [Real.pi_pos]
  have e := (inputs k).1
  simp only [ite_eq_right h,mul_zero,sub_zero] at e
  rw [(tail_formula k (by linarith [Real.pi_pos])).2,e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact ⟨(tail_formula k (by linarith [Real.pi_pos])).1,rfl⟩

end Operator

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
@[instance_reducible] def list0 : Data 0 where
  bias := 1056972070
  rTable := ![![184616840, 339755714, 461282654, 557305943, 645517003, 702207744, 764519731, 817970855, 873366857, 926478467, 969000312, 1006739512, 1041196577, 1041605561, 1070428201, 1076728393],
    ![100438658, 233271165, 345810856, 439592811, 537763479, 599081619, 662700474, 723827963, 782314283, 830256928, 879721959, 919337057, 950874736, 984177969, 998625134, 1020417904],
    ![-57016864, 49965830, 139340111, 218724953, 308638576, 384385411, 446828727, 507129133, 573269774, 640117998, 703764316, 755112470, 786592222, 826588590, 828487749, 846340287],
    ![-228759121, -139476699, -72193211, -8715859, 61060679, 122346209, 177796763, 227130158, 279483237, 334629678, 384047318, 430686639, 474506838, 525728095, 540269962, 538652111],
    ![-387218881, -299807362, -236117363, -183032424, -122120151, -73975951, -18815132, 34922210, 86074263, 129746350, 174289553, 214747962, 249854564, 283573087, 319156342, 352218478],
    ![-487722168, -412763305, -354819094, -308055433, -261750020, -226050978, -189290701, -150879261, -111473164, -86498414, -49613694, -18806643, 10766339, 45294619, 73115807, 101914939],
    ![-530328216, -472947043, -430635458, -387358614, -345818902, -313442474, -283203128, -251238082, -222219278, -195082924, -173024535, -146691409, -121477037, -95069902, -70701095, -62230521],
    ![-556912952, -513096568, -478221617, -448324518, -418848848, -393249766, -366643119, -338944135, -311164101, -285520085, -263247358, -242268772, -222567614, -202118633, -184132687, -165894821],
    ![-564383992, -529020060, -501013843, -475218432, -452140504, -433137523, -414804969, -396688388, -378406598, -360224143, -338991947, -319743646, -300610390, -282891964, -265981046, -248774747],
    ![-556044632, -527002220, -505189133, -486299740, -469567389, -456031817, -442605560, -429577163, -416453161, -403402897, -390804019, -378270534, -365853563, -353946391, -342070692, -330568268],
    ![-534477837, -512183088, -495608050, -481270739, -469570094, -460573063, -451960188, -443915436, -435982994, -426967673, -419628479, -411548628, -402784998, -393372661, -384447977, -375644850],
    ![-511642766, -493991083, -481043353, -469489325, -461761127, -454776735, -448090278, -441639005, -435855514, -429914941, -424147098, -418345825, -412584858, -406424474, -401152201, -395619383],
    ![-486748782, -473401604, -463844487, -455648090, -449314286, -444238733, -439401823, -434788929, -430320960, -425959638, -421775324, -417709697, -413546017, -409547821, -405694855, -401947111],
    ![-442528566, -433121960, -426488962, -420628325, -416938660, -413714595, -410668435, -407751422, -404934630, -402177765, -399573303, -397125204, -394686946, -392301732, -390021294, -387836226],
    ![-414827673, -409908222, -406041643, -402721109, -400951984, -399480966, -398079547, -396731158, -395136927, -393477144, -391894240, -390380647, -388874962, -387536689, -386638674, -385542402],
    ![-401947519, -399931134, -398511104, -397315525, -396583414, -395885800, -395031222, -394329948, -393696727, -393097675, -392522688, -391970036, -391413718, -390870855, -390340575, -389810403]]
  zTable := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1986044, 43095513, 34924597, 63897084],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1901068, 4513284, 29771461],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9309539, 73512315, 126698334],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35397860, 163136405],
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
  le := by decide +kernel
  taps := ![⟨0,0,0,0,0,44501097⟩, ⟨1,0,0,0,0,95810520⟩, ⟨1,1,0,0,0,582719822⟩, ⟨2,0,0,0,0,225715809⟩,
    ⟨2,1,0,0,0,1139662297⟩, ⟨2,2,0,0,0,498522351⟩, ⟨3,0,0,0,0,326999412⟩, ⟨3,1,0,0,0,405412440⟩,
    ⟨3,2,0,0,0,694115238⟩, ⟨3,3,0,0,0,0⟩, ⟨4,0,0,0,0,16979770⟩, ⟨4,1,0,0,0,78029619⟩,
    ⟨4,2,0,0,0,54767448⟩, ⟨4,3,0,0,0,72349500⟩, ⟨4,4,0,0,0,226803484⟩, ⟨5,0,0,0,0,197478881⟩,
    ⟨5,1,0,0,0,0⟩, ⟨5,2,0,0,0,168698324⟩, ⟨5,3,0,0,0,595551872⟩, ⟨5,4,0,0,0,315770065⟩,
    ⟨5,5,0,0,0,114827732⟩, ⟨6,0,0,0,0,0⟩, ⟨6,1,0,0,0,0⟩, ⟨6,2,0,0,0,0⟩,
    ⟨6,3,0,0,0,0⟩, ⟨6,4,0,0,0,0⟩, ⟨6,5,0,0,0,0⟩, ⟨6,6,0,0,0,0⟩,
    ⟨7,0,118,0,0,0⟩, ⟨7,1,0,0,0,0⟩, ⟨7,2,0,0,0,0⟩, ⟨7,3,0,0,0,0⟩,
    ⟨7,4,160,0,0,0⟩, ⟨7,5,0,0,0,0⟩, ⟨7,6,0,0,0,0⟩, ⟨7,7,0,0,0,0⟩,
    ⟨8,0,19091242,0,0,0⟩, ⟨8,1,15929509,0,0,0⟩, ⟨8,2,8217564,0,0,0⟩, ⟨8,3,2374375,0,0,0⟩,
    ⟨8,4,195,0,0,0⟩, ⟨8,5,1195070,0,0,0⟩, ⟨8,6,0,0,0,0⟩, ⟨8,7,1841838,0,0,0⟩,
    ⟨8,8,178226,0,0,0⟩, ⟨9,0,30318160,0,0,0⟩, ⟨9,1,28323417,0,0,0⟩, ⟨9,2,22568889,0,0,0⟩,
    ⟨9,3,14583640,0,0,0⟩, ⟨9,4,9423190,0,0,0⟩, ⟨9,5,4625878,0,0,0⟩, ⟨9,6,947128,0,0,0⟩,
    ⟨9,7,14145050,0,0,0⟩, ⟨9,8,0,0,0,0⟩, ⟨9,9,0,0,0,0⟩, ⟨10,0,33019325,0,0,0⟩,
    ⟨10,1,39279752,0,0,0⟩, ⟨10,2,28510472,0,0,0⟩, ⟨10,3,19597045,0,0,0⟩, ⟨10,4,8490210,0,0,0⟩,
    ⟨10,5,661853,0,0,0⟩, ⟨10,6,0,0,0,0⟩, ⟨10,7,0,0,0,0⟩, ⟨10,8,0,0,0,0⟩,
    ⟨10,9,0,0,0,0⟩, ⟨10,10,0,0,0,0⟩, ⟨11,0,25447885,0,0,0⟩, ⟨11,1,25277270,0,0,0⟩,
    ⟨11,2,21706515,0,0,0⟩, ⟨11,3,12067197,0,0,0⟩, ⟨11,4,4268325,0,0,0⟩, ⟨11,5,3144452,0,0,0⟩,
    ⟨11,6,1574729,0,0,0⟩, ⟨11,7,0,0,0,0⟩, ⟨11,8,0,0,0,0⟩, ⟨11,9,0,0,0,0⟩,
    ⟨11,10,0,0,0,0⟩, ⟨11,11,0,0,0,0⟩, ⟨12,0,14259103,0,0,0⟩, ⟨12,1,15023900,0,0,0⟩,
    ⟨12,2,14882083,0,0,0⟩, ⟨12,3,10975130,0,0,0⟩, ⟨12,4,3061118,0,0,0⟩, ⟨12,5,0,0,0,0⟩,
    ⟨12,6,0,0,0,0⟩, ⟨12,7,0,0,0,0⟩, ⟨12,8,0,0,0,0⟩, ⟨12,9,0,0,0,0⟩,
    ⟨12,10,0,0,0,0⟩, ⟨12,11,0,0,0,0⟩, ⟨12,12,0,0,0,0⟩, ⟨13,0,14091298,0,0,0⟩,
    ⟨13,1,15283657,0,0,0⟩, ⟨13,2,16532506,0,0,0⟩, ⟨13,3,16161608,0,0,0⟩, ⟨13,4,12680127,0,0,0⟩,
    ⟨13,5,5762305,0,0,0⟩, ⟨13,6,0,0,0,0⟩, ⟨13,7,0,0,0,0⟩, ⟨13,8,0,0,0,0⟩,
    ⟨13,9,0,0,0,0⟩, ⟨13,10,0,0,0,0⟩, ⟨13,11,0,0,0,0⟩, ⟨13,12,0,0,0,0⟩,
    ⟨13,13,0,0,0,0⟩, ⟨14,0,25493510,0,0,0⟩, ⟨14,1,26207074,0,0,0⟩, ⟨14,2,26731738,0,0,0⟩,
    ⟨14,3,25401102,0,0,0⟩, ⟨14,4,21446442,0,0,0⟩, ⟨14,5,13875173,0,0,0⟩, ⟨14,6,1377385,0,0,0⟩,
    ⟨14,7,0,0,0,0⟩, ⟨14,8,0,0,0,0⟩, ⟨14,9,0,0,0,0⟩, ⟨14,10,0,0,0,0⟩,
    ⟨14,11,0,0,0,0⟩, ⟨14,12,0,0,0,0⟩, ⟨14,13,0,0,0,0⟩, ⟨14,14,0,0,0,0⟩,
    ⟨15,0,25967961,0,0,0⟩, ⟨15,1,27734577,0,0,0⟩, ⟨15,2,30491925,0,0,0⟩, ⟨15,3,30785684,0,0,0⟩,
    ⟨15,4,27142260,0,0,0⟩, ⟨15,5,19573891,0,0,0⟩, ⟨15,6,8009601,0,0,0⟩, ⟨15,7,0,0,0,0⟩,
    ⟨15,8,0,0,0,0⟩, ⟨15,9,0,0,0,0⟩, ⟨15,10,0,0,0,0⟩, ⟨15,11,0,0,0,0⟩,
    ⟨15,12,0,0,0,0⟩, ⟨15,13,0,0,0,0⟩, ⟨15,14,0,0,0,0⟩, ⟨15,15,0,0,0,0⟩,
    ⟨16,0,17918531,0,0,0⟩, ⟨16,1,20190930,0,0,0⟩, ⟨16,2,24289752,0,0,0⟩, ⟨16,3,26641334,0,0,0⟩,
    ⟨16,4,25510548,0,0,0⟩, ⟨16,5,20515044,0,0,0⟩, ⟨16,6,13944881,0,0,0⟩, ⟨16,7,7096352,0,0,0⟩,
    ⟨16,8,0,0,0,0⟩, ⟨16,9,1416211,0,0,0⟩, ⟨16,10,0,0,0,0⟩, ⟨16,11,0,0,0,0⟩,
    ⟨16,12,0,0,0,0⟩, ⟨16,13,0,0,0,0⟩, ⟨16,14,0,0,0,0⟩, ⟨16,15,0,0,0,0⟩,
    ⟨16,16,0,0,0,0⟩, ⟨17,0,10953161,0,0,0⟩, ⟨17,1,13139462,0,0,0⟩, ⟨17,2,17640309,0,0,0⟩,
    ⟨17,3,21745318,0,0,0⟩, ⟨17,4,22969818,0,0,0⟩, ⟨17,5,20129954,0,0,0⟩, ⟨17,6,15785935,0,0,0⟩,
    ⟨17,7,13481779,0,0,0⟩, ⟨17,8,14184784,0,0,0⟩, ⟨17,9,15577457,0,0,0⟩, ⟨17,10,14159096,0,0,0⟩,
    ⟨17,11,0,0,0,0⟩, ⟨17,12,7191405,0,0,0⟩, ⟨17,13,0,0,0,0⟩, ⟨17,14,0,0,0,0⟩,
    ⟨17,15,0,0,0,0⟩, ⟨17,16,0,0,0,0⟩, ⟨17,17,0,0,0,0⟩, ⟨18,0,4155327,0,0,0⟩,
    ⟨18,1,6150694,0,0,0⟩, ⟨18,2,10993853,0,0,0⟩, ⟨18,3,16826606,0,0,0⟩, ⟨18,4,20079997,0,0,0⟩,
    ⟨18,5,17191077,0,0,0⟩, ⟨18,6,11032956,0,0,0⟩, ⟨18,7,7561599,0,0,0⟩, ⟨18,8,10559140,0,0,0⟩,
    ⟨18,9,20707354,0,0,0⟩, ⟨18,10,33583447,0,0,0⟩, ⟨18,11,26382637,0,0,0⟩, ⟨18,12,8648833,0,0,0⟩,
    ⟨18,13,0,0,0,0⟩, ⟨18,14,9812114,0,0,0⟩, ⟨18,15,0,0,0,0⟩, ⟨18,16,0,0,0,0⟩,
    ⟨18,17,0,0,0,0⟩, ⟨18,18,0,0,0,0⟩, ⟨19,0,1026399,0,0,0⟩, ⟨19,1,0,0,0,0⟩,
    ⟨19,2,3970019,0,0,0⟩, ⟨19,3,8777174,0,0,0⟩, ⟨19,4,11317971,0,0,0⟩, ⟨19,5,8374254,0,0,0⟩,
    ⟨19,6,4834224,0,0,0⟩, ⟨19,7,2823297,0,0,0⟩, ⟨19,8,7108760,0,0,0⟩, ⟨19,9,21516277,0,0,0⟩,
    ⟨19,10,34148047,0,0,0⟩, ⟨19,11,42015459,0,0,0⟩, ⟨19,12,27537228,0,0,0⟩, ⟨19,13,9707073,0,0,0⟩,
    ⟨19,14,0,0,0,0⟩, ⟨19,15,0,0,0,0⟩, ⟨19,16,0,0,0,0⟩, ⟨19,17,0,0,0,0⟩,
    ⟨19,18,0,0,0,0⟩, ⟨19,19,0,0,0,933010287⟩, ⟨20,0,779178,0,0,0⟩, ⟨20,1,991574,0,0,0⟩,
    ⟨20,2,1862948,0,0,0⟩, ⟨20,3,834275,0,0,0⟩, ⟨20,4,1452294,0,0,0⟩, ⟨20,5,2861249,0,0,0⟩,
    ⟨20,6,3419988,0,0,0⟩, ⟨20,7,3613480,0,0,0⟩, ⟨20,8,6632954,0,0,0⟩, ⟨20,9,15053326,0,0,0⟩,
    ⟨20,10,31654005,0,0,0⟩, ⟨20,11,41455936,0,0,0⟩, ⟨20,12,32947614,0,0,0⟩, ⟨20,13,15969895,0,0,0⟩,
    ⟨20,14,0,0,0,0⟩, ⟨20,15,0,0,0,0⟩, ⟨20,16,0,0,0,0⟩, ⟨20,17,0,0,0,0⟩,
    ⟨20,18,0,0,0,0⟩, ⟨20,19,0,0,0,0⟩, ⟨20,20,0,0,0,0⟩, ⟨21,0,937424,0,0,0⟩,
    ⟨21,1,866043,0,0,0⟩, ⟨21,2,762806,0,0,0⟩, ⟨21,3,606977,0,0,0⟩, ⟨21,4,986725,0,0,0⟩,
    ⟨21,5,3328276,0,0,0⟩, ⟨21,6,4935884,0,0,0⟩, ⟨21,7,4905480,0,0,0⟩, ⟨21,8,6456381,0,0,0⟩,
    ⟨21,9,12359214,0,0,0⟩, ⟨21,10,24529245,0,0,0⟩, ⟨21,11,41613562,0,0,0⟩, ⟨21,12,35146667,0,0,0⟩,
    ⟨21,13,18933564,0,0,0⟩, ⟨21,14,0,0,0,0⟩, ⟨21,15,0,0,0,0⟩, ⟨21,16,0,0,0,0⟩,
    ⟨21,17,0,0,0,0⟩, ⟨21,18,0,0,0,0⟩, ⟨21,19,0,0,0,0⟩, ⟨21,20,0,0,0,0⟩,
    ⟨21,21,0,0,0,0⟩, ⟨22,0,866320,0,0,0⟩, ⟨22,1,918294,0,0,0⟩, ⟨22,2,1222781,0,0,0⟩,
    ⟨22,3,1290120,0,0,0⟩, ⟨22,4,4325317,0,0,0⟩, ⟨22,5,5868379,0,0,0⟩, ⟨22,6,7476211,0,0,0⟩,
    ⟨22,7,6755878,0,0,0⟩, ⟨22,8,7400958,0,0,0⟩, ⟨22,9,12236814,0,0,0⟩, ⟨22,10,23582199,0,0,0⟩,
    ⟨22,11,47076702,0,0,0⟩, ⟨22,12,42141991,0,0,0⟩, ⟨22,13,24177116,0,0,0⟩, ⟨22,14,0,0,0,0⟩,
    ⟨22,15,0,0,0,0⟩, ⟨22,16,0,0,0,0⟩, ⟨22,17,0,0,0,0⟩, ⟨22,18,0,0,0,0⟩,
    ⟨22,19,0,0,0,0⟩, ⟨22,20,0,0,0,0⟩, ⟨22,21,0,0,0,0⟩, ⟨22,22,0,0,0,0⟩,
    ⟨23,0,4674894,0,0,0⟩, ⟨23,1,4374596,0,0,0⟩, ⟨23,2,4280886,0,0,0⟩, ⟨23,3,4121270,0,0,0⟩,
    ⟨23,4,7127581,0,0,0⟩, ⟨23,5,6769830,0,0,0⟩, ⟨23,6,7528558,0,0,0⟩, ⟨23,7,5185514,0,0,0⟩,
    ⟨23,8,3588342,0,0,0⟩, ⟨23,9,6447230,0,0,0⟩, ⟨23,10,18152410,0,0,0⟩, ⟨23,11,38487554,0,0,0⟩,
    ⟨23,12,40733366,0,0,0⟩, ⟨23,13,22179280,0,0,0⟩, ⟨23,14,1246727,0,0,0⟩, ⟨23,15,0,0,0,0⟩,
    ⟨23,16,0,0,0,0⟩, ⟨23,17,0,0,0,0⟩, ⟨23,18,0,0,0,0⟩, ⟨23,19,0,0,0,0⟩,
    ⟨23,20,0,0,0,0⟩, ⟨23,21,0,0,0,0⟩, ⟨23,22,0,178507115,0,0⟩, ⟨23,23,0,257169292,0,0⟩,
    ⟨24,0,6800553,0,0,0⟩, ⟨24,1,6367195,0,0,0⟩, ⟨24,2,5713256,0,0,0⟩, ⟨24,3,5164658,0,0,0⟩,
    ⟨24,4,7573724,0,0,0⟩, ⟨24,5,6265252,0,0,0⟩, ⟨24,6,6382996,0,0,0⟩, ⟨24,7,2939980,0,0,0⟩,
    ⟨24,8,2282710,0,0,0⟩, ⟨24,9,2017738,0,0,0⟩, ⟨24,10,11267070,0,0,0⟩, ⟨24,11,31781153,0,0,0⟩,
    ⟨24,12,38445524,0,0,0⟩, ⟨24,13,23905760,0,0,0⟩, ⟨24,14,2505539,0,0,0⟩, ⟨24,15,0,0,0,0⟩,
    ⟨24,16,0,0,0,0⟩, ⟨24,17,0,0,0,0⟩, ⟨24,18,0,0,0,0⟩, ⟨24,19,0,0,0,0⟩,
    ⟨24,20,0,0,0,0⟩, ⟨24,21,0,0,0,0⟩, ⟨24,22,0,156148825,0,0⟩, ⟨24,23,0,98013900,0,0⟩,
    ⟨24,24,0,26476323,0,0⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
@[instance_reducible] def list1 : Data 1 where
  bias := 396758968
  rTable := ![![-28947254, 88516499, 181499365, 260821837, 246397127, 230241942, 221084374, 196479847, 181591778, 185117174, 190867144, 213207872, 210930569, 228983886, 239146115, 247399854],
    ![-51256412, 63447460, 151372917, 223301934, 278343588, 242812941, 230581310, 223482753, 213427487, 208111582, 199901347, 168383010, 251257235, 188476192, 202033704, 217420238],
    ![-88159586, 12781984, 94939751, 164979717, 234817968, 289315639, 247175362, 235461341, 231943505, 231080756, 222545797, 208643879, 160418558, 146540719, 175026064, 192943485],
    ![-141656889, -52516396, 15013669, 75875514, 138077625, 189813287, 235969380, 254080285, 224830328, 218924448, 215202286, 209145514, 192041454, 172366715, 173927220, 127839309],
    ![-206436226, -123712971, -60405702, -5349297, 53331457, 100621586, 150315613, 197914426, 241950223, 279915136, 249903028, 232599760, 218017980, 206465530, 200245198, 191907847],
    ![-267827420, -195425970, -139107948, -91020357, -44083256, -5371848, 33860249, 73351142, 114389731, 140510563, 177132123, 210464467, 242019740, 273432048, 248025938, 222384222],
    ![-313806562, -258834546, -215703011, -174234348, -133891060, -100983662, -69026101, -35250151, -4011423, 25342469, 50597975, 78428593, 105869718, 133268934, 159723865, 173553077],
    ![-352409037, -308251961, -274079109, -244324650, -216534037, -191989075, -166574116, -140715128, -114694355, -89641210, -67267435, -45567238, -24706241, -3864834, 15650027, 35755739],
    ![-370713778, -334051333, -305836917, -280837104, -259882509, -242714253, -226565757, -210659331, -194594926, -178670906, -160721959, -142956638, -125437481, -108634517, -91594086, -74567674],
    ![-373904039, -345075060, -323573884, -304648209, -288303397, -275265867, -262755207, -250510378, -238562997, -226981504, -215552408, -203974948, -192361176, -180394900, -168888605, -157693330],
    ![-353584443, -330672237, -313927297, -299473480, -287871781, -278345049, -269399665, -260839745, -252368581, -242804785, -235766941, -227336814, -218689375, -209322218, -201011166, -192709580],
    ![-324052971, -306303650, -293059292, -281464167, -273644655, -266596748, -259778921, -253170436, -247016706, -240982434, -235242005, -229308688, -223264617, -216623531, -211089501, -205288098],
    ![-296472794, -283286986, -273698436, -265465534, -259408136, -254402151, -249646694, -245119484, -240714605, -236453453, -232430735, -228421852, -224213275, -220157400, -216242636, -212354145],
    ![-268166737, -259184711, -252757861, -247068516, -243533072, -240387627, -237434337, -234589821, -231855714, -229208752, -226638520, -224166756, -221691303, -219305045, -216977439, -214711485],
    ![-256482131, -251164311, -247463553, -244315170, -242718672, -241293829, -239896132, -238544885, -236954056, -235298374, -233715290, -232194477, -230683544, -229334093, -228406649, -227288048],
    ![-249503233, -247132397, -245491065, -244128904, -243314098, -242618246, -241962402, -241335964, -240734085, -240151314, -239588993, -239043129, -238494876, -237957716, -237430431, -236915661]]
  zTable := ![![0, 0, 0, 0, 209649833, 324146508, 407470985, 494714519, 559413944, 595526446, 600000000, 600000000, 600000000, 600000000, 600000000, 600000000],
    ![0, 0, 0, 0, 60636344, 235192639, 329945726, 399203891, 463503032, 508445119, 550230362, 600000000, 494707935, 600000000, 600000000, 600000000],
    ![0, 0, 0, 0, 0, 5602357, 189031940, 278696967, 349467201, 400950550, 452472681, 500868996, 592465332, 600000000, 600000000, 600000000],
    ![0, 0, 0, 0, 0, 0, 0, 55638139, 190010393, 264125368, 318825951, 366557678, 423280112, 480501520, 510996969, 600000000],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2009425, 129938408, 215978616, 282069448, 333500818, 370926785, 408339287],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68607, 93967050, 177840875],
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
  le := by decide +kernel
  taps := ![⟨0,0,0,0,0,1417830⟩, ⟨1,0,0,0,0,3853502⟩, ⟨1,1,0,0,0,249822932⟩, ⟨2,0,0,0,0,69304007⟩,
    ⟨2,1,0,0,0,265643953⟩, ⟨2,2,0,0,0,280974847⟩, ⟨3,0,0,0,0,210289625⟩, ⟨3,1,0,0,0,191106515⟩,
    ⟨3,2,0,0,0,167796813⟩, ⟨3,3,0,0,0,108448971⟩, ⟨4,0,0,0,0,102539556⟩, ⟨4,1,0,0,0,27138304⟩,
    ⟨4,2,0,0,0,39178553⟩, ⟨4,3,0,0,0,12943681⟩, ⟨4,4,0,0,0,233363065⟩, ⟨5,0,0,0,0,58503386⟩,
    ⟨5,1,0,0,0,559622960⟩, ⟨5,2,0,0,0,195407901⟩, ⟨5,3,0,0,0,436947220⟩, ⟨5,4,0,0,0,256506762⟩,
    ⟨5,5,0,0,0,1900685⟩, ⟨6,0,0,0,0,0⟩, ⟨6,1,0,0,0,0⟩, ⟨6,2,0,0,0,0⟩,
    ⟨6,3,0,0,0,0⟩, ⟨6,4,0,0,0,0⟩, ⟨6,5,0,0,0,0⟩, ⟨6,6,0,0,0,0⟩,
    ⟨7,0,0,0,0,0⟩, ⟨7,1,0,0,0,0⟩, ⟨7,2,0,0,0,0⟩, ⟨7,3,0,0,0,0⟩,
    ⟨7,4,0,0,0,0⟩, ⟨7,5,0,0,0,0⟩, ⟨7,6,0,0,0,0⟩, ⟨7,7,0,0,0,0⟩,
    ⟨8,0,0,0,0,0⟩, ⟨8,1,0,0,0,0⟩, ⟨8,2,0,0,0,0⟩, ⟨8,3,0,0,0,0⟩,
    ⟨8,4,0,0,0,0⟩, ⟨8,5,0,0,0,0⟩, ⟨8,6,0,0,0,0⟩, ⟨8,7,0,0,0,0⟩,
    ⟨8,8,0,0,0,0⟩, ⟨9,0,0,0,0,0⟩, ⟨9,1,0,0,0,0⟩, ⟨9,2,0,0,0,0⟩,
    ⟨9,3,0,0,0,0⟩, ⟨9,4,0,0,0,0⟩, ⟨9,5,0,0,0,0⟩, ⟨9,6,0,0,0,0⟩,
    ⟨9,7,0,0,0,0⟩, ⟨9,8,0,0,0,0⟩, ⟨9,9,0,0,0,0⟩, ⟨10,0,17898358,0,0,0⟩,
    ⟨10,1,12957456,0,0,0⟩, ⟨10,2,0,0,0,0⟩, ⟨10,3,0,0,0,0⟩, ⟨10,4,0,0,0,0⟩,
    ⟨10,5,0,0,0,0⟩, ⟨10,6,0,0,0,0⟩, ⟨10,7,0,0,0,0⟩, ⟨10,8,0,0,0,0⟩,
    ⟨10,9,0,0,0,0⟩, ⟨10,10,0,0,0,0⟩, ⟨11,0,24239272,0,0,0⟩, ⟨11,1,22023457,0,0,0⟩,
    ⟨11,2,10281086,0,0,0⟩, ⟨11,3,0,0,0,0⟩, ⟨11,4,0,0,0,0⟩, ⟨11,5,0,0,0,0⟩,
    ⟨11,6,0,0,0,0⟩, ⟨11,7,0,0,0,0⟩, ⟨11,8,0,0,0,0⟩, ⟨11,9,0,0,0,0⟩,
    ⟨11,10,0,0,0,0⟩, ⟨11,11,0,0,0,0⟩, ⟨12,0,12244147,0,0,0⟩, ⟨12,1,14021061,0,0,0⟩,
    ⟨12,2,12985688,0,0,0⟩, ⟨12,3,0,0,0,0⟩, ⟨12,4,0,0,0,0⟩, ⟨12,5,0,0,0,0⟩,
    ⟨12,6,0,0,0,0⟩, ⟨12,7,0,0,0,0⟩, ⟨12,8,0,0,0,0⟩, ⟨12,9,0,0,0,0⟩,
    ⟨12,10,0,0,0,0⟩, ⟨12,11,0,0,0,0⟩, ⟨12,12,0,0,0,0⟩, ⟨13,0,18258592,0,0,0⟩,
    ⟨13,1,21566391,0,0,0⟩, ⟨13,2,24283272,0,0,0⟩, ⟨13,3,15738766,0,0,0⟩, ⟨13,4,0,0,0,0⟩,
    ⟨13,5,0,0,0,0⟩, ⟨13,6,0,0,0,0⟩, ⟨13,7,0,0,0,0⟩, ⟨13,8,0,0,0,0⟩,
    ⟨13,9,0,0,0,0⟩, ⟨13,10,0,0,0,0⟩, ⟨13,11,0,0,0,0⟩, ⟨13,12,0,0,0,0⟩,
    ⟨13,13,0,0,0,0⟩, ⟨14,0,32819670,0,0,0⟩, ⟨14,1,34116685,0,0,0⟩, ⟨14,2,33196417,0,0,0⟩,
    ⟨14,3,21133690,0,0,0⟩, ⟨14,4,73129,0,0,0⟩, ⟨14,5,0,0,0,0⟩, ⟨14,6,0,0,0,0⟩,
    ⟨14,7,0,0,0,0⟩, ⟨14,8,0,0,0,0⟩, ⟨14,9,0,0,0,0⟩, ⟨14,10,0,0,0,0⟩,
    ⟨14,11,0,0,0,0⟩, ⟨14,12,0,0,0,0⟩, ⟨14,13,0,0,0,0⟩, ⟨14,14,0,0,0,0⟩,
    ⟨15,0,0,0,0,0⟩, ⟨15,1,0,0,0,0⟩, ⟨15,2,2559150,0,0,0⟩, ⟨15,3,0,0,0,0⟩,
    ⟨15,4,0,0,0,0⟩, ⟨15,5,0,0,0,0⟩, ⟨15,6,0,0,0,0⟩, ⟨15,7,0,0,0,0⟩,
    ⟨15,8,0,0,0,0⟩, ⟨15,9,0,0,0,0⟩, ⟨15,10,0,0,0,0⟩, ⟨15,11,0,0,0,0⟩,
    ⟨15,12,0,0,0,0⟩, ⟨15,13,0,0,0,0⟩, ⟨15,14,0,0,0,0⟩, ⟨15,15,0,0,0,0⟩,
    ⟨16,0,0,0,0,0⟩, ⟨16,1,0,0,0,0⟩, ⟨16,2,0,0,0,0⟩, ⟨16,3,0,0,0,0⟩,
    ⟨16,4,0,0,0,0⟩, ⟨16,5,0,0,0,0⟩, ⟨16,6,0,0,0,0⟩, ⟨16,7,0,0,0,0⟩,
    ⟨16,8,0,0,0,0⟩, ⟨16,9,0,0,0,0⟩, ⟨16,10,0,0,0,0⟩, ⟨16,11,0,0,0,0⟩,
    ⟨16,12,0,0,0,0⟩, ⟨16,13,0,0,0,0⟩, ⟨16,14,0,0,0,0⟩, ⟨16,15,0,0,0,0⟩,
    ⟨16,16,0,0,0,0⟩, ⟨17,0,0,0,0,0⟩, ⟨17,1,0,0,0,0⟩, ⟨17,2,0,0,0,0⟩,
    ⟨17,3,0,0,0,0⟩, ⟨17,4,0,0,0,0⟩, ⟨17,5,0,0,0,0⟩, ⟨17,6,0,0,0,0⟩,
    ⟨17,7,0,0,0,0⟩, ⟨17,8,0,0,0,0⟩, ⟨17,9,0,0,0,0⟩, ⟨17,10,0,0,0,0⟩,
    ⟨17,11,0,0,0,0⟩, ⟨17,12,0,0,0,0⟩, ⟨17,13,0,0,0,0⟩, ⟨17,14,0,0,0,0⟩,
    ⟨17,15,0,0,0,0⟩, ⟨17,16,0,0,0,0⟩, ⟨17,17,0,0,0,0⟩, ⟨18,0,0,0,0,0⟩,
    ⟨18,1,0,0,0,0⟩, ⟨18,2,0,0,0,0⟩, ⟨18,3,0,0,0,0⟩, ⟨18,4,0,0,0,0⟩,
    ⟨18,5,0,0,0,0⟩, ⟨18,6,0,0,0,0⟩, ⟨18,7,0,0,0,0⟩, ⟨18,8,0,0,0,0⟩,
    ⟨18,9,0,0,0,0⟩, ⟨18,10,0,0,0,0⟩, ⟨18,11,0,0,0,0⟩, ⟨18,12,0,0,0,0⟩,
    ⟨18,13,0,0,0,0⟩, ⟨18,14,0,0,0,0⟩, ⟨18,15,0,0,0,0⟩, ⟨18,16,0,0,0,0⟩,
    ⟨18,17,0,0,0,0⟩, ⟨18,18,0,0,0,0⟩, ⟨19,0,0,0,0,0⟩, ⟨19,1,0,0,0,0⟩,
    ⟨19,2,0,0,0,0⟩, ⟨19,3,0,0,0,0⟩, ⟨19,4,0,0,0,0⟩, ⟨19,5,0,0,0,0⟩,
    ⟨19,6,0,0,0,0⟩, ⟨19,7,0,0,0,0⟩, ⟨19,8,0,0,0,0⟩, ⟨19,9,0,0,0,0⟩,
    ⟨19,10,0,0,0,0⟩, ⟨19,11,0,0,0,0⟩, ⟨19,12,0,0,0,0⟩, ⟨19,13,0,0,0,0⟩,
    ⟨19,14,0,0,0,0⟩, ⟨19,15,0,0,0,0⟩, ⟨19,16,0,0,0,0⟩, ⟨19,17,0,0,0,0⟩,
    ⟨19,18,0,0,0,0⟩, ⟨19,19,0,0,0,0⟩, ⟨20,0,0,0,0,0⟩, ⟨20,1,0,0,0,0⟩,
    ⟨20,2,0,0,0,0⟩, ⟨20,3,0,0,0,0⟩, ⟨20,4,0,0,0,0⟩, ⟨20,5,0,0,0,0⟩,
    ⟨20,6,0,0,0,0⟩, ⟨20,7,0,0,0,0⟩, ⟨20,8,0,0,0,0⟩, ⟨20,9,0,0,0,0⟩,
    ⟨20,10,10310502,0,0,0⟩, ⟨20,11,14559400,0,0,0⟩, ⟨20,12,0,0,0,0⟩, ⟨20,13,0,0,0,0⟩,
    ⟨20,14,0,0,0,0⟩, ⟨20,15,0,0,0,0⟩, ⟨20,16,0,0,0,0⟩, ⟨20,17,0,0,0,0⟩,
    ⟨20,18,0,0,0,0⟩, ⟨20,19,0,0,0,0⟩, ⟨20,20,0,0,0,0⟩, ⟨21,0,0,0,0,0⟩,
    ⟨21,1,0,0,0,0⟩, ⟨21,2,0,0,0,0⟩, ⟨21,3,0,0,0,0⟩, ⟨21,4,0,0,0,0⟩,
    ⟨21,5,0,0,0,0⟩, ⟨21,6,0,0,0,0⟩, ⟨21,7,0,0,0,0⟩, ⟨21,8,0,0,0,0⟩,
    ⟨21,9,0,0,0,0⟩, ⟨21,10,37750524,0,0,0⟩, ⟨21,11,66571868,0,0,0⟩, ⟨21,12,9429877,0,0,0⟩,
    ⟨21,13,0,0,0,0⟩, ⟨21,14,0,0,0,0⟩, ⟨21,15,0,0,0,0⟩, ⟨21,16,0,0,0,0⟩,
    ⟨21,17,0,0,0,0⟩, ⟨21,18,0,0,0,0⟩, ⟨21,19,0,0,0,0⟩, ⟨21,20,0,0,0,0⟩,
    ⟨21,21,0,0,0,0⟩, ⟨22,0,0,0,0,0⟩, ⟨22,1,0,0,0,0⟩, ⟨22,2,0,0,0,0⟩,
    ⟨22,3,0,0,0,0⟩, ⟨22,4,0,0,0,0⟩, ⟨22,5,0,0,0,0⟩, ⟨22,6,0,0,0,0⟩,
    ⟨22,7,0,0,0,0⟩, ⟨22,8,0,0,0,0⟩, ⟨22,9,8548175,0,0,0⟩, ⟨22,10,59212892,0,0,0⟩,
    ⟨22,11,99997522,0,0,0⟩, ⟨22,12,52209677,0,0,0⟩, ⟨22,13,0,0,0,0⟩, ⟨22,14,0,0,0,0⟩,
    ⟨22,15,0,0,0,0⟩, ⟨22,16,0,0,0,0⟩, ⟨22,17,0,0,0,0⟩, ⟨22,18,0,0,0,0⟩,
    ⟨22,19,0,0,0,0⟩, ⟨22,20,0,0,0,0⟩, ⟨22,21,0,0,0,0⟩, ⟨22,22,0,0,0,0⟩,
    ⟨23,0,0,0,0,0⟩, ⟨23,1,0,0,0,0⟩, ⟨23,2,0,0,0,0⟩, ⟨23,3,0,0,0,0⟩,
    ⟨23,4,0,0,0,0⟩, ⟨23,5,0,0,0,0⟩, ⟨23,6,0,0,0,0⟩, ⟨23,7,13664,0,0,0⟩,
    ⟨23,8,0,0,0,0⟩, ⟨23,9,10164024,0,0,0⟩, ⟨23,10,49878595,0,0,0⟩, ⟨23,11,90792918,0,0,0⟩,
    ⟨23,12,52865826,0,0,0⟩, ⟨23,13,0,0,0,0⟩, ⟨23,14,0,0,0,0⟩, ⟨23,15,0,0,0,0⟩,
    ⟨23,16,0,0,0,0⟩, ⟨23,17,0,0,0,0⟩, ⟨23,18,0,0,0,0⟩, ⟨23,19,0,0,0,0⟩,
    ⟨23,20,0,0,0,0⟩, ⟨23,21,0,0,0,0⟩, ⟨23,22,0,0,0,0⟩, ⟨23,23,0,38427764,0,0⟩,
    ⟨24,0,0,0,0,0⟩, ⟨24,1,0,0,0,0⟩, ⟨24,2,0,0,0,0⟩, ⟨24,3,0,0,0,0⟩,
    ⟨24,4,0,0,0,0⟩, ⟨24,5,0,0,0,0⟩, ⟨24,6,2350779,0,0,0⟩, ⟨24,7,2459703,0,0,0⟩,
    ⟨24,8,38915,0,0,0⟩, ⟨24,9,3606211,0,0,0⟩, ⟨24,10,36807388,0,0,0⟩, ⟨24,11,77054119,0,0,0⟩,
    ⟨24,12,43518908,0,0,0⟩, ⟨24,13,0,0,0,0⟩, ⟨24,14,0,0,0,0⟩, ⟨24,15,0,0,0,0⟩,
    ⟨24,16,0,0,0,0⟩, ⟨24,17,0,0,0,0⟩, ⟨24,18,0,0,0,0⟩, ⟨24,19,0,0,0,0⟩,
    ⟨24,20,0,0,0,0⟩, ⟨24,21,0,0,0,0⟩, ⟨24,22,0,0,0,0⟩, ⟨24,23,0,70162,0,0⟩,
    ⟨24,24,0,770961,0,0⟩]

@[instance_reducible] def operatorData : (o : Fin 2) → Data o :=
  Fin.cases list0 (fun i => by rw [show i = 0 by omega]; exact list1)

/-! ## The six lists, with repeated choices retained

Motion indices below refer to the compact ordering in sourceIndex.
An entry therefore selects precisely the corresponding validated velocity.
-/

abbrev Plan := Fin 2 ⊕ Fin 4

def policyTable : Fin 6 → Fin 16 → Fin 16 → Motion :=
  ![![![73, 73, 73, 17, 96, 95, 24, 24, 24, 87, 69, 68, 68, 68, 68, 68],
    ![72, 16, 72, 16, 5, 5, 5, 5, 5, 92, 93, 94, 94, 94, 68, 68],
    ![16, 16, 16, 73, 20, 5, 4, 19, 4, 4, 4, 101, 101, 9, 9, 96],
    ![76, 76, 76, 3, 18, 56, 84, 84, 84, 84, 84, 84, 84, 90, 90, 77],
    ![75, 75, 75, 76, 58, 57, 11, 34, 11, 31, 31, 31, 31, 31, 31, 59],
    ![49, 45, 49, 49, 97, 97, 27, 99, 10, 36, 36, 36, 36, 38, 38, 38],
    ![47, 48, 50, 79, 97, 97, 97, 26, 26, 26, 97, 97, 97, 26, 26, 36],
    ![81, 81, 81, 81, 97, 97, 97, 97, 97, 97, 98, 98, 98, 97, 97, 97],
    ![51, 51, 80, 80, 71, 29, 29, 29, 30, 29, 103, 103, 103, 29, 29, 29],
    ![51, 51, 51, 6, 12, 106, 106, 107, 107, 12, 14, 14, 12, 107, 107, 105],
    ![52, 22, 22, 53, 14, 12, 12, 12, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 66, 66, 66, 66, 66, 40, 40, 40, 40, 41, 66, 40, 40],
    ![23, 23, 23, 23, 65, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
    ![43, 54, 54, 62, 65, 65, 62, 62, 62, 62, 62, 62, 64, 64, 64, 64],
    ![1, 0, 2, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63],
    ![55, 54, 54, 64, 62, 63, 62, 63, 63, 64, 63, 64, 63, 63, 64, 63]],
    ![![73, 73, 73, 17, 96, 95, 24, 24, 24, 24, 69, 68, 68, 68, 68, 68],
    ![72, 16, 72, 16, 5, 5, 5, 5, 5, 92, 93, 94, 94, 94, 68, 68],
    ![16, 16, 17, 72, 74, 5, 4, 19, 19, 4, 4, 101, 101, 9, 9, 96],
    ![76, 76, 76, 3, 18, 56, 84, 84, 84, 84, 84, 84, 84, 90, 90, 77],
    ![75, 75, 75, 76, 58, 57, 11, 34, 11, 31, 31, 31, 31, 31, 31, 59],
    ![49, 47, 49, 49, 97, 97, 99, 99, 10, 36, 38, 36, 36, 39, 38, 38],
    ![47, 48, 50, 79, 97, 97, 97, 26, 26, 26, 97, 97, 97, 26, 26, 36],
    ![81, 81, 81, 81, 97, 99, 97, 97, 97, 97, 98, 98, 98, 97, 97, 97],
    ![51, 51, 82, 80, 71, 29, 29, 29, 30, 29, 103, 103, 103, 29, 29, 29],
    ![51, 51, 51, 6, 12, 106, 106, 107, 107, 12, 14, 14, 12, 14, 107, 105],
    ![52, 22, 22, 53, 14, 12, 12, 12, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 66, 66, 66, 66, 66, 40, 40, 40, 40, 41, 66, 40, 40],
    ![7, 7, 7, 23, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65],
    ![54, 54, 54, 62, 65, 65, 62, 62, 62, 62, 62, 62, 64, 64, 64, 64],
    ![1, 0, 2, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63],
    ![55, 54, 54, 61, 62, 63, 62, 63, 63, 64, 63, 64, 63, 63, 64, 63]],
    ![![73, 73, 73, 17, 96, 95, 24, 24, 87, 87, 68, 68, 68, 68, 85, 85],
    ![72, 16, 73, 16, 95, 5, 5, 5, 5, 8, 24, 8, 87, 87, 68, 68],
    ![16, 16, 17, 73, 20, 5, 4, 4, 4, 4, 4, 101, 100, 100, 102, 96],
    ![76, 76, 76, 3, 25, 84, 84, 84, 84, 84, 84, 84, 84, 90, 90, 78],
    ![75, 75, 75, 76, 58, 58, 11, 33, 11, 31, 32, 32, 31, 31, 31, 32],
    ![49, 47, 49, 49, 97, 97, 99, 99, 27, 36, 38, 36, 36, 38, 38, 38],
    ![47, 48, 49, 79, 97, 97, 26, 26, 26, 26, 26, 26, 91, 26, 26, 36],
    ![81, 81, 81, 81, 28, 99, 97, 97, 97, 97, 98, 98, 98, 99, 99, 99],
    ![51, 51, 80, 80, 71, 103, 37, 103, 104, 104, 104, 104, 104, 104, 104, 29],
    ![6, 6, 6, 6, 14, 14, 14, 12, 12, 12, 14, 14, 12, 14, 107, 105],
    ![52, 22, 22, 53, 14, 108, 14, 14, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 66, 66, 67, 109, 109, 40, 40, 40, 40, 66, 66, 66, 66],
    ![23, 23, 23, 23, 42, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
    ![43, 54, 54, 62, 65, 65, 65, 62, 62, 62, 62, 62, 65, 65, 65, 65],
    ![1, 0, 2, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70, 70],
    ![55, 54, 54, 64, 64, 64, 62, 64, 64, 64, 64, 64, 63, 64, 70, 64]],
    ![![73, 73, 73, 17, 96, 95, 86, 87, 87, 87, 68, 68, 68, 68, 68, 68],
    ![72, 15, 73, 15, 95, 95, 95, 21, 5, 92, 93, 94, 87, 87, 68, 68],
    ![16, 16, 17, 73, 21, 5, 4, 4, 4, 4, 4, 101, 101, 101, 102, 100],
    ![76, 75, 76, 3, 25, 56, 84, 84, 84, 84, 84, 89, 89, 88, 89, 77],
    ![75, 75, 46, 76, 58, 57, 11, 33, 11, 31, 31, 31, 31, 31, 31, 60],
    ![49, 47, 49, 49, 97, 10, 27, 27, 27, 27, 38, 35, 39, 39, 39, 39],
    ![47, 48, 49, 79, 97, 97, 26, 26, 26, 26, 26, 26, 91, 26, 26, 26],
    ![81, 81, 81, 81, 97, 97, 97, 97, 97, 97, 98, 98, 98, 99, 99, 99],
    ![81, 51, 80, 80, 71, 103, 28, 28, 30, 29, 103, 103, 103, 29, 28, 28],
    ![51, 51, 51, 6, 12, 106, 106, 107, 107, 12, 13, 14, 12, 107, 107, 105],
    ![52, 52, 52, 53, 14, 12, 12, 12, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 109, 109, 109, 109, 109, 40, 40, 40, 40, 41, 66, 40, 40],
    ![7, 7, 7, 44, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65],
    ![43, 54, 54, 62, 65, 65, 65, 62, 62, 62, 62, 62, 65, 65, 65, 65],
    ![1, 0, 2, 70, 70, 70, 70, 70, 70, 63, 63, 63, 70, 70, 70, 70],
    ![55, 54, 54, 64, 64, 64, 62, 64, 64, 64, 64, 64, 63, 64, 64, 64]],
    ![![73, 73, 73, 17, 96, 95, 24, 24, 24, 87, 69, 68, 68, 68, 68, 68],
    ![72, 16, 72, 16, 5, 5, 5, 5, 5, 92, 93, 94, 94, 94, 68, 68],
    ![16, 16, 16, 73, 20, 5, 4, 19, 4, 4, 4, 101, 101, 9, 9, 96],
    ![76, 76, 76, 3, 18, 56, 84, 84, 84, 84, 84, 84, 84, 90, 90, 77],
    ![75, 75, 75, 76, 58, 57, 11, 34, 11, 31, 31, 31, 31, 31, 31, 59],
    ![49, 45, 49, 49, 97, 97, 27, 99, 10, 36, 36, 36, 36, 38, 38, 38],
    ![47, 48, 50, 79, 97, 97, 97, 26, 26, 26, 97, 97, 97, 26, 26, 36],
    ![81, 81, 81, 81, 97, 97, 97, 97, 97, 97, 98, 98, 98, 97, 97, 97],
    ![51, 51, 80, 80, 71, 29, 29, 29, 30, 29, 103, 103, 103, 29, 29, 29],
    ![51, 51, 51, 6, 12, 106, 106, 107, 107, 12, 14, 14, 12, 107, 107, 105],
    ![52, 22, 22, 53, 14, 12, 12, 12, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 66, 66, 66, 66, 66, 40, 40, 40, 40, 41, 66, 40, 40],
    ![23, 23, 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14],
    ![43, 54, 54, 62, 65, 65, 62, 62, 62, 62, 62, 62, 64, 64, 64, 64],
    ![1, 0, 2, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63],
    ![55, 54, 54, 64, 62, 63, 62, 63, 63, 64, 63, 64, 63, 63, 64, 63]],
    ![![73, 73, 73, 17, 96, 95, 24, 24, 24, 24, 69, 68, 68, 68, 68, 68],
    ![72, 16, 72, 16, 5, 5, 5, 5, 5, 92, 93, 94, 94, 94, 68, 68],
    ![16, 16, 17, 72, 20, 5, 4, 19, 19, 4, 4, 101, 101, 9, 9, 96],
    ![76, 76, 76, 3, 18, 56, 84, 84, 84, 84, 84, 84, 84, 90, 90, 77],
    ![75, 75, 75, 76, 58, 57, 11, 34, 11, 31, 31, 31, 31, 31, 31, 59],
    ![49, 47, 49, 49, 97, 97, 99, 99, 10, 36, 38, 36, 36, 38, 38, 38],
    ![47, 48, 50, 79, 97, 97, 97, 26, 26, 26, 97, 97, 97, 26, 26, 36],
    ![81, 81, 81, 81, 97, 99, 97, 97, 97, 97, 98, 98, 98, 97, 97, 97],
    ![51, 51, 82, 80, 71, 29, 29, 29, 30, 29, 103, 103, 103, 29, 29, 29],
    ![51, 51, 51, 6, 12, 106, 12, 107, 12, 12, 14, 14, 12, 14, 107, 105],
    ![52, 22, 22, 53, 14, 12, 12, 12, 14, 40, 14, 14, 14, 42, 42, 42],
    ![83, 83, 83, 66, 66, 66, 66, 66, 40, 40, 40, 40, 41, 66, 40, 40],
    ![7, 7, 7, 23, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65],
    ![54, 54, 54, 62, 65, 65, 62, 62, 62, 62, 62, 62, 64, 64, 64, 64],
    ![1, 0, 2, 62, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63],
    ![55, 54, 54, 64, 62, 63, 62, 63, 63, 64, 63, 64, 63, 63, 64, 63]]]

def policy (l : Plan) (c : Cell) := policyTable (Sum.elim
  (fun o => (⟨o.val,by omega⟩ : Fin 6)) (fun j => ⟨j.val+2,by omega⟩) l) c.1 c.2

/-- One occurrence of each active field, as (list, row, column). -/
def occurrence : Motion → Fin 6 × Fin 16 × Fin 16 :=
  ![(0,14,1), (0,14,0), (0,14,2), (0,3,3), (0,2,6), (0,1,4), (0,9,3), (1,12,0),
    (2,1,9), (0,2,13), (0,5,8), (0,4,6), (0,9,4), (3,9,10), (0,9,10), (3,1,1),
    (0,1,1), (0,0,3), (0,3,4), (0,2,7), (0,2,4), (3,1,7), (0,10,1), (0,12,0),
    (0,0,6), (2,3,4), (0,6,7), (0,5,6), (2,7,4), (0,8,5), (0,8,8), (0,4,9),
    (2,4,10), (2,4,7), (0,4,7), (3,5,11), (0,5,9), (2,8,6), (0,5,13), (1,5,13),
    (0,10,9), (0,11,12), (0,10,13), (0,13,0), (3,12,3), (0,5,1), (3,4,2), (0,6,0),
    (0,6,1), (0,5,0), (0,6,2), (0,8,0), (0,10,0), (0,10,3), (0,13,1), (0,15,0),
    (0,3,5), (0,4,5), (0,4,4), (0,4,15), (3,4,15), (1,15,3), (0,13,3), (0,14,4),
    (0,13,12), (0,12,4), (0,11,3), (2,11,5), (0,0,11), (0,0,10), (2,14,3), (0,8,4),
    (0,1,0), (0,0,0), (1,2,4), (0,4,0), (0,3,0), (0,3,15), (2,3,15), (0,6,3),
    (0,8,2), (0,7,0), (1,8,2), (0,11,0), (0,3,6), (2,0,14), (3,0,6), (0,0,9),
    (3,3,13), (3,3,11), (0,3,13), (2,6,12), (0,1,9), (0,1,10), (0,1,11), (0,0,5),
    (0,0,4), (0,5,4), (0,7,10), (0,5,7), (2,2,12), (0,2,11), (2,2,14), (0,8,10),
    (2,8,8), (0,9,15), (0,9,5), (0,9,7), (2,10,5), (2,11,6)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem active_fields :
    (∀ i : Motion, let t := occurrence i
      policyTable t.1 t.2.1 t.2.2 = i) ∧
    (∀ i j : Motion, i < j → sourceIndex i < sourceIndex j ∧ fields i ≠ fields j) := by
  decide +kernel

def opWeight : Fin 2 → ℕ := ![43232773, 69701958]
def flatWeight : Fin 4 → ℕ := ![151732700, 455747149, 82686179, 196899241]
def flatB : Fin 4 → ℤ := ![-62500000, -62500000, 0, 0]
def flatC : Fin 4 → ℤ := ![-68750000, -68181819, -100000000, -125000000]

theorem unit_mass : opWeight 0 + opWeight 1 + flatWeight 0 + flatWeight 1 +
    flatWeight 2 + flatWeight 3 = 1000000000 := by decide +kernel

def cellWeight (o : Fin 2) := @wc o (operatorData o)
/-! ### The two normalizers

In one of the sixteen equal columns of row i the unconditioned mass
is the integral of (2-y-√3 l)/8. A supporting line at the row midpoint
suffices to bound it from below. All integer comparisons are exact. -/

def stripDensity (y : ℝ) := 2-y-√3*chord y
def rowMass (i : Fin 16) :=
  (∫ y in (i.val:ℝ)/32..((i.val:ℝ)+1)/32, stripDensity y)/8
def normalizer (o : Fin 2) :=
  (∑ i : Fin 16, rowMass i * ∑ j, cellWeight o (i,j)) / q

def weightTicks {o : Fin 2} (d : Data o) (i j : Fin 16) : ℤ :=
  let v := (1000000000 : ℤ) - d.zTable i j
  v * (v + 2*(d.bias-d.rTable i j))

theorem weight_eq {o : Fin 2} (d : Data o) (i j : Fin 16) :
    @wc o d (i,j) = (weightTicks d i j : ℝ) / 1000000000000000000 := by
  simp only [wc,zc,b,rc,weightTicks]
  push_cast
  ring

def chordCeil : Fin 16 → ℤ :=
  ![1731840,1730147,1726757,1721660,1714840,1706276,1695943,1683807,
    1669830,1653964,1636155,1616339,1594440,1570371,1544032,1515303]
def densityFloor (i : Fin 16) : ℤ := 2000000 - 15625*(2*(i.val:ℤ)+1) - chordCeil i
def limitScale : Fin 2 → ℕ := ![164,545]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem weight_checks :
    (∀ i : Fin 16, 0 < chordCeil i ∧
      3*(4096-(2*(i.val:ℤ)+1)^2)*1000000000000 ≤ 4096*chordCeil i^2) ∧
    (∀ o i j, 0 ≤ weightTicks (operatorData o) i j) ∧
    (∀ i j, 164 * weightTicks list0 i j + 545 * weightTicks list1 i j ≤
      2100 * 1000000000000000000) ∧
    (∀ o, (opWeight o : ℤ)*256*1000000000000000000000000*10000*9311 <
      (limitScale o : ℤ)*100000*1000000000*
      (∑ i, densityFloor i * ∑ j, weightTicks (operatorData o) i j)) := by
  decide +kernel

theorem tangent {t m y : ℝ} (ht : 0 < t) (hm : 3*(1-m^2) ≤ t^2)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    2-m-t + (3*m/t-1)*(y-m) ≤ stripDensity y := by
  have hx : (√3 * chord y)^2 = 3*(1-y^2) := by rw [mul_pow,root_sq,chord_sq hy]
  have e : 2*t*(√3*chord y) ≤ 2*t*t - 6*m*(y-m) := by
    nlinarith only [hm,hx,sq_nonneg (t-√3*chord y),sq_nonneg (y-m)]
  unfold stripDensity
  field_simp
  linarith only [e]

theorem mass_lower (i : Fin 16) :
    (densityFloor i : ℝ) / 256000000 ≤ rowMass i := by
  let a := (i.val : ℝ)/32
  let b := ((i.val : ℝ)+1)/32
  let m := (a+b)/2
  let t := (chordCeil i : ℝ)/1000000
  have he := (weight_checks.1 i)
  have ht : 0 < t := div_pos (by exact_mod_cast he.1) (by norm_num)
  have hm : 3*(1-m^2) ≤ t^2 := by
    have g := Int.cast_le (R := ℝ) |>.mpr he.2
    push_cast at g
    unfold m a b t; linarith only [g]
  let f (x : ℝ) := 2-m-t + (3*m/t-1)*(x-m)
  have ab : a ≤ b := by unfold a b; linarith
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous stripDensity := by unfold stripDensity chord; fun_prop
  have h : (∫ y in a..b, f y) ≤ ∫ y in a..b, stripDensity y := by
    refine intervalIntegral.integral_mono_on ab (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) ?_
    intro x hx
    have hi : (i.val:ℝ) ≤ 15 := by exact_mod_cast (show i.val ≤ 15 by omega)
    exact tangent ht hm ⟨le_trans (by unfold a; positivity) hx.1,
      hx.2.trans (by unfold b; linarith)⟩
  have v : (∫ y in a..b, f y) = (b-a)*(2-m-t) := by
    have hi : IntervalIntegrable (fun x : ℝ => x) volume a b := (continuous_id' : Continuous fun x : ℝ => x).intervalIntegrable a b
    unfold f
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hi.sub intervalIntegrable_const).const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi intervalIntegrable_const,integral_id,
      intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    unfold m; ring
  rw [v] at h
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 8))
  unfold densityFloor m t a b
  push_cast
  exact le_of_eq (by ring)

def scale (o : Fin 2) : ℝ := opWeight o / 1000000000 / normalizer o
def listCost (c : Cell) : Plan → ℝ
  | .inl o => scale o * cellWeight o c
  | .inr j => (flatWeight j : ℝ) / 1000000000

def debit (c : Cell) := ∑ o : Fin 2, listCost c (.inl o)
def O (d : ℝ) := ∑ o : Fin 2, scale o * @R o (operatorData o) d

def Denominators := ∀ (o : Fin 2) k, ‖dual k‖ ≤ 176*π →
  0 < ell (@P o (operatorData o)) (@Q o (operatorData o)) k

def WeightBounds := (∀ o, 0 < normalizer o) ∧
  (∀ o c, 0 ≤ cellWeight o c) ∧ ∀ c, debit c ≤ 21/100

theorem cell_nonneg (o : Fin 2) (c : Cell) : 0 ≤ cellWeight o c := by
  obtain ⟨i,j⟩ := c
  rw [cellWeight,weight_eq]
  exact div_nonneg (by exact_mod_cast weight_checks.2.1 o i j) (by norm_num)

theorem q_bounds : 0 < q ∧ q < 9311/100000 := by
  have a := area_pos
  have h : 90689 * area < 100000 * π := density_bound
  have g : π < area := by
    have r : 17/10 < √3 := by nlinarith [root_sq,root_bounds.1]
    unfold area; linarith [Real.pi_lt_d2]
  unfold q
  constructor
  · exact sub_pos.mpr ((div_lt_one a).mpr g)
  · rw [sub_lt_comm,lt_div_iff₀ a]
    linarith

theorem norm_bound (o : Fin 2) :
    0 < normalizer o ∧ scale o ≤ limitScale o / 10000 := by
  let A := ∑ i : Fin 16, rowMass i * ∑ j, cellWeight o (i,j)
  let L := ∑ i : Fin 16, densityFloor i * ∑ j, weightTicks (operatorData o) i j
  have e : (L : ℝ) / 256000000000000000000000000 ≤ A := by
    unfold A L
    push_cast
    rw [sum_div]
    refine sum_le_sum fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_right
      (mass_lower i) (sum_nonneg fun j _ => cell_nonneg o (i,j)))
    simp_rw [cellWeight,weight_eq,← sum_div]
    exact le_of_eq (by ring)
  have t : (opWeight o : ℝ) * 256 * 1000000000000000000000000 * 10000 * 9311 <
      (limitScale o : ℝ) * 100000 * 1000000000 * (L : ℝ) := by
    exact_mod_cast weight_checks.2.2.2 o
  have b : (opWeight o : ℝ)/1000000000 * q < (limitScale o : ℝ)/10000 * A := by
    have left := mul_le_mul_of_nonneg_left q_bounds.2.le
      (by positivity : 0 ≤ (opWeight o : ℝ)/1000000000)
    have right := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (limitScale o : ℝ)/10000)
    linarith only [t,left,right]
  have l : 0 < (limitScale o : ℝ)/10000 * A :=
    lt_of_le_of_lt (mul_nonneg (by positivity) q_bounds.1.le) b
  have pos := pos_of_mul_pos_right l (by positivity)
  have ha : 0 < normalizer o := div_pos pos q_bounds.1
  refine ⟨ha,(div_le_iff₀ ha).mpr ?_⟩
  change _ ≤ _ * (A/q)
  rw [← mul_div_assoc,le_div_iff₀ q_bounds.1]
  exact b.le

theorem weights_valid : WeightBounds := by
  refine ⟨fun o => (norm_bound o).1,cell_nonneg,?_⟩
  rintro ⟨i,j⟩
  rw [debit,Fin.sum_univ_two]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (norm_bound 0).2 (cell_nonneg 0 (i,j)))
    (mul_le_mul_of_nonneg_right (norm_bound 1).2 (cell_nonneg 1 (i,j)))).trans ?_
  have h := Int.cast_le (R := ℝ) |>.mpr (weight_checks.2.2.1 i j)
  push_cast at h
  change (164 : ℝ)/10000 * @wc 0 list0 (i,j) + 545/10000 * @wc 1 list1 (i,j) ≤ _
  rw [weight_eq,weight_eq]
  linarith only [h]

theorem scale_nn (h : WeightBounds) (o : Fin 2) : 0 ≤ scale o :=
  div_nonneg (by positivity) (h.1 o).le

def T₁ (p : Sites) := ∑ i, debit (cellAt (p i)) * row p i

theorem operator_bound (ht : TileBound) (he : Denominators) (hw : WeightBounds)
    {p : Sites} (hp : Bad p) : -(∫ t, T₁ (place p 0 t) ∂law) ≤ avg p O := by
  let g (o : Fin 2) := S (@omega o (operatorData o))
  have e (s : Sites) : T₁ s = ∑ o, scale o * g o s := by
    unfold T₁ debit g
    simp only [weighted_sum,mul_sum,sum_mul,weighted,listCost,cellWeight,mul_assoc]
    rw [sum_comm]
  have f (o : Fin 2) : Integrable (fun t => scale o * g o (place p 0 t)) law :=
    (@singleton_int o (operatorData o) p).const_mul _
  have a : avg p O = ∑ o, scale o * avg p (@R o (operatorData o)) := by
    simp only [O,Fin.sum_univ_two,avg,pairTotal,pairs,sum_add_distrib,← mul_sum]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun o _ => f o,a,← sum_neg_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [integral_const_mul,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (scale_nn hw o)
  rw [neg_le_iff_add_nonneg,add_comm]
  exact (@rotation_bound o (operatorData o) ht
    (@ell_of_cutoff o (operatorData o) (he o)) p hp)

/-! ## Integer check for (I)

A slightly stronger check than minimization after consolidation works here.
Minimize the six lists independently. The two operators have identical
polynomials. Charge a negative minimum against 21/100, and a positive
one against zero. All products in the last comparison are in 10⁻¹⁸ units. -/

def p₀ : ℝ := 2559763731/1000000000
def p₁ : ℝ := -1672961227/1000000000

def band (x : ℝ) : Fin 3 := if x < 1/10 then 0 else if x < 1/5 then 1 else 2
def uTick : Fin 3 → ℤ := ![-14000000,0,102537463]
def vTick : Fin 3 → ℤ := ![1400000,0,-16375571]
def pairG (x : ℝ) := (290410516 + (uTick (band x) : ℝ))/1000000000
def tripleG (x : ℝ) := (-19546916 + (vTick (band x) : ℝ))/1000000000

def rawB : Plan → ℤ := Sum.elim (fun _ => 0) flatB
def rawC : Plan → ℤ := Sum.elim (fun _ => -90909091) flatC

def ticks (l : Plan) (m k : ℤ) :=
  k * (1000002000 + rawB l * (k-1) + rawC l * (m-1))

def lowTicks (l : Plan) (m : ℤ) :=
  min (ticks l m (if m = 1 then 1 else 0)) (ticks l m (17-m))

def opFloor (m : ℤ) := min 0 (lowTicks (.inl 0) m - (if m = 1 then 1000000000 else 0))

def lowerTicks (m : ℤ) := 210000000 * opFloor m +
  ∑ j : Fin 4, (flatWeight j : ℤ) * lowTicks (.inr j) m

def binTicks (m : ℤ) (t : Fin 3) :=
  290410516 + uTick t + (m-2)*(-19546916 + vTick t)

set_option maxHeartbeats 2000000 in
theorem count_table :
    (∀ l : Plan, ∀ m : Fin 14, ∀ k : Fin 18,
      1 ≤ m.val → m.val+k.val ≤ 17 → (m.val = 1 → 1 ≤ k.val) →
      lowTicks l m.val ≤ ticks l m.val k.val) ∧
    (∀ m : Fin 14, ∀ t, 1 ≤ m.val →
      let n := (m.val : ℤ)
      1000000000 * (2559763731 - 1672961227*n + n*(n-1)*binTicks n t) ≤ n*lowerTicks n) := by
  decide +kernel

def cost (c : Cell) (l : Plan) (m k : ℝ) := listCost c l *
  ((1000002000*k + rawB l * (k*(k-1)) + rawC l * (k*(m-1))) / 1000000000)

theorem cost_bound (hw : WeightBounds) (c : Cell) (m : Fin 14) (hm : 1 ≤ m.val)
    (K : Plan → ℝ) (hK : ∀ l, ∃ k : ℕ, K l = k ∧ m.val+k ≤ 17 ∧ (m.val = 1 → 1 ≤ k)) :
    (lowerTicks m.val : ℝ)/1000000000000000000 ≤
      (∑ l, cost c l m.val (K l)) - debit c * (if (m.val : ℝ) = 1 then 1 else 0) := by
  have each (l : Plan) :
      listCost c l * (lowTicks l m.val : ℝ) / 1000000000 ≤ cost c l m.val (K l) := by
    obtain ⟨k,hk,h₁,h₂⟩ := hK l
    have e := count_table.1 l m ⟨k,by omega⟩ hm h₁ h₂
    have a : (lowTicks l m.val : ℝ) ≤ (ticks l m.val k : ℝ) := by exact_mod_cast e
    have nn : 0 ≤ listCost c l := by
      cases l with
      | inl o => exact mul_nonneg (scale_nn hw o) (hw.2.1 o c)
      | inr j => simp only [listCost]; positivity
    rw [cost,hk]
    unfold ticks at a
    push_cast at a
    linarith only [mul_le_mul_of_nonneg_left a nn]
  have ho (o : Fin 2) : listCost c (.inl o) * (opFloor m.val : ℝ) / 1000000000 ≤
      cost c (.inl o) m.val (K (.inl o)) -
        listCost c (.inl o) * (if (m.val : ℝ) = 1 then 1 else 0) := by
    have e : opFloor m.val ≤ lowTicks (.inl o) m.val -
        (if (m.val : ℤ) = 1 then 1000000000 else 0) := min_le_right _ _
    have a := Int.cast_le (R := ℝ) |>.mpr e
    push_cast at a
    have nn : 0 ≤ listCost c (.inl o) := mul_nonneg (scale_nn hw o) (hw.2.1 o c)
    have h := mul_le_mul_of_nonneg_left a nn
    simp only [Nat.cast_eq_one]
    have h' := each (.inl o)
    split <;> rename_i eq <;> simp [eq] at h h' ⊢ <;> linarith only [h,h']
  have oh : (21/100) * (opFloor m.val : ℝ) / 1000000000 ≤
      (∑ o, cost c (.inl o) m.val (K (.inl o))) -
        debit c * (if (m.val : ℝ) = 1 then 1 else 0) := by
    have e : (opFloor m.val : ℝ) ≤ 0 := by exact_mod_cast (show opFloor m.val ≤ 0 from min_le_left _ _)
    have s := sum_le_sum (s := univ) (fun i _ => ho i)
    rw [sum_sub_distrib,← sum_div,← sum_mul,← sum_mul] at s
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_right (hw.2.2 c) e) (by norm_num)) s
  have f := sum_le_sum (s := univ) fun j _ => each (.inr j)
  simp only [listCost,div_mul_eq_mul_div,← sum_div] at f
  rw [Fintype.sum_sum_type]
  unfold lowerTicks
  push_cast
  linarith only [oh,f]

def pairRate (m x : ℝ) := pairG x + (m-2)*tripleG x

theorem rate_bound (m : Fin 14) (hm : 1 ≤ m.val) (x : ℝ) :
    p₀ + p₁*m.val + m.val*((m.val : ℝ)-1)*pairRate m.val x ≤
      m.val*((lowerTicks m.val : ℝ)/1000000000000000000) := by
  have h := Int.cast_le (R := ℝ) |>.mpr (count_table.2 m (band x) hm)
  dsimp only [binTicks] at h
  push_cast at h
  unfold p₀ p₁ pairRate pairG tripleG
  linarith only [h]

def losses (p : Sites) (i : Site) (l : Plan) (j : Site) :=
  charge (policy l (square (p i))) (p i) (p j)
def K (p : Sites) (i : Site) (l : Plan) := ∑ j ∈ univ.erase i, losses p i l j
def Drow (p : Sites) (i : Site) := ∑ l, cost (square (p i)) l (countMiss p) (K p i l)
def bill (c : Cell) (p : Sites) := p₀ / countMiss p + p₁ + debit c * single p

theorem charge_binary (a : Motion) (x y : ℂ) : charge a x y = 0 ∨ charge a x y = 1 := by
  unfold charge; split <;> simp

theorem K_range {p : Sites} (hp : Bad p) (i : Site) (hx : p i ∈ sector)
    {m : ℕ} (hm : countMiss p = m) (l : Plan) :
    ∃ k : ℕ, K p i l = k ∧ m+k ≤ 17 ∧ (m = 1 → 1 ≤ k) := by
  have hi : H (p i) = 1 := by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hx.1.2)]
  obtain ⟨k,hk⟩ := binary_sum (univ.erase i) (losses p i l) (fun _ => charge_binary _ _ _)
  have hn (j : Site) : 0 ≤ losses p i l j := by unfold losses charge; split <;> norm_num
  refine ⟨k,hk,?_,?_⟩
  · have t : ∑ j ∈ univ.erase i, H (p j) + ∑ j ∈ univ.erase i, losses p i l j ≤ 16 := by
      rw [← sum_add_distrib]
      apply le_trans (b := ∑ _j ∈ univ.erase i, (1:ℝ))
      · refine sum_le_sum fun j _ => ?_
        unfold losses charge
        split
        · rename_i h; rw [h.1,zero_add]
        · rcases H_binary (p j) with h|h <;> simp [h]
      · simp [card_erase_of_mem,Site]
    have e := sum_erase_add univ (fun j => H (p j)) (mem_univ i)
    unfold countMiss at hm
    exact_mod_cast (show (m:ℝ) + k ≤ 17 by linarith)
  · intro he
    have ht : countMiss p = 1 := by rw [hm,he,Nat.cast_one]
    obtain ⟨j,hj,h⟩ := repair_failure hp i hx (policy l (square (p i)))
    have eq : losses p i l j = 1 := ite_eq_left ⟨other_hits ht hi (mem_erase.mp hj).1,h⟩
    have e := single_le_sum (f := losses p i l) (fun j _ => hn j) hj
    rw [hk,eq] at e
    exact_mod_cast e

/-- Per missed root, including the singleton debit. Summing the constant
shares gives p₀ once and p₁ once per miss. Each partner uses its own bin. -/
theorem pose_I (ht : TileBound) (hw : WeightBounds) {p : Sites} (hp : Bad p)
    (i : Site) (hx : p i ∈ sector) (x : Site → ℝ) :
    bill (square (p i)) p +
      ∑ j ∈ univ.erase i, H (p j) * pairRate (countMiss p) (x j) ≤ Drow p i := by
  obtain ⟨n,hn⟩ := binary_sum univ (fun i => H (p i)) (fun _ => H_binary _)
  change countMiss p = n at hn
  have lo := hp.lower
  have hi := Bad.upper ht hp
  rw [hn] at lo hi
  let m : Fin 14 := ⟨n,Nat.lt_succ_of_le (by exact_mod_cast hi)⟩
  have hm : 1 ≤ m.val := by exact_mod_cast lo
  have costLo := cost_bound hw (square (p i)) m hm _ (K_range hp i hx hn)
  have h : H (p i) = 1 := by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hx.1.2)]
  have e : ∑ j ∈ univ.erase i, H (p j) = (n:ℝ)-1 := by
    unfold countMiss at hn
    linarith [sum_erase_add univ (fun j => H (p j)) (mem_univ i)]
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => pairRate n (x j)) univ_nonempty
  have hs := sum_le_sum (s := univ.erase i) fun j _ =>
    mul_le_mul_of_nonneg_left (hk j (mem_univ j)) (H_nonneg (p j))
  rw [← sum_mul,e] at hs
  have hn' : 0 < (n : ℝ) := by linarith
  have lt := rate_bound m hm (x k)
  dsimp only [m] at lt costLo
  unfold bill Drow single
  rw [hn]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hn'.ne']
  linarith only [lt,mul_le_mul_of_nonneg_left costLo hn'.le,mul_le_mul_of_nonneg_left hs hn'.le]

/-! ## From counts to ordered partner pairs -/

def partnerSum (i : Site) (f : Site → Site → ℝ) :=
  ∑ j ∈ univ.erase i, ∑ k ∈ rest i j, f j k

def kernelTerm (l : Plan) (v w h g : ℝ) :=
  (1000002000*v/15 + rawB l * (v*w) + rawC l * ((v*g+h*w)/2))/1000000000

def gain (x y z : ℂ) (l : Plan) :=
  let a := policy l (square x)
  listCost (square x) l * kernelTerm l (charge a x y) (charge a x z) (H y) (H z)

def score (a : ℝ) (x y z : ℂ) :=
  (∑ l, gain x y z l) - (pairG a / 15 * H y + tripleG a * (H y * H z))

theorem marginal (i : Site) (f : Site → ℝ) :
    partnerSum i (fun j _ => f j) = 15 * ∑ j ∈ univ.erase i, f j := by
  unfold partnerSum
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by simp [rest_card hj]

theorem prod_total (i : Site) (v w : Site → ℝ) :
    partnerSum i (fun j k => v j * w k) =
    (∑ j ∈ univ.erase i, v j) * (∑ j ∈ univ.erase i, w j) - ∑ j ∈ univ.erase i, v j * w j :=
  off_diag _ _ _

theorem gain_sum (p : Sites) (i : Site) (hi : H (p i) = 1) (l : Plan) :
    partnerSum i (fun j k => gain (p i) (p j) (p k) l) =
      cost (square (p i)) l (countMiss p) (K p i l) := by
  let v := losses p i l
  let w := fun j => H (p j)
  have vv (j) : v j * v j = v j := by
    unfold v losses charge; split <;> simp
  have vw (j) : v j * w j = 0 := by
    unfold v w losses charge
    split
    · rename_i h; simp [h.1]
    · simp
  have wv (j) : w j * v j = 0 := by rw [mul_comm,vw]
  have hw : ∑ j ∈ univ.erase i, w j = countMiss p - 1 := by
    rw [eq_sub_iff_add_eq,← hi]; exact sum_erase_add _ w (mem_univ _)
  have e : partnerSum i (fun j k => gain (p i) (p j) (p k) l) =
      listCost (square (p i)) l * ((1000002000 * partnerSum i (fun j _ => v j)/15 +
      rawB l * partnerSum i (fun j k => v j*v k) +
      rawC l * ((partnerSum i (fun j k => v j*w k) +
        partnerSum i (fun j k => w j*v k))/2))/1000000000) := by
    simp only [partnerSum,gain,kernelTerm,v,w,losses,← mul_sum,← sum_div,sum_add_distrib]
  rw [e,marginal,prod_total,prod_total,prod_total]
  simp only [vv,vw,wv,sum_const_zero,hw]
  change _ = cost _ _ _ (∑ j ∈ univ.erase i, v j)
  unfold cost
  ring

theorem correction_sum (p : Sites) (i : Site) (hi : H (p i) = 1) (x : Site → ℝ) :
    partnerSum i (fun j k => pairG (x j)/15 * H (p j) +
      tripleG (x j)*(H (p j)*H (p k))) =
    ∑ j ∈ univ.erase i, H (p j) * pairRate (countMiss p) (x j) := by
  unfold partnerSum
  refine sum_congr rfl fun j hj => ?_
  rw [sum_add_distrib,sum_const,rest_card hj,nsmul_eq_mul,← mul_sum,← mul_sum]
  have e : ∑ k ∈ rest i j, H (p k) = countMiss p - 1 - H (p j) := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ hj,eq_sub_iff_add_eq,← hi]
    exact sum_erase_add _ (fun k => H (p k)) (mem_univ i)
  rw [e]
  unfold pairRate
  rcases H_binary (p j) with h|h <;> rw [h] <;> push_cast <;> ring

theorem rooted_I (ht : TileBound) (hw : WeightBounds) {p : Sites} (hp : Bad p)
    (i : Site) (hx : p i ∈ sector) (x : Site → ℝ) :
    bill (square (p i)) p ≤ partnerSum i (fun j k => score (x j) (p i) (p j) (p k)) := by
  have hi := show H (p i) = 1 by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hx.1.2)]
  have e : partnerSum i (fun j k => score (x j) (p i) (p j) (p k)) =
      (∑ l, partnerSum i (fun j k => gain (p i) (p j) (p k) l)) -
      partnerSum i (fun j k => pairG (x j)/15 * H (p j) + tripleG (x j)*(H (p j)*H (p k))) := by
    simp only [score,partnerSum,sum_sub_distrib]
    congr 1
    rw [sum_comm (s := (univ : Finset Plan))]
    exact sum_congr rfl fun j _ => sum_comm
  simp_rw [e,gain_sum p i hi,correction_sum p i hi]
  exact le_sub_iff_add_le.mpr (pose_I ht hw hp i hx x)

/-! ## Expectation of (I)

The left side of rooted_I depends only on the root cell and the initial
miss indicators. These data descend to the torus. The right side is
evaluated in the folded sector with both orientations. -/

theorem countBM {X : Type} [MeasurableSpace X] {p : X → Sites}
    (hp : ∀ i, Measurable fun x => p x i) : BM (fun x => countMiss (p x)) :=
  BM.sum (F := fun i x => H (p x i)) fun i => bmH.comp (hp i)

theorem singleBM {X : Type} [MeasurableSpace X] {p : X → Sites}
    (hp : ∀ i, Measurable fun x => p x i) : BM (fun x => single (p x)) :=
  ⟨single_meas hp,1,fun _ => by unfold single; split <;> simp⟩

theorem billBM {X : Type} [MeasurableSpace X] {p : X → Sites} {c : X → Cell}
    (hc : Measurable c) (hp : ∀ i, Measurable fun x => p x i) :
    BM (fun x => bill (c x) (p x)) := by
  have h : BM (fun x => p₀ / countMiss (p x)) := by
    refine ⟨measurable_const.div (count_meas hp),‖p₀‖,?_⟩
    intro x
    obtain ⟨n,hn⟩ := binary_sum univ (fun i => H (p x i)) fun _ => H_binary _
    rw [countMiss,hn,norm_div]
    rcases n with _|n
    · simp
    · exact div_le_self (norm_nonneg _) (by simp [abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)])
  exact (h.add (BM.const _)).add (((BM.finite debit).comp hc).mul (singleBM hp))

def owed (p : Sites) (i : Site) := H (p i) * bill (cellAt (p i)) p
def innerBill (p : Sites) (i : Site) (t : Pose) := bill (localCell t.2) (pivot p i t)

/-- A bounded measurable function of the root cell and the initial distances
to the lattice. The same change of variables folds both the bill in (I)
and the probability of three simultaneous misses. -/
structure Observable where
  value : Cell → Sites → ℝ
  regular : ∀ {X : Type} [MeasurableSpace X] {p : X → Sites} {c : X → Cell},
    Measurable c → (∀ i, Measurable fun x => p x i) → BM (fun x => value (c x) (p x))
  congr : ∀ {p p' : Sites} (c : Cell), (∀ j, d (p j) = d (p' j)) → value c p = value c p'

abbrev sectorLaw := rot.prod inSector

namespace Observable
variable (F : Observable)

def atRoot (p : Sites) (i : Site) := H (p i) * F.value (cellAt (p i)) p
def inside (p : Sites) (i : Site) (t : Pose) := F.value (localCell t.2) (pivot p i t)

theorem outer_int (p : Sites) (i : Site) :
    Integrable (fun t => F.atRoot (place p 0 t) i) law :=
  ((bmH.comp (place_cont p 0 i).measurable).mul
    (F.regular (cell_meas.comp (place_cont p 0 i).measurable)
      (fun j => (place_cont p 0 j).measurable))).int _

theorem inner_int (p : Sites) (i : Site) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Integrable (F.inside p i) (rot.prod ν) :=
  (F.regular (local_meas.comp measurable_snd) (fun j => (pivot_cont p i j).measurable)).int _

def mean (p : Sites) (i : Site) (x : ℂ) := ∫ θ, F.inside p i (θ,x) ∂rot

theorem mean_turn (p : Sites) (i : Site) (x : ℂ) :
    F.mean p i (turn*x) = F.mean p i x := by
  have hp : Function.Periodic (fun θ => F.inside p i (θ,turn*x)) (2*π) := by
    intro θ
    apply F.congr
    intro j
    simp only [pivot,u,Real.sin_add_two_pi,Real.cos_add_two_pi]
  unfold mean rot
  rw [integral_smul_measure,integral_smul_measure,angle_shift _ hp (π/3)]
  apply congrArg (fun r : ℝ => ((angles Set.univ)⁻¹).toReal • r)
  apply integral_congr_ae
  filter_upwards with θ
  simp only [inside,localCell,low_turn,norm_mul,turn_norm,one_mul]
  apply F.congr
  intro j
  simp only [pivot,u_add,turn_u,mul_comm (u θ) turn,mul_assoc,← mul_add,d_turn]

theorem mean_conj (p : Sites) (i : Site) (x : ℂ) :
    F.mean p i (conj x) = F.mean (mirror p) i x := by
  unfold mean rot
  rw [integral_smul_measure,integral_smul_measure,angle_flip]
  apply congrArg (fun r : ℝ => ((angles Set.univ)⁻¹).toReal • r)
  apply integral_congr_ae
  filter_upwards with θ
  simp only [inside,localCell,low_conj,Complex.norm_conj]
  apply F.congr
  intro j
  rw [← d_conj]
  simp only [pivot,mirror,u_neg,map_add,map_sub,map_mul,starRingEnd_self_apply]

theorem recenter (p : Sites) (i : Site) (θ : ℝ) :
    (∫ x, F.atRoot (place p 0 (θ,x)) i ∂torus) =
      ∫ x, F.inside p i (θ,x) ∂inHoles := by
  rw [transport (-(u θ*p i)) (fun l x => by
    simp only [atRoot,place,add_assoc,cell_add,H_add]
    congr 1
    apply F.congr
    intro j
    simp only [place,add_assoc,d_add])]
  trans ∫ x, F.value (cellAt x) (pivot p i (θ,x)) ∂inHoles
  · unfold inHoles holes
    rw [← setIntegral_indicator D_meas]
    apply integral_congr_ae
    filter_upwards with x
    have he : place p 0 (θ,-(u θ*p i)+x) = pivot p i (θ,x) := by
      funext j; simp only [place,pivot]; ring
    rw [he,atRoot,pivot_self]
    by_cases h : x ∈ DiskCover.Loss.Geometry.D <;> simp [H,mark_val,h]
  · apply integral_congr_ae
    filter_upwards [cell_ae] with x hx
    rw [hx]; rfl

def inCell (p : Sites) (i : Site) := ∫ t, F.inside p i t ∂sectorLaw

theorem fold (p : Sites) (i : Site) :
    (∫ t, F.atRoot (place p 0 t) i ∂law) =
      6*(F.inCell p i + F.inCell (mirror p) i)/area := by
  rw [integral_prod _ (F.outer_int p i)]
  simp_rw [shiftLaw_integral,F.recenter]
  rw [integral_div,← integral_prod _ (F.inner_int p i inHoles),
    integral_prod_symm _ (F.inner_int p i inHoles)]
  have hi : Integrable (F.mean p i) inHoles := (F.inner_int p i inHoles).integral_prod_right
  change (∫ x, F.mean p i x ∂inHoles) / area = _
  rw [fold_integral hi (F.mean_turn p i)]
  simp_rw [F.mean_conj]
  unfold inCell
  rw [integral_prod_symm _ (F.inner_int p i inSector),
    integral_prod_symm _ (F.inner_int (mirror p) i inSector)]
  rfl

end Observable

def billTest : Observable where
  value := bill
  regular := billBM
  congr := by intro p p' c he; simp only [bill,single,countMiss,H_eq,he]

def sectorBill (p : Sites) (i : Site) := ∫ t, innerBill p i t ∂sectorLaw

theorem owed_int (p : Sites) (i : Site) : Integrable (fun t => owed (place p 0 t) i) law :=
  billTest.outer_int p i

theorem fold_row (p : Sites) (i : Site) :
    (∫ t, owed (place p 0 t) i ∂law) =
      6*(sectorBill p i + sectorBill (mirror p) i)/area :=
  billTest.fold p i

def twoMiss (j k : Site) : Observable where
  value _ p := H (p j) * H (p k)
  regular _ hp := (bmH.comp (hp j)).mul (bmH.comp (hp k))
  congr := by intro p p' c he; simp only [H_eq,he]

theorem lossGeneric {X : Type} [MeasurableSpace X] {x y : X → ℂ}
    (hx : Measurable x) (hy : Measurable y) (f : Cell → Motion) :
    BM (fun t => charge (f (square (x t))) (x t) (y t)) := by
  have he (c : Cell) : Measurable (fun t => charge (f c) (x t) (y t)) := by
    have h := (charge_meas (f c)).comp (hx.prodMk hy)
    exact h
  refine ⟨lookup_meas (fun t => square (x t)) (square_meas.comp hx) (fun c t => charge (f c) (x t) (y t))
    he,1,?_⟩
  intro t
  rcases charge_binary (f (square (x t))) (x t) (y t) with e|e <;> rw [e] <;> simp

theorem BM.div_const {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : BM f) (r : ℝ) :
    BM (fun t => f t / r) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (BM.const _)

theorem scoreBM {X : Type} [MeasurableSpace X] {x y z : X → ℂ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (a : ℝ) :
    BM (fun t => score a (x t) (y t) (z t)) := by
  have h (l) : BM (fun t => gain (x t) (y t) (z t) l) := by
    have v := lossGeneric hx hy (policy l)
    have w := lossGeneric hx hz (policy l)
    exact ((BM.finite (fun c => listCost c l)).comp (square_meas.comp hx)).mul
      (((((BM.const _).mul v).div_const _).add ((BM.const _).mul (v.mul w))).add
        ((BM.const _).mul (((v.mul (bmH.comp hz)).add ((bmH.comp hy).mul w)).div_const _))
        |>.div_const _)
  exact (BM.sum (F := fun l t => gain (x t) (y t) (z t) l) h).sub
    (((BM.const _).mul (bmH.comp hy)).add ((BM.const _).mul ((bmH.comp hy).mul (bmH.comp hz))))

def trialScore (a : ℝ) (v w : ℂ) (t : Pose) :=
  score a t.2 (t.2 + u t.1*v) (t.2 + u t.1*w)

theorem trial_int (a : ℝ) (v w : ℂ) : Integrable (trialScore a v w) sectorLaw := by
  have hm (z : ℂ) : Measurable (fun t : Pose => t.2 + u t.1*z) :=
    measurable_snd.add ((u_cont.measurable.comp measurable_fst).mul measurable_const)
  exact (scoreBM measurable_snd (hm v) (hm w) a).int _

def joint (a : ℝ) (v w : ℂ) := ∫ t, trialScore a v w t ∂sectorLaw

theorem joint_rotate (a : ℝ) (v w r : ℂ) (hr : ‖r‖ = 1) :
    joint a (r*v) (r*w) = joint a v w := by
  unfold joint
  rw [integral_prod_symm _ (trial_int _ _ _),integral_prod_symm _ (trial_int _ _ _)]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [trialScore,hr,one_smul,mul_assoc] using
    shift_mean (fun z => score a x (x+z*v) (x+z*w)) r

def rowScore (p : Sites) : Tri := fun i j k =>
  joint (radius p i j) (p j-p i) (p k-p i)

theorem sector_I (ht : TileBound) (hw : WeightBounds) {p : Sites} (hp : Bad p) (i : Site) :
    sectorBill p i ≤ partnerSum i (rowScore p i) := by
  let f := fun j k => trialScore (radius p i j) (p j-p i) (p k-p i)
  have hi (j k) : Integrable (f j k) sectorLaw := trial_int _ _ _
  have hs (j) : Integrable (fun t => ∑ k ∈ rest i j, f j k t) sectorLaw :=
    integrable_finsetSum _ fun k _ => hi j k
  have e : partnerSum i (rowScore p i) =
      ∫ t, ∑ j ∈ univ.erase i, ∑ k ∈ rest i j, f j k t ∂sectorLaw := by
    rw [integral_finsetSum _ fun j _ => hs j]
    simp_rw [integral_finsetSum _ fun k _ => hi _ k]
    rfl
  rw [e]
  have hint : Integrable (innerBill p i) sectorLaw := billTest.inner_int p i inSector
  refine integral_mono_ae hint (integrable_finsetSum _ fun j _ => hs j) ?_
  have hz : ∀ᵐ t ∂sectorLaw, t.2 ∈ sector :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd sector_meas)).mpr
      (Eventually.of_forall fun _ => ae_restrict_mem sector_meas)
  filter_upwards [hz] with t hx
  have h := rooted_I ht hw (hp.pivot_bad i t) i (by rw [pivot_self]; exact hx) (radius p i)
  rw [pivot_self] at h
  unfold innerBill
  rw [local_eq hx]
  exact h

/-- The combined integrand is A L / 15 + B L L' + C (L H' + H L')/2
minus (g₂ + u) H / 15 and (g₃ + v) H H'. Thus 4080/15 = 272 on both
pair terms. The two signs are averaged before taking the vertex mean. -/
def localScore (a b c : ℝ) :=
  6*(joint a a (tip a b c) + joint a a (conj (tip a b c)))/area

def combined : Profile := mean3 fun a b c =>
  -(p₀ + p₁*mu) + O a + 4080 * localScore a b c

theorem joint_sides {p : Sites} (inj : Function.Injective p)
    (i j k : Site) (hj : j ≠ i) :
    evaluate p localScore i j k =
    6*(rowScore p i j k + rowScore (mirror p) i j k)/area := by
  let v := p j-p i
  let w := p k-p i
  have h := reflect_avg (joint ‖v‖ ‖v‖) (v := v) (w := w) (distinct_pos inj hj)
  have d : ‖w-v‖ = radius p j k := by unfold w v radius; rw [sub_sub_sub_cancel_right]
  rw [d] at h
  have e := joint_rotate ‖v‖ v w (align v) (align_unit v)
  have f := joint_rotate ‖v‖ (conj v) (conj w) (conj (align v)) (by rw [Complex.norm_conj,align_unit])
  rw [align_self] at e
  rw [← map_mul,← map_mul,align_self,Complex.conj_ofReal] at f
  rw [e,f] at h
  simp only [evaluate,localScore,rowScore,mirror,radius,← map_sub,Complex.norm_conj]
  exact congrArg (fun x : ℝ => 6*x/area) (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0) |>.mp h.symm)

/-! ### Splitting the integral into the terms of (II) -/

def partnerPos (v : ℂ) (t : Pose) := t.2 + u t.1*v

theorem partner_meas (v : ℂ) : Measurable (partnerPos v) :=
  measurable_snd.add ((u_cont.measurable.comp measurable_fst).mul measurable_const)

def missesBoth (v w : ℂ) (t : Pose) := H (partnerPos v t) * H (partnerPos w t)

theorem both_int (v w : ℂ) : Integrable (missesBoth v w) sectorLaw :=
  ((bmH.comp (partner_meas v)).mul (bmH.comp (partner_meas w))).int _

def jointH (v w : ℂ) := ∫ t, missesBoth v w t ∂sectorLaw
def H₃ (a b c : ℝ) :=
  4080 * (6*(jointH a (tip a b c) + jointH a (conj (tip a b c)))/area)

theorem jointH_rotate (v w r : ℂ) (hr : ‖r‖ = 1) :
    jointH (r*v) (r*w) = jointH v w := by
  unfold jointH
  rw [integral_prod_symm _ (both_int _ _),integral_prod_symm _ (both_int _ _)]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [missesBoth,partnerPos,hr,one_smul,mul_assoc] using
    shift_mean (fun z => H (x+z*v) * H (x+z*w)) r

theorem H₃_mean {p : Sites} (inj : Function.Injective p) (i j k : Site) (hj : j ≠ i) :
    evaluate p H₃ i j k =
      4080 * ∫ t, H (place p 0 t i) * (H (place p 0 t j) * H (place p 0 t k)) ∂law := by
  let v := p j-p i
  let w := p k-p i
  have h := reflect_avg (jointH ‖v‖) (v := v) (w := w) (distinct_pos inj hj)
  have d : ‖w-v‖ = radius p j k := by unfold w v radius; rw [sub_sub_sub_cancel_right]
  rw [d] at h
  have e := jointH_rotate v w (align v) (align_unit v)
  have f := jointH_rotate (conj v) (conj w) (conj (align v)) (by rw [Complex.norm_conj,align_unit])
  rw [align_self] at e
  rw [← map_mul,← map_mul,align_self,Complex.conj_ofReal] at f
  rw [e,f] at h
  change 4080 * (6 * (jointH ‖v‖ (tip ‖v‖ ‖w‖ (radius p j k)) +
    jointH ‖v‖ (conj (tip ‖v‖ ‖w‖ (radius p j k)))) / area) =
    4080 * ∫ t, (twoMiss j k).atRoot (place p 0 t) i ∂law
  rw [(twoMiss j k).fold,(div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp h.symm]
  simp only [Observable.inCell,Observable.inside,twoMiss,pivot,mirror,← map_sub,
    jointH,missesBoth,partnerPos,v,w]

theorem H₃_rotate {p : Sites} (inj : Function.Injective p) (i j k : Site)
    (hj : j ≠ i) (hk : k ≠ j) :
    evaluate p H₃ j k i = evaluate p H₃ i j k := by
  rw [H₃_mean inj j k i hk,H₃_mean inj i j k hj]
  have e (t : Pose) : H (place p 0 t j) * (H (place p 0 t k) * H (place p 0 t i)) =
      H (place p 0 t i) * (H (place p 0 t j) * H (place p 0 t k)) := by ring
  simp_rw [e]

def linearGain (x y : ℂ) :=
  ∑ l, listCost (square x) l *
    (1000002000 * charge (policy l (square x)) x y / 1000000000)

def jointGain (x y z : ℂ) :=
  ∑ l, let e := policy l (square x)
       let v := charge e x y
       let w := charge e x z
       listCost (square x) l *
         ((rawB l * (v*w) + rawC l * ((v*H z + H y*w)/2))/1000000000)

theorem score_split (a : ℝ) (x y z : ℂ) :
    score a x y z = linearGain x y / 15 + jointGain x y z -
      (pairG a / 15 * H y + tripleG a * (H y * H z)) := by
  unfold score linearGain jointGain
  rw [sum_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [gain,kernelTerm]
  ring

def loss1 (v : ℂ) (t : Pose) := linearGain t.2 (partnerPos v t)
def loss2 (v w : ℂ) (t : Pose) := jointGain t.2 (partnerPos v t) (partnerPos w t)
def miss1 (v : ℂ) (t : Pose) := H (partnerPos v t)

theorem loss1_int (v : ℂ) : Integrable (loss1 v) sectorLaw := by
  unfold loss1 linearGain
  refine integrable_finsetSum _ fun l _ => ?_
  exact (((BM.finite (fun c => listCost c l)).comp (square_meas.comp measurable_snd)).mul
    (((BM.const _).mul (lossGeneric measurable_snd (partner_meas v) (policy l))).div_const _)).int _

theorem miss1_int (v : ℂ) : Integrable (miss1 v) sectorLaw :=
  (bmH.comp (partner_meas v)).int _

theorem trial_split (a : ℝ) (v w : ℂ) :
    trialScore a v w = fun t => loss1 v t / 15 + loss2 v w t -
      (pairG a / 15 * miss1 v t + tripleG a * missesBoth v w t) := by
  funext t
  exact score_split _ _ _ _

theorem loss2_int (v w : ℂ) : Integrable (loss2 v w) sectorLaw := by
  have h := (trial_int 0 v w).add (((miss1_int v).const_mul (pairG 0/15)).add
    ((both_int v w).const_mul (tripleG 0)))
  refine (h.sub ((loss1_int v).div_const 15)).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply,Pi.add_apply,trial_split,sub_add_cancel,add_sub_cancel_left]

def integralJ (v w : ℂ) := ∫ t, loss2 v w t ∂sectorLaw

theorem joint_split (a : ℝ) (v w : ℂ) :
    joint a v w = (∫ t, loss1 v t ∂sectorLaw) / 15 + integralJ v w -
      (pairG a / 15 * (∫ t, miss1 v t ∂sectorLaw) + tripleG a * jointH v w) := by
  have h₁ := (loss1_int v).div_const 15
  have h₂ := loss2_int v w
  have h₃ := (miss1_int v).const_mul (pairG a/15)
  have h₄ := (both_int v w).const_mul (tripleG a)
  rw [joint,trial_split,integral_sub (h₁.fun_add h₂) (h₃.fun_add h₄),integral_add h₁ h₂,
    integral_add h₃ h₄,integral_div,integral_const_mul,integral_const_mul]
  rfl

def G (a : ℝ) := 272 * (12 * (∫ t, miss1 a t ∂sectorLaw) / area)
def Y (a : ℝ) :=
  O a + 272 * (12 * (∫ t, loss1 a t ∂sectorLaw) / area) - pairG a * G a
def J (a b c : ℝ) :=
  4080 * (6 * (integralJ a (tip a b c) + integralJ a (conj (tip a b c))) / area)

theorem split_vertex (a b c : ℝ) :
    O a + 4080 * localScore a b c = Y a + J a b c - tripleG a * H₃ a b c := by
  rw [localScore,joint_split,joint_split]
  unfold Y G J H₃
  ring

/-- Equation (II). The three calls of J have different designated roots. -/
def Phi₀ (a b c : ℝ) := -(p₀ + p₁*mu) + (Y a + Y b + Y c)/3 -
  ((tripleG a + tripleG b + tripleG c)/3) * H₃ a b c +
  (J a b c + J c a b + J b c a)/3

theorem formula_II {p : Sites} (inj : Function.Injective p) :
    triples (evaluate p Phi₀) = triples (evaluate p combined) := by
  refine triples_congr fun i j k hj hk hkj => ?_
  have e := H₃_rotate inj i j k hj hkj
  have f := (H₃_rotate inj j k i hkj (Ne.symm hk)).trans e
  unfold evaluate at e f
  rw [radius_symm p i j,radius_symm p i k] at e
  rw [radius_symm p i k,radius_symm p j k] at f
  simp only [evaluate,Phi₀,combined,mean3,add_assoc,split_vertex,e,f]
  ring

/-- The sign choices used in the interval bounds for (II). -/
theorem correction_sign (a : ℝ) : 0 < pairG a ∧ tripleG a < 0 := by
  have h : ∀ t, 0 < 290410516 + uTick t ∧ -19546916 + vTick t < 0 := by decide +kernel
  obtain ⟨u,v⟩ := h (band a)
  exact ⟨div_pos (by exact_mod_cast u) (by norm_num),div_neg_of_neg_of_pos
    (by exact_mod_cast v) (by norm_num)⟩

theorem jointGain_nonpos (x y z : ℂ) : jointGain x y z ≤ 0 := by
  have h : ∀ l, rawB l ≤ 0 ∧ rawC l ≤ 0 := by decide +kernel
  have hn (a : Motion) (p : ℂ) : 0 ≤ charge a x p := by
    rcases charge_binary a x p with e|e <;> rw [e]; norm_num
  refine sum_nonpos fun l _ => ?_
  have hw : 0 ≤ listCost (square x) l := by
    cases l with
    | inl o => exact mul_nonneg (scale_nn weights_valid o) (cell_nonneg _ _)
    | inr j => simp only [listCost]; positivity
  refine mul_nonpos_of_nonneg_of_nonpos hw (div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (hn _ _) (hn _ _)))
      (mul_nonpos_of_nonpos_of_nonneg ?_ (div_nonneg (add_nonneg
        (mul_nonneg (hn _ _) (H_nonneg _)) (mul_nonneg (H_nonneg _) (hn _ _))) (by norm_num))))
    (by norm_num))
  · exact_mod_cast (h l).1
  · exact_mod_cast (h l).2

theorem J_nonpos (a b c : ℝ) : J a b c ≤ 0 := by
  have h (v w : ℂ) : integralJ v w ≤ 0 :=
    integral_nonpos fun _ => jointGain_nonpos _ _ _
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos (h _ _) (h _ _))) area_pos.le)

theorem T₁_int (p : Sites) : Integrable (fun t => T₁ (place p 0 t)) law := by
  unfold T₁
  refine integrable_finsetSum _ fun i _ => ?_
  have h j := (place_cont p 0 j).measurable
  exact (((BM.finite debit).comp (cell_meas.comp (h i))).mul
    ((bmH.comp (h i)).mul (singleBM h))).int _

theorem owed_total {p : Sites} (hp : Bad p) :
    ∑ i, owed p i = p₀ + p₁*countMiss p + T₁ p := by
  have h : countMiss p ≠ 0 := by linarith [hp.lower]
  simp only [owed,bill,T₁,row,mul_add,sum_add_distrib,← sum_mul]
  have e (i) : H (p i)*debit (cellAt (p i)) = debit (cellAt (p i))*H (p i) := mul_comm _ _
  simp only [← mul_assoc,e]
  unfold countMiss at *
  field_simp
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem expectation_I (ht : TileBound) (hw : WeightBounds) {p : Sites}
    (inj : Function.Injective p) (hp : Bad p) :
    p₀ + p₁*mu + (∫ t, T₁ (place p 0 t) ∂law) ≤ triples (evaluate p localScore) := by
  have e : (∫ t, ∑ i, owed (place p 0 t) i ∂law) =
      p₀ + p₁*mu + (∫ t, T₁ (place p 0 t) ∂law) := by
    simp_rw [owed_total (hp.place_bad 0 _)]
    change (∫ t, p₀ + p₁*misses p 0 t + T₁ (place p 0 t) ∂law) = _
    have h := (misses_int p 0).const_mul p₁
    rw [integral_add ((integrable_const p₀).fun_add h) (T₁_int p),integral_add (integrable_const _) h,
      integral_const_mul,mean_misses,integral_const,probReal_univ,one_smul]
  have eq : triples (evaluate p localScore) = triples (fun i j k =>
      6*(rowScore p i j k + rowScore (mirror p) i j k)/area) :=
    triples_congr fun i j k hj _ _ => joint_sides inj i j k hj
  rw [← e,integral_finsetSum _ fun i _ => owed_int p i,eq]
  refine sum_le_sum fun i _ => ?_
  rw [fold_row]
  simp only [← sum_div,← mul_sum,sum_add_distrib]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (sector_I ht hw hp i) (sector_I ht hw hp.mirror_bad i)) (by norm_num)) area_pos.le

theorem triangle_II (ht : TileBound) (he : Denominators) (hw : WeightBounds) {p : Sites}
    (inj : Function.Injective p) (hp : Bad p) : 0 ≤ avg3 (evaluate p Phi₀) := by
  rw [avg3,formula_II inj,combined,eval_cycle,triples_cycle]
  unfold evaluate
  rw [triples_add,triples_add,triples_const,triples_pair,triples_mul]
  have h := expectation_I ht hw inj hp
  have a := operator_bound ht he hw hp
  unfold avg pairTotal at a
  unfold evaluate at h
  linarith only [h,a]

/-- (I) for any simultaneous choice of folded representatives. No assumption
is needed at an initially hit root. For integration we will fold one root
at a time, so we need no measurable choice of representatives on ties. -/
theorem pose_inequality (ht : TileBound) (hw : WeightBounds) {p : Sites} (hp : Bad p)
    (f : Site → Sites)
    (folded : ∀ i, H (p i) = 1 → Bad (f i) ∧ f i i ∈ sector ∧
      square (f i i) = cellAt (p i) ∧ ∀ j, H (f i j) = H (p j)) :
    p₀ + p₁ * countMiss p + pairs (fun i j =>
      H (p i) * (H (p j) * pairRate (countMiss p) (radius p i j))) ≤
    (∑ i, H (p i) * Drow (f i) i) - T₁ p := by
  have h (i : Site) : owed p i +
      ∑ j ∈ univ.erase i, H (p i) * (H (p j) * pairRate (countMiss p) (radius p i j)) ≤
      H (p i) * Drow (f i) i := by
    unfold owed
    rcases H_binary (p i) with e|e
    · simp [e]
    obtain ⟨hf,hs,he,hj⟩ := folded i e
    have t := pose_I ht hw hf i hs (radius p i)
    simp only [bill,single,countMiss,he,hj] at t
    simp only [bill,single,countMiss,e,one_mul]
    exact t
  have a := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,owed_total hp] at a
  unfold pairs
  linarith only [a]

/-! ## Profile data

Units are millionths for knots, billionths for amplitudes, and quarter
billionths for the combined weights. On each of the original 30-knot
splines we evaluate the original line directly, including at new knots.
Each word in a packed spline is 32 bits, little-endian, biased by 10⁹. -/

structure AnchorRow where
  lo : ℕ
  hi : ℕ
  bx : ℤ
  by₀ : ℤ
  sx : ℤ
  sy : ℤ
  ux : ℤ
  uy : ℤ
  rad : ℕ
  weight : ℕ

def anchors : Fin 48 → AnchorRow :=
  ![⟨250000,400000,0,0,(-469846310),(-171010072),939692621,342020143,439000000,11459943⟩,
    ⟨250000,400000,0,0,(-433012702),(-250000000),866025404,500000000,439000000,70032412⟩,
    ⟨400000,550000,0,0,(-433012702),(-250000000),866025404,500000000,398000000,70272220⟩,
    ⟨400000,550000,0,0,(-383022222),(-321393805),766044443,642787610,398000000,22177801⟩,
    ⟨550000,700000,0,0,(-433012702),(-250000000),866025404,500000000,356000000,60164384⟩,
    ⟨700000,850000,0,0,(-433012702),(-250000000),866025404,500000000,315000000,42515706⟩,
    ⟨850000,1000000,0,0,(-433012702),(-250000000),866025404,500000000,274000000,38060504⟩,
    ⟨850000,1000000,(-139942845),242388119,(-433012702),(-250000000),866025404,500000000,234000000,5745505⟩,
    ⟨1000000,1150000,0,0,(-433012702),(-250000000),866025404,500000000,423000000,70514422⟩,
    ⟨1000000,1150000,(-127902306),221533293,(-433012702),(-250000000),866025404,500000000,203000000,56064330⟩,
    ⟨1000000,1150000,325000000,562916512,0,0,885042450,(-465510324),202000000,45439555⟩,
    ⟨1150000,1300000,(-112623266),195069218,(-433012702),(-250000000),866025404,500000000,310000000,170509270⟩,
    ⟨1150000,1300000,325000000,(-562916512),0,0,885042450,465510324,340000000,79254202⟩,
    ⟨1150000,1300000,325000000,(-562916512),0,0,799573784,600567868,232000000,442978⟩,
    ⟨1300000,1450000,0,0,(-433012702),(-250000000),866025404,500000000,273000000,40420⟩,
    ⟨1300000,1450000,0,0,0,0,987227283,159318207,252000000,238326⟩,
    ⟨1450000,1600000,1000000000,0,(-500000000),0,1000000000,0,231000000,108361⟩,
    ⟨1450000,1600000,0,0,0,0,949235418,314566561,225000000,365780⟩,
    ⟨1600000,1750000,0,0,0,0,949235418,314566561,302000000,15385543⟩,
    ⟨1750000,1880000,(-190000000),329089653,0,0,985441160,170016822,217000000,142129423⟩,
    ⟨1750000,1880000,325000000,(-562916512),0,0,999991133,4211121,348000000,54907929⟩,
    ⟨1880000,1960000,325000000,562916512,0,0,999991133,(-4211121),348000000,302623064⟩,
    ⟨1880000,1960000,(-650000000),0,0,0,1000000000,0,228000000,493676563⟩,
    ⟨1960000,2040000,1000000000,558848817,(-500000000),0,1000000000,0,263000000,22461112⟩,
    ⟨1960000,2040000,0,0,0,0,1000000000,0,920000000,1333396800⟩,
    ⟨1960000,2040000,650000000,0,0,0,1000000000,0,308000000,207163139⟩,
    ⟨1960000,2040000,325000000,562916512,0,0,999991133,(-4211121),334000000,445432292⟩,
    ⟨2160000,2320000,1000000000,549240385,(-500000000),0,1000000000,0,256000000,11859412⟩,
    ⟨2160000,2320000,1500000000,866025404,(-433012702),(-250000000),866025404,500000000,208000000,10891206⟩,
    ⟨2160000,2320000,(-325000000),(-562916512),0,0,848557423,529103297,237000000,24364247⟩,
    ⟨2160000,2320000,325000000,562916512,0,0,916305475,400480058,239000000,49585158⟩,
    ⟨2320000,2500000,1000000000,0,(-500000000),0,1000000000,0,239000000,993174⟩,
    ⟨2320000,2500000,1500000000,866025404,(-433012702),(-250000000),866025404,500000000,256000000,700879⟩,
    ⟨2320000,2500000,(-325000000),(-562916512),0,0,848557423,529103297,211000000,4336847⟩,
    ⟨2500000,2720000,2000000000,0,(-500000000),0,1000000000,0,248000000,3482609⟩,
    ⟨2720000,3000000,2000000000,373396572,(-500000000),0,1000000000,0,257000000,26150222⟩,
    ⟨3000000,3500000,0,0,0,0,934623010,355640027,305000000,254657143⟩,
    ⟨3000000,3500000,325000000,562916512,0,0,840798000,541348985,225000000,84636385⟩,
    ⟨3000000,3500000,650000000,0,0,0,1000000000,0,348000000,73939587⟩,
    ⟨3500000,4500000,1379856588,1074119897,(-433012702),(-250000000),866025404,500000000,256000000,11792342⟩,
    ⟨3500000,4500000,2000000000,0,(-500000000),0,1000000000,0,239000000,9722164⟩,
    ⟨3500000,4500000,2000000000,0,(-500000000),0,1000000000,0,449000000,349214⟩,
    ⟨3500000,4500000,190000000,(-329089653),0,0,996290403,86054820,322000000,39215918⟩,
    ⟨1750000,2160000,(-325000000),562916512,0,0,996995011,(-77465791),277000000,67179693⟩,
    ⟨1880000,2160000,(-650000000),0,0,0,1000000000,0,228000000,2751542⟩,
    ⟨1880000,1960000,(-190000000),329089653,0,0,985441160,170016822,267000000,2265828⟩,
    ⟨2040000,2160000,1000000000,0,(-500000000),0,1000000000,0,294000000,27743652⟩,
    ⟨2500000,2720000,0,0,0,0,1000000000,0,278000000,1042908⟩]

def knotsA : List ℕ := [2500, 120000, 200000, 350000, 480000, 580000, 650000, 720000, 800000, 900000, 1000000, 1120000, 1280000, 1420000, 1480000, 1560000, 1680000, 1820000, 1940000, 2000000, 2060000, 2200000, 2420000, 2700000, 3050000, 3600000, 4200000, 5200000, 12000000, 29400000]
def knotsB : List ℕ := [2500, 120000, 200000, 350000, 480000, 580000, 650000, 720000, 800000, 900000, 1000000, 1120000, 1280000, 1420000, 1480000, 1560000, 1680000, 1820000, 1940000, 2000000, 2060000, 2200000, 2420000, 2700000, 3050000, 3600000, 4200000, 5200000, 5700000, 6410000, 6730000, 7400000, 8350000, 9520000, 11100000, 11400000, 11700000, 11900000, 12000000, 13600000, 15300000, 15500000, 15650000, 15850000, 16000000, 17050000, 17250000, 17400000, 17600000, 22000000, 29400000]

structure Spline where
  order : ℕ
  weight : ℕ
  packed : ℕ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def splines : Fin 633 → Spline :=
  ![⟨4,5089752,0x3b9aca003b9aca003b9aca0039aeb2b83fb830a33b920baa3c8849353dda4b483c1cb0dc3b9aca004eac52823b9aca003ba9ab6d3bf2dc103047f976393cf75a445f81e73837ec5e34b0999d40c9fd9861a7d6115288df494b843f0948c77e733bdcdb443814407c26cf642c375f4e503a29f82c3b9a116b⟩,
    ⟨3,15231048,0x3b9aca003bd1941839c635ad3bd432493ccab412422711a733b532e836f63f753efd09d83aa581772900371e3ab2d4993dd34750399bff2d41dd611b4161883d5119d4003d042f3539ec3f143c8010b83c7f7a602505c32e150c586427928cd1377ec41c3667a6eb39fbfd123364f2f43b9ac9173b9aca00⟩,
    ⟨11,1070650,0x3b9aca003a37f4553731a69349bb1d5147f4dd7f27ab02114dfbc67b4ead93f0492a14493b5727e124c0709f3d411b2e337c81623810c6bb2c4284b43800905d3ad441734706ef8736e6fff13431c8904cc83b464831b76346dad7364478695942c01f813f16398e330a1e1c35336f0f3b9ac6323b9aca00⟩,
    ⟨0,3095123,0x3b9aca003b7af73c38c3e176315649ae3ac4f4ce37ee7c3138b8464c3177959b1edc40413b71374245705d4138a66e6c38138c883f1964c4304709683c2ec098400c955d23003db43818e92a56cce2c94810cd9a31b9879b32c6fc9e2df7296d37128f4435ef7e744c1186fb3ef952333b9ad0663b9aca00⟩,
    ⟨11,5098009,0x3b9aca0038213fdc2ed433d5470c6443483dd15039e7d0e743214fde3ca3c6783bd4b74e3b46241920dc6b9c3a55dbec376ae50b3d6fa2f13567c2a53113052443f7a67954c2ff4e52f2926a399bed3b2ce532684618c23c3e4ff827443bb4eb36863c4f361c08f6333d276f28d0820b3b9ac0da3b9aca00⟩,
    ⟨10,10251281,0x3b9aca003a15e699356497653d09222e3b9690592b4862f7450403d939e776503be4c6ae383993ca1bb28ff32a6658a634bc223122da094f2a48882b31875bc0302058f836b5d5473b90bd7c3523ab9047066191436a511c4878f54c45cd7c1e372e1a543d9486163707b8ab33bbc9c33b9acc963b9ac9fa⟩,
    ⟨1,11316951,0x3b9aca003b9aca003ea425514d9324993c851777424e878038bdc8f03950735f4913d6033b984b2a27b0ae023a022c823d52976d464489793ee58b7a4b22c9ce464bd39f414e275740be4f9b352d8f8c23360d2a2b2f46f23206495d38590456401893424f1980b254b5573e3bc14e293b9af4723b9ac971⟩,
    ⟨4,20767168,0x3b9aca003b8cecd43e27ac1433e9e4af3224ff9a430d643835045b392a9e4a9c3b9eef8c3c5c01744c1c24b53b994c4a3d50f7e63c9fee5f29244f522de0371037cd436b368670eb2df7504b49de37654ccd955c59738bad490a8eac49e87a8e4111b3f02f583ac63b9bc66a4051523d3b9acc903b9ac9fb⟩,
    ⟨5,7876493,0x3b9aca003b6924d93a25f66e484f21e13cadfb1f2acf85a93d58af7f42768a6239b3f0413cf72aeb31ad65373a2387fd3c2f684f461d483e45efc06641591fe84e059b933601e24522350f04301fef511e4711592ae1741b375eb532401528c9499292064740952e420f5e7f3ce442ff3b9acac93b9ac9fc⟩,
    ⟨5,1962469,0x3b9aca003af83acc3ec760864a48135e2bb0f35e40f32f6f4a5178663952094d34a3078e470fd421298701433d8b25b3302170ef3bfa8daf4352e9ee443649aa43501bc039ff10fa355971da217b7451334a4a9a28a50994209c11933bfd69f037c61edb45227ce53bd2d7f23c917db63b9ab9ff3b9aca48⟩,
    ⟨4,6233840,0x3b9aca003b5374303de5b5f7352839094a97e0922f4332cd475a1b664e56399b404d5cc33c1d016f51ae48823c2dcdf93afbc4973beef31a41ffe49a4b377f734617268b3a65bde23de8e3c43856d5df2d8056f844bf283c43c393c23b21b7773a5c81dd290ad2a51c4292e6355134773b9ad17c3b9ac9f2⟩,
    ⟨5,2076291,0x3b9aca003bd19cf43a9ee4112faf5eff4302eec24b8367b324e64f6632c0c5fd4527f6b13c27b818511761913b450c813af6a1e43fb194ab3586aab82f45e9ee3b3edcfe3ef0d28551aa9f173cdd2b6731dcfa2848d2dd5146e9b1624fb9cb4635cb614227f9cc0f367765733c932ca43b9ac7153b9aca0b⟩,
    ⟨8,13463226,0x3b9aca003cee9ab24f2e5e303f338c1a2af089c64d9a249d2fda870e3d35f13d4d98bb483bbfdef653919bdf3c4875513ca9dbe7399b236031b727022aa380fb30cfa9813c0898fc3c799a5a31076b4540f3723d3b37df9c4624382d528ebc7843255d6e3fcb97a3311e6a9f350c5c633b9ac9f53b9aca00⟩,
    ⟨9,3433583,0x3b9aca0039f4ee3e3af2ad303aec1b6c4faf17182f071c9745a1a31c2b7b9df81cd106e43c139552300106e83a177c263995317d3933bcf635c180f24d5db91e3a4276113c895cc12d6b09052a42280230f92ecc376ab2da3c8b6b184d247d923800db7e2dfc87653c6cb2c941ea2f0c3b9acb4d3b9ac9f6⟩,
    ⟨4,1236317,0x3b9aca003b9a40783f44b542340cb3dd448f53a648bdbde23af11ebd3bb2faab4249106b3c1108385a0c65d33d4f0bfa3b08535d39c5619d4032fb0e4979c54839a5b08a320f5a4724f567f344c4fdcb3f0c88003b95dce748a7c5454d4cd85e40c3bc592986ee73268384433466c7883b9ac9823b9aca01⟩,
    ⟨9,7490603,0x3b9aca003c995e9f2e9903813d4077db2076ef8d3f4e02e039ac7f124285874d59b3707d3af00fdb49c91a543e1c5882421f6d203f6383f73fe5878c49a42346471723473d314ff6504092c846355ad0359c92772b88cb833dcc691e3a7d4f8638a871753be96c8e2d2f8e8a3d05c5013b9acd3f3b9ac9e6⟩,
    ⟨2,17332700,0x3b9aca003b96bcd73a70035d358ad7bb3cc5b60c3e07a6ff3baae90e39fd4b8d3c03189b3b9b95283c857a583a9c3d98360883463b52ee93352f3520308dd2003221f81e425e81d347c815ae526a2a3c46094af73be4e0ad385283fe2a7511db2a6bcf3422ab29632963e69c1e97c3c93b9abcf03b9aca19⟩,
    ⟨4,13973630,0x3b9aca003bbd163e301b7068434cd05c38a31b9b483895633be32af6413de4242caa62223af35c111fab11f5372f4725357b4afd3c80b903381571ff3df426ff3c0539d445b4530d339f678736b790892bed5b822927bfab22a345de324f489244350f97400e9552400a76e34412a90f4fdf07443b7779e8⟩,
    ⟨10,3684962,0x3b9aca003b1264ee3bb62bfc351fe2d04618ba5137a8375b3b22c39220f5a93f35c5ab4e3b1e2afe2fb7c3f43a85f2624092e72b38ae252840016dba45e8162150a726b121c4e1e42d69a76b2d8bbe913a37e0255145e8f045010ef643b8cc1a3987a8be402dc89d449d266d375e5b9932afce0b3baa75da⟩,
    ⟨5,5079391,0x3b9aca003bb1ed0a3f3c1c2f359189ec455ac4563e823aba429e188629e24da438d751083c3db11343c8688c3f0b115c4897b96939317f4d3c85caa73f70c6ec43ea834a4681b50750c6c33f5fdcd745459eaf8234bd98a337690c7c2f8e1dc9305310f92c9620a82f9758fe3ac3d0893abda7ab3b9dd744⟩,
    ⟨8,8570749,0x3b9aca003c75075e4ca6dbd14379d2ab400a68de4490e17d3a897f1d3dec698e44e02cd73cdf369f526e60b23c51a89142537a61428ee29b2461250a27410b4039ec79ab3ea571463f50824728195f802d8440972cb22c9d30c2472d3e86f14e484a91c83682d028406354f2316f793f2e8dea5d3bb0d9e3⟩,
    ⟨2,8924965,0x3b9aca003cf5694f3fa3fc3042309c63335789e8429f59533ac64ca23d9c586242cac8493a092668292ca0073acbdb7147005e7f4ca7254e372d07ec34b6bd423abf6b4845b1b96936d47cd134d03f7b418505143c74bb1e41caf21f530a69034db855595310daaa39dd20d02270dfda2e49739d3bb2179a⟩,
    ⟨7,6495829,0x3b9aca003ae02b003029dcf441eec9fc2f8eb9672d8b3fab3fbf82e745b88c1b3a17f2f83cfe3c28284515a63a7253bb3f7d56c83dbabb18342b009e57f5cf023fee08d0351af97e30c46dc644d808e05324f77f52a47ef6479f04be3909750736fab57f350166c331d123603b2feaa53b6f1fe13b9b1368⟩,
    ⟨8,4413827,0x3b9aca003c251a323d92f28f3c11b28043acb6e04821e7b92a47f6873e3c938039402be13c39d1e14654f5b63c3bd6753ad7a81c37837dd723433efa2031b92d2b73d0044b2e3f1b3a7b30c435b98d762dd5d6e63a85b1f33994fc2f40f349e143839f122e15c7ea417f0804513761f9366e91243ba35435⟩,
    ⟨1,15867162,0x3b9aca003a5a072637279d3c3aa4470135299b3a346bb6aa3c1849e836770f032c8460f83a6f8b034b4893e53c2e3aaf38183f792faee2eb377fc6cd2dea2a353539b0bc35e38dad3d67b0fe4ec1acb9430426be507875244e0378e64542aba031d722bd346374a31b911c753584372b3b68ae9e3b9b6e7f⟩,
    ⟨10,2374702,0x3b9aca003cecee483cd4eb7e3730ebfd39b7a9d93f48c22a365af2132e573fcc3f41e4033cee384f489cc2813c95d1c23e97fed65584d77847f336ba51a1ea3439a2b115313061413dc78119228a2f4d22d92ac331b40e632bbcae9d36ef44a73b38688c407bfbd13d09b6333e3ed37f422d22923b8fcfe2⟩,
    ⟨7,10984409,0x3b9aca003b8e87b83ab958da39e4c02c307fa2f542a10ff12856b91b3db2c83f352750713bef068d38667d353af2cb7b3c08f179321e0c162d6298641f12733730a36aea416122d6356a98bc3c7005003464da743005771823ed4cc92f49c91423af34c6300556d238f7d74d41b611573b37c4ac3b9c20dd⟩,
    ⟨10,3612069,0x3b9aca003b8da8013801c68c3adcf4cf458ab7771eac66054b91aa425314ef5541b45fb43b6960753a18b2e53bab2e83381d3c013bef5b7b25aae15c2fbf9e592836d1d3328322a42ec919f63cd2059c32fbf245373edb3630081a83398c6f973a0b4d9c4550a7bb488436793d68e6e43a88a70b3b9cabc3⟩,
    ⟨10,5505905,0x3b9aca003cd5f10a2edfe42d45d82d4936062cfb2efb428a388eb5494f2b17dd5103410a3d7395984dce75743eb4908a40c6defc439e6a092a4f12cd2c3d59362e4e07b445e889992e50570f4ed929bc44b020853cf7690c3e6733323282cd163a15fd113ce987123fa0cbaa49cf70f942638e1e3b8ffe26⟩,
    ⟨5,8506886,0x3b9aca003b336a563b94c52d4500e016354362be42f5c4ab3bdd73883b05ef162f0cef533c53250b303092b736db317b3ace025b393b73862ee299f7455c0d23347a469145187db133d61b6f182dd0f0272139b43ceaff77353a3692338c413d42f7fd5a43002bef3c444522561d4de13c45554f3b989ece⟩,
    ⟨6,4253484,0x3b9aca003b8ac2583eab42093c70037549914e3636cf66d8396753b4431c168539bce75b3b60a71c3cf197823c18139b3c8a02b32d842bd535745e6d4b48350051c83eca3de13fee3d7be36e3610804f1de47c02466c4b953e31a6cb3bf1ea845522782d5100192844062389341ea0c03c5fb5233b99c26f⟩,
    ⟨10,10900729,0x3b9aca00395edc273ea6c81538ec1e6b3963bd8b37d0cbd042c839a92f0fe3132d04eeb338c236792495bf853a25583d38b4113938b33a661f4d276841373b954394569a2d755c2930e05492382661353e807bc748d1702c4fc97f9e4c42b0cc41255411341011353cfffcde38da33102906012f3bbbd5ec⟩,
    ⟨7,2226081,0x3b9aca003b2c29bc3426564a3ca9932822e4d9b33cf562a433de63d34d5c4b444160cf733d4a4e552caf81113e6f2d303f6e1f383976747e4563af744ca6e22f4efe79682fd243313d34dfd95399f2eb4abd437436f3ebe949efa78a3757dfca3f8f9133307f9f5e3bb4386e46c1f4de3959aac43ba2cbf2⟩,
    ⟨7,12252853,0x3b9aca003c7b37f433d0964d322f111d42c1ee771bcdd4a74877c4a73e630cd34b5ead3d3b5dfe223d352b3c3757c2cf2e48dfc638d7c3583b6bfc093fe10bdc41f70e2d2f5d0e99188a0d1e3413b3214104c4313fe59ae83fef3bcf435a1bf237f5a50a391c7c39332d3ac73c519d933be5e5c43b99b991⟩,
    ⟨5,5052198,0x3b9aca003c213b7843012bf028d41e324311241e4a01d4c531447e2335234914409917f23a77d79d4e3731c93b9006483e4dddb03ee444c54f175233381fcc113c133a6a4dd1859e57f67fee479856324d5f714c3f299d1742e1044e333e55173b5b048b2eb2fdc2349ad27539e2c6193a894d823b9e40b5⟩,
    ⟨7,8897044,0x3b9aca003b015556350eda7841e1d0bc322850d934290c213f8811d4520609603d912aa33d526ce42c6240693dd617c03f8ea81132712202416372d44fda5b385300471d226c0d2b33cc48563c4d31464a2f91104d1a75dd4167904d3c06b0502f226414384a56b737a89b5035381caf3a095a833ba020e9⟩,
    ⟨2,6987536,0x3b9aca003b227c643bdf992633e9a2f33e10fe043d16f31f34a8552438534d76328953853cae837c474730e13be7b81734b00bdb34b61b00356096843740316e2b02d16b409669ad469a61044b60a19b4454397d2ebc9dda3b48da0f34e3bdd027ddae502a823eb819d1eff54aa20fc94278fdfd3b8f0362⟩,
    ⟨0,4223646,0x3b9aca003cea45194c2dc676454291c045abf01d4025421e47a7cfb349d735103b1949cf3f423ff62762f6263d6f4f4d3f08202f4617cca63e3e7e4d3adb54d35a8b306c463d10054d7e25f040a7410b44782c0734b85a7233f8417f438384593184d617384d92742c7a7616393c431a47cb0dce3b8a75b0⟩,
    ⟨3,13229532,0x3b9aca003d0fe5d54b76a2e82d3b0358357499ff31b2f71f452d5f243894c4e0427e90853ce1ed222b54520b38bd9c8d3dbfff2844b3393538e64d50370edf7b39994de32a7225d23c58a5c84f172b7c4e94936243ffc3ef4055aa754e34ca254ce4e6a1421164435255096f3284e3b23ab06dc23ba1fbe4⟩,
    ⟨11,16473719,0x3b9aca00370ebb712f72f1a446eb02e35449ee482d617a164a1963853e0b754b3decef6339578c841c764e143c718d42360ac16e38949e47405edc6636375d9435ed1dd64f223688484946683b8c041c43555fa9466cb0ab48f490c83ae27e3d3165d382362571cb399dfb6a423974c234f9d7193bb2313a⟩,
    ⟨5,5276294,0x3b9aca003b8d25903ad0c9cd3ccc3d6534fea0214385bdb241d79ea32aa806443f0fbd703c76450f32324fba39d9a9a03872e73f3761e78a33ae3b374c72f34c49b71caa357ba9e329aebbf8404c78be2f6219982bd858611f85e6a721a002b9319261673dcdde443ff9153b330fcf143c9085403b9643b5⟩,
    ⟨9,4844942,0x3b9aca00349729e73c6ea2a043865b2347d1d639442a1c5148201260295498e62eb2bf4d3e77e45149b610623af251de3e49ab043f3690d446dcdd8e421a36884e880b6456d4f58f2869be83314b7a0d3437d41331e9c0853aea5f263a68e3dd44c7caab35be0b963402dd712ba11b8738dbc6823ba7c3f5⟩,
    ⟨10,4776607,0x3b9aca003941788f3e81d259457b288a3c7e8af92ed2bd8049f68d964b6203dc3175643b38084b6623007e6c39fd90d638832e502ee96d2224f1120e32f08fa141c7ea6948ebecb63b5e17884200fabc372500633d613a2d3eb0ff9d4b37ad023bbca4704f29cad336d8ef2a3a2d17c327a1b9093bbd67cb⟩,
    ⟨5,27739401,0x3b9aca003c27599a404f88292c25a1514016df7936b664172d5dba1f4563295a48c752ad3a2a652c48ced4483ea5e60142363aa74b36f33b2b08ab15321fdb8f397ba4493bab0c014954dc7e4778875a5109cad64e1aed0a529359d8473c4d6540649803413d255e445f39eb39535a3b39f1d1c83ba2b5dd⟩,
    ⟨4,17688954,0x3b9aca003bbca9c23e36ebca37ac77081f9b617544ca51153ef94e2e40c310ba401b6f543b8447933b16fecb3bff3c7e40483b333c3a883c25f6ecce30812bd2324103b7377db94549584af64d8277634e1e03d043ec2417457ae6954d80c1384b0958814a43f3b34517300139e56d943c1e8e183b99e333⟩,
    ⟨7,2779268,0x3b9aca003bb6c0174911dfce39403b50488966003cb7a4263c2ca993422541de45b771f039b6bd6d46b5144b3c4ec6843515044d330196c34cf7d32550774c384a4aad963c3292dc3358b467377c17d43c9b5a574fd618fc4a8cecc854ed06aa5162db633e4bcd693e40bea03d0bb7283dc270d93b9073af⟩,
    ⟨7,555803,0x3b9aca003ac3e85b357846b24a31297f2647cbc942f63fef301cc1624573eb682cd357ee3dd2d634249d25793f671aa74607d6ca3d2b5ff0366b2ee3411cef8a4ec63c413b878f7747e9fddc48ea18a6435dd56933e834f5437a502030cca73e29f002f2372ec3cf2e20045230a8c3cc3a7005b93b9fd374⟩,
    ⟨6,3196626,0x3b9aca003bf169f7372b21bd32f42da03435b100367d91863f8566212edb1f1932738d593bf77241397055963ba224053cc66d003b954f9c43fe73a92f80cec31637a47638990c793cf85a443b0c326f442a79b1542db8a838316afe3910c9142edbf24624cf047b32061dcf37dda3fc3af611c63b9bd18b⟩,
    ⟨2,5136350,0x3b9aca003d1af88a3b64f82040728df533b78a2c4473fcf23d3bbce03acd37cc4f7cb9a53937d26523fb937a3801256d460510be4cd84ea43f2b6d11376bd1f134b6e3c84cecaa863b75db2c3a6c6b57301b2b383eb57cc5534607ef44878b984a84aa7b4b2338b83551dc9d2b83533e3284d2b93ba9cf67⟩,
    ⟨1,5588627,0x3b9aca003cb9d199438495504a944310440ff5c835f0d6934296ea27416bb573569136f83e955ccf21a687ff3cbe382f43439de9418cbba24f0076b047d918324225af80464b441445e5e2b632cae15d36c2bb292ff016c12cc96a96418b328449a7b7b744d0d1a33c4e000a388491283bdeaaca3b99972e⟩,
    ⟨11,19059618,0x3b9aca003880ab753c8f646e494766464e67a7a136dce29d450adcbc2871562c4efe3c003ddec23b1e541f4a3d85fa5f3248de022eb4a07238b76ae13db013ae3a91316d4c22b877453bea6c3d32039c3f0275d83971dac43289ee463b45ecee327b89d0340d3e22358fcacd29efe55e33fa6dda3bbf1240⟩,
    ⟨3,230111,0x3b9aca003a5f364e3b96d0dd42cc20e032cf43314b422e0c3289a3d9433e949149cdf5c83d850c2943859a143cfdeef84007ee7333c450a8418325683b737fc7463ba09d2aa4bea8457014ca509b737c2cac52ce282d1396288b773f303f149422fe173f396822c13e6f87ca3c40bfee3c48456d3b978a80⟩,
    ⟨2,319759,0x3b9aca003db540883afd4eeb42b9abae2ee632b3449930eb4304c69239e2d2d14526b54e38e3aa3d25488d2c383b5f2f41f57f9844c63c1932e62e7433d652e62308973948d0c6ee4299dcd73d94847a3f9f7c083d71aafb3df3c73d407d582a4de4aa34415c0aa631d5cd2a29ba285c21ce4dfa3bc8349c⟩,
    ⟨1,3121698,0x3b9aca003ad52fc83a6159f13a7eb78d3a008c773420d1343eaf54503a2733a23c0487a63aacc85c427985d53b2ef9cd38d725683df929b93faf1aed3224116226b692b64d739df141c7bf24589dad084a311ed93e30f4c137ece46232eee0b947214e9230e2abd0225441f725a746ba3b641a9c3b9bd133⟩,
    ⟨8,9558547,0x3b9aca003b9aca0043aaa1244805392b4cfcdf66441b4c134e64199d2fef6f433475497c3c07d3ec405f5f4a3d36425b3edfe9d83d0d35e83fde53f1539c04244eedf77c348a3f78495bdeb345b28e393e298fb03773f51627981b5c33551d822d07e54836aea351295143ba3d436c25394740b63b9eb53b⟩,
    ⟨9,11720131,0x3b9aca003afc80483ee6d15a372a827b3122adfc4030842932022ec04aced66341080a153a8352653731caa03b7df876368b77db38b5b38326eb3dc01bfdfe7b239264ed282d2e3d3be6b75a4419c73e38a16aec3ca55da035b706ef30dcd645408c562b479dcb73479acec34316946b3c5706a13b97546a⟩,
    ⟨8,4875009,0x3b9aca003b68218c3b97685d3957bc861bc294f94270758e314d306b3c7c6c0d48eab1303b651ec342552d7d3ba6a93940cc517340134f9540a373923770b9dd31062ce646b1cc4c48139db834bb8a2239947b4f4e3edbf64a1657ec47de79b9589ccb773f6050213785c67241774c743835e6e53ba07c12⟩,
    ⟨8,3241969,0x3b9aca003b9b8839462111d64ce91c79555ede1d49666bef397b009033bcce493683472c3fa2830c464a8f2c432476183e9e5b913a2f1ebb30dd0a502936ef3628a7f7ba3d68cca4376422f62bac6ac4263af0063368227d499d9a7336702de74015296f37344dcd442869a637f391af3582a52d3ba5f0a2⟩,
    ⟨9,4471221,0x3b9aca003b76581c3e295e4b36ba191f40d6469e3180066142fbb6473c2804bd3bb7372d369e1b4d2f78717c3d6ad85933dd210d3c441e202e722eef241db5c7266497a53580020e374c2c782c03afbc51ca4d304d9390294e062e4f45921a554258311e3a357f112bbce27c43416f8e3fc1b2b53b85f91a⟩,
    ⟨4,12414704,0x3b9aca003b9bb5b543392c1e3c18046f47fcfcc438f7ed6d3ec69671310c28913f64b92a493eccb75b693fc44cb60d4d3f3f31b126c252a93602e79f3a2486a53c8664fb34c120e03a0e3d8842857f41457095b546ce928b433a0ac83d92ac8838c1fa6630c98f733672ff8d30f91bde2386f91a3bc6e63f⟩,
    ⟨2,8325524,0x3b9aca0039b664e74082905a2e3c787f4cf39f723ab3d1782e7c81f53e4a532b275e5fe73d8c10515244308a3d29249d39ed18ab3d7628683e67179547a75b992f6c549a33427ceb300ecc6737549fa54366c9c838041f2637faf82f305cb4a43249fa3f2826f1d73246fd6454eea12b3c2ab69a3b9a1221⟩,
    ⟨9,807847,0x3b9aca003ced8bab37dd734c3dc682d2391cceb33f7dba573840f9d3517cdd405ac620953d86473e45770f343cf04c303f01ee922df17f8530ec01611fea371b344fc95639146206489e12893f088a7648efe2ed2d866f8d369c82b034cf9922380a01b9420cf79845a4e6034095871a3b8b8cd43b9b063e⟩,
    ⟨1,8709524,0x3b9aca0039d86cb835fc9290383200453558a16c3b24e3a93c52493f2f338e32307bed1739ea9d914a7cdf43384cc58d2d8012cc28d6b5fe39ec11902ec312db32148471387d8de7507d61f14aa34bcd45c43b544ac339ec33ce2661408255144240642b2e7e89a5259969a628ca6aa13b42a9d03b9c29d8⟩,
    ⟨3,2011072,0x3b9aca0035773fbd32ab60b24d03dffb3fc8ffc3392324b03ec7c070385086952a7b87fc44b6b5026141424945682e9a326dac184084fd253d39bf2c2cb6419536eb90f540c5096730cdf6d82af0a19b401473e741f4f28445dc448049a4c9993fd0860c364ec51a3c631eb93daf6bd23e8d44303b884138⟩,
    ⟨11,6450415,0x3b9aca003b4eff0f417d30393ba4bbe54d3f2ab93c70eb883e1ce36527dd7b3749fbd7913d2621ed22462b363c6c00c5373fa5343488eea1459fd975327d0cb739cde05d48392c05445f3a95362664cf2b62392534afacd847d7bc5034c8ea5f43af460f3e289f972eae50bf218778cf38463cf63ba786cc⟩,
    ⟨0,7002490,0x3b9aca003a8e765233e18a20307584e12f6eada23e3652c9380fbb2425848a483d1e553e378621024daecb203b48510f3fd44a7231a8a94c27ad8f363e01234f2fef34d72bcbf996287766ea345602b242555d1842ce0f4f39e3f8ee2bab1ff241d2edba4869ce81408347184ac02f5c2c63fce83bb25128⟩,
    ⟨11,7809935,0x3b9aca003fdbcbc744959d05340cb1132d68b7cf33ca29cc2e907bf341aaa05931515dfa3955dec655b556d03dd7733b3abe27d74058389e42387b8c4169bc5b3193684b24d4fbfd220742653ec75221402c3b374b52997f3f3799e136bd341d2eff01ee34f7318b41752be747eb3af942d84ac93b7cfcb5⟩,
    ⟨4,1616012,0x3b9aca003b06991f3e1c7c7c2d44c2275094d4fe346163c438230a822d1dcece3e24563d3cfb70f36206273e3da69fd23963026c3b3b87cd3b20f8fe3e23a4ab387a175538c3d0e6422ead643b29a9c73e72698736b7312049abd2f73fe550a5377380392a5c4cea2545e5373d6913983baa23a33b9aca00⟩,
    ⟨1,100835,0x3b9aca003d9623f93bdcfcf0416a712440e440853df507e33e4111c54475aa0c3f6815d53aab5e1b2c3479553b6c9c413b9c2aaa3da019b94433f8dc429ced4a3e50fcab4e7f394f412c7e53310da1e839d39e5833b1fa3224cbaec83d25cdf93ccdd45a4c100b105456e2201b6a4eb13a88a0123b9aca00⟩,
    ⟨7,6621751,0x3b9aca003bf5c64939cffe6732f9ebed429142b035a734933fde2c7b3a586eed3a6a37c03c30fc5640a5b9483a53a80038287abf416b80dc3f30ddef51e88a0e511c73c73d55080534eaf80a35e8c00049d6dbe64197c4d653712bf45411f4d04bb971ea4d8bf05b31d4da6d484d49483b922c973b9aca00⟩,
    ⟨9,1015456,0x3b9aca0035fd38333bdcc22b3b4e738e3051ce3c39d8ef763604bba039215e9b41568d0e3df60f3f207aac4a3b7fabe83b0894163cdfbd53385cd6e83e0e8c6b4124398b24296c194d47a729495f2d4f4a0b1472419772ca4d49dc9651439d824e189f5a37e807333ade9df04567fe193b9acae93b9aca00⟩,
    ⟨6,4459097,0x3b9aca003c0e55913f8ccf773b8a14b13f09531b3e6ff8fb44cbe4d92d31c34a185553a73bdf56023c29c38d3c4a15163c37e6e53e1c1c28366b3e5d3ab398dc3e20b840365ec33449b93fe657d42682466adc3c318f69bd2ffcec192d770d0647d0e8e83c79bc7348056bed434db95f3b9ace833b9aca00⟩,
    ⟨0,7148815,0x3b9aca003b8bca9b471f085c405e34c747c98a0e39a8d1b94367d6ce4d831c55299f1c103c5f8fd42bc6f9753d5f58db430a66b34b6f03cc377571924026ca69461f64c84476973f52da8cf948683ab64d6e21453a11ce9d2fa224712c28701a317da73c2e6a15b541a4431835c4a63e3b9ab7843b9aca00⟩,
    ⟨7,2837634,0x3b9aca003bb382893ba082933a99cafe37aa3c0043c7ee773e3f1d9238c20caa3e84add63b70010d3b485e2e3ecd228e44ed8ae137a4f224517ede955043c0013bc9d0d341357f4855467f02528a595e37d00525417afed83e442270570c65974a43cef93f508a963f71477748299ac63b9aca283b9aca00⟩,
    ⟨3,6100878,0x3b9aca003b4cc25342d405a43418a8e44bf0a0212b89036d3fbce2b03849ace02c99b9113ba0f8b43b36f1a93bd64501376f8daf405f49753fa293f9434108c13789cbc03930c4fd321a06623be235f24989e8ad3bf760fe40e9f69f42b65ab259437a9e5530453b50aa1ac82deb93113b9ac7de3b9aca00⟩,
    ⟨12,1318513,0x3b9aca003b238f5e439ec30036faa28a3cb2d8413022f71520022d322a296fa43b11cea43b6d99153e2b251f3d9bf616437708d944ad8e9f362c49c42b66ab323cb1ef754a1b8a9236acce012969d7b12aea25e33b3085893fb9d19d2e7d2584433663f736e6175b53ff300a310839b53b9ac2d43b9aca00⟩,
    ⟨10,10419712,0x3b9aca003ef8fe613681745636078f9b450571413836e231324f7cb52f8ad3e242786af73c971f8c5670b7913eacdc2b455683d54bb1bd104ca3c66b4bef742a4fad503f2f18dfe72acb85612edc32ae457f441d3d47007e3a482b6a36a7cd49317f63953089198e438be35b42516a3e3babf7453b9aca00⟩,
    ⟨2,6025749,0x3b9aca003bc9de0a38ecdbf94210fc313d8697093ce5bf1f440ff04a3b0e66dd42d849bc3b3fbb8636bf6cb83bb6870941da552838f14678481c3ed24205b6513de48c223b05181d31d99e3c3682c98c2300b2202b1a21c44207c58d50f2b1da50cedacf52c6ca7b487775d850e614173b24381e3b9aca00⟩,
    ⟨0,4095889,0x3b9aca003bd536df36bb0e9e2c9c0eed364bebd438f952a427f76ed92da646212edfc1df38bb75d64e86d3a13aa8651e3ea12d74384082993602e8c04077626c329353aa28236c6229c50d2337ca34353f58a8fa3b456f5b329f88a63c95b91730ff11e434afc9474efaea46554836973b7a22f93b9aca00⟩,
    ⟨11,4650556,0x3b9aca003c3baff335dccd003e666fe1331f84fc2ab0160d3b0d5b7755fb11593466ff1a3bfbe4ea468706b53bef97fe3e5638973881e8152a3a1486336d75a6483dbcb22c8f6f5d1fed127b3e92c17a498ad4c24863d4ea40c899323b8a6c6038e5a2d3475e22703db7aa6b2d4e95e03ba9209c3b9aca00⟩,
    ⟨2,6493822,0x3b9aca003c6902083d7adde6433eae3936bcca3f38589c723f4a9bd43c5941ca454fe43b3ad2e7242285adcf397b3c723c4f75df3f683cc6293f275e305d99d03adcec44344470e04b9acd963bf6f1d83c21a77c431542f74149313f4772889d5511f9664c1de152410eefd7205034b43b9ac94f3b9aca00⟩,
    ⟨10,2494373,0x3b9aca00399656204695471c3d2c197c3a1ad6773856ecde4770633c29d5b0a731e2483b3aa2ad9026cd42793a2ed3e43baf8f1d353df57c4b1d23f045ec601c360803851b9f44803bfb9e242bb71ecd3973eb6c3bf447eb37fc5fc42ec919ab369864f942fe260c2e8c01662a4688ee3b9aca863b9aca00⟩,
    ⟨8,5584083,0x3b9aca003c3d1dd42e95b56e2d41ab682fa4d13d2dd8f6482e2779515053323834edcc673ae721a133a37caa3a8cec9839739a4c282f83ac31d3807e26a74e373399161234e8b3a22cb9240c38b6e9c0374a7bb239803d6c29586d214290368b477f12843df31aa645d4efb34a35a59f3bba9f743b9aca00⟩,
    ⟨10,1218742,0x3b9aca003f6055753c5476ef3925b3aa34cdde1b4ae09bb532b292292d0196583beac6393c29ed7e46c78c023cebc1ce3d87841d3db2068b37b27f1e44f278eb59c1ced547a8db16465e58433b5b213d4a4ffbcb405706024c11aea342485a7e34b27b5640aefa133e01c44859e708893c1d01373b9aca00⟩,
    ⟨0,9498033,0x3b9aca003b471ba935b0ed4f24231b72372f84f6416fda9d31e840d52944d2fc314f1c233a16ce284dea362a39d84dde3d23ddef45e1aee339ca21c23979335e427880322a0f62cf2748a39d3852665e347ccfd9365b6e3e35e1e9893b0ebcf9359c50f137236d7256a730b94b2f7c2f3ae5410e3b9aca00⟩,
    ⟨5,1813744,0x3b9aca003b38f85b3e546a9d4972afdd2e254a573fab0dab4bb4ab1b355eeaed3107c1db39cac3412922e0053b23e83f38e7cdd138ad9cc431a00ff33dbb65884f9780872f8e40f43c2c4b5b2bf71d5b3a3c70cf1e117c382ced371c334b6a07392a6b26324e7083455317ab47b18e8c3b89900e3b9aca00⟩,
    ⟨2,17194310,0x3b9aca003e5403f239ef0d8241cac78a2ae811973f83286c39586b963556c4274a478fb33bf2969132c64b3b38085e11344a8d5740f5c50c2e4c360b3165394f3b5e50633aa9759c4af12c444c1bf2943ec5e5e2431d4f91386f742733e480b92a7351121fb0e9621fcc6c573970c0733c1bdefc3b9aca00⟩,
    ⟨8,1178847,0x3b9aca003a6cac2a2d1467523242c0602a4c772b2a3e1ae84338baa637c34d583a7397ad3957025b270812783a4818983ad858fb44402ea5565a6fe34420f9b83887492f465a375f3b2dda8738953a3f451163ca4efd58464206d4004aa0f5d348bd532748de6e4143e8aff83b0008db3b8eabf13b9aca00⟩,
    ⟨9,4908493,0x3b9aca003ca8e164400dd7af403703f643ad25793f9d090943deb1dc2d27d44b287a18833ca3c07e429154583ac084103a0333603353247529ad589f3a35fbbd3b8fd0b14ec174652f977a1c14fc35182d2263d43c358cd933b730ce397acd943db893a7367cba053b40c23535f6c1413ba290223b9aca00⟩,
    ⟨2,8286969,0x3b9aca003e24ddb8370a359348260b322a4bf50a451fba5042f095203d2622534d2dc3ee38b3dd80215a6494399913c33f79d7d643e24a2f45f45c8b3559b0a1438e9c1341b0848039cc107528dff75d3059243c397b36794495bf42493bf2c85278ef2c47ee0425370079d74728a6db3b8c57363b9aca00⟩,
    ⟨7,1560114,0x3b9aca003ae1ed0239d30d2b49361ba8311b97bd3cee5d083d193d773d598ce1343b26ac3d40395d28e2d856398206f03e97e2633fd860b52f23ae62376e61a72b598353380f993836c55fc8439d565650739018386812ee1ba7c2502823560f2a8222133e8aa372415fc2924532ff543b8e1cb83b9aca00⟩,
    ⟨1,16769162,0x3b9aca003a2324133c70fccc2e10d5853bcddb7d45815fa339ad197e38d4d1ea32cb6b5e3bdf977744506b5f3b81f9713c85590638bd5ec73677d0f935e4e3b646d7e9862d2ce0e41a4fd2c7351b25043cc0f97b40c1adb04eb4f37d3e32048b3143d0e03aacd5cb2632dd8153c7b9f93c3f83f93b9aca00⟩,
    ⟨7,1908194,0x3b9aca0039d586f0325e33f9452f0d1d34e41c572fb9fb863baa245b4b33a0e53b0fa87e39a8c88829624e383d828e9f3ba02b152e1b2cd94d6fa6474e35a6444a11cc4d31d1fc722bc2113c515638ef50318ab043f981ec3b6aa7553b881f224385071b42d1a02c3a8355e030b4bca73bc099d33b9aca00⟩,
    ⟨8,5069831,0x3b9aca003cd2f92f3781435e31b3696329d3e9de4434dac03c1282ec397b59cd40f2ac583ae551d93d056fe03d1643f8424182b84c0cc8d34d590cc94ed85cef340637cd42d374625684323d4ff001fc40b72ebe454edb2b4148131632fb82d82faa2bdb2c259bd936188cd1308780263b9ac7103b9aca00⟩,
    ⟨12,1044322,0x3b9aca003ad49c613bed19853f2d2876395101f34d5522e144f742a93467cd782f858d423be588bc389238b53804c7bc325741874003d0f33e364d73420b9ea23232d60a2394b1e851f5218954766c4c4af579543a3df4862e99f0b53cc869394b881dcf3fc1243a37f5c3ab4c6e6bb23b9ad7453b9aca00⟩,
    ⟨1,4846072,0x3b9aca0038467aa8378dbbac30c2d1af2f8b4cf846c577d636936e61310c0bc3263fd5843d5fed615428ffc43ef1eaa23bd58be541a504ee36fce3ab2c3573922e6cc588260be7082a8810be48d50c1d44d2ac0e471d418d386d7cc52ea6ed1b427d74ad3bc53a2f34afd8a53585484a3b9ad49e3b9aca00⟩,
    ⟨2,8498687,0x3b9aca0038567d5a3c28d0f73400809e467bc571394214253d041f783f445e2a345323ee3c529ed94dee57db3ddede783c69193e374b82c03cd376534797da8f4e7773663029455631fd81d02885c5a139a3946f4a7081e23d580f0c23eac03c34d10caf3be70a1755ecc4c04d5d9ce33b9acbbf3b9aca00⟩,
    ⟨10,5322945,0x3b9aca0035bb3d24398ecb0d3f0219cc3fa7c0ec26ea81444f3f5c1633c75e7734020e16392ba8bf2241cf533a696695387032b72dd8019436f8f55d4bd54b4037dc8b6b30e9bab21d0509f232e66c82362efef33ef080814431eaf93acb5b053119b7e539dcb2e835a212fa3f8f488c3b9ad2e03b9aca00⟩,
    ⟨9,6418843,0x3b9aca0038c6fba131e5c7a633d010d947b9b1271eb933c64b6cc16045d480cc41612ac53b99c5102f215dc13d50fd393b9e05d23a5378dd2fa3480f299b7bfa317b50a63350ab372fed770642222f5950bf20a144ff11d1499a6c814378395d3aee12053bb248bc35678cb32d1273623b9abf7d3b9aca00⟩,
    ⟨6,6209852,0x3b9aca003b91e8fc3e14e4a84509ea7b50f9669438aad0ae37e47b313c551a623556618e3c9481e33e5d265c3d01e99f398dd9503d35cbba3a22f5c6496c00f94e76d72545f427693e166a9233ce4ac3296cff592eb9c0fd312f75d950095280487d6bab5adaf07737be951a3fec59193b9ad6ee3b9aca00⟩,
    ⟨10,4632814,0x3b9aca003e5ab1b2455b303730f3b2f33f2febba4bb99a5738377b031e644d41306d65503c11bd5d41ef6e273c9945ac42c2d1ad3f242d4948f7eee551c75ef24f8813e732563d833c623da228a58a8c38423b5c3740ce4d3fbf1d032d712dc842d1b2df38e7000947a834683d6df0b93b9aceaa3b9aca00⟩,
    ⟨1,11080949,0x3b9aca003d0af49a42bda7723f7791a7462c332a443ef5073c7d187a4440511249af042f3cff21212564b7663ee70cd7438599313ece86933db918d14884e7864fbe281f2a763c7a2835b5ef332c821d2b3ca74630cbba85399f4ccc472dc69b44f9415537c6b2063bd477f35205ba5b3b9e3dfc3b9aca00⟩,
    ⟨2,4253535,0x3b9aca0038fbe6944088b03233f142d84192da0136180faa3b5996d83d78c58424fa70863f460b8658f981863e69ce4827c23fd937896a643a7a2bb34c42408936559fb12b5a976f40821e6235ebdbe7384d072037584ee4365be77837bbbdc830d7835f30907fbb46b3b774529397fa3b9583933b9aca00⟩,
    ⟨8,2087338,0x3b9aca003a4eeac23e289df1425a1c5e2f530df54688180e34a9108736a1410030d5d9a339f789ad2e6287e03df8849c414ad11244da8528459004f53fb075ed4645d6e24bf1a73e630ba3f04536341b3adf78744779d1913c544bb54ac069c941ca47b93d7c4f1438dcb6da48c85a053b9cc8fd3b9aca00⟩,
    ⟨6,5568469,0x3b9aca003cb528eb37e532ce37ff5c4646cf6e7839345af73251c39245484e503bfa41863b71adaa3dc0fe823aa4dc3f372aaa9d3c9a4d114149c09e4137690a61b443e337e7e24d3a45b43333fd980042a48288336bfa7031a5b33d42aea98c4b810cba583dd83e4a0484153464e46f3b9833a13b9aca00⟩,
    ⟨3,13590998,0x3b9aca003b77d10c3eac9fd43796752a3f9af2932c7fdcbb4192d4cb446949ba52aa04143abd678b36e97a153a70ac4d35a04a6d371903c031a1a8e546eb17292ff65de9286cb46d4924e9134fffaf044b7d3b5844821975434914b24389d19d443f598c511ea2794019fb302ce4ed383b977e6b3b9aca00⟩,
    ⟨0,6327362,0x3b9aca003afc6745427ec8414a309d2c45554a6332adc45047fbf7aa445e016b45db06a53c942ec92c98b2c03c49716d39ec849632de0451308892593a46f7724a3b564a4bdf72924907854d424e824030dcdc7145788d7d415979944df87d9b4442789a2f28ea3f237129292bbd82d13c44d2fb3b9aca00⟩,
    ⟨2,7981868,0x3b9aca003cebc6f03a6ce39f372724d73918fb274da93ba42e093e9735cd418e3acb80f83b327acd363c34d539d8fa09377e478e3762e3aa375ddf34343a28292cbb8f56375173e34374d19c4b0a9c353ba058bc3d24bb8c378f097243e9fc4e3560333d22c6abee14a5d891355d10a63c7589003b9aca00⟩,
    ⟨4,2593119,0x3b9aca003bca717837ace1853c5243ff558655c03a5c3b2c3d9500504b528bcc400902e63d1e2d53436221bd3bcfb68838749f7839a73bc73e34933550b19d573eefa2043e9e1cd3460c9af2257cd41d2d91816a27982d38329e91602fe3c00e2f86c887295e614a3b1a91e32f4523363b9ac9043b9aca00⟩,
    ⟨1,24022796,0x3b9aca00391ee15039e03d0c35ecc3c1336dfcf43699a3723a2c53c2350d701a30de77203dd39c74504c6cab3947dc9a39f9d2b03f8fc77834a822ed2e7ac64429b3435c38f6fbb23fa2d6973c5052be5028db084b9f53055268992e3e6c42d135ccbee823db46a1296e9e53317ab1cb3b9acde83b9aca00⟩,
    ⟨7,16161755,0x3b9aca003f7b13e3400e7c2627c79f6844e711093c86a25239df501c38afd5144f3cc25f3dfd17a550fd519d366ac3dd31166a743ae9c8e84af9afa4380c6e554de1624142336c95292fab92305651273288a4b544c6363547af768f4f630dd241ab5d32343b13e037cb75e147566da93b9acd103b9aca00⟩,
    ⟨4,4989011,0x3b9aca003e095e2543b5a4df3fb8c4a529f23ae92a4214d84181b22b46163ac437c60b9d3815799419915eeb377b3d7d3f11e3e23fb482494b539233338802f63c44e81e4ac0bf0a4172fdac3ba968cd386de7053b2cf3f4350b556a3822745b3f4ed9e73d75f73f4defe0e7518554483b9ac8e83b9aca00⟩,
    ⟨10,805306,0x3b9aca003cc819c62a1262fc3440181a3e73250b2b4851dc3e26452d480faedd4e026acc3c00000f40b570563b90b19639dea43c3bd882f2317a274e233ae2ba44953c1e4587320a2d9ea9d3474102f6551d45a444f1524043ff4b4c4842b8d148684909395014a03ef5e090410ca4993b9ad41a3b9aca00⟩,
    ⟨2,8001380,0x3b9aca003dbc3b3238517ad6444ad8792f1dabfb47233c7f3f6e1b68432291b4460f3fc33b42aca62d5d651e3b62863946df058144f317ca3a50682b3265f6d743d0bf69405ea392309688863131321c25d722b941a81d163ac510684e3a00d54f650d63597b1e4f3dcac1824049a8a43b9ae4733b9aca00⟩,
    ⟨3,29266115,0x3b9aca003fe4b6af420066e43025316e39eead43345182e13dd08c4a3db97a8737c068fe3f6c543624862e95351939743b6027d34835209d3f6bbb1f3bbaf9ce2cd0023d4757f44639aa2c3b3af4a3a94ac5cbdc50d8079e52fc809d4dd682744d2c4306480f5c2440f465ac315706223b9ad31b3b9aca00⟩,
    ⟨2,14492041,0x3b9aca0038889142427551ee30c053724a7f5fae3097965443d4ef843f0a73d934b3a4a53bee3c2b4b7eb7203f9336f53c5f657a301d16b43ecf588d4cd7f827424e3d5d3eddaafd2c583c822fba8dda369d4ea23da238402f052b073a067ce736a73dab499cadd25bb4ae164dc0587e3b9abf9a3b9aca00⟩,
    ⟨0,11654920,0x3b9aca003bebc8f534a04b7b46ee3a783b6ad6244225dffe4170814138a133a434b304533c7db3ac35ba0faf3b4523ee3609408e386fc1bc35f779c03b351aa13f71c20753ba34a540943b7c46431c0c4fab613e46af10f6347a6f013146f1b539a9721549384ffa3155ad4615e745183b9aa8c83b9aca00⟩,
    ⟨4,5817788,0x3b9aca003cf8ccbf35378f7445be4e6f3561140a3d5e51a43f7b2cf32d335d732b579c9539028e811f4344b138ed25c03d407f4e403a4560374706e02e3eef6f37b2d86f37b82f704b19c33344fce73d2e9ccacc379e72432489e1593642a0d24db235fa4a51f8e5489145064084e1023b3de36d3b9aca00⟩,
    ⟨12,2285498,0x3b9aca003a790c1e325d817246a8a06a3e0051ca47d080124e524b7a44049394259767173ca8273332f32ffe39f2b1b734b7b4803c4914aa41c6eec7453ef57036443ee83611a2085812b33d4bcba419391a69873e280cdb4cc028fe3d506a8c4dc1a26d3c885a924b3ca5303884379f3bab60a93b9aca00⟩,
    ⟨5,3629906,0x3b9aca003c092f753a58c0573f2097f2341fdc1e46a6961b40dcf5e33d83d2d13577d3283cc322b933ca3dac3b0ab351393f8220436ee1ff441d40c6414c34073774c1484120e3a12f328c4948c41cdf53b41c5c477d42251a65cc4f271b9f432c8d2488348c2e2b40c46c3a473338bb3b952a9b3b9aca00⟩,
    ⟨2,7046803,0x3b9aca003e312c68350f8dc745f646602cea360c42a5976548cf98183846007e418376503850cd98299c18f53a83e7eb44bc596b4b48b9b835a41e5e3b9799c73eb56e673b0ade3e2e5cfabb3784f1bf41c472fc42a6a3b841a5cb153aed35065468482d595ea0514f24a13b3b77742c3b6bc4a63b9aca00⟩,
    ⟨11,5094570,0x3b9aca0042c6805b3d7b4a7e39be00c62b1045bf39a8cc0936f7d65148cc29e82d4b1a4a37725d945975c23c40a0f5e845271e9d41fddf8c537e8be344bf72c83ffc26083a2fd5501f7525f035b3ecf641e44d8946b7412f3e3828773f2a79ec41839adf3efe79c23f39657a39229be73ba2f8eb3b9aca00⟩,
    ⟨2,9839092,0x3b9aca003dedbd533859da033bd099bb35951cf6481074e4391309d23146bfa5437371da3a5e0965358f07ce3afa6fca3baea6bb388c35222a57a9422e6ac13b389124f74a57c1ef251565de498f869655b64a7544b529712bf73cae2bfe777d3436c3e630f24b552ce08c13326971803bd0122f3b9aca00⟩,
    ⟨1,9419089,0x3b9aca003e352b094ffb81c933f0559d48948ef33ee3f84e38dec63642084b693dbf0fda3fa0c34c2784f9c23923d0c13de1983f3a6af2d33f6aff9a51b39c2e4987695b3dd6f43531983c7130d354aa279d408e2aaeabe34139056e3c2ef25146c1b3e2404a0fee457542215293be653b9ad79a3b9aca00⟩,
    ⟨9,4104035,0x3b9aca00415ea7d12cfa064a451e93624178a6da32a938e04489c38a3fcd2b1438ce47674551b0fc54613b29389630153dca745342978f6a3ab8d297486d86574cb1c7ea4f4721762c9e02da3947eb062ff2eafa30d87bb13448a92f27cf37572bd0fd82384113ea2e8d319f36e5faeb3b9accc63b9aca00⟩,
    ⟨0,7978961,0x3b9aca003b4ce2c42b64f4e3381dc62134213a6438cea50633fe3b9e2f1818263280239f354f34544a8ca8d138ac9b753adfd92442265c3428d9339840f444f535a051e627b6461433fdc287375a3ef548e06c0d37e6d4d529b15e8a2e2989d02ee375394943ed7d5270073d47f6b6293b9adc8d3b9aca00⟩,
    ⟨7,3069596,0x3b9aca00380a22583c4942374aed9a292c90f9e22faf0ac43ac9418c47c93ab236b145b0385c680c26356ad236bf41b23fa7c33e3bab19f4391837f4357bab0a41beb879230fdb9e3e9352353833909c445c8ec43efffbc830618ead2667355820bfb9a2305365913ca1dfc741bba3d53b97fe0e3b9aca00⟩,
    ⟨3,8596879,0x3b9aca0033a9580743588267446d97ec4aef192126c233e5490a3e4a3e06eecc450a0c30365b8cd662d3183f35395698393f15d63640ef2a48a991cf3912b53031bdcb9e2eb55a0e419388cf3df170d741e6184142cd96563ca7174e467205323c40d4f63d92daa23ff1802042c7071d3b9aed4e3b9aca00⟩,
    ⟨8,2009817,0x3b9aca003ec4612a42704d363f1eb638533cf666393d18224fbb3407337673d13b0be36b3d9d621742c18b6e3d8398073a5b208f3a7954e23cec3d974f4ef8d9414158b335daedf43321b6e73af0c5be3f80fea830b5aa12311d52af334b356f2d8219332f7a5d6338b39ca3191675193b067d1e3b9aca00⟩,
    ⟨11,5343436,0x3b9aca003cc977d52965cb8c4fe7314d317e3ea72a600e3b4b53351e502d00583206fa5b3da3ab4244b5e9913e11e2eb39ed465c3a9a513f33b265fc4853a1b03f66eb5b29ae33b535a3fdbd4efa9cdd48311fc944b59aaf4116d0c22f7957dd3c399a4b38d11f293b27a35f47eb7b9e3b4562083b9aca00⟩,
    ⟨4,12174088,0x3b9aca0036e008da38c2bda5385d3fd8469ba3353bebd2fe384ee6fd381e90474d78e4803ec634885f294da541f7b7ea3b4d19ae334bbba341e3af32424d4afa313300283dcadcec425cbdfd483818913d603dba41bbd9f64f2ddd5842156dc23e7797da22511ee5337054af328ea9db3bf7d6ce3b9aca00⟩,
    ⟨1,12294074,0x3b9aca003e95a5a4440fc84944e263a143a9bb793172b16e3f1e9ed44714a2354a81376e395ac78c2485b7283883b57a3c818f853c7180663e0f51944c56020f3f6dd99d5b5a677b4c4dc11234460b8936698a27310d0ddb3d303e73324f069341da39c043aac6dc491e54e52f736acf3b0ac0ff3b9aca00⟩,
    ⟨3,3667485,0x3b9aca0041f3074b3ea354a12e3c76b341ea275a30cfa38248268ba12e8e5406416532c83ecd566a28da2edd3f7ec44937a069d93b17b89f34d8581d3c61ea413bcc21a72ca5844f3bd88b1845a7f5464e810b353f8738bd2af97d9b4237b7165bc7d62a4d2592e63abb2e223e12e3e13b871b3a3b9aca00⟩,
    ⟨7,13549227,0x3b9aca00354c60ec36ff07b3489ab1882577582037fbee682fde13ad4f9f79cc3e65dd7c36dd3e5022d769a4360cb74d3f5259203e73db033958534e442ee5b746dd6da2218147e73cee5bca416b6aa841d7481a3abcbc6d36c65d1a2a6bea872f902d91333ccbf232804599391652ea3bc33ee73b9aca00⟩,
    ⟨2,11777131,0x3b9aca0040218f424567c80739f1357e37b01bd7312719574072740531941f333f4369a73a9751c228ca3daf388f1b723add65ed3ebf4775355cc9aa350aecb033129f4e5b191f184a742f734d938aaa44a80dc342284ad238247d18376ee5da34ecd249395c725729a951032386e9bf3c9bcb193b9aca00⟩,
    ⟨6,2301100,0x3b9aca003bb76c5d38618e9f3656008928cc631e41a74ed84125b6c73678ea0c32076bc03cecfa1837cce25b3b127ead3e7a8825386934dc3e99281b31929ced3cc948f22af6e190430012cf3d89e7c354ce48853043037b2d0acb4d335c432025e927c123fb29de47e6eb572b283b873b8a55eb3b9aca00⟩,
    ⟨7,1400735,0x3b9aca003d8aeea84641eda034ed415e429226b4484dd7732abaa84a3b4c429b4c5a170c372954614e56f8493d2ee82e3212f1043802106f420d10be21c2f68930b342223a5ed4b73d5058da21302efd353206c435582a9d442e2eda2b5aeac43eb24edb2fd267393c9660e6420006653b8c86463b9aca00⟩,
    ⟨3,222712,0x3b9aca003e4bc55f353c4d55347c791c3e3540e03963570b3595d87146b513cb3d7c11c4330fb1551f893f883c75680438bcb63442348d1145d000114754426f41af07884701faed4734d8a13b180e9b37a9a8d53c1f66523536ec6719919f8d246529d13814c339421c47e837d8334d3b83e4633b9aca00⟩,
    ⟨5,6007878,0x3b9aca003be15b223c2e98c73cff43ef44cd9e4336fac4e83f8adb6e2aed1a073ba61b043bbcad083ad1df3f3c7ff8fb3dcc240c3bc55cfd3c98c0604413236642805a2a3d73cc3e35f7581d4b009cf540c498e53abd4229243926e027525115338d654d4b341dd05003207e1b54833d3b67d8af3b9aca00⟩,
    ⟨4,9728436,0x3b9aca0039f82c953b50c93634380a183ada2ca03fd675a93309e9822a9a964c3ffc4eea406f9ad350221eb04049eafb417488503a91068f360f3a582fd0ca3f3cdcd2dd2c343dec33804d304af263743fa1caea4f63ead05a4af91546ce76e14e27c6823f2a6fc7347839af3ca85fe43bacf14f3b9aca00⟩,
    ⟨2,617447,0x3b9aca003d24db2b3d3789123d7e449a4009e7782c504f764d3c6ee739b3b7c83aed468439b01f89320e455f3abeaa5b3f9a372440f13e88490fa9bd46e7f68c359f230441c3738929c49fd63567f2c03460480d44d32ed04302edb93c70c7795762972e4d864d0056fe92a933d351423b2feeb13b9aca00⟩,
    ⟨1,11636197,0x3b9aca003ace8d373b6a2c5e3526b41537ce03253a7e2fa43ba59d513711eb8c2f4e873538b0ffa54884937e3b94a22f3c2cdb453eda697b3806aaf92aca49c53dad7be337b18d9c3df6d094516f0d83512dac0d43781d2c3a2be2123b38424544d915f139ed2408122e6f6b3de6ce973c70037a3b9aca00⟩,
    ⟨7,590428,0x3b9aca003a9ac9672f21d20744b17ccd29d2f52b35a06d7e361633444a3e67ec21390764406795cd274c403338a4b16440da2fb33b2f6073369350844157141438fcaf393c6485ce3af7085053b4936342ad529e4717d5b039ca72452fbdd26135da5adc24eae08a36ae32133d9d03b03ba286523b9aca00⟩,
    ⟨1,938994,0x3b9aca003b3bbd01398f6c0d4034f7f43af24d8f50bce16738dcd6d7399a32e13d1846473f0023282d824cf239c5b3823e89f4e83aeeff73519bab1441d9c33241303aa438769c823334d35935e385f42936210525978b6030d8b1d631acb6644b4997a3549c49ff4b0e89c241002e6b3b6ce3fe3b9aca00⟩,
    ⟨7,821996,0x3b9aca003cf211c5367320b73268f43a41b3eb3534330f34386f59d63719b25b3d365bd33b99907341a2a0ce3aad3b66403e92743dff67ee3f7de7b72877d17c29133d4b3a58cb4e37ce7ffe1ff59ed94bffa2bb3969c9db1d20d9ac2db8d69c2fe972b237728324481b181d41ef349f3b91a8bd3b9aca00⟩,
    ⟨5,8019351,0x3b9aca003adad51a3d1724974a818f033575b59632f5199348281d39367604c131e22f4e3b6d03a62e2659b23ad7c6513eba24b32cb58b6a32e5d839468702a8478ad4ee3233e0753c85be3b25ed09d321e32b912c7a02aa37e2be963388489a39909b4254556dd83e0b4a54359d57ff3b93536c3b9aca00⟩,
    ⟨11,18039596,0x3b9aca003660be493822259b41bc5ab751d458642eea0f9c4bc6d955379988504960a6823a9299891a294bd43a563c5536f51b5a2fd554a62d06074b3337ab304b3425d041cb6cea37e0b630443afbb23f8df0283e21a9d343de88a54155c1a33d4976c435fc0a123987edd42b8f20fa3bb819ec3b9aca00⟩,
    ⟨5,4822435,0x3b9aca003bd8c7073e2c00bc347c561d43cab7e948022c8c324e285b22ed41153ea0375e3c1ca4a846d4ff603d8d26dd3683dfbe388acf2b339952d14686f4ae3758f6654dd24cf14d1a588334743d5d2c16184f26f1a7d039a52f913cf962be282b3d622b8f9d6b31dafe04461a8d3b3ba68d083b9aca00⟩,
    ⟨9,714218,0x3b9aca003cb36bf23c90076d43b228dc3df71d3f3e0b243a42f267fd4a4e8dcc358c84be3a2674be4783d4e43d18a4943b921bbd3cdd25e02dc68abd19524dca32fd39b94cb619333055574620ca549a37b6f7a643e3cae93847795e3e7dea053651957a46faec9e2e7117cd393134433b9b5cf73b9aca00⟩,
    ⟨5,5766676,0x3b9aca003b026fb03bfc72234a2853112c93167b3e6cf2413a7a56e1469f08c63181c70539a408a92db5a5bb3ad558893965ab8a3ccb2ed12ce22113311f29044c13be113c472355235fcfe62e03d7d23a79e88131c46902352c662c4f473a164a69ddae3be9682248abce5e4f6347313b9926893b9aca00⟩,
    ⟨8,1201958,0x3b9aca003a5997e3406f1bf1418b5167315589a9446516af26ab22164481516c3d9f521c3adbbd6e38de5db23b0b8dda3af8527944b400aa399eb3462055eb9a238465d23c0696933d33485731519b132fad884d40157364369d8149482c762b4f9290ff3dfe1f284eb0fb1b47b4e9863b9bd7903b9aca00⟩,
    ⟨5,1683341,0x3b9aca003aff59dc3c911bd84212587d325402db3d343a4145473632471d14ae36051f9339d05bf92ff4585d3bd5d53c3cd3dedf3518954452a7d305415223ac3170d9dc354dc9a7217744195210ce452a9c2f1e26c7855a40c036b1374dfce32e69776f3bc31bc23be4c11b2f9520593b9b29f43b9aca00⟩,
    ⟨6,2654379,0x3b9aca003bfa8ed73cd52ce034a52c3a336737ba424d708f452111a921cc2e3927a26a603ba6934f3b7aced13db9188d441132653e2798633d076a8e23c467b13dcfa57030246dbe4edc240b3dc91f194052c27840d1ab923306c5883cce134b205b0eff3d039b7237e06e3e2de9ca343b9abc503b9aca00⟩,
    ⟨5,2272056,0x3b9aca003bef320536b7aa494a1f1ded2cb0f88250b6be2e4d6a3084373c91b822893c433e5782372af0c5d83cde7da43d95d4aa395926f742612d2b3af1b614483dfc6b3561d4423e3fff403bca41aa4270be9c3bad4421265dce5c271acd3a31d9909834a9ed4d3b8526354456babc3b9acd853b9aca00⟩,
    ⟨2,15073342,0x3b9aca003dbac8173359977d4534333b2e0783ef4d7ed1ee3f3c5c673740981749f7f8d837fdcb482c426c0a3de84ad649ae90e64c21c2f643ca95e0335ebee43e45d4a04438477e1e1712243282a71e399c8ca3421eeda8423d85a74a8512dd4c5f85b446c701363aabb54a411860513b9aed1f3b9aca00⟩,
    ⟨12,3456464,0x3b9aca003c5f49833d70e6e73b52083a3a3aca103349fb012d179826322a8efe493123613a82ea9f400c16f73ee3569d457860f841760c8d270a0bf832b7560138f0287e3c8eff5f3319f7af1af6870c32a8750b3e3faf7e3188790d2d54c2ad2b3e3fb64b3224d84649152a2ec0c1db3b8d708f3b9aca00⟩,
    ⟨1,3609317,0x3b9aca0038d30bb72d4db75139e72d68317c054633abbae83c8e40bf31cdc5ce2948d35839fc95835336d9893f65ed8e3a54201e3f51ab8e332109172c44c56937cce96e3aa177692ee319bc4f35e5d648406155500e76ff3fc28ae13ce1fc7d394430a024c666463451ef8a3163cbe83ba688a23b9aca00⟩,
    ⟨8,6277186,0x3b9aca003aba79fa3ed78d8b4a4a8fd65592c0cc44ac6e9833a762c53a35faae3047bedc3c9e76493ce3fe433cd4fe043881e2da2d2f785d2b0888591f45092a309cdcb4391c766e33a61cb22c4ff7822de8f20c351111753f28e5da392a100c2c8714a83583e3d04734e226397b6ea53b8e232b3b9aca00⟩,
    ⟨3,3251770,0x3b9aca00401eea643fb10d1431ed66a82e7f14ca3d7e48713d37cf153ded4d004057296a35d840f31c91bd294317548a3d3ef84f41a1de39493560df415cae9d45051eb33e75104c38709907478b09a63ecf6a52471ebc27440e70b533c0c00538819f314af5786759662a3f2bdc0b113b1f97b73b9aca00⟩,
    ⟨2,10105383,0x3b9aca003e867962404d0ae84467bdec315e81633c93f95d4032216b4534bc4843c44c5137a1e297242a58a138ff9a203d70c63d3fc7a77c3fea5e582c92e8b2357b4505500551d446b8f00e3494f0ad3a16281b332c82d9426cf7b14a3090c74dd719cd577c1c783d9f4f3c2bdb3bf23bb63e533b9aca00⟩,
    ⟨9,38893,0x3b9aca0041fecc8736e07720268c6eee4bfc1c5f44a885e22ff2fd6732596e2a3d45d8c239d092431dc8b1833cf21e93396df473396f55f63ae11df0335275e140b4a46d2de734f949dabe973ce2e5a1557723ac4206c637335375f03eecd4ab4997320e443d803e3af29b0f4016b73d3b9ace3b3b9aca00⟩,
    ⟨1,918344,0x3b9aca002b552b25331d0a6c414968792ae8e7213549b607398b4b703e5fedf42891ce983a7c2eb757c6b1b03d87d1e73817a19e2c27e9c32fae45842a43b66231c06f2e2d5ce42437be81a944c39ef63e3f33254974bbb54234aae837a1ab532b84f2d03306b88b3e3bcee23d0b6cf43b9aca443b9aca00⟩,
    ⟨1,67255,0x3b9aca003bfe93593e0c1fae3484b2a443a7eeb43cedd0543c80f1a239e1ff8e3d5e54f93bc46dab37a79a7a3d3946dc3fecf0f13e14d23f3fcfddf940ce81e84768ba3b39f529012b8acbc01b4a0f2233bbcc6650e07bb64a1983d636350da1390d79fb241953c83f23d3cd5362afb83b9b48713b9aca00⟩,
    ⟨8,5515414,0x3b9aca003c69e5e446bb705430390cf22b0ce7e35469e94b3112d0f1316fd1164e790f133d9baa1f55f3d6833cac625e3e98c1fd468e9e4f289f6b0a3d55940d2a3433383fba36593ef95bdb36c87b49399bbfed4297e5b53a94ff0a3b1eed11444061bd39d596222ff9abae368a5b263b9adaf93b9aca00⟩,
    ⟨1,1845625,0x3b9aca003392027a34596bdf3c7b165830181a333c63bda135c59b1234830fb22da3f8ae39521099508578cc3aa0097f3f6cf54538aaa0f035edb2e22fd456422005544a2febde003556a8be40e2b71a5c84b9fd3847ba072ff182544505b67e3f8902eb34b93afe35a9d3d13d4c33e53b9aeeaa3b9aca00⟩,
    ⟨11,807940,0x3b9aca003ff165c53b4743b13625511f4b74278e3c9f5e9c32d90e9e2e38505140f45a173d3e8b172495ee063ace28d633cbe0983825f92933aaab9938c97aa723aa1d794dab4b764a98c87440556b4133a99b743d480d365111bc393d53d9d4303852a53922f6fe25d87b263dd230b33b9ad7053b9aca00⟩,
    ⟨10,885405,0x3b9aca003daf29a44097289c33819e114181acca48948c94343f1ec822dc6070371bc31d3c5c8a8940d301b03d7ece6e42bc4bd83b9482044c7f668b413dd3643bb8331028fd97632559d83f2d887fed44e6c08e434a4f7434268ca734f4997e24de5d15466932ab39c82db02be5b8663b9a8d333b9aca00⟩,
    ⟨5,3728298,0x3b9aca003b5359ed3b5522f5443f5a71369d3b4e4da8e93c49b0aaf534e2758b30b610d73ca3fb9530e8475239e323473764f4583828efa53df42a064f0d170b2cc1ba0133dadb44313067ad31e4925e3d5353152a21dc1532d6208720de49b62fac886b30d8122843438eaa4dd9e5753b9ade803b9aca00⟩,
    ⟨2,766332,0x3b9aca0042593d824cd5d83c3f0539b12af765134953f50d420590ad303b495c5331580c387a3f0e1c3de4683a12d7113eacbfa73d66c0d53672ca2d2f830df13d708e6c36c6c3513f52d7853ee208083983fe6f31be05aa3e9887e948e93374496efed13a52b7c136a890212b3329853b9b3e0f3b9aca00⟩,
    ⟨9,1499422,0x3b9aca0040356d4b3a410fef32127009475cb5e1422f4c5e3913d80141fffe2d32dedb6f391f67ae30967c523c97dd9035cff8f33236b0242a7b129916ea96ae34e727d73904fa2234c8cf363fb241e73d0d0b29527810a137b93d8633a9db9c3d6726034019873336cec5815182eea73b9a78e23b9aca00⟩,
    ⟨11,2362933,0x3b9aca0041104b2832139410421004c5496e3e15274ae769499988f8446ffe8545643e013d858c532325567e3913643c3649d74b3a850e04279cde2239c255963f0f3790461dd8f6524102e03b6486b0539fa7133f314d3d3e5f00693810cb6d42eaa6e4391918b6423763cc40d44b763b9aaabf3b9aca00⟩,
    ⟨3,1204810,0x3b9aca00321c87003c63eb4a3fa4c4d04a3f9310397fdece3622805144ec450b3281b45a3f3cfd844b9415123df5c8263b8358d63f960df948bebe953a420c7a3913ba4a4330fa9d3abf2b6b1f6dae5d459962be4b366cdf58f6165e3f01b43f3e19735336406e4350dbf6793aa6a11a3b9a00863b9aca00⟩,
    ⟨3,482662,0x3b9aca002f8b39de4352c23842c412fd2b65579c405b27ca483962ec2d60339c3c30c5c7410522d85029e0693f4215e53ac2cbad3a8cfe43408dbc63329069dd37550f07347121e837588fcb39dbf85231de6a862ba7feb64210cc335c5ef0bb3da88c8234c026463662c87d50a0a70f3b9c3d953b9aca00⟩,
    ⟨8,1550715,0x3b9aca003939cf2d4a4550963e416def42c9da1158853e033872c62026c546a73485bbd03c0886083fad7f703c5607a93bd87556382457754a6d00de3855cdef2cbe4e763beee0fa47c89390414187174329cc6548e8ae5649aae55b30ea8dc72bbac5242821d58a35c5e3cb4403d83a3b9b7b393b9aca00⟩,
    ⟨7,2667842,0x3b9aca003e7a9ebd361260ae333e2f8c4bdd8d9f2faa925a3dc8634c47449f2c39ccb9cd3a4e9a7242ba32833a453d4737e3b5143a68a9d64c6df4fc4babd5ac47fd20013739e03a304ad67c3932bd0145fe2981404146d04ce89e504befe6a54e74d45347c8b9d54feb172b28872c453b9a10453b9aca00⟩,
    ⟨4,96151,0x3b9aca0043f04bb641986efd33061931383f5c0a213443bb3b044cb4497ca8d635fc089e37c60a4c1c1ebe6637c6aaf63b3d15733eaaa47a3c8bfa473625570b3d5e687733a1526f4162e586458690d139054d1128f67ffd39a56ed648287b3345af003c4a2a1799381e86cd4e0c15b23b98eb143b9aca00⟩,
    ⟨0,4073295,0x3b9aca003c2091c04157500155b94089462fdc3e336098a745e9e4594f923bbd3ccd9e1341e0deb52730ff9c3f42a20f40ea28b6486e8f8c3d4b242d3f555d7f4af36e9e48faf2025117028e3bc088993c17855c41d2284b310d63333528b886426a8f6c344108802ae2c3d936a55dae3b9ded8d3b9aca00⟩,
    ⟨8,2344561,0x3b9aca003dcaf7d133ad56fc347b5a46388b56fa256908d03f2d3dba3e540d8e4248415a3b98dec53b9b8f263b1620ec3b0a3b2b3b2af59b3b57e86d320e58f33acc4b962fa03a1d20551f8a3ab9e40f452982cf4de186fd48dfa05f5557867245b0e0ce418fe9722a0cba9248ef281b3b9b34d53b9aca00⟩,
    ⟨3,1308588,0x3b9aca004c08fdd93915a5ec30d01c66356cfe453be859ef3b46f8e23bdebe423e61b7e434486e981e93466f363941803caacfed430c8edf30fbccb339ee98d23b7a338339732a85430b28ff4a6d483d4d2e81f73283313b285783fd3106ac1d3554ba5951a7a8ca3eff18842993a12b3b99beb63b9aca00⟩,
    ⟨5,2174479,0x3b9aca003b475f903d3ace2c343f4d8b33b0323f4bdd68a23ad060a63c63c03e437ac7783ac53f3c430012463b4f25aa394d66274021660a542bd8263e2126063bdd6c32433c7556543a10702961f2662f645acf44965c2835844fbb364e40c52e0110eb1de9e5243420625a3c2da2e53b9b71a63b9aca00⟩,
    ⟨8,622591,0x3b9aca003f5e83cb2f14ccf834f59d4f28eb708c304665b23232ffe3430932fe365951ca390d2c3a233017073a9411b73957ccec3dc77d0e3ed12b6d49221a244f74e8c33a6ea6c94b1b9c854261aea85271598f3feb9ef04b7bcec232b592fd45f0928830a92e6a45b30d6b3beaddc93b9aaf343b9aca00⟩,
    ⟨10,4217112,0x3b9aca00389f16d64ad58903398801cf3f8f77eb3e8f89913c92ed2c2b14b00c2e47d0ac36f5abda21b35ef138361afd3783e27c2effb5623b1350573a7910d549d14b463b1f594d2c14b3e03bf395d148254641534f89774d1f0c1d42ee3f9d3aa080683829a68d2863bc72425519653b9b57633b9aca00⟩,
    ⟨7,1511148,0x3b9aca003ccbf2aa3d63ed9a3068227f4d9df482331827d1372bab6437266e0145f2c409391feb844a28bde238f0872e3726a9ff3b94b5b532ef85ed338ae4b343f2857c36098fa11de97e3d309560cd42d694485975c51332d8214840d840174485e89738e8189c300a3539308da26d3b9b31553b9aca00⟩,
    ⟨5,4401829,0x3b9aca00412f63ec394916862128baa24fe161382fcc7f76264a9f8729e3c0ae46518a3b390a0331500152f23acc76323a91f89b3aeca82f2f27a9753bef7ca53f1355ee44ab5ceb4531e90747d0b58c45a60b8f4c65a9f5398999e3361e68553a2e02a93b28ef1e35a49aaa37fade793b9aebc93b9aca00⟩,
    ⟨12,10420768,0x3b9aca003e27ec5f433a203f3c93acf43f11dc3a4f3c350c4b9f632232b1ccef1ee73ec73e02f3cb3380b3013c01ea04399a7350408d4ea344f349244313c72f3ba9d8ea400f4af45ac0146e4af0efeb3d4577294bc53219389e2ebd3dcfe34e463a41cf402899c741bff1463f21c2d03b9ae9ed3b9aca00⟩,
    ⟨9,324335,0x3b9aca003d1f507c3417f05d366dbe4626cbad8b3889df6037822cfc4629da2d4bfd947238bcd65c327426ce399ed9de3a207fc737868e55360dfe7f30a7e44c3608ca8c355bbdf84a88e3733e411f2b35b721e346cae2da540c55f04de4f1b54172072946b0a7d5473c7f3d218e79cb3b9b804d3b9aca00⟩,
    ⟨1,6912404,0x3b9aca0046242d453b8c8068441a72f43f39adae436b0a3a3d4f2e513b1456765439aa0f3eb8c6e9290b523f3d2081cc3d4cc2b63c20a1a94f389dda423856de4b8835543d17c096533283b2334189233d7b550f2ace00962b1eb9dd3b6dbac646dceaf1422d5d3d3af3ec022aa576b13b99b7973b9aca00⟩,
    ⟨7,1925655,0x3b9aca003d9387e135f5d4ea3e9660cd3e76703c33d1c4fe447bea743d37dd6b3b5715403cde3dfa3559e7513ccf4a413c9452c636d858a0494477fc4d5ab6a652c6ae39344b74ea33bb9b755325a2b24a69c3463e07b40656abe69e545d5f213e4c1d1e3ca38cb93a19aab93a1682703b9ad1b43b9aca00⟩,
    ⟨6,3778893,0x3b9aca003c8462953e49a8e9356afda72c6137d24707bd124ca798982a2afe49288d49d13ca071ad38858fd23ce402af3f654642390a999c29c957d933e2ed8c33cfac603369569b45b40d6356320a9f4bc42ccb3876e5ef3c001db92f1af5cc2a307647403f138f324acd243c0813cb3b9af87a3b9aca00⟩,
    ⟨8,1802693,0x3b9aca0038ef638c3ff78a0d430f0f7b3dc0e8fc42945927356c7ece4d35ae7f3263fbe93c68189b43ce8ac73c2a77b03d41af8d33d16eb119fc72f635d88044414dd2d84183b0bc3b0105343b11aebf2b45c92223757d0c284096e032d5c9d348194cc03fc5ba033c93e6272f84b3a13b9a57e63b9aca00⟩,
    ⟨9,1055277,0x3b9aca003f9be441393eabc22e62299b3f42645841e620ff3742ed8824172250390d8e64380b350d2d55c428383cff3839efe0dc554c21dd53a2ce34562908093a4bc9c02f7ffc014024d3c243c7ae9b47aeb31833d288664313a9c640e084833ccc8b853b53b0b940781daa3aa968e03b9aaef83b9aca00⟩,
    ⟨10,2781471,0x3b9aca00403e71ac34b99e622febbf103a2e361d42699c4e2bb33bb434b1291e4c5254eb41d3e9dc5c9f742c41adc69643cca08b47ea937142ed2dc53ecf4d9252644d123e5efd7d3a36a00f32fbfd0d3788376c43fe7f07302f8a5d38ed9c5f38d26b644e79c79c4125aefd4289fea73b9accdf3b9aca00⟩,
    ⟨0,1091342,0x3b9aca003cc1569448184d684a0370bf4ba663c93a2943fa48912f574cfd544e3c8371f842c98ca125d0041f3ec7b8533d80e4952fb7d54a3fe7c3013b3ceecb4ed48f724b18050f5353d81b4656128441eb8d2d39ec913735ab440f35eb3a793b72a44b3419b9303eebc5c02a8487d83b9dc37a3b9aca00⟩,
    ⟨9,3371954,0x3b9aca00370c4d6e444a969144dd60803cbbc9c6497d84c1331881b1348acd9b43af231741c3f6b24f0cc60941b3656f3d30fc294409e2644afb995843010979472c5be042a2aa473dd447f439b528f72cfb7d9c37690cca265210831e80a1832e95328246fe1d873f7779c3472a37253b99214d3b9aca00⟩,
    ⟨4,14030915,0x3b9aca00462573fc446ccc17359c29fc298de9a23604b36e3de9f7c0500102513657fba935cfb0161cf456553697095c3b411a4e480c60ae426701753ac4fa1a38b1a13e3a2b8d6748c9e6234107174c2b8c96722de58eae40d957283ce49201470c80064bbffb524b1b70c93a8ec1943b98a2793b9aca00⟩,
    ⟨9,633605,0x3b9aca003816fe863da56cfb4658c3f93136a4073c9aaf8941870b4c3d9ff91a48b8fde1410e2c78561e68e13f9a020f3e07671f422f09d54b67dd715b6938ce37318ba34516810138e0a1ff48b0a0bd36ffc3ee3716e32e28f934ed386d76b6310df9b6373ce8fc2fee98c4323a53d33b9b275c3b9aca00⟩,
    ⟨4,444447,0x3b9aca003466ac05381daa67405f30bf5441e75c41f116983a94fd753c4342f6391ab38e3fcfa8925c20f29a3f09edc33b44a73c34b68cb54c35bad5431ae1c8423cb87738efd90b4d122931344b5af227db85293c8afdd83ed348ac3d1f2c4e2810256f3a38581430fd8c5f35ca73163b9b36403b9aca00⟩,
    ⟨3,1850735,0x3b9aca0047540edc3229030c405799db2cd73ce9560ab24430b080df42cfe2404a26f78e34b9dac51f32add6361d8fff3ac04a4440e83d553dc7d296448d9134436220f440650d703cfc796243135fd63a0744e831623abb39a4f48720e202723ba1aae639caae2a37359e083770bac33b9ad0153b9aca00⟩,
    ⟨7,1437515,0x3b9aca0039287dfc42998ce636e401c53efa5aa24d995daa356cd4e83ed7154a3f7f9f13396dd09a47dc8eb23a8695c63e1c538d3f2b23f73e6e21ab44969e393733e124486c19a43e436ed449d6a1fb34f27ab929ae67ba50625d1d51876c884a5866181f0ac4323abcf0c245f98fd63b9b0eaa3b9aca00⟩,
    ⟨0,6556529,0x3b9aca003c7a808d498a3de643f2488349390fda39f437984677e1ba3dfb92d2298b538b40ae86c42b5acace3cc4f5ff358572e63963c1ad4a13a8ee3b6159e74943a7a73ebb1f02526428105a10ec1c39c73a7630ff510d3e092f9f3bdcdc442fbcea443034f9153e49a44133961d573b9b4b6a3b9aca00⟩,
    ⟨10,3007299,0x3b9aca003cbb1b643f038311378210864112af3e26d7a897456e71d652f4b6373b94eebf3633a2702326c31d372627603945c37d3180c47432f7273e229aa5362d0a09c2366720d7441636963d34c3f04ad7bd0345d63f9e3f5b1ff142d8cc803e9dfcb83d80241d324bed492f5f6e373b9a7c293b9aca00⟩,
    ⟨8,2242822,0x3b9aca0040c69c4433eb601735646773264b87e727093da13a1137934425d05c33d992243905ddd9292190da39e1c3163b8e64e63af4d5813471c9483d7d2f8c5060bcde34adb0373b47092a32c4459e3baba96741c138693cf4dea43dfa4bfa54f60d474ff3541a4e3a65ae39f005363b9a06453b9aca00⟩,
    ⟨9,750325,0x3b9aca003665a1693d3debec469b78fc4bd1a27629e9474d49f4e4fb45e2eaf4438dd9d54123ed205088cb773f5206f43d749be7410b2ead40ee11e046efa92a3b94ddd140e94b2e32c6afcd3564b17d33eb6eb240aa5dbf3006b8cb387c6d1d1d7e0f8f2b8a69233f9e8d1d2c9d87b23b9c01de3b9aca00⟩,
    ⟨10,5156127,0x3b9aca003beba064450487783e1a6b8b43950b0e313269c14d4db9d2385658bb2a3ced50356564fd18e326593689dfc135c89ffd32eccb022fe83f8333ae95dd36c30a8b3230d34237d31bd845946ac833a6e1433c2e7c5845225175477ddfd9360354b739edf049467659f927651b313b9919f93b9aca00⟩,
    ⟨2,3453893,0x3b9aca0043d92c2c491181d0398b9a5d3f01307b2f772c8440f0585f3ec4398b430f15913886d352259822223894adef3f5b34313a0e607740f2d15a3f06cc873e2b5e8d453a1c1b48156408428eb370311ba9c925f6b0384526d28c51398e6f522bf78837bc9b704a72e0c62a3d01793b9bfb1a3b9aca00⟩,
    ⟨5,257437,0x3b9aca003a312bc13c24373d35d6d660465c1a9a3962340d2aa042ef2882a7d14646f77e39f70377486c16b73bfed41f3bf995a13a866c0310737bce3998f3e13760706345abd991405bc04b47fad1003d3c205f380c86d443534603469a62c64420800d37b5b87c3f7435243ce6923f3b9aaf893b9aca00⟩,
    ⟨8,3645744,0x3b9aca003c4eca1e367c93c73635ddb73106aafe3db9f9c0434fe00f3dcd87b649735d533cb5b49f4523555e3dd14d6042d70d3342981d933afe49365640f7205b40cca9466bc4cd4aaf53303e2b8cc64513b9bf374f0d97376dce112c6cd7b640361a5a33b8470f324cd863293ddb703b9afc0e3b9aca00⟩,
    ⟨10,836567,0x3b9aca003834f7f9493adc8149a1e0533e1c29374b25c2423dced78c1f2cc37b2b9bbb1839c662b7337d948e3b2eb54240ece04f39206cfa4da90d02507de4f649633e0538a38a6539a2aefd2d09e20630da111739f2004f417ec6b931d273a5352b400b2f157e3f35ae362d447d32d83b9c0ce43b9aca00⟩,
    ⟨3,3723144,0x3b9aca0046a71aa236784fc543a1577d17df3e8d4e0732333ffb0885300bd5c23b7cc8c0353288fb29b5b68537317141408c3d154222ac894012c2ad3b862d4739afb1e63cabe69b34db6c32488829e32def173b2bdf1ef733f6445338e82c153a2893233f077b294227220c2978b5633b984c753b9aca00⟩,
    ⟨9,2753489,0x3b9aca0030ac4afa47d15eda4b1a366f2de931224be490aa3b8b1d4e3d9d909a4b897144434b80a451246c3d417a8e553b7a9e883c19af444d32216439224d8b4927b4f640a17c6d409e000d39cd646a3f9540ce27f123bd2f6d9b113262c51341cba5b64551b6b626e06f07408ec23a3b9b06f43b9aca00⟩,
    ⟨5,1456818,0x3b9aca003c160a183eb3db0a3bcbc17f34e2220845559fe6482614c6328dede4389e0b913c4032033763d4b43d92db4d40e75893451303f2316d596749b406fb3644bc10345e99ac44f1f91a49e6985552c4c2ee2ccaf2ec306f37161f06cd14320b3a10299f7eed38536db12cdd55513b9b4afa3b9aca00⟩,
    ⟨11,613282,0x3b9aca003d461968383c9141339639324d7097e13e1acb594047edf124593ce2449e00753d6d2abb25bcdd493b68d627354efade3c900a463c6bd43d4150c0ac21c72668471c7c28428b1c1441b72df32a8aebd4366461dd46d0ff9434262ef82879fbb230de5c9f4465fba138d466fb3b9b2af73b9aca00⟩,
    ⟨2,1439721,0x3b9aca0041e73cc43b006f6c55176d7b28b9db7c3ee5e9613bd3aa163c70905649d5b75437c182ac2178b3973829662543dc7b684e8ef16d3a68d08530d7170f380bfbd041a7d331432f7e9d3e98b6d43b0bfe94427f12bf3adbb6593f373518505b305545d92fd63691330f2a46f30b3b9e786d3b9aca00⟩,
    ⟨8,33996,0x3b9aca003b91a23b35791cfb3b808f8434fd2b633474c4a72f7fdfbf5128081e36f624753ac0a13234b43c8539d36f552e6a7f1525cbad573c1b93fc1ede9ab634f0f8d342eb5f313b7cea98300a496b2d2e8e7d3a6c575c4155c36648c691a146f63b76403f668b4afe43d64aa264a23b99d9cd3b9aca00⟩,
    ⟨5,595749,0x3b9aca003d0101de3bb8b1993752188d2fa659e43a62d7b84095d7f5532bb2db3f2a555e3bd320933a0e2c3f3e4e9ba14088c87d31d1341e415df4c931cae3a731f27a302b01079c497f10a54560b9193e16fad431b069ff50cb306e57fb22ac3ea4fba1359068372f2decce29b9b3b83b9b99f03b9aca00⟩,
    ⟨9,4532226,0x3b9aca003d21fa5b2a4610fe33c031864206eeda1d926d23407edf6a4d5a5cab48f8e80e34f98f0427e6c6f6365223b532468ae73753bce72b738e642e8f4fe639c2e25933d505893d8b4389424462d549d439884676a88c41f2253a445bfe8b36d2dcaf3c5eb5bb3ac5089a482a83db3b98f0213b9aca00⟩,
    ⟨10,2615721,0x3b9aca0041cfa87a38c0f6ed2b5aa70d41f826c23b99e73931d073083141d9f43dc28c5b40662711517804cf40419a0e4ac7806046dcfa8c4801f8004d370b7847837e994fae94e0269e45d5314be53340080ce33f965d363a2a5b6e37a2ae0534e20c8733600b18373aa2064eed0aff3b9de6573b9aca00⟩,
    ⟨12,1495369,0x3b9aca003c5f430a3e81a2162e585465372069754a78628a2eb827762ea085353c6058c43a0498e540db3b223a6087af4468061544eb23d148ab40352aacbee53961e1ed3853b2c339b2503e2bc31aaf413ea8353d473f411d9a53f321ea9a5e3d5c882f3a3aede14ad1b5cb357f050a3b9a57073b9aca00⟩,
    ⟨3,12261603,0x3b9aca0026d5a34c3d93b665460c5bbf46997a7b3aaf31cb38947a553b35b09228182fc946de49e95fb1121239dacb1e3be563f6317c2c0e435a3ca635c03fd22d539972373ee3b33112e1b3344f06ad4186454c3a9e3a7243c700033ccdef153a65e6282dfd77a13c350b7a495c9bf63b9bb2253b9aca00⟩,
    ⟨11,2712122,0x3b9aca00393cd2ee3d70990832e9d25d2eff7add3e947e0137b342c843fda3a42e3b779f394914f051eeddf23d895e8041bc914939d4faa63a0f755b3f7f36af57e307572f0728d730c689b7388bc5d45379fa1930b5cf863143f1283db03d133e1989c150dfd908435e40f2336fe7883b9b1b083b9aca00⟩,
    ⟨12,614813,0x3b9aca003c467d813d6462fd278aff7f337421f038eb054646bd4ed64caff7ba43184a7237c79ef94663e53b39ddaeed40b4b9493de8d1683cc1d953429def3344bf0096287b1f39292926ee421e49bf34dd66965190456f416425ae28a0a21c4952bcd02f415b722a8e14443c7081433b9b0d673b9aca00⟩,
    ⟨5,3436596,0x3b9aca003ce434563d1578a03f32250a30081819471e278c4fedccf437d7c57233f7e7b43dbce9c52dd172ac3a6b9d2d3cc4283d34826b3a308757ab487e82933a6654e13bf7e1f22b4e40724930ec01357939bd31eb3cd02d477f3624b0b7a9329ca65925fd74763c1a8a354f3db6353b9bb6e63b9aca00⟩,
    ⟨10,2032598,0x3b9aca0040dc083b35a36bee33b46ecf3bf500cb3e041bf6315e80fd41cae1d549888cc042e24cb75989145241b70793424244303ecff88338cff1df3078564d3f000acd5115283e3022c9dc3c82533b59dc067d47db79e42fcd315837e538863e644eb43725c69838342d8f429404cc3b9b3d553b9aca00⟩,
    ⟨7,1551601,0x3b9aca0039923d4b35ee4e9049ccc8c529f1ffec37c9c1043d83f6913ebaf6cf3146e2d8406e32fe26a19cc138f3ec68468829952f401fa82a4cde7b466ca2a5332efdef2ffc62843ce412503935ad92507e906e3dbbe76d2e6628e3369cfd4c23c8f739354102993b5c6dfd2bd865603b9b37283b9aca00⟩,
    ⟨3,2570160,0x3b9aca003ac0a3ad3de2d9ee3bd010a02247b0114ade46c34247ab742f320b1041324c4a3b8425713b5fce223bd1ca053eb3f61a3e04216b2a4de4cd282c0dfd2a81221e305f698d378eb88b423f7d5a3e70f9443ddcdd5a4f9d52184e403d8c4bb4181e33c826e945482bf531d0c2e93b99fcca3b9aca00⟩,
    ⟨6,2649763,0x3b9aca00395548ed3c6895dd3cbdd97a32a0d82433e7ed544fc19b8926c45c782ac64fa53ccac9f038bc1f213c0d9b1341a2d3233cac4e8a359db53b2dcfaa3a389a28ab358529624553ce0352762c4c3ba625344867d1743255bd633148dfd0204d20ed3104690d32ae4f7042d503f63b9b45f93b9aca00⟩,
    ⟨8,2273599,0x3b9aca003bd8c6d638db6bf2408a58ab3d4d68cd3c34ebeb31b664a842f6816c34b2fb88380a34d6251161ea3985d6fd3855da69277522e44bf826e5443369c84c4227ac3e5d35ee4569f4f04be3bf4541b78e46359fe16e2b4a03f7218fe6f930d5bf1939def6973bad726a4b77f0813b9b1a123b9aca00⟩,
    ⟨2,12916073,0x3b9aca00326738123899ad5735ad079a4700af58322552d837fd9b9e36f681b530e021893f5ef6384e4e83b03d6d5cc32a3c7c1529d9c4c43ca95a4245f4f9e43ab9705a410f5591416f31eb4096eb03467d414a3b7ca21830bd25c434c445331c745ac626e493af31ab8064452d9b493b9b101a3b9aca00⟩,
    ⟨0,134025,0x3b9aca003c9e1c693712947d5113340f431d20e1385039cb472d6ebb3e10544336abd701414560e12ec9e5243d72e7cb44be190d40274a883fea15413b296f4d474e91d455883c474816042141dd21394f3fc0e74cd8ae0e2faf235739d4b7ab315ec4f93273cf50349f8b8e267bcbd23b9dce4b3b9aca00⟩,
    ⟨8,2113196,0x3b9aca003b79e0373f0e7b4a39dd11f645a16eed3d76c11847d396f241036ff44036ab833b9ac5584f694d013cabc2693f1eed0632c465b425ae4a3f48c897923a9e61db42ec1b863eb5b6723812990823ef48e53126188831ae5ee32896d1b423003d4d3782d893326946892e16153f3b9b193e3b9aca00⟩,
    ⟨4,1230503,0x3b9aca0038b1a784442e4e16293b84253b9d640d361c4b3b2eb345682a9b02a03f41368f3b9ac0755001f76d3e6de3523e07eceb2b9d15922fe9b8d43308cc3531f278483e7ebc9d324cbab84d45ebdb44cee0423de2e8ad4efcfe4d5190fc66358e36ae41d0b2704a0920513e224cf83b98a7633b9aca00⟩,
    ⟨9,950076,0x3b9aca003f40f5e433a625bd30659a7638a0c72a416b83cd2f9ccd473d48a9264a1a3fb03b9ac74f2bed9215382ae3123c60b7e4384e83993a88e8da27d38fa4262a70b729b986e542227bb24906f05e515e866c4c630e2f3815a2c83c0446f746dca13331c801ac4c93333238b57d343b9a68973b9aca00⟩,
    ⟨3,2137936,0x3b9aca00381052113b7f0864376713cc5c2e1e282c7e811a3e8e7ada35dbf8b039a600243b9aced145ddfedb3e251db137199edd2fca23bb409c3e7f4610925339f3e0782ab0cd0d3a291e1d4be496f73a3099c82dcbb8752431185333b56a344b6f32383a3ec7443643568f477a5a7a3b9d361f3b9aca00⟩,
    ⟨7,795014,0x3b9aca00397a38583a10a737461aea0b30817dd84807fa6d3a47dbb944eecf4034fa7bc33b9ac6fb2f5c1eaf40935a08498b0f354745cba83c67eb6a4f10abec48fd0d7141521adf52ced6a95092dd8537915221396e0fc3412a43244ead813d329dfe014e7d0f1931cf8e5a3a36644b3b9ac8613b9aca00⟩,
    ⟨6,1874133,0x3b9aca003a6ad1253d1dc3f63c24104d2aad7c5438099791362706d53f1e015547219d783cb4a7b838134de13bb199793b0ca5c1405a58994818b92d2f5602ba2a63a14231c7a16d31ab43fa3b54882a3a7838e643e68e8a33f067e63f3b849325d1bac31646f59439b26e722c90fc783b9b2cce3b9aca00⟩,
    ⟨12,1455899,0x3b9aca003a96171c39cecb36505e0da3382e3d443a5451b15b0a5fb54ee588c1429850c83cb3131f382768953ba53d42383b77df38e39e2c37afeaa74b5a90a03c1b19443515dc71386fa9bd4a8b459d3d84e18b4740cae34c3f21053feafba533c3f2594359e9002464821036476c053b9aaa423b9aca00⟩,
    ⟨3,2645696,0x3b9aca0037c6b6dd42b8ee5b3a46f34b3270aa90394ef2b74cc3bc4c26386bed3f8629953d9b46a341b1741a3cf4210f3dd2e93f494324d730c222872f5cccc9367ad4253056b18834f34461383d3fb43def11e3458660f24961e67460469ce74a1a7630411179da3c26668d354bcc673b9a9c863b9aca00⟩,
    ⟨2,1471743,0x3b9aca0041ca4d73412df1d840bc7a7634aed929398bd56c46aea83130675be743112d8638a55837296f147e39c929c23e52a5a03786701e46004d91324874282d6826193b3c7141361dcb184698de264a67bc98421bbabc337989613dfafcc44c34ff8d51814ce8494919ad1d6986b83b9b37bb3b9aca00⟩,
    ⟨1,2529116,0x3b9aca003b67f6963d122c753b4d30253d9cf77b3cbc2e6c3f4477263bbb6b394645e37e3c3fe974380dfd7d3d4fbc1b3fdaef18425298c72fc158983d61f3a845e7467c3778721a343a8d1123aa4dfb263eec31540223654bfe81a23996eb8c2f10c76c3d893e8e4aa1fdfd56af206c3b9b3b8e3b9aca00⟩,
    ⟨9,2408393,0x3b9aca00377ab3df3c88850e4c190476395940e33da28178415886a947b3f18b3d1384a644b672ea552d76ba4151d7ee36e167d444f2a82f29571cd4325af49e41eea77b4f9760363779d22f292f2f0d33de6ad33324718a2c3d11152f64bc912755bf6d399a01793e65117641d075df3b9aacae3b9aca00⟩,
    ⟨4,10590778,0x3b9aca0030a7495a3afbd0fe3c909b3d3ad9f0fb451d02073ffe0698477314d74b7e6126419f60b85958e5cc3f8d9ad93cf3c2ba4383508b3fda57d84322eaa03f6f55203fce97fd3c724b3944d8eedf4954917247e3e43c426bf1cb4d5077ad3f5cbae33bc0820b28aa0c1021df62263b9bb5223b9aca00⟩,
    ⟨10,3065203,0x3b9aca003876739349cb8060418915fe3c3d1bbc40f345dd3f5fca05244b49063623832b375112a5295c680e3992ec1739ba580141b9ee73518039694aefb3aa3bc8d1e121ab92da38aff3e33065a7452cc4160a408483d436c4afb13af524f03f7a9eda2f486e1b3607eff22a1aed553b9a7ba03b9aca00⟩,
    ⟨8,1292984,0x3b9aca004008858d311814c52cd976e220290b8b345c8772328417fa414ba4a73d98722b39b3db192dd4d4e43bafb8173d6100612ed5a7a844be728e3cb538943a353dca3906eff44ca380494166b78c4a4e35e949a5bc004937cbfe4b86843b486ba977312184044520c1064c8b07f13b9ae5503b9aca00⟩,
    ⟨5,3004207,0x3b9aca003e2b7b5c3326ab2c4a489c05305bff0f3c2224f64d71dfd753145d18324d8daa3e7d8253297bdae53ccee62d3d5d26044f63fdce3ec4ba6643b28e2231a09dd92e2c3c3e2c241b01474c4a2237b162593d3497c83c8434d0304216cd3fec64de4a21954941773fbe2a40ab063b9a633d3b9aca00⟩,
    ⟨2,2167319,0x3b9aca0035667c913b39f4732eb652334866f7de2e4237923cb8894340bc2dac29265e3f3f212e2b4f7fc7133d7d345035dd72bd413d802231e4fa0c440e9fca3ece443b3b2056b338e49e67426ab9384f8edf9238da0d972e7bf4c7390b338a387243113227928c5d4c218d30ffb4da3b9a78563b9aca00⟩,
    ⟨9,836711,0x3b9aca003ab613403596cdfc3e2fb509357970ba2bcb140b4f9dfdfa3ad9cadb3931d622401dc1a547a7eff33e1a2b0939f99472442c81894cfd522850bd398137854345445d2d6f31faf4283f54bc3632f2f078305793a94bdf2d2d4d1b90b62dde3a9c369db3262f20f27e25ca1d9f3b9b79083b9aca00⟩,
    ⟨9,799674,0x3b9aca003e4701102f88d24036ec07f71feb01b92f0161bc3f9aafd13d27fd8b3b6210163b9ab6c545520d603e191a03407036643f2d5c48511f43be58c7167d4666c3233e36761a3d880c7f44c1586d23ad16a23ed297f941d1b40840456ac535342a9c369fb6be362e497d35c4d6ee3b9aec963b9aca00⟩,
    ⟨10,4668918,0x3b9aca0042381a0d2a3191882ff15e5b42da7b1026d2d7bb3cfb06cb472c3f7353a71beb3b9aafa0541b08ef3fa29cfc3c4360cf46e44e8c423c20893ad6bae33602671440b94c1f24d392d43c3a7e8143a58b7f34f2971b2bd20626320a85b334c056a43a49c2393b4188603e4edc0e3b9acfab3b9aca00⟩,
    ⟨10,1105897,0x3b9aca003318e6ea44b1ccb34fea7d023f906f732a9d8dec45cb58184327cbca35bda1b83b9ad2b1276e71d838cf8a803b9df8fc33cccd16345885de42f55a352ab896ad333ef26f1fbecb272f2772c237d8c04f39dbda763dd517b72fbd73473262d62f39209a4f369e63972936d1883b9a7ce93b9aca00⟩,
    ⟨4,6589434,0x3b9aca0032b9fea8450c876e36b70c69403d5d683f3ca2423bca81d83de3bc99460ae09c3b9ab9ba570b8c3a3fef60be3ba5751233ae546d3fa459c94ebfa6ff383121ac3c61af4d473652c33b2d86e32eddb56024fb28eb396b01e74657b1fb38095a97318e08cb2140643b2bf37e1a3b9b8dff3b9aca00⟩,
    ⟨8,2503182,0x3b9aca003cc96dd42f8e433738749ab33c52b129284e530b4a4fed273cdedd98343295183b9ab1fc297d30ee3a4e06ac3ec19df63b806b1f48be576751a35cc5585b1a8f3c629b8a3d235b2535d21c7f4e33d6c03ba79c9230bb84943511f1ef469a475d4a800f1e41a623d939c4c77f3b9a96ac3b9aca00⟩,
    ⟨9,1789317,0x3b9aca003bfa0c133642d8cd3d67f4412b439ccf2ca507283fc5b6ea54d349ed53ab1bf03b9ab090481540a63f814d9e3b74b8d246abd12c2e2680482a7cbad925bc8334408f502c3ca4ce303dafb3eb426438ac41a661f13c1587753b36d1d232dd9e8f39fa79712ff462692ca285a03b9b42613b9aca00⟩,
    ⟨5,16737,0x3b9aca003a5eb09f3fd9ec8432c2223f479b3dc84412b0e1311c8bc92fd6723c3efb7ffc3b9ac9a547c950f03ad4f2e63b067336426f168b3c63554c461ec6ca311b56e84b69c8bc388fdf6937fb5ec038cef98950557b3d410b144827e9bacb37462e5f273b3eab24cccecb5188025f3b9d18213b9aca00⟩,
    ⟨12,1839688,0x3b9aca003bc22f3840c7db3d275b8ccd3dfb059b40973f17311cb90233d7bdf3460903ac3b9ad05a3f204a3e3be765513e2a578d3df60af43a0bd5842e323e9b368ab321474367ab31e4925922b65f3825af095a45c214c42aaccfb52364b94b3d310fb8361bd11c3c6302a42c4ca2fd3b9964fb3b9aca00⟩,
    ⟨0,2410836,0x3b9aca003c7af5e74201649f49a1056442b4c79740507c0a4bd466d43b1df0772f02a8f93b9aadd12c4771403d4181d1363d10ff459a0e084433be2037f2b6a04457ebcb453838ab50c1406f53e9a50c4bbab84b40b5bdb032121ac8300a925f4925cec432595b0a300009c92bf7d4b33b9e069f3b9aca00⟩,
    ⟨1,598163,0x3b9aca00412ada3f404ad7943c7a18714298b80f420c08c33edf84da3899643441b899203b9acc2f2d54517c3d9a741a3cf1535a4342e4b43c62e6f443df105748b68d0337267e3a3c32cea92cbcf196411278002d066cc333b89fed44a8877b4e6c53392ec19050277a75015f871b783ba142e73b9aca00⟩,
    ⟨6,3823636,0x3b9aca003bfebfde3f62ba003758b655304682ad39fdd72d48aa9e95217287c93a50f0513b9aca13392f44f83c4b34363d5bc9e13119409a2d69e1b82376549c2903b60a36d2c4b83cd70d98445760724d3c9c4b3d209a343566c5183859146f268f77282984b89039d8278b34bfa2863b9bcd7c3b9aca00⟩,
    ⟨10,2072415,0x3b9aca003948e07e3a940e724bfa22013d4a958f29b710674eb213a556e0a503427cde1a3b9ac35c2fa3f18939412c6a395cf6663d6ebf34340265ae2c35283a2c64229b4750aa013764607d473669823972d2b028e687862ec074fe33db08e1388ba99d42e40b88354d25b32f9113073b99d96f3b9aca00⟩,
    ⟨8,2859334,0x3b9aca003f4e137c30b9900830c08e401bf99d982754d6f03979b2bf4f80dbcb2f3e5a293b9ac2472d7c85a53aeec8763b3b93373e262bd145b65b59427f7797424504b4360dd0ab48d0a6d438922a0f39a643f548edc4003d6dc664442b8b823c74cb0649c5ccc247039578300d76233b994f4c3b9aca00⟩,
    ⟨5,1023402,0x3b9aca0039d8c56c3e3c9884355ead1c4e8abc522e193a57314cdf482b26449a48c8ed0a3b9ac8324d54b6ad3af892ab3c4686f739e3e1a339eecc6d35bfce7040a8c9d84857e0265374632b4054211638eb798533fa62ff43f22e884b7272954eb9aae82cec65a5439761ea2be1bfe63b9a23bd3b9aca00⟩,
    ⟨10,2002067,0x3b9aca003c64527f2a81a5383add4c70337e1b54406de0d02b249d3f483e6aba3f2dc15d3b9ab7cb5f05f40e425f9b853f2fe9cc510fbeec3b750f9e361e2c1d3dfb6f324b1899dc39f0c3344634dce83e1b21d337c18d33303bc7c436e266ef4da460c43c12867a3f59537242ab53133b9b51b83b9aca00⟩,
    ⟨4,2627926,0x3b9aca0033aec15a41b5fb252ce15b3e3f3bc3ae352c057d433c7dd742960bd24062e6013b9abac856daeeb340d7d24b3fa8ffa33f7bc6b337352086418b09dd2da3392d3e80297235409f264af7c51c4ec206204f7dffd24d32ab2b46c6beb93bb3fbda4395adf12d09c9a42c04afd03b9d8b7f3b9aca00⟩,
    ⟨3,4594200,0x3b9aca002e105218409b98873e04706937fe049d38f9990b415d9e66455e7efb2edf4baa3b9ac19051a9d717439c7a253f583ace4405f51d3c818cae3b2652bd3f9c60fb447f1f693710627029371f1839a513f73bcb34ba48ed412b49b7bb57428bb75b323f417a2794a7e55b8b7d023ba0be2c3b9aca00⟩,
    ⟨10,1548697,0x3b9aca003d54257f398deac73bdae95935e198004b34699c361e0e4b223522f4385e467e3d7939924bf717fb3df8cbd63fa6c6ca4249154d50ac322a5652bebe49eaa9ea38e065743d6c15013172493746f134013ab2960b31b5cda72da311612cdd3af0415eea4844e5ad713ecdb0573b9a8aea3b9aca00⟩,
    ⟨0,1312551,0x3b9aca003d1546c73f6cd78a52533cc84439e61e2743e2844122e79d513fdf4a5924ec033e57b9712c8fe1593cc0614639c1327143aec9ab3118531d4224111d3d70665e4117e8cb4a0048cc378efdb335c06e4b352e3cd4408814d14108ea1b2fc472393627759e373aecbd46e77e033b9936923b9aca00⟩,
    ⟨9,2696671,0x3b9aca003afcb1d03d9a24eb3edaf8f8300f899b432f748a2f9ebad13ef62eab4eb9934a3d6fd56944fc862d3dd535d63f47cada471cb3ff53e07fc458beec5d3ccab3383bb8bd784ac64c654bc4607242f336772af0c4ff30fcfc392fc2a9523dacc7d63965e89743177aae3d6c43473b9a203f3b9aca00⟩,
    ⟨5,1879806,0x3b9aca003c6e13353b2f585c3b9035573100b1454201878c43b5ed0a513a5ae53049f5f63c0b70d336a3e6063f26e4324517573f3c56cf5251b794ce3096d5dd2fa6a6d82e57d79241a648f359a736ed4ba4cdd9453c514942521e143c327a5f34de2ae12bf4ca7b347ca5613dad930d3b9ccf333b9aca00⟩,
    ⟨11,128607,0x3b9aca0037b7b06d4b133f0b3b45e764281391d54d3ef6683c5fd5333873ae2931e4e74439a8672256d4ffb539f6ee0b3be50f94365ebd78484cf5a14935895143806c0f30f9232b376cf49b4212105438fafb143a8597b92c29360c3cf764193b386c883d38505c572ad9e9472a61493b96e12e3b9aca00⟩,
    ⟨4,2876915,0x3b9aca0032696d993df53d113490bd564d57f8fc37ae2d973bf59a4626f5bc1a4fbb8c893fc010d95ca796653feecdbb389e89093351ca3b3cc8f875407a357b2e13b70b3107132a43072d493c89da4e32d28f69420a87343519cf3643c4613d2e0cd90d36ed8e9c40c526992d1c7b493b9d07c43b9aca00⟩,
    ⟨2,4314244,0x3b9aca0030f269b52ffb573140069e953ef589e7394063e12e48e79241eed9002a8c36253e196bce5237996b3db7989634acb2632df7520c302f0c4e46fda42c432ea69128d40fa83c7785d03df492673a0cb3f23070ac5546753db03d53dc4d23fd49d0259e39823a75b1a741a99f923b9b58393b9aca00⟩,
    ⟨7,4642,0x3b9aca003b72ed933352f33643de5d9430e9f0642b3c251b456d743e4c669fcd320f8dd63da040c02d5fb6cb3c8825e339a95a6b351da25c3a8b9e724fd4193b4340fe9938aa87af2fa10356427bd1243b823eb736bfedd65aba7fc7396dd71f2eecccbd3433739c2913c49944e9ffd73b9ce3c03b9aca00⟩,
    ⟨9,2195935,0x3b9aca003bf75f7e3b470b7f4094c19f4b2f075329b5b8914bda4006417609f54496c62f417111a95383920240da135b3c5b8b1a467962cc3bc656b03f51e1fd348c9446511192452b52f2a72f0390cf39320bec2c7c1aac417124b82e3ab2462989289f326ea5c036849b333a2f2bec3b9bf6433b9aca00⟩,
    ⟨4,924304,0x3b9aca00419d206c36d3473343db958b41de9ffe39c47b503f9121d429bde9a636466cb739106e27296653d63a667cd53d82285b3fa7d14e3c25c60335e5d21135b8249c3d85feaf4b1a8d34403c1ab92c94e00524547ef22bf8770d34931e9139944b5d4ab717c75af5d888347a72313b9603bc3b9aca00⟩,
    ⟨8,770307,0x3b9aca003c9afa9d380b82693a7c3c1d39b9c632426d7fba29eb44cd395d00d728fd50b7399e0e63278a90ab3c41307a40c7b2112e00571755856547352ba8f949b429743ba9fc034c9e02f83cd8c82438b698d64db78dd34551771036853fa73459b44d4439bb8634df3ca84eea6e8e3b9be7163b9aca00⟩,
    ⟨3,721908,0x3b9aca002a6afab33d4c2fd3449a58f63d3987a53bdbae01341b47103e9a992a36acb2c041629159512144d641cc2ad43bc68b483faa75313ec8c6c83a15003f33985acf475c95eb37f05d8935abead1306a70b233795e4a3918bb7e4179657c35ea58032cf535f611a7fe7a40dbcb2e3ba4901b3b9aca00⟩,
    ⟨4,2755340,0x3b9aca003b1a73d2386ae7fe3eedb16242d104443bb7a50f3cde88233d31ec203722ff433bc31b013ca32bca388c2c9b30a172f23ff6d8e1410eae093e000cb64cfc40593d1d18342d076f012161d85e35576cb44535c6b633b178ea1f3f766c235ea2492ab876aa49325e1f3ec5a0fe3b99746f3b9aca00⟩,
    ⟨4,525559,0x3b9aca0034a604ea347f5e164b10384b528190b154356ff43a5886ae3ed83f44410987cf3bea2cb2572103233de84d8033e803da3082a91039ad471148fcc1ba308498843c0f404b35b5baba34dd30d936bc9d8235ee4c213b024b683015968c3c8fe02a3d993b6c2b30e83c2bd5a1f33b9abe023b9aca00⟩,
    ⟨3,854337,0x3b9aca004b25f9e539d25d77311bb91130ebed5e3138e2de375269b63c389a7a36e79f5b3acdbb5014e26cda334ee0c240a30dd82b8f61d3391d154b47f0395b49d20b5e3895decb41fdcb843dd71faf4357170038d92ec7341f27872a8ac79a464f3275409c284738a977d7315714ef3b9ac8953b9aca00⟩,
    ⟨2,4893871,0x3b9aca0037f3a463371132cd3750ef933c9173fc4533bfb03549eaea3647ac343ba794433bc16ea349611e313a46f96624ddaaa3390799984024f6693288add42f8b10d930733ba54603cee24ec6300043c60c6c3e18d4022441df8330e260262c907e0a23151dbd2dc4fc4436c60ee43b9ab33c3b9aca00⟩,
    ⟨5,799140,0x3b9aca00402df2ac3e17f8c83b7a0f3e27a0fbee4192bd574fe5edd0338bc51335d5b5e23bc934502abf67303c2db0673c8683032d7b8c663d44864a3f22c92638c2bc7e236b66c72d14af40429261f932e3a27d1df80070369658513850ad942e5e85023ebc30293d326f40347e22983b9aca9a3b9aca00⟩,
    ⟨10,2299726,0x3b9aca003df0bc883c85ede033126e973b5bd2882a37f94d493f06664cc238a14355bc493b3248fa230a4cbc35de9e722bb1c96233a109fd2a3ffef9265831003809a72d3c0daffe3e259ce34d87924f4384df524342d6f447dcd82d4b83634a3fc2ec483ce9fd283a3f870641d257023b9ad6d03b9aca00⟩,
    ⟨12,3055511,0x3b9aca003cf6b8983c0b2e3b46a6fd75408ab10a4a815766448afdbc3ac3ed9d2f14a6e63bdf221b319cac1038f7b9da2685dc4b3d1e43324b624d69412e0ad12c5f879444f7882850e5cfc34e1f2903389f95aa3712cf1743dcc6fe46c1215e4354ce9a45cc817f5430ba613de048403b9acd043b9aca00⟩,
    ⟨3,3547449,0x3b9aca003f7c9fa8378bc23e431f90e91e369c9f58281b2536c64d4b38db553554d5cde73b749fb83629f4d53a3e152a442220dd40a22974366d93eb2d70d13c3d9f29de3bbb2da240099fdf4417c1183ca1a1db29f6d59c3aa941fc37e73f8c32adece02c0e011839418b963832df473b9ac8a03b9aca00⟩,
    ⟨2,729840,0x3b9aca003f868de2459d42af41b110e73743a15a3edbe7b7358a105f3e3023d3427369df3b7492f530365eb938ef1c373d6fd4463384479f3b416bfd3aca9da5329a683a3f0be21242d7cd143faf09d12e824f881cd4aa713dccf9f24966c6704a7da6233380ebbf1a849e434a4fa76e3b9adcf03b9aca00⟩,
    ⟨6,130935,0x3b9aca0039477a1e4139e516421a6424376015ab4c0c5ac1494f881a33d2aa52229a01a93ba31e263a70cd4f3edd07b74c8603ac39229bcb3626fee539521d4e3f2b87de2d9923da46848a4f4b03a4a3437117592d6e58632c1c1b034832be23228596f5465139e23a3021603bb242d63b9ac5e33b9aca00⟩,
    ⟨4,1650913,0x3b9aca0033b94cdf3b8d6b7e347e48a245b5077130985a6b3fa7f8fa22331b38419cebbd3c0282a2547b500c400e0b6c3bb538b43e9dd7043430da2f2f30e7e13a172d342e3a8f83451d95653974f163493616b84dd679a750fb2edc47a0d1a6381395203b437ac930b2642a47385bc83b9ae6b93b9aca00⟩,
    ⟨7,6569948,0x3b9aca003c9f2628395e5d9231fe2f2049388b912db257014523587132fbb9b7479ebf4b3b72eea044740d643349e6871f191870324ec5ff3c5a4d6b3e61b6103eae7e6c436dddb32096d70b28f01368447cefda46b99f8f4c8db112404046e43d1ff9183fcea2803889c9524037c69e3b9ac4033b9aca00⟩,
    ⟨9,1067875,0x3b9aca003adcf73d4215b2844575cc5145af2ccd41ea35b63d3054d43137a4c3390f2f70411ed4c84f5c005d3fe0f11e3ea97ecb3c1ea6dd416cb3fc50364ac945da79024c548cec385ec7342f62eed927ed5194430a726d27adf2e22ec9a89c35adb3f62ad222452925553a421194353b9ac6283b9aca00⟩,
    ⟨10,87084,0x3b9aca003a5ae9813ff9fffb3e8347d3333a33f63f129bec3955bdbd3d57f3913c88e7343a5f9b6034f98cb93a995d3539ead54636a5761839acb4313c0291a130e07d5e4a77e32e4ee5f7a945160bcc3d0ae2944b2e86833dd5665e3b8ead17436a83fa15653aa423273c3c494f8ec63b9ad7663b9aca00⟩,
    ⟨7,765498,0x3b9aca003c9166c040d3faac2ff0d46d4496054c4304739a2bc49bb537d2dc1d3e8bbddc388b8df24bf870a83946177f407b12ac45872156470b6c302b26facc37ded6d943c788b354fc678e2cadb00b3b8c98ac52d05d43277d38384267b88e3f36357f446d68ec31560c1741da53313b9aceb73b9aca00⟩,
    ⟨3,16758,0x3b9aca003832237e3b5171553d92885a3726e11541c32d00401721503820653c38c35c413dcfc6c9428acba63d73cb0e3cc8876f47889407416b157c2c2af8493e52c37a48668e323b1677ca2167014f3967971c4348c8445de7ac2c4e03c9c9318865b52a58d50f3141b737406f9a593b9ad6483b9aca00⟩,
    ⟨5,57794,0x3b9aca003c23bf7f3c0562243dc9504e38c5e16f3384918332254e323e6d806e3fc2083d3bb5f7ab3ad8e2833bdb186337ed8a2a2e1e5d113fdd49af3470779438afa2273b09eaaa3a324aad3b091af6281c174622fe2b9c401668605b919ddf362a2fb34f42d1084214c330232ab00a3b9ac5b73b9aca00⟩,
    ⟨4,2314183,0x3b9aca0036a7b6633932d36240b78a11489fbd3441ffffa349587e464d74224740bac3e23f1fced64e48403a3e55eb8a3b5aba3e393947a04b118c934d87d7963e1f761439ae7cdd37907f9d2fc0066935eeb64d3a27ac66338fdb1c335b5cc637653de93444827516517d0c36f4807a3b9ace743b9aca00⟩,
    ⟨11,1243606,0x3b9aca00387f76b1420efdc63817e9182a9a2ef24260d9a93caa195b42baf750353bbf7938bdbff55416913e3a576ed24123424c48ba0dda455c7f51489cb7824a30c8e03eb70a4341672b6d41df72ca3fae51a82cc73fe12edfe6fc424990b7417f2f224bf876d63b1ce5ad5a53e6e13b9ac9833b9aca00⟩,
    ⟨7,3363311,0x3b9aca003abdd2d941f938a03714799039f69b8c4b2ca45a3689f9d541977a624755a56e39e33c4343515c9d3a72f5793a64df4c3feef6d1404d92c94d0001755851166d3e4390a1443877f146cda3d3336d09c83aab77d04bef27f353dbe7134d3a0c1d47b79bfc44b3abd62f97f54d3b9ac31d3b9aca00⟩,
    ⟨3,1394009,0x3b9aca0043a912e439bd5e51391abd5f3458774841e6eebd383e56e540cf72d435c9572236b4f03a2ef67783379dd7e23cc79fd8403bffa45708fe0f409d0fb74110bea0488eb6133f77517a2b44c6122e25a71630f4323d2d70a1f21d147bf72e940bdc318a576430be349a3fde83ec3b9abca93b9aca00⟩,
    ⟨2,629212,0x3b9aca003395a53638ab9e513831069f4527a1803320b2393e9cce44382cade92c86555f3f6dfe4b50472ce53ea9b6183ea63cdd3401d9fc447aa6834865be18299ee0ef36c1349c2347803b420f2865436e875235129e5f2be17fc1276d1a6143de8b45347256c64ea248e1444eebc63b9ac6273b9aca00⟩,
    ⟨8,270351,0x3b9aca003a4b353640af8a183f00b8623ce16c37452818164cc26bb522e6f4a545da439f3c8333f441bdc9eb3c74045c3e7301314a8f170b450f1f154c9f5b05384f27213a9e2490436e923b4c19f5f35292630a3bd0958e4ff7d2e83e9366613ed47729266402143b95406a39750dea3b9ad8fe3b9aca00⟩,
    ⟨1,2636684,0x3b9aca0030e8ab013a2d2e73360dd11f378f142737815bb838a2394a37e800d72d9fd2e538360cf14bcc4f0239eaf18c325668792ef925a338b752632f4ddf47407be45b325884bf4167aa2f276ddf9d4414bc8b59cf299a49e653c73ddde9c52a6c43c52e43eb322de841c843da81aa3b9ac79d3b9aca00⟩,
    ⟨4,2013280,0x3b9aca003a3136bc36c93e3236da4cbe2b3206d83e5bed70452848b04394c9be3ec8eae73ccf97bc40cbaa973ca9da9d3f06ddeb3ef5871c31d6c30831ba171d4751f8dd3c06ca6140e2ae133e4470f157f303f360ff55a544a5cc982e0628923e10b8523ab6184f338b19fc3154938f3b9ab0593b9aca00⟩,
    ⟨8,333672,0x3b9aca003eaa302c319a00892b5967f2224b3f5c34c2dfe339724fe23a3240ed4227433e3c3aa5c440f7666f3b27e3823e433ffd4a2f9af7436f16893f3c21fa3caf2be83cfbc67e3889698a368652c553b8fd463e013b114e273530505ce023524b0e1d47d107e0383e9d273511e6f83b9ac2853b9aca00⟩,
    ⟨4,922077,0x3b9aca0043d574d43da3a5632e718d7b2989b3d03087ffe5428081764708988f33aae7af368c99511f15774236c55f233bbbfbc6440a2a25394cd0733111550f3c4a51f640e3e6b4374d249148e623c053a144ab432d7f032e6fef873c6087fd3cd8508c4c593d614aec2c853ff1343d3b9ac19e3b9aca00⟩,
    ⟨10,414806,0x3b9aca0040746b432fa657da28679c1e3e15f5384ac6dd6b304f479632c15d1745ba77ef422d638859920264406c3c6f415757e44b07593845de294d36cd20f23dbd7a874408454b3bbb2896415038594d90c46a3ae0830a38d61f6e358428df3651708a4a9c91274e71111f40a276693b9acca73b9aca00⟩,
    ⟨7,269777,0x3b9aca003aa1053a39ea6e3d423a72962ef1b3733ded37d9420cba8042e6259d343c87473e5f0bef2e7fd7da3b6b51953d4077d93c4ddf373dec9d5659cf6b91329c76583f7458a53180d53853f93ee1425594253e6896423dc550b854bf96623a95e51a29f931e32a997d9a3e4a4bf83b9ac98b3b9aca00⟩,
    ⟨1,2678587,0x3b9aca003537a3e73130a59f3fa0e88d33b862762e47e14d3686457e3ecd28a12bc833dc382a0c1a4e7cf9c63c2b8f2c36fae33023172b8d2cacaef4336e48ac2e8418b133b6abed37ea1f3850512afb5357064f365051fe42a82af13f23c5053754bd0b35d09e422dbe6fa6390440b33b9aca0b3b9aca00⟩,
    ⟨5,84554,0x3b9aca0039b3c1933e4460fc3e015f94346952e23e51cf152f4504684d1285593be2503b3b0ad7c23f2a50533b174ba33dd763952d8c735f352fe4e0299bc9373c6907623c836b3b3611dd2a43fc140c26f14e5c37d9ca23570221e753bf96c750b4736e310decf53b4a3f15395bdd793b9ac0c53b9aca00⟩,
    ⟨11,33055,0x3b9aca003ed41d5b32109ecf433b5f96484de88035425e184670bddb356066b64320d0793ecbcac7218517ca3aa1c92738d6d00a37a61e9337cbe2be3c945ace2f27bcbc522bb7065a5b29f13facf7dc3a8ea18137ae99423f1382872e323a8036bf58bb36b199e92bf5629f469d4de33b9ad8033b9aca00⟩,
    ⟨9,706466,0x3b9aca0036e6b118420dc1674c0aba8a256fb6b239c689543644dde052a1a2c54387563b444bc99c525998133cd223353febfb5740f215a045ec5305470f952041bb82474253e71743ffccd345a8ba282570912f35124052301350f73a9247902f3288f844f8cab937e5599c34da43e53b9ad0e43b9aca00⟩,
    ⟨12,570440,0x3b9aca003d25342a3d668b3c373ac32f4242bb963ec5df704adc4d9c41869e0a2664fa3c3e7947b0344ff0e83cdc7d703b80624f3148a75435d3bd9b4c50b8fd3762ca2c3199c88553fd6bbd533870db434a1d8d3edbd56045ca68a0565bb5b2433beaa03c9bb03f3f01379f42362c8e3b9ac8a33b9aca00⟩,
    ⟨6,1133535,0x3b9aca003d46e0313898ecb938a2926247b565b637298ba044c571bc3791b3da295c114539edbb643fb8fa533b3faf373c1eeb2c46c55c9346d560c53d59be2c4c339884457c0cfc46c7bac147b324484bb8b8d03bc46f8b28dc9be749f0591541d919014fdd899b38c9a3f256d0bf703b9ae9e73b9aca00⟩,
    ⟨7,1401928,0x3b9aca004154fe7c395a66e321cd92ba472d4f4a2be3faab3de7e2a33c888d524757686836cb99284e6df03b3afcb3ec388813193ca30d5b3cbebc573f664e5f3ed57ce63d4a8d46239c95e242befc2b336d81f33614c29d50c12b3d48f80fe74f51c7253817126144d516b8332ff3fd3b9ac0573b9aca00⟩,
    ⟨3,401464,0x3b9aca0049f2e54c3f8083542643d57946d1796b345c22093c1f1b363b7a72cc4538d43a32305576257ea83e3a1ff299388097ff351f55f2432833e33b94ac2b421ace403c0922e7425f3cb338ea6520581b461e416762f03ad6815634e784b94fd2295a3cac183c50f9c04b33a2a3db3b9ad68f3b9aca00⟩,
    ⟨8,461800,0x3b9aca003921ca9139d0b2b943b77fdb35da3cd730f478703292757749c2bbb123646a2937728cd5220b6e6638193dd1387cb24334b34ff93c7ae66e3c2257e3476c76003accc8b951aad27836591e90356675ff3706741142e47dfd392552b944a221cb548dccb048161e954501f2883b9ac0fa3b9aca00⟩,
    ⟨2,2939162,0x3b9aca0034be5813320635e54837ba0e378b7441382036d1421d64f045c1b91431eebc2a3e2d096347df38c13deb7a293ca8b7dd468940e13ee649be470631a53d67b23c3b1533c02f7a92fa2836520c36b784db3b10734e40208e4e469cc879457c0c5252e262bf5aaec0434be26e063b9adf773b9aca00⟩,
    ⟨7,506817,0x3b9aca003dc4414d384eb11239a4211644d17edd3f380d6e3eeee7343395d2943daea6733ab9995e3edd94133c54cd0139ed9aad3fa9a67b563a23904109bf3040be831e4674e79c4b2b089a43361f705bce90f93fdf297037855c8f3c32c17f557312384756efbf402afd7c4b32eefc3b9ad2fe3b9aca00⟩,
    ⟨11,533478,0x3b9aca0039f606dc497183852bf2bd88380851e24ec7d1e829f672e628a538983b57b6f739f3be9046d9090c3b5f60b83cf1de2b44ee1f82462efd603a7deeae2eafd7853d1f35fe40466f6b468ea4002f3d6c122dc41e893234eee02f387dba2fb52ffe4b688feb35ad57534fcb1ce93b9acbee3b9aca00⟩,
    ⟨12,281762,0x3b9aca003a9f6a8f3a937f663747f15036f76ddd335dfc214f9d66e957b8b14a4c0246a138c7266b418aff313aa2f7a93a724e433df0691a3574c9ba495a0e6c3af8478c2f9d37dc25f9cc6f3d08ad7530c140c4486dace6415dc79c446a3bb22ee8dd5a338fe9d52635d2c73f602e963b9ad14c3b9aca00⟩,
    ⟨8,3209149,0x3b9aca003aa8a5da3de6775e3b29c4c4350bdbfb3b388f0c3184e83b483099403f5d423c3d5e57eb44fc435c3ca7b0b43ee0051a2b13bf28235df67b20d8b67b2680f9f636f8575f3101bf672ba6a435320e1e5a2df96a713823e077414172014ec99ab33cf8d5753e4cd4663fd4063e3b9ad3873b9aca00⟩,
    ⟨4,3392124,0x3b9aca00368a11333c830b0a38d58a253c49a3b13c14a4f92f40fc462e9073533f1ffe28403e0f784c138db53f63c43f3c1549613364131d2ff065aa370c7c502e3374aa33f052462a58870e4f1aea644e5e4b9649dea23c4c70169e54ac50ed444100be47fa1bf8362ffcf53ec627823b9ad5353b9aca00⟩,
    ⟨11,313214,0x3b9aca003d163e4b3cd7ebb63e8185fc4c1c20e23775eb2a3476087c2469ee663ceac3713d36d6f22939ce013ae1f6553bbe384d3b03017031c1845f339ebdcd25827a8d415a0ec835922e593b98aade259163013fb993bd3549188f34e0cc74240d33d544ab0c6639ebe09c2848db673b9ac5bc3b9aca00⟩,
    ⟨8,794443,0x3b9aca0036f8c3024f8c9cac4dd88dda4d11f8f55907c0d3311fbd703697eba33e5d4f403d2f639549da8fb13d8bdbd93ca69254388291d433e575af30e9f14d336f0834495d8f6c496f4ced3608de052bad4d6a33af2f5230719ae744667247333a06b1374f25463e741c753bb95fc33b9accc83b9aca00⟩,
    ⟨6,42244,0x3b9aca003a48ee823bdb4fea42693ee53f8316423f1e08743a9031894672a41d3a02d18c3b4c11103c9817953bbeba103bd135044a0f4297416849294551c8e947269dab3ea46074398335ac3f1d2f71505e10532f74e504176b1fa93f0a98825040227427775efe438e245e43924c103b9ac7623b9aca00⟩,
    ⟨3,1173771,0x3b9aca0049728084347020b939f336a639e601843b34d0893767557a3b9e38a835e6cefa3079a4681a2ef0c63a65aaaf3a194bef3972d6d92993022c492b6bb3459761b631ce59fa373f2d1e57eb78c43d8442da3b4c15ab3bb30c41377078ec49da78d548e988723fa8de6833c6eb433b9acff73b9aca00⟩,
    ⟨0,197384,0x3b9aca003bb82b6f3f92705e520d628d4447cbb034cfc47f4577433743a9c0693f6b3ba241c8a2902ac725283d9aef7438348e92434ecdfb3f3b480d3d385fb33f3caebd400b768356a8743850d926483791998d4a366a283df8caee269400983b9775ec2c69b015416c24202ec43cab3b9aabe83b9aca00⟩,
    ⟨4,1226808,0x3b9aca0035698e453ed96c98392012b3444d1c854b6fb7e7444d48f31e6ad74e4813ee6c41567b04572c0cdd402a2a8b3cd5c0033b426f5f2805a5513065152637355e7d3d105c9b39bacb724855a6e94d43568b3ab1977b442fa639368704fe46658bf73a0836a63b178e5734d9f6223b9acf793b9aca00⟩,
    ⟨2,1409706,0x3b9aca00374c445d418aa599280b55e54abaeffb2cf649be47aa6be6413b07522c5b59b53e4730ee4ab823083d4bd6393c3aa26037e67ff544ab4bed440a7c053ab155b93cb23ca12d7250933b35f7544b973b933da4a98431d1495b2488969f4383064d3bf1d4f655bed0174035f6cb3b9ac5e73b9aca00⟩,
    ⟨7,789431,0x3b9aca003bed77f831cf11ee437b35212e83ea8a37eed08f47805d8a42ac54d63675c9893fa8bc662a2745953c75939b40467b4141e338cf41ca9c365113246334700a793bf0d95553ced6a84703ffd7538cde9d376493d22d1376113bdbcf3e3acd29d83e60587139ecddb85298f4983b9ad1e93b9aca00⟩,
    ⟨5,493092,0x3b9aca003b4fbf5337d7f6f939edaae33fd42c1740e7c2c12f2fe1d843a2759d3627236239af7157474714603c7d9db83d93fd133daf00172ff88e99301b5e3a4a8785d93838985d55a1c9773d2d9d433b2be9ef5682235e37a171be521ff05f4537cf1a4251dcaf47f8f59a284865993b9ac8063b9aca00⟩,
    ⟨8,876744,0x3b9aca003cc25ea13a86e1933934f084470150c63e0028b545a973fa375f07a736e7f1643b359ba938eabede3cc4399d3dcd07553d7087223e087fa354f9b74741b4015e34f3022954385ab546dd07124a597c052fa4b6bb2d3c0c1227bb3f1a27f360d627d8c9a03ac6b64a34b307513b9ac78e3b9aca00⟩,
    ⟨5,801307,0x3b9aca003b57a66333fcecb94bd755c82ef200a536c3cd41461b34ea54b6956533d3963c3ea23db42a39c71b3a73c7b63b06120038c3dc883d1a264239733f513512507f3031e79e2ae13a3f3c728346465b42ea3f4f0cb23b95ec424170eb5f3070575159d9368e48d672da324543323b9ad9cc3b9aca00⟩,
    ⟨12,331826,0x3b9aca003c00461e395cc1b24274db923c8b4a6a3471da6b534922964dbe025731e7cfd63cc29bff38ec97853bb0885c38346f86387ba1784636c0784d1e57cf4616ba61329eb32a3d6bfe2c54109ded431971dc48a5bab3517c9c6149821b4a37f27ac42a7e170f379352cd3a10be523b9ac07b3b9aca00⟩,
    ⟨3,432857,0x3b9aca0044e45a5233a58be33be446793a454a8b47346daa28f1f59845e8ad3f32682cdc33930aef29c4dee23aa49a1d3b4248463aa359e43a2569b3382b4ae139abbd204e7fe90f3b95b4e02a1eefa231d5bd0055ac085848ba4a3d3c4edb612efa73363e26aa40243cfd413d67d18f3b9ac5893b9aca00⟩,
    ⟨9,952625,0x3b9aca0036af69594a772be648080ebd42000bca4f297c54328e18d044b8137648871df742e4d4d54b1ea3bc3c9229503de5b6053b1cf35935e054b82d5af1a747fba2f73faff34c4753109f3991518c353084c8378ddce125482bfe2dc6454535d4740b43a2bb863c384c445627f09e3b9ad0a83b9aca00⟩,
    ⟨4,20649021,0x3b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca0039aeb2b83fb830a33b920baa3c8849353dda4b483c1cb0dc3b9aca004eac52823b9aca003ba9ab6d3bf2dc103047f976393cf75a445f81e73837ec5e34b0999d40c9fd9861a7d6115288df494b843f0948c77e733bdcdb443814407c26cf642c375f4e503a29f82c3b9a116b⟩,
    ⟨3,38714445,0x3b9aca003bb2171f3bbff1f33bc0932b3bc10c153bc1ad4d3bc4fbb43bc5749e3bc615d63bc68ec03bc72ff93bcc8a563bd194183bc9e1c43bba7d1b3ba3661e3b8c4f203b12b3eb3ab8a70f3a6f88ed3a3bf7b83a2356aa39ecb15339c635ad3bd432493ccab412422711a733b532e836f63f753efd09d83aa581772900371e3ab2d4993dd34750399bff2d41dd611b4161883d5119d4003d042f3539ec3f143c8010b83c7f7a602505c32e150c586427928cd1377ec41c3667a6eb39fbfd123364f2f43b9ac9173b9aca00⟩,
    ⟨11,25773933,0x3b9aca003b03e1e33aaa27713aa613553aa304403a9ef0233a89868e3a8677793a82635c3a7f54473a7b402b3a5895393a37f4553a2c914e3a15cb4139f3a22d39d17919391d8fb1389855e4382c292537dfde7837bb6e63376a95b43731a69349bb1d5147f4dd7f27ab02114dfbc67b4ead93f0492a14493b5727e124c0709f3d411b2e337c81623810c6bb2c4284b43800905d3ad441734706ef8736e6fff13431c8904cc83b464831b76346dad7364478695942c01f813f16398e330a1e1c35336f0f3b9ac6323b9aca00⟩,
    ⟨4,82249233,0x3b9aca003b94e4953b9163173b913a4c3b911bb33b90f2e83b901cbb3b8ffe223b8fd5573b8fb6be3b8f8df33b8e33313b8cecd43b96baef3baa57263bc7c1783be52bca3c8017793cf2cfb93d4ff5bc3d91a7733db107ca3df6a58c3e27ac1433e9e4af3224ff9a430d643835045b392a9e4a9c3b9eef8c3c5c01744c1c24b53b994c4a3d50f7e63c9fee5f29244f522de0371037cd436b368670eb2df7504b49de37654ccd955c59738bad490a8eac49e87a8e4111b3f02f583ac63b9bc66a4051523d3b9acc903b9ac9fb⟩,
    ⟨5,28555842,0x3b9aca003b85acf53b791f263b788d113b781f813b778d6c3b748e7e3b7420ee3b738ed93b73214a3b728f343b6db5823b6924d93b64642a3b5ae2cd3b4ca0c13b3e5eb43af3471f3abbabef3a8e85733a6eadad3a5f784a3a3db9d83a25f66e484f21e13cadfb1f2acf85a93d58af7f42768a6239b3f0413cf72aeb31ad65373a2387fd3c2f684f461d483e45efc06641591fe84e059b933601e24522350f04301fef511e4711592ae1741b375eb532401528c9499292064740952e420f5e7f3ce442ff3b9acac93b9ac9fc⟩,
    ⟨9,39163686,0x3b9aca003c070f173c476f863c4a5ca23c4c8e773c4f7b933c5ed8683c610a3d3c63f75a3c66292f3c69164b3c81f5bc3c995e9f3c64a8933bfb3c7c3b5d1a593abef835377e2249351569f33320a88331bf7e683116d1762fa091bc2e9903813d4077db2076ef8d3f4e02e039ac7f124285874d59b3707d3af00fdb49c91a543e1c5882421f6d203f6383f73fe5878c49a42346471723473d314ff6504092c846355ad0359c92772b88cb833dcc691e3a7d4f8638a871753be96c8e2d2f8e8a3d05c5013b9acd3f3b9ac9e6⟩,
    ⟨2,85510653,0x3b9aca003b9910e93b980aa43b97feb83b97f5c73b97e9db3b97ab453b97a2543b9796683b978d773b97818b3b971c363b96bcd73b92674a3b89bc303b7cbb893b6fbae13b2b3ff93af88a3a3acf5d7d3ab2537f3aa474ef3a85af1f3a70035d358ad7bb3cc5b60c3e07a6ff3baae90e39fd4b8d3c03189b3b9b95283c857a583a9c3d98360883463b52ee93352f3520308dd2003221f81e425e81d347c815ae526a2a3c46094af73be4e0ad385283fe2a7511db2a6bcf3422ab29632963e69c1e97c3c93b9abcf03b9aca19⟩,
    ⟨10,10973388,0x3b9aca003b60c8363b3e4a9c3b3cb9433b3b8c413b39fae83b31bfd83b3092d63b2f017d3b2dd47b3b2c43223b1eefb23b1264ee3b14cd813b199ea73b20d8603b2812193b4e1ff93b6a4de53b812f5a3b9152663b99076f3baa211d3bb62bfc351fe2d04618ba5137a8375b3b22c39220f5a93f35c5ab4e3b1e2afe2fb7c3f43a85f2624092e72b38ae252840016dba45e8162150a726b121c4e1e42d69a76b2d8bbe913a37e0255145e8f045010ef643b8cc1a3987a8be402dc89d449d266d375e5b9932afce0b3baa75da⟩,
    ⟨5,26161734,0x3b9aca003ba4a0fe3baa7ac53baabeda3baaf1ea3bab35fe3bac9b6b3bacce7b3bad128f3bad459f3bad89b43bafcc643bb1ed0a3bbf408e3bd9e7973c01e2243c29dcb13cfc6aa83d9855673e16eed03e7037fa3e9adcd43ef97a993f3c1c2f359189ec455ac4563e823aba429e188629e24da438d751083c3db11343c8688c3f0b115c4897b96939317f4d3c85caa73f70c6ec43ea834a4681b50750c6c33f5fdcd745459eaf8234bd98a337690c7c2f8e1dc9305310f92c9620a82f9758fe3ac3d0893abda7ab3b9dd744⟩,
    ⟨8,23229144,0x3b9aca003bf79a893c2eca6b3c314c993c332e3a3c35b0683c42dbd53c44bd773c473fa43c4921463c4ba3733c60f5f43c75075e3cb1ff333d2beedc3de2d6593e99bdd7425d098e45265d2b47698f8d49020c0449c525124b7604aa4ca6dbd14379d2ab400a68de4490e17d3a897f1d3dec698e44e02cd73cdf369f526e60b23c51a89142537a61428ee29b2461250a27410b4039ec79ab3ea571463f50824728195f802d8440972cb22c9d30c2472d3e86f14e484a91c83682d028406354f2316f793f2e8dea5d3bb0d9e3⟩,
    ⟨2,43050591,0x3b9aca003c2e34013c85dad13c89d6c43c8cd3b93c90cfab3ca5ba633ca8b7593cacb34b3cafb0413cb3ac333cd589be3cf5694f3cff820f3d13b38e3d31fdcc3d50480b3defcf113e65f09e3ec5dbba3f09818a3f29d0bc3f7180723fa3fc3042309c63335789e8429f59533ac64ca23d9c586242cac8493a092668292ca0073acbdb7147005e7f4ca7254e372d07ec34b6bd423abf6b4845b1b96936d47cd134d03f7b418505143c74bb1e41caf21f530a69034db855595310daaa39dd20d02270dfda2e49739d3bb2179a⟩,
    ⟨7,10392705,0x3b9aca003b4b6be63b1c3add3b1a15b93b1879df3b1654bc3b0b11c23b0975e83b0750c43b05b4ea3b038fc73af1541b3ae02b003ab7d7073a672f1639ee332c3975374236f808833520320c33a114523292e1b73211d50230f380cf3029dcf441eec9fc2f8eb9672d8b3fab3fbf82e745b88c1b3a17f2f83cfe3c28284515a63a7253bb3f7d56c83dbabb18342b009e57f5cf023fee08d0351af97e30c46dc644d808e05324f77f52a47ef6479f04be3909750736fab57f350166c331d123603b2feaa53b6f1fe13b9b1368⟩,
    ⟨8,23189178,0x3b9aca003bd59ca83bf896743bfa2d723bfb5eb03bfcf5ad3c054e613c067f9f3c08169d3c0947db3c0aded93c1862453c251a323c2a7b7f3c353e183c4561fe3c5585e43caa87393ce979a03d1c95f93d40a1e13d51d93c3d780c103d92f28f3c11b28043acb6e04821e7b92a47f6873e3c938039402be13c39d1e14654f5b63c3bd6753ad7a81c37837dd723433efa2031b92d2b73d0044b2e3f1b3a7b30c435b98d762dd5d6e63a85b1f33994fc2f40f349e143839f122e15c7ea417f0804513761f9366e91243ba35435⟩,
    ⟨1,41137920,0x3b9aca003b125f983ac142eb3abd93113abacf2e3ab71f553aa3c4203aa1003d3a9d50643a9a8c813a96dca83a7785f13a5a07263a4dfe103a35ebe33a11d0a039edb55e392f8c3138a2bb7a3830652637dfc1de37b93e633763caac37279d3c3aa4470135299b3a346bb6aa3c1849e836770f032c8460f83a6f8b034b4893e53c2e3aaf38183f792faee2eb377fc6cd2dea2a353539b0bc35e38dad3d67b0fe4ec1acb9430426be507875244e0378e64542aba031d722bd346374a31b911c753584372b3b68ae9e3b9b6e7f⟩,
    ⟨10,6052170,0x3b9aca003c2a98b23c801a833c83fd813c86e7bf3c8acabd3c9f32723ca21cb03ca5ffae3ca8e9ed3caccceb3ccdd6593cecee483cec93e33cebdf193ceacfeb3ce9c0bc3ce42c833ce00ae73cdcb0293cda52853cd931423cd6af763cd4eb7e3730ebfd39b7a9d93f48c22a365af2132e573fcc3f41e4033cee384f489cc2813c95d1c23e97fed65584d77847f336ba51a1ea3439a2b115313061413dc78119228a2f4d22d92ac331b40e632bbcae9d36ef44a73b38688c407bfbd13d09b6333e3ed37f422d22923b8fcfe2⟩,
    ⟨7,35109531,0x3b9aca003b9593543b9279be3b9255ab3b923a9d3b92168b3b91592a3b913e1c3b911a0a3b90fefc3b90dae93b8fa84c3b8e87b83b8b65263b8520013b7bb84a3b7250933b40c7f23b1c19db3afe516d3ae950323adf47f73ac905b53ab958da39e4c02c307fa2f542a10ff12856b91b3db2c83f352750713bef068d38667d353af2cb7b3c08f179321e0c162d6298641f12733730a36aea416122d6356a98bc3c7005003464da743005771823ed4cc92f49c91423af34c6300556d238f7d74d41b611573b37c4ac3b9c20dd⟩,
    ⟨10,34101240,0x3b9aca003b95342f3b91e2063b91bb613b919e663b9177c13b90ace03b908fe43b9069403b904c443b90259f3b8edd273b8da8013b804e1a3b659a4b3b3d8c953b157edf3a428bfd39a656843927806e38ce0c7938a3532f384488113801c68c3adcf4cf458ab7771eac66054b91aa425314ef5541b45fb43b6960753a18b2e53bab2e83381d3c013bef5b7b25aae15c2fbf9e592836d1d3328322a42ec919f63cd2059c32fbf245373edb3630081a83398c6f973a0b4d9c4550a7bb488436793d68e6e43a88a70b3b9cabc3⟩,
    ⟨5,23560527,0x3b9aca003b6ed3563b54af603b537f323b529b0f3b516ae13b4b2def3b4a49cc3b49199e3b48357c3b47054e3b3cebc63b336a563b34d8d93b37b5df3b3c01693b404cf23b56ebd73b67ac093b7545e73b7edd893b8372603b8d9c9d3b94c52d4500e016354362be42f5c4ab3bdd73883b05ef162f0cef533c53250b303092b736db317b3ace025b393b73862ee299f7455c0d23347a469145187db133d61b6f182dd0f0272139b43ceaff77353a3692338c413d42f7fd5a43002bef3c444522561d4de13c45554f3b989ece⟩,
    ⟨6,20783007,0x3b9aca003b93f8c43b8feb0f3b8fbbe43b8f98843b8f69583b8e71b63b8e4e563b8e1f2b3b8dfbca3b8dcc9f3b8c3bb13b8ac2583b9687fc3bae13463bd164333bf4b5203caeb4ae3d38704c3da845e63df7254e3e1cd0f63e7065d33eab42093c70037549914e3636cf66d8396753b4431c168539bce75b3b60a71c3cf197823c18139b3c8a02b32d842bd535745e6d4b48350051c83eca3de13fee3d7be36e3610804f1de47c02466c4b953e31a6cb3bf1ea845522782d5100192844062389341ea0c03c5fb5233b99c26f⟩,
    ⟨10,25700454,0x3b9aca003aa78e0b3a16edda3a105aef3a0b6cbf3a04d9d439e2568239dd685239d6d56739d1e73739cb544c3993737f395edc273972bdbd399a80ea39d625ad3a11ca703b4be9ea3c3486163cf1652a3d7699663db638133e4360253ea6c81538ec1e6b3963bd8b37d0cbd042c839a92f0fe3132d04eeb338c236792495bf853a25583d38b4113938b33a661f4d276841373b954394569a2d755c2930e05492382661353e807bc748d1702c4fc97f9e4c42b0cc41255411341011353cfffcde38da33102906012f3bbbd5ec⟩,
    ⟨7,13223736,0x3b9aca003b6bbdc03b4fc44e3b4e7ec83b4d8aa43b4c451f3b4598243b44a4003b435e7b3b426a573b4124d23b3655e63b2c29bc3b11b9733adcd8e03a8d88053a3e3729389c7c3e3767274c366bfc9435bad91035663e8c34aa87b83426564a3ca9932822e4d9b33cf562a433de63d34d5c4b444160cf733d4a4e552caf81113e6f2d303f6e1f383976747e4563af744ca6e22f4efe79682fd243313d34dfd95399f2eb4abd437436f3ebe949efa78a3757dfca3f8f9133307f9f5e3bb4386e46c1f4de3959aac43ba2cbf2⟩,
    ⟨7,56250249,0x3b9aca003b5986bb3b32b8ad3b30f5213b2fa2783b2ddeeb3b249c4b3b2349a23b2186163b20336c3b1e6fe03b0f71b83b0155563aeaf1a63abe2a453a7aff333a37d42238d6137237d01eae36fb6ba236656951361dc3e9357ecceb350eda7841e1d0bc322850d934290c213f8811d4520609603d912aa33d526ce42c6240693dd617c03f8ea81132712202416372d44fda5b385300471d226c0d2b33cc48563c4d31464a2f91104d1a75dd4167904d3c06b0502f226414384a56b737a89b5035381caf3a095a833ba020e9⟩,
    ⟨2,43081290,0x3b9aca003b67a02b3b4934443b47d2453b46c8c63b4566c73b3e244d3b3d1ace3b3bb8cf3b3aaf503b394d513b2d8c5b3b227c643b2544583b2ad43f3b332c1b3b3b83f63b6774cf3b87fea73ba26a333bb50c473bbdf2863bd1b1633bdf992633e9a2f33e10fe043d16f31f34a8552438534d76328953853cae837c474730e13be7b81734b00bdb34b61b00356096843740316e2b02d16b409669ad469a61044b60a19b4454397d2ebc9dda3b48da0f34e3bdd027ddae502a823eb819d1eff54aa20fc94278fdfd3b8f0362⟩,
    ⟨11,25618542,0x3b9aca0039abbafb38855f063877fdc1386df4cd38609388381a54dc38104be83802eaa337f8e1af37eb80693779c59c370ebb7136f2169736b8cce43662de57360cefcb34485cc332f93a6a31e91c573129323f30cd8920300229e42f72f1a446eb02e35449ee482d617a164a1963853e0b754b3decef6339578c841c764e143c718d42360ac16e38949e47405edc6636375d9435ed1dd64f223688484946683b8c041c43555fa9466cb0ab48f490c83ae27e3d3165d382362571cb399dfb6a423974c234f9d7193bb2313a⟩,
    ⟨5,77524554,0x3b9aca003bd6915f3bfa1cac3bfbba473bfcf07b3bfe8e153c0709823c083fb63c09dd513c0b13853c0cb1203c1a6cc43c27599a3c36ffef3c564c993c853f983cb432963dab76a13e6290b63ef73cdc3f6017493f922b8c40014880404f88292c25a1514016df7936b664172d5dba1f4563295a48c752ad3a2a652c48ced4483ea5e60142363aa74b36f33b2b08ab15321fdb8f397ba4493bab0c014954dc7e4778875a5109cad64e1aed0a529359d8473c4d6540649803413d255e445f39eb39535a3b39f1d1c83ba2b5dd⟩,
    ⟨4,56540760,0x3b9aca003ba931fd3bb1c2d93bb226863bb271473bb2d4f43bb4e0403bb52b023bb58eaf3bb5d9703bb63d1d3bb98c5b3bbca9c23bc5fd8d3bd8a5243bf4a0863c109be93ca3fb103d111c423d69b84f3da836883dc60f793e0848d13e36ebca37ac77081f9b617544ca51153ef94e2e40c310ba401b6f543b8447933b16fecb3bff3c7e40483b333c3a883c25f6ecce30812bd2324103b7377db94549584af64d8277634e1e03d043ec2417457ae6954d80c1384b0958814a43f3b34517300139e56d943c1e8e183b99e333⟩,
    ⟨2,75457941,0x3b9aca003c3e2d3e3c9f537f3ca3bdf63ca70dcf3cab78473cc2a7393cc5f7123cca618a3ccdb1633cd21bda3cf7a4d03d1af88a3d1487983d07a5b33cf452db3ce100043c7b3aa63c2fddf73bf2acf73bc785053bb2e8633b852cdd3b64f82040728df533b78a2c4473fcf23d3bbce03acd37cc4f7cb9a53937d26523fb937a3801256d460510be4cd84ea43f2b6d11376bd1f134b6e3c84cecaa863b75db2c3a6c6b57301b2b383eb57cc5534607ef44878b984a84aa7b4b2338b83551dc9d2b83533e3284d2b93ba9cf67⟩,
    ⟨11,71914077,0x3b9aca003a490f6739803f9639771ede397046543967259c393739d63930614c392740943920680a3917475238c9b1353880ab75388ff1f138ae7ee938dc525e390a25d239fb7f7b3aae38283b3f55c33ba5ae033bd68f903c4304013c8f646e494766464e67a7a136dce29d450adcbc2871562c4efe3c003ddec23b1e541f4a3d85fa5f3248de022eb4a07238b76ae13db013ae3a91316d4c22b877453bea6c3d32039c3f0275d83971dac43289ee463b45ecee327b89d0340d3e22358fcacd29efe55e33fa6dda3bbf1240⟩,
    ⟨3,28556319,0x3b9aca003b1494043ac4c6f13ac126593abe6de73abacd4f3aa7c2303aa509be3aa169263a9eb0b43a9b101c3a7c3b0f3a5f364e3a63cb673a6cf5983a7ab4e23a88742c3ad0db193b0678533b3200be3b50b47d3b5f5e663b7fe7623b96d0dd42cc20e032cf43314b422e0c3289a3d9433e949149cdf5c83d850c2943859a143cfdeef84007ee7333c450a8418325683b737fc7463ba09d2aa4bea8457014ca509b737c2cac52ce282d1396288b773f303f149422fe173f396822c13e6f87ca3c40bfee3c48456d3b978a80⟩,
    ⟨2,33609951,0x3b9aca003c7fca633d07f4223d0e24933d12c8e83d18f95a3d3977ad3d3e1c023d444c733d48f0c83d4f213a3d83bcfd3db540883dab04823d968c763d77d8643d5924523cb76ff23c3fb1aa3bde77713b99e5483b7925353b307b093afd4eeb42b9abae2ee632b3449930eb4304c69239e2d2d14526b54e38e3aa3d25488d2c383b5f2f41f57f9844c63c1932e62e7433d652e62308973948d0c6ee4299dcd73d94847a3f9f7c083d71aafb3df3c73d407d582a4de4aa34415c0aa631d5cd2a29ba285c21ce4dfa3bc8349c⟩,
    ⟨8,30784266,0x3b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003bb923c13bf5d7423c50e4833cabf1c53e8b7bda3fee95f3410eea9841da43ef423b63244312e06143aaa1244805392b4cfcdf66441b4c134e64199d2fef6f433475497c3c07d3ec405f5f4a3d36425b3edfe9d83d0d35e83fde53f1539c04244eedf77c348a3f78495bdeb345b28e393e298fb03773f51627981b5c33551d822d07e54836aea351295143ba3d436c25394740b63b9eb53b⟩,
    ⟨9,27254583,0x3b9aca003b5778a03b2f71c13b2d9ffc3b2c42a93b2a70e53b20e39e3b1f864b3b1db4863b1c57333b1a856f3b0b0e6a3afc80483b0b3db53b28b8903b54f0d93b8129213c6a0d493d1682633da289f33e054be93e3476e13e9d1e373ee6d15a372a827b3122adfc4030842932022ec04aced66341080a153a8352653731caa03b7df876368b77db38b5b38326eb3dc01bfdfe7b239264ed282d2e3d3be6b75a4419c73e38a16aec3ca55da035b706ef30dcd645408c562b479dcb73479acec34316946b3c5706a13b97546a⟩,
    ⟨9,20485077,0x3b9aca003b8b4a1e3b8212d53b81a7983b8157293b80ebec3b7eb8e93b7e687b3b7dfd3e3b7daccf3b7d41923b79b2083b76581c3b80819d3b94d49e3bb351203bd1cda23c725d603ce942f53d49cd3c3d8de34d3dae681c3df68ec73e295e4b36ba191f40d6469e3180066142fbb6473c2804bd3bb7372d369e1b4d2f78717c3d6ad85933dd210d3c441e202e722eef241db5c7266497a53580020e374c2c782c03afbc51ca4d304d9390294e062e4f45921a554258311e3a357f112bbce27c43416f8e3fc1b2b53b85f91a⟩,
    ⟨11,16451994,0x3b9aca003d69ee113e7d4f9f3e89d40e3e9337613e9fbbd03ee173183eead66b3ef75adb3f00be2e3f0d429d3f77a84e3fdbcbc73fed966240112b9940468b6b407beb3c4195060542652eea430e33ad4385678a43be5648443ca7fd44959d05340cb1132d68b7cf33ca29cc2e907bf341aaa05931515dfa3955dec655b556d03dd7733b3abe27d74058389e42387b8c4169bc5b3193684b24d4fbfd220742653ec75221402c3b374b52997f3f3799e136bd341d2eff01ee34f7318b41752be747eb3af942d84ac93b7cfcb5⟩,
    ⟨7,8924826,0x3b9aca003ba54d723bab8dc43babd6823bac0d103bac55ce3badd3b33bae0a413bae52ff3bae898e3baed24c3bb13c9a3bb382893bb33b023bb2abf33bb1d55d3bb0fec73bac949f3ba94fbc3ba6a8363ba4c8f73ba3e4133ba1e8383ba082933a99cafe37aa3c0043c7ee773e3f1d9238c20caa3e84add63b70010d3b485e2e3ecd228e44ed8ae137a4f224517ede955043c0013bc9d0d341357f4855467f02528a595e37d00525417afed83e442270570c65974a43cef93f508a963f71477748299ac63b9aca283b9aca00⟩,
    ⟨3,11897586,0x3b9aca003b799a993b65df473b64f9ac3b644d783b6367dd3b5eb26f3b5e063b3b5d20a03b5c746c3b5b8ed03b53ef2b3b4cc2533b6919e73ba1c90f3bf6cfcb3c4bd6873e0ba4aa3f573eee40647eec4122634c417d152542464fc042d405a43418a8e44bf0a0212b89036d3fbce2b03849ace02c99b9113ba0f8b43b36f1a93bd64501376f8daf405f49753fa293f9434108c13789cbc03930c4fd321a06623be235f24989e8ad3bf760fe40e9f69f42b65ab259437a9e5530453b50aa1ac82deb93113b9ac7de3b9aca00⟩,
    ⟨2,35115435,0x3b9aca003baecf953bbab7393bbb41c13bbba9a63bbc342e3bbf0b753bbf735b3bbffde23bc065c83bc0f04f3bc589ce3bc9de0a3bbf167b3ba9875c3b8930ae3b68da003abe88f53a406a1b39da024a3991c93d396f4aa63922c1c638ecdbf94210fc313d8697093ce5bf1f440ff04a3b0e66dd42d849bc3b3fbb8636bf6cb83bb6870941da552838f14678481c3ed24205b6513de48c223b05181d31d99e3c3682c98c2300b2202b1a21c44207c58d50f2b1da50cedacf52c6ca7b487775d850e614173b24381e3b9aca00⟩,
    ⟨2,72786945,0x3b9aca003cc34f843d739ee83d7ba2833d81a5383d89a8d43db3bbc63db9be7b3dc1c2173dc7c4cb3dcfc8673e13e7133e5403f23e4378cb3e22627c3df0c1063dbf1f903cb9bc233bf82cd83b5b02e33aec2b5b3ab73ade3a41c54739ef0d8241cac78a2ae811973f83286c39586b963556c4274a478fb33bf2969132c64b3b38085e11344a8d5740f5c50c2e4c360b3165394f3b5e50633aa9759c4af12c444c1bf2943ec5e5e2431d4f91386f742733e480b92a7351121fb0e9621fcc6c573970c0733c1bdefc3b9aca00⟩,
    ⟨1,62373426,0x3b9aca003afb07d93a9c0a073a97b8ac3a947ba83a902a4d3a797f2f3a76422b3a71f0d03a6eb3cc3a6a62703a45aeeb3a2324133a2bd0ac3a3d29df3a572fab3a7135773afa42ed3b5fbfee3bb2279f3bec45a23c08078d3c459dcd3c70fccc2e10d5853bcddb7d45815fa339ad197e38d4d1ea32cb6b5e3bdf977744506b5f3b81f9713c85590638bd5ec73677d0f935e4e3b646d7e9862d2ce0e41a4fd2c7351b25043cc0f97b40c1adb04eb4f37d3e32048b3143d0e03aacd5cb2632dd8153c7b9f93c3f83f93b9aca00⟩,
    ⟨1,12266616,0x3b9aca003a304ffb3958c928394efd363947a440393dd84e390a6996390310a038f944ae38f1ebb838e81fc63894da3a38467aa83843c324383e541d38362d92382e0706380319e537e3506137c980fd37b74d0b37ae9b66379b513f378dbbac30c2d1af2f8b4cf846c577d636936e61310c0bc3263fd5843d5fed615428ffc43ef1eaa23bd58be541a504ee36fce3ab2c3573922e6cc588260be7082a8810be48d50c1d44d2ac0e471d418d386d7cc52ea6ed1b427d74ad3bc53a2f34afd8a53585484a3b9ad49e3b9aca00⟩,
    ⟨2,36742122,0x3b9aca003a371f1b3963a4bc395a07e63952d246394935703916be0e390f886e3905eb9838feb5f738f5192238a3640838567d5a3864e0773881a6b038acd00638d7f95c39bb4a873a639ef03aec4c803b4cb15a3b7abb4f3be0e1673c28d0f73400809e467bc571394214253d041f783f445e2a345323ee3c529ed94dee57db3ddede783c69193e374b82c03cd376534797da8f4e7773663029455631fd81d02885c5a139a3946f4a7081e23d580f0c23eac03c34d10caf3be70a1755ecc4c04d5d9ce33b9acbbf3b9aca00⟩,
    ⟨10,20059452,0x3b9aca00391b5921379f23db378ddb9e3780e570376f9d323714e1f03707ebc236f6a38536e9ad5636d8651936457f0f35bb3d2435c9a4e035e674583611ab8c363ce2bf37207cf237c9076e3851e0e838b264b938e07d793946c462398ecb0d3f0219cc3fa7c0ec26ea81444f3f5c1633c75e7734020e16392ba8bf2241cf533a696695387032b72dd8019436f8f55d4bd54b4037dc8b6b30e9bab21d0509f232e66c82362efef33ef080814431eaf93acb5b053119b7e539dcb2e835a212fa3f8f488c3b9ad2e03b9aca00⟩,
    ⟨6,24180150,0x3b9aca003b9703513b94c4873b94aa673b9496cf3b947cae3b93f3843b93dfec3b93c5cb3b93b2333b9398133b92b9ff3b91e8fc3b9b5da03bae46e93bcaa4d63be702c43c7c68e93ceb0a6d3d44de873d8438d53da27ae33de59d723e14e4a84509ea7b50f9669438aad0ae37e47b313c551a623556618e3c9481e33e5d265c3d01e99f398dd9503d35cbba3a22f5c6496c00f94e76d72545f427693e166a9233ce4ac3296cff592eb9c0fd312f75d950095280487d6bab5adaf07737be951a3fec59193b9ad6ee3b9aca00⟩,
    ⟨10,38113401,0x3b9aca003cc626a73d7826643d803da73d864f193d8e665b3db8e07a3dbef1ec3dc7092f3dcd1aa13dd531e43e19f79c3e5ab1b23e750de93ea9c6563ef8dafa3f47ef9e40e86d64421cd77d4317438443c7e08c441c3ad544d76325455b303730f3b2f33f2febba4bb99a5738377b031e644d41306d65503c11bd5d41ef6e273c9945ac42c2d1ad3f242d4948f7eee551c75ef24f8813e732563d833c623da228a58a8c38423b5c3740ce4d3fbf1d032d712dc842d1b2df38e7000947a834683d6df0b93b9aceaa3b9aca00⟩,
    ⟨1,18584691,0x3b9aca003c375d973c9477133c98b26a3c9bdeec3ca01a433cb651cc3cb97e4d3cbdb9a43cc0e6263cc5217d3ce919e13d0af49a3d20682c3d4b4f513d8baa073dcc04be3f1ef3914019eef440e5b8e14175726841ba176f4252659742bda7723f7791a7462c332a443ef5073c7d187a4440511249af042f3cff21212564b7663ee70cd7438599313ece86933db918d14884e7864fbe281f2a763c7a2835b5ef332c821d2b3ca74630cbba85399f4ccc472dc69b44f9415537c6b2063bd477f35205ba5b3b9e3dfc3b9aca00⟩,
    ⟨8,10159470,0x3b9aca003b0da5e93ab9b9f73ab5e96c3ab30d043aaf3c793a9b359f3a9859373a9488ac3a91ac433a8ddbb83a6d6f1a3a4eeac23a5d69a13a7a675e3aa5e3fb3ad160973bb668583c6001873ce9b6cb3d4ad5a03d7938693de023973e289df1425a1c5e2f530df54688180e34a9108736a1410030d5d9a339f789ad2e6287e03df8849c414ad11244da8528459004f53fb075ed4645d6e24bf1a73e630ba3f04536341b3adf78744779d1913c544bb54ac069c941ca47b93d7c4f1438dcb6da48c85a053b9cc8fd3b9aca00⟩,
    ⟨3,43558755,0x3b9aca003b8bea6c3b8312753b82ab8d3b825e5f3b81f7773b7fdb333b7f8e053b7f271c3b7ed9ee3b7e73063b7b084f3b77d10c3b83e3263b9c07593bc03da53be473f23ca32b853d3065b03da311a23df3f14d3e1a919f3e7045543eac9fd43796752a3f9af2932c7fdcbb4192d4cb446949ba52aa04143abd678b36e97a153a70ac4d35a04a6d371903c031a1a8e546eb17292ff65de9286cb46d4924e9134fffaf044b7d3b5844821975434914b24389d19d443f598c511ea2794019fb302ce4ed383b977e6b3b9aca00⟩,
    ⟨1,68463078,0x3b9aca003a8c585439eb8a5c39e43b2e39debfcc39d7709d39b110eb39ab958839a4465a399ecaf839977bc939595ac1391ee1503921b94039276920392ff0f0393878bf396566283986ab0639a1ae6d39b4bb9b39bdd50139d2055c39e03d0c35ecc3c1336dfcf43699a3723a2c53c2350d701a30de77203dd39c74504c6cab3947dc9a39f9d2b03f8fc77834a822ed2e7ac64429b3435c38f6fbb23fa2d6973c5052be5028db084b9f53055268992e3e6c42d135ccbee823db46a1296e9e53317ab1cb3b9acde83b9aca00⟩,
    ⟨7,66393756,0x3b9aca003d40cbff3e3bb86e3e4720443e4fae253e5b15fc3e96f7223e9f85033eaaecd93eb37aba3ebee2903f1fd52f3f7b13e33f7d3ed53f8194b93f88158f3f8e96643fb0d6863fca33623fdecb5c3fed517e3ff441514003a56d400e7c2627c79f6844e711093c86a25239df501c38afd5144f3cc25f3dfd17a550fd519d366ac3dd31166a743ae9c8e84af9afa4380c6e554de1624142336c95292fab92305651273288a4b544c6363547af768f4f630dd241ab5d32343b13e037cb75e147566da93b9acd103b9aca00⟩,
    ⟨2,40413537,0x3b9aca003c82c23c3d0cafc73d12f4c23d17a87e3d1ded793d3ed79d3d438b593d49d0543d4e84103d54c90a3d8a135d3dbc3b323da7d67c3d7f0d103d41deee3d04b0cb3bc2798f3ad3df3d3a12227b39897fb739483d7138b7726438517ad6444ad8792f1dabfb47233c7f3f6e1b68432291b4460f3fc33b42aca62d5d651e3b62863946df058144f317ca3a50682b3265f6d743d0bf69405ea392309688863131321c25d722b941a81d163ac510684e3a00d54f650d63597b1e4f3dcac1824049a8a43b9ae4733b9aca00⟩,
    ⟨3,46437501,0x3b9aca003d6db8f53e835bcc3e8ffa793e99717b3ea610273ee851323ef1c8343efe66e03f07dde23f147c8e3f7fc14a3fe4b6af3feca6743ffc85fd4014554a402c249840a98a86410666354151cc004186f8d841a05e8041d8b80d420066e43025316e39eead43345182e13dd08c4a3db97a8737c068fe3f6c543624862e95351939743b6027d34835209d3f6bbb1f3bbaf9ce2cd0023d4757f44639aa2c3b3af4a3a94ac5cbdc50d8079e52fc809d4dd682744d2c4306480f5c2440f465ac315706223b9ad31b3b9aca00⟩,
    ⟨4,11108952,0x3b9aca003c2fa4ea3c8827153c8c2cff3c8f316f3c93375a3ca8566a3cab5ada3caf60c53cb265353cb66b1f3cd89d6a3cf8ccbf3cdb9ae73ca137383c49a1b13bf20c2a3a24c57438cf317e37b9d7fd36f63d3f3698d0f335c988ab35378f7445be4e6f3561140a3d5e51a43f7b2cf32d335d732b579c9539028e811f4344b138ed25c03d407f4e403a4560374706e02e3eef6f37b2d86f37b82f704b19c33344fce73d2e9ccacc379e72432489e1593642a0d24db235fa4a51f8e5489145064084e1023b3de36d3b9aca00⟩,
    ⟨11,26970987,0x3b9aca003ea77e8b4077b28b408ccc2e409c9f6840b1b90b41207fa2413052dc41456c7f41553fb9416a595c421db34442c6805b42b29263428ab673424eec8b421322a340d83f893fef12813f31bdcd3eac369d3e6c70503ddef0563d7b4a7e39be00c62b1045bf39a8cc0936f7d65148cc29e82d4b1a4a37725d945975c23c40a0f5e845271e9d41fddf8c537e8be344bf72c83ffc26083a2fd5501f7525f035b3ecf641e44d8946b7412f3e3828773f2a79ec41839adf3efe79c23f39657a39229be73ba2f8eb3b9aca00⟩,
    ⟨2,24456684,0x3b9aca003c97d0613d2e42e03d3519883d3a3a873d4111303d64f8253d6a19243d70efcc3d7610cb3d7ce7743db7080e3dedbd533dd8bdbf3daebe973d6fbfdb3d30c11f3be4fafd3aef4cb93a27d0bb399b205c3957ee8238c2d7e73859da033bd099bb35951cf6481074e4391309d23146bfa5437371da3a5e0965358f07ce3afa6fca3baea6bb388c35222a57a9422e6ac13b389124f74a57c1ef251565de498f869655b64a7544b529712bf73cae2bfe777d3436c3e630f24b552ce08c13326971803bd0122f3b9aca00⟩,
    ⟨3,1176483,0x3b9aca003839fd933637c937362069be360ee22435f782ab357ccd72356b45d83553e65f35425ec5352aff4c346453cc33a9580733e463f2345a7bc8350b9f8835bcc3493961b2c73c148b023e457c393fd118de408e0bce423146d143588267446d97ec4aef192126c233e5490a3e4a3e06eecc450a0c30365b8cd662d3183f35395698393f15d63640ef2a48a991cf3912b53031bdcb9e2eb55a0e419388cf3df170d741e6184142cd96563ca7174e467205323c40d4f63d92daa23ff1802042c7071d3b9aed4e3b9aca00⟩,
    ⟨4,42073956,0x3b9aca003997ded83865b3e33857c935384d5933383f6e8537f65e7337ebee7037de03c237d393c037c5a912374f5e4a36e008da36e7221936f55498370aa055371fec133790149337e3225e38269236385621c4386cd8f5389f3f6938c2bda5385d3fd8469ba3353bebd2fe384ee6fd381e90474d78e4803ec634885f294da541f7b7ea3b4d19ae334bbba341e3af32424d4afa313300283dcadcec425cbdfd483818913d603dba41bbd9f64f2ddd5842156dc23e7797da22511ee5337054af328ea9db3bf7d6ce3b9aca00⟩,
    ⟨6,2505273,0x3b9aca003ba6f7833bae352b3bae896c3baec89e3baf1ce03bb0d7393bb1166a3bb16aac3bb1a9de3bb1fe1f3bb4ca4f3bb76c5d3baaddcf3b91c0b33b6c15083b46695e3a80036639ed191b3975ced53921ad5038f97ebd38a0576538618e9f3656008928cc631e41a74ed84125b6c73678ea0c32076bc03cecfa1837cce25b3b127ead3e7a8825386934dc3e99281b31929ced3cc948f22af6e190430012cf3d89e7c354ce48853043037b2d0acb4d335c432025e927c123fb29de47e6eb572b283b873b8a55eb3b9aca00⟩,
    ⟨1,55387020,0x3b9aca003b43edf13b1048813b0def873b0c2ccc3b09d3d33afd80b53afbbdfa3af965003af7a2453af5494c3ae155033ace8d373ad0d7163ad56ad33adc486f3ae3260b3b074eca3b2215773b37d33b3b47288f3b4e7b573b5ebb043b6a2c5e3526b41537ce03253a7e2fa43ba59d513711eb8c2f4e873538b0ffa54884937e3b94a22f3c2cdb453eda697b3806aaf92aca49c53dad7be337b18d9c3df6d094516f0d83512dac0d43781d2c3a2be2123b38424544d915f139ed2408122e6f6b3de6ce973c70037a3b9aca00⟩,
    ⟨1,34901655,0x3b9aca003b725d7c3b5a54503b593ca03b586adb3b57532b3b5196cc3b50c5083b4fad573b4edb933b4dc3e23b447a853b3bbd013b3570853b28d78d3b15f2193b030ca53a9f87633a55d5513a19feb739efcb1139dba31e39aeea7a398f6c0d4034f7f43af24d8f50bce16738dcd6d7399a32e13d1846473f0023282d824cf239c5b3823e89f4e83aeeff73519bab1441d9c33241303aa438769c823334d35935e385f42936210525978b6030d8b1d631acb6644b4997a3549c49ff4b0e89c241002e6b3b6ce3fe3b9aca00⟩,
    ⟨5,24406905,0x3b9aca003b4926ff3b189c903b1667ba3b14c0193b128b423b06f5dc3b054e3b3b0319653b0171c43aff3ced3aec7bce3adad51a3ae33faf3af414d83b0d54963b2694543bab8eb43c0e074c3c5dfbd03c965f813cb14e2a3ced0fb03d1724974a818f033575b59632f5199348281d39367604c131e22f4e3b6d03a62e2659b23ad7c6513eba24b32cb58b6a32e5d839468702a8478ad4ee3233e0753c85be3b25ed09d321e32b912c7a02aa37e2be963388489a39909b4254556dd83e0b4a54359d57ff3b93536c3b9aca00⟩,
    ⟨6,14739006,0x3b9aca003bc384b43bdbbc5d3bdcd62a3bdda9853bdec3523be48ac93be55e233be677f13be74b4b3be865183bf1c06b3bfa8ed73bfdc5df3c0433ee3c0dd9053c177e1c3c4a49fc3c6fe76f3c8e72383ca3fc853cae46373cc519ba3cd52ce034a52c3a336737ba424d708f452111a921cc2e3927a26a603ba6934f3b7aced13db9188d441132653e2798633d076a8e23c467b13dcfa57030246dbe4edc240b3dc91f194052c27840d1ab923306c5883cce134b205b0eff3d039b7237e06e3e2de9ca343b9abc503b9aca00⟩,
    ⟨3,19033248,0x3b9aca003d86799d3eaad4323eb81e223ec215953ecf5f853f1523ae3f1f1b223f2c65113f365c853f43a6743fb49ae8401eea64401d4cc8401a1191401538bf40105fec3ff6d8ec3fe3f1b73fd498723fc9c5463fc499bb3fb9211e3fb10d1431ed66a82e7f14ca3d7e48713d37cf153ded4d004057296a35d840f31c91bd294317548a3d3ef84f41a1de39493560df415cae9d45051eb33e75104c38709907478b09a63ecf6a52471ebc27440e70b533c0c00538819f314af5786759662a3f2bdc0b113b1f97b73b9aca00⟩,
    ⟨8,4872351,0x3b9aca003bf2deb03c273e043c299f713c2b68823c2dc9ef3c3a49693c3c127a3c3e73e73c403cf83c429e653c56da803c69e5e43c90be843cde6fc33d52f9a23dc78382402d489141f3c8ab4364d2994469179444e5666045f9353546bb705430390cf22b0ce7e35469e94b3112d0f1316fd1164e790f133d9baa1f55f3d6833cac625e3e98c1fd468e9e4f289f6b0a3d55940d2a3433383fba36593ef95bdb36c87b49399bbfed4297e5b53a94ff0a3b1eed11444061bd39d596222ff9abae368a5b263b9adaf93b9aca00⟩,
    ⟨8,22601586,0x3b9aca003c8906ae3d16ae383d1d1e903d21f2d23d2863293d4a30f63d4f05383d5575903d5a49d13d60ba293d9775133dcaf7d13da4e2a13d58b8403ce678af3c74391e3a1a83f0385cf26e36f3292335f40193357a242b346bc0ee33ad56fc347b5a46388b56fa256908d03f2d3dba3e540d8e4248415a3b98dec53b9b8f263b1620ec3b0a3b2b3b2af59b3b57e86d320e58f33acc4b962fa03a1d20551f8a3ab9e40f452982cf4de186fd48dfa05f5557867245b0e0ce418fe9722a0cba9248ef281b3b9b34d53b9aca00⟩,
    ⟨5,6108852,0x3b9aca003dfa5ae93f639c503f7408033f8058ca3f90c47d3fe6f9ea3ff34ab04003b6644010072a402072dd40ac0651412f63ec4111a68c40d62bcd407cf3ae4023bb8f3e4dd8423cf1e3ca3bd75cbd3b101b233ab0f05739ddc964394916862128baa24fe161382fcc7f76264a9f8729e3c0ae46518a3b390a0331500152f23acc76323a91f89b3aeca82f2f27a9753bef7ca53f1355ee44ab5ceb4531e90747d0b58c45a60b8f4c65a9f5398999e3361e68553a2e02a93b28ef1e35a49aaa37fade793b9aebc93b9aca00⟩,
    ⟨6,22337946,0x3b9aca003bfe226e3c39346b3c3be3c73c3de74d3c4096aa3c4eaf523c50b2d83c5362353c5565ba3c5815173c6ee7ad3c8462953c8b0d073c9861eb3cac61423cc060983d29b2713d77afdc3db703193de3ac4a3df900ea3e2854af3e49a8e9356afda72c6137d24707bd124ca798982a2afe49288d49d13ca071ad38858fd23ce402af3f654642390a999c29c957d933e2ed8c33cfac603369569b45b40d6356320a9f4bc42ccb3876e5ef3c001db92f1af5cc2a307647403f138f324acd243c0813cb3b9af87a3b9aca00⟩,
    ⟨10,12621906,0x3b9aca003e3e83d63fd04c473fe28f913ff0420a400285554062669e4070191640825c6140900eda40a25224413d8e2241cfa87a41ad8f4741695ce141031148409cc5af3e8204563cf310b43baf21503acaabad3a5d8e3d396b74ed38c0f6ed2b5aa70d41f826c23b99e73931d073083141d9f43dc28c5b40662711517804cf40419a0e4ac7806046dcfa8c4801f8004d370b7847837e994fae94e0269e45d5314be53340080ce33f965d363a2a5b6e37a2ae0534e20c8733600b18373aa2064eed0aff3b9de6573b9aca00⟩,
    ⟨5,12143208,0x3b9aca003c26e2a03c7a2f8a3c7df8da3c80cfd63c8499273c987a0d3c9b51093c9f1a5a3ca1f1563ca5baa63cc5e9d23ce434563ce4edd03ce660c33ce88d2f3ceab99c3cf62c1c3cfea62b3d05882d3d0a62dc3d0cb4613d11d9403d1578a03f32250a30081819471e278c4fedccf437d7c57233f7e7b43dbce9c52dd172ac3a6b9d2d3cc4283d34826b3a308757ab487e82933a6654e13bf7e1f22b4e40724930ec01357939bd31eb3cd02d477f3624b0b7a9329ca65925fd74763c1a8a354f3db6353b9bb6e63b9aca00⟩,
    ⟨10,147528,0x3b9aca003dd6e7693f2b14923f3a8afd3f4623cd3f559a373fa6c7e73fb260b73fc1d7223fcd6ff13fdce65c406054e640dc083b40b1c9b2405d4ca13fde91073f5fd56d3cc45fca3ad61dbf3944cbac3829c24c37a293ca3676a49935a36bee33b46ecf3bf500cb3e041bf6315e80fd41cae1d549888cc042e24cb75989145241b70793424244303ecff88338cff1df3078564d3f000acd5115283e3022c9dc3c82533b59dc067d47db79e42fcd315837e538863e644eb43725c69838342d8f429404cc3b9b3d553b9aca00⟩,
    ⟨8,3460494,0x3b9aca003b8cca9f3b8477f73b84171e3b83ce7b3b836da23b81712e3b81288b3b80c7b23b807f0f3b801e363b7ce7003b79e0373b875af73ba250783bcac0b93bf330fa3cc82ad83d65e0a13de5eec43e403ecc3e6b61333ecb15883f0e7b4a39dd11f645a16eed3d76c11847d396f241036ff44036ab833b9ac5584f694d013cabc2693f1eed0632c465b425ae4a3f48c897923a9e61db42ec1b863eb5b6723812990823ef48e53126188831ae5ee32896d1b423003d4d3782d893326946892e16153f3b9b193e3b9aca00⟩,
    ⟨9,6183339,0x3b9aca003bc34d173bdb63ae3bdc7bfb3bdd4e353bde66813be426143be4f84e3be6109a3be6e2d43be7fb213bf149ad3bfa0c133be4878e3bb97e853b78f0f63b38636839e468cf38e8a724381c3c36378c1123374735e136ae6f653642d8cd3d67f4412b439ccf2ca507283fc5b6ea54d349ed53ab1bf03b9ab090481540a63f814d9e3b74b8d246abd12c2e2680482a7cbad925bc8334408f502c3ca4ce303dafb3eb426438ac41a661f13c1587753b36d1d232dd9e8f39fa79712ff462692ca285a03b9b42613b9aca00⟩,
    ⟨9,13502604,0x3b9aca003b4a0f433b1a0eef3b17e05f3b163d743b140ee43b089a733b06f7873b04c8f83b03260c3b00f77d3aee6bb93adcf73d3af8272b3b2e87083b8016d23bd1a69d3d7f35843ebd4cb43fbf940b4075bb9440ccbb5b418dc2dd4215b2844575cc5145af2ccd41ea35b63d3054d43137a4c3390f2f70411ed4c84f5c005d3fe0f11e3ea97ecb3c1ea6dd416cb3fc50364ac945da79024c548cec385ec7342f62eed927ed5194430a726d27adf2e22ec9a89c35adb3f62ad222452925553a421194353b9ac6283b9aca00⟩,
    ⟨7,25032960,0x3b9aca003b3cd0b53b04f05e3b02662c3b007e863afdf4533af09eca3aeeb7243aec2cf23aea454c3ae7bb1a3ad2246d3abdd2d93ad90cd13b0f80c03b612ea73bb2dc8e3d610a093e9f96a73fa23d584058a82040afc805417116ca41f938a03714799039f69b8c4b2ca45a3689f9d541977a624755a56e39e33c4343515c9d3a72f5793a64df4c3feef6d1404d92c94d0001755851166d3e4390a1443877f146cda3d3336d09c83aab77d04bef27f353dbe7134d3a0c1d47b79bfc44b3abd62f97f54d3b9ac31d3b9aca00⟩,
    ⟨12,27835824,0x3b9938123b4336bf3b60520a3b61a4bc3b62a2c23b63f5743b6ae79a3b6de5c03b71e3493b74e16f3b78def83b9aca0035d39fcc33ac43fa2f5d8c5528e778dd227165660069edd03b1c219b3f67e4c53ba85d1b3c0961563b9c58a33bcdd4083b5cea813b1e69da3bb9919c3b9fb07a3b87f63b3b90df983b9ac01c3c3170043b9224063b9698383b98c4c33b9aba063ba01dcb3b98b3123b8871243b7be3623b82e5d13ba0ce7a3b987a1e3b942dfa3b953dba3b9e90d23b989e483ba110ad3b998c623b9ac9ff3b9aca00⟩,
    ⟨8,11466120,0x3bffd09341a081c33d713a683d40889f3d1c03473ceb517d3bebac193be69df73bdfe0753bdad2543bd414d23b9aca0037f53d7938295e2138919f72392e016b39ca63643d0200fa39f098443d17802029cba9604df400bd3c86a93041942c6c3be65c3348eb35bb3a786ce73d42d3cf33ebf0673cec641d3b97ac36459491e23c1c35a73cb9c8503d54ca73389382262612714d28005bf73efe6bcc35d8420e2f69c7592f84d8493ddbd9e957cae10e4eb4d997375fa2a444846d053a997db73b540ae13b9acbfe3b9aca00⟩,
    ⟨4,32862198,0x3c3e8fb8373bd14f3810abc3381a589a38219a3b382b4712385e12793891ddf138d6ed3d390ab8b5394fc8003b9aca003af512a63b1aa8e23b65d55a3bd6980f3c475ac33e993a1239d5badd3b69db113e87f02844173755301be93b2b1414ba43908e0639f3369537ac52fd382c4f9542d2b41a35ec510e3b9acea01533ed403a6fc1e03b3e5e803bcf9e64474aa8d93ec321533b4bc9c63a8a39ff36b6b1e73ca2b0ca34ce1bfb31a9ec842d90d0f6300f36314bb664c240438a45483fb0cb4c5f0dad3b9ad22a3b9aca00⟩,
    ⟨7,2104254,0x3b4e34753b0f9e9e3b350f613b36c30d3b3809cd3b39bd793b42acbf3b482e933b4f86583b55082d3b5c5ff23b9aca003b8cdbc73b9755fb3bac4a633bcbb9003beb279c3c90b26e3a2f8be3382b740d3f7d49373b0b976b3df20aba375bdc6239acc2874392f6712fc04ecd417132ad420c3bc438ea94683be031c837c3c9513c0a312d3c9baf383ae368f03cc59e5751081369446378de3cf6fb3a341bb5584c8941215352343033a22a07530704e0596e65983b1f3c2c49a17a334207ba923908beff3b9ac8ac3b9aca00⟩,
    ⟨3,1114824,0x3bb92b5c3b7853543a0a814b39f9e07939ed67dc39dcc70a39857abc39a6cfb039d340f639f495ea3a2107303b9aca003ebf5fa23e814ccb3e05271e3d4aee9a3c90b61638bbf2d6406fe5cf35f60e483ae52a54361bdba8493345483dd9d3314113901d223fb108445b2c3537f8543743d8854539db9ecd39072381266411333a53f68e3fa896de3e7442a340b5e94d4dbff02239a7ab97436c8bd439186e8741ecaa892f32e50e3608618138752924234ba542226a18cb3c74f486350318463e3cfa9c3b9accb83b9aca00⟩,
    ⟨4,123741,0x3bf4d2e63c4ec38a3e6c7fac3e851f7f3e97975d3eb037303f317e443eff4f7e3ebc66763e8a37b03e474ea83c0e91e439ef01f039fdfc913a1bf1d43a48e1b83a75d19c3b627cc33bbb91864234c4453e74141e3cb588ea306cd0193813ff383e64d7132b76b8943a2cce414280fc2d624203eb3df265f13ab83b692fa82e803b73080f3e6c80903de565a7361011a153752bdc437b89a0495858bf44938f3e3ebb434e30a74d563905c19f3c589dc43e7fc6382d799377391d5fb4324f15ae39e206a43b9ac8d03b9aca00⟩,
    ⟨5,2606178,0x3c8c082f3aaafbc737f3173937d3759037bbbc51379c1aa736f609ee374c577837bf69853815b7103888c91d3c5ae28f3ce5a1ca3cdd60ce3cccded73cb41be53c9b58f23c18efd234b76077393347112b5541ef509fd8003701c2e02e3a79f2329eb390567b3a5d3124f1a637bb3e6b3c0f6ef23f6cba9b3a6f6c234e560a493c68d2a43fa1f68e3de5a68c3b6a5ad235c92fca39670e22441b2a114af36a3346c40ec938392f245011391035ddb0b74961737e412497854187929a33d594783c1833bc3b9aca953b9aca00⟩,
    ⟨2,6480729,0x3c4e4f044576186c34b3ca3333f0c6a5335e83fa329b806c2e9badc12f6b9f853080e1e03150d3a3326615fe3b9aca003fd951e53fbe29563f87d8373f365e8a3ee4e4dc3d37ca6c43c497823fbef94d3ec75bca3ea9932b35cd37d130f11ffd4ddc70aa32214dbd33d349464776d8733284f3d14b89de0339a07ead23d335ed3a6aef733ceaee563b1c80ca387d73803aa65fb34899623442a3b0fa398cdae73fc9422637bb1c5733ea0ba84b70380f3e7355424c02fae447c299304fa45f8d32b096ba3b9acf993b9aca00⟩,
    ⟨9,5940465,0x3c4a915f3dcfe65f37d80e4b37929bbf375e85d53719134935ac79e7360b5ee93689e59536e8ca97376751443b9aca003c33d7003c4b7a5e3c7ac1193cc1ab313d08954a3e7e10dd367d93f2382f61143cf370f24f6d785f505690243f82090f3bf1983c46395eed5449db662d626385327884d34067597e3e2b5d3249380cdb3d397c733c69ffa03ca38cb23c00553f342e4d0f431f9aa633e4c4d93aff8a733b5eaccd3a392ff03aa479d2354b5f2519f17eb940b6ece83c48a633403fb35b39d9a07f3b9ac8cc3b9aca00⟩,
    ⟨9,3287637,0x3b8a7f183b03646b39bb41d739ac578a39a127d139923d843943ef7239695d1b399b44a739c0b25039f299db3b9aca003ad4bcf63ad72b273adc07883ae352193aea9cab3b11034439e8b3dc3c29914e4378c50c4c957419405497e146e0ffaa3ce7bca053bf820342f0c47d47c9a6cc2a2f93372a7f50c63d2bba60440494c93c4f62d93f6eba7544ef2c0c395e428448712bea3d0097b746a5ca282ef9062a2839b344358e38c03868c9704a7ebe1c3aaeefe0307e4e752ede90ad35b391d333789bb63b9ac5ce3b9aca00⟩,
    ⟨11,2080680,0x3ec74ebd362fc45d3450962c343ace42342a78513414b06633a256d53421de0834cbe7a1354b6ed335f5786c3b9aca00380470f537fce10e37edc14137d7118d37c061d93748e69d386dc02c3c0eb1483da313f63eba9d6f365e4f0c3816e5603579315c516e09043b3efd8b3c2c94863e0e535d40e5c7c53cd5fb16228e767f3c5ade943725c55636c43d2c3bfc68af2c02d8b7441454634ab7e8122c81293439b1ca5a2ee8413e3228a3b24199d70334fccc1337bf9295351e0231383a19061ca1b2143b9abdab3b9aca00⟩,
    ⟨12,9406362,0x38c0d06f38736f453902a462390926cc390e089b39148b053936b7b2395cf8d7398ffa5d39b63b8239e93d093b9aca003c6fb1c63c71bc0e3c75d09e3c7bef763c820e4e3ca24a583c6ddfaf3b9d1bcd434931f43bbd71f83cc1aea63d89c6453939eec63789a6d83bc941e32081f43a2ece4e93448de4903aa99c6041313f0e3bd2e65240b390a9477849773b9d76a22ad06f18355086093dee29c632f70ca128deb82b32044eb326682f512269d008303ac3314695174b3b32e88f3fc7bd6d33681fae3b9ac2693b9aca00⟩,
    ⟨5,11372034,0x3abf92ec3c4a409e3a30888a3a1817713a05c29f39ed5187396cffc8398fdc6c39be57f039e134943a0fb0183b9aca004038be9f3fe28cd93f36294e3e3393fc3d30feab37df1f763ddbfd933bda0de2393d6a8e40687aee3d92d32f2eb695f02bb7a56f4188286536e8eee2317110c9367cc1ce3dde34f93adb626445054e603b1cf24d3c9ed2fa3ad563102ed42dbf2f3d022d47e48f184510acb83e6fb42133ad7fc123515dcb39ff35414a72c5c451fa5151473cae7940993d57356482c654c219083b9ad4303b9aca00⟩,
    ⟨0,598194,0x3c1025c04408841140d9000440b3ee604098212640730f823fb072e83f6f185a3f17f4f13ed69a623e7f76fa3b9aca003f9d56303fd23082403be52540da741a4179030f44bc16183f6a06bc3c7563a3341aab1f46370ad83ee5ab4941fb3524490b43e443ad40232ef075cb3889f58d4fdd02ed46b6c4633dad20022fa93d2f3c5951fa3b9186c73c02dc9a3be310a53c4b6ef0432ccec33ae642c5484e81dc34ce148632d122863fb5319d522aa67248dd99fb40f2b1eb3b5e9e941ca3a0a63c2b8cb93b9ac7b93b9aca00⟩,
    ⟨4,11318187,0x3acec8c1393c7a89366ed3c5364e34eb3635bdc736151eec3569dcf235ccebc33650ff8436b40e55373822163b9aca003b06d7773b019a4a3af71fef3ae768673ad7b0df3a84ea453d47dce33d9d2df438f9516e33397d74341f5064437f012d4171bc7c3df161e840de18744dc2271040ed1e8d4166fc213de6b5b35223295c3c8ae0923ab6a04b3b06add5419599363d4894713d28d21637b975fe30727bb3372a9c4945c7ef435223f6793670868e29a671792ffa93171f930819303a2f2230ab060b3b9acca73b9aca00⟩,
    ⟨7,20612748,0x3d8385de3e9e2b453c38411f3c1c59633c076b963beb83da3b5903403b5d1fac3b629ae73b66b7533b6c328d3b9aca003ccbd5ef3d4f6b353e5695c13fe15593416c1564498b18b53d34f20630b8d3363db768024bc5b5e63612a43147b9c65f35bdbc0754c06f553e1d44c742addf41341fc8993e3a8a023907ddbf522110283a7ace2f3b9870713c0a8125422119473ba29e3e3efd48f44689156d42d78ca034f2af2d3da9530939a680f43cb231b653e93d58478821624eaa1e5f3c5e2e8e45b584d33b9acd853b9aca00⟩,
    ⟨3,13512372,0x3bd7e2043bb8cbd839e7262339d1fbb239c21bdd39acf16c393dd29b3963a21139960c0439bbdb7b39ee456e3b9aca003520642335a5b91136b062ed384061b839d06082420b04ce428b0cb036ed08823c686314385314e3456625ff440bb2663062c6d723ceb5974520bddc43123e6736a37c62308034383580a78921062b98387166343cfd60fb3e6d0e8b30d014972db7e6682e8dbe2a4387e0e338711eca3326b505323f3a6f4ea6cbc34e51a78c3db78b2438ea226d3b379b863646bbe63be9be283b9ace8e3b9aca00⟩,
    ⟨7,4711134,0x3b0535443ace1ad63b74044a3b7b8ee73b8136dc3b88c1793bb0592f3baf003c3bad344d3babdb5b3baa0f6c3b9aca003b62438d3b3a429f3aea40c23a723df839fa3b2d37822c7a3a4bcb333f2683c7458ed7283538b53039572a7d2a3c2af03917f41a3ff7888d21bfa1b14d0dd2f33aa52667388e6a483c66528b35ebfdda3b13a57c38f6a4673b8161bd3f60c3f04435905d41f495063935030e290fde013750ce014007c30752ac22864d5ab9254b572a9b3808f58346c9dad82f40cb52307992513b9ac22b3b9aca00⟩,
    ⟨1,1387164,0x39ec4e9e3a749cbf3d1ecd3d3d3dcf713d5511183d74134d3e16dedf3def1d913dba1bd43d925a863d5d58c93b9aca00393b84b9392a3b413907a85138d3cbe9389fef82378ecd1b3504c6fa448d4ebe40a0744033c4b9b039b8e680437bc0d72da10a6736d2ac3d402fead43785fd743424ed2e2dc9fb56392f99384fc5759c399fe9c636b24f033b77e9b14df12a4a23ecb3b82846ffee35f242cd45aadf2f4bc02e8e4bf639bb3bc5ceb53612ae4f40a0d8c42db084f135ce4f50375755f63355a60a3b9ac4963b9aca00⟩,
    ⟨8,12390507,0x3b7fae0f3c8958f43aa928b73a9355123a82f6553a6d22b039fa8b8a3a148f713a373f513a5143383a73f3173b9aca00395d10033969021d3980e65139a4bca039c892ee3a8550f140eeff393d9262642ff4b1883a67a09939727bd24334c3ed3d9aa9e83572558641e9b84121dd0dfe4781b26c408403fd3c0c922540a945953b60101c3b6fc2ac3b7b967a29cf452f1f57b43d271fd2673d16c4be35cfc4482dc2546b2cbfe2553ed16743404c2ad843a2266049db54bf3e4f0f3a35103482351c3fc03b9ac4533b9aca00⟩,
    ⟨11,41290248,0x3bceae93394280d037d437f837c391c037b7151537a66edd374f06353793c27237ef681838342455388fc9fb3b9aca00371960b436f6601136b05eca36475ce135de5af733b550e532d2accb3c33e45d3c02767f5901f3ca4f323b414eb740f82d7d075546a8a42e523318f8329699702b51899e3f8918d23c6b8f0f312d089d3bf6aed43b01827b3a8cb89741f6abf7389a2d274053078240aeca0e3f1add1438392a183553e79d2f56d31d33b552723f78cbd4414d32273d8273bb3af40dda369baa673b9acafd3b9aca00⟩,
    ⟨7,13403109,0x3bef10a63c2588323be3b11a3be0b2f63bde745b3bdb76373bcbbffa3bc8b09a3bc49c1b3bc18cbb3bbd783c3b9aca003bb532c13bad16863b9cde113b8489613b6c34b13aec10463b3cb96f3a76d7d8405302fe3c2ba7f13a02b4002f2187f12f25be9d45a80e80328ed47c439cbd6d39bbf40e3ee64c043b9b523040ae280e3af28a34354ad9723c9604903ff9c58f4d10f46245fe27193f671c2636bfc6182d0ab71f535189a94d6a19f34cd640634f46427f48211d6d496d49504c86354c3e2797923b9acc493b9aca00⟩,
    ⟨2,22786344,0x3bd1bb5938f5301540b7538841119af64155508941af97f743898ef8430aa2a84261679441e27b44413940303b9aca003c063e773c3f594c3cb18ef63d5cdf743e082ff3418e717d38d856a73662edb535f03c6e36e350a532204bc537d10df43478b64b4b3685be32af40d13b91dcab3c5e889e2bdbd5f43b9ba05a538f341a3dce37f732e4d0d93070434a3b33596f53ae7c3b2f01692029fe9e052fe3503332980e523b8204a0401ee0bf3bb8193741e9dedb2c181c3a336d7e024a094f983e92636a3b9ac18c3b9aca00⟩,
    ⟨8,9097056,0x3b9b70073c2c53813b3200f83b26a0213b1e177f3b12b6a73ad6fa3b3ae337373af388883affc5843b1016d43b9aca003b006d8e3b1f41153b5ce8223bb962b73c15dd4b3dfceb693b7eea373bada97c4270033d41cf9fa8406efba03f5145dd451bc1505e0561c139c371bb3d2d53c53db918bc4066a8313b9adfd33dd41f223c949a6f34783c5932f9056c37a08adf36f7c5e9350551743ac7c30436ae0a4c3a20abe92525d4f43b8c7437304aeb67300779bb26398879278b9ba34b4d3a273d9cdeac3b9accfa3b9aca00⟩,
    ⟨12,4329153,0x3bd649f241a64e8d4076d9d040690eb0405eb6584050eb38400880d13fc1a5643f632b7d3f1c50103ebdd6293b9aca003c2239b33c044de73bc8764f3b6eb2eb3b14ef88393c2ebe3b7598953dcfa8612e5d4fad42bb4a403bc32ad738b277483b3b2dba41e904424fef37124a6705c1399e4ce032a23f333b9a8a343191073339d08b562acad03f336600f24008b1d93bdfe370449dc73e37d51c2b54f35177490cf3734edcfef037f91db6447f82904008e0362f74f01850c8a89440441bfb3cddbbb03b9aca6a3b9aca00⟩,
    ⟨1,28057311,0x3c81abe93c58d0e53aed0f9f3adc86d63ad0203f3abf97763a68c9573a7be9623a9569703aa8897a3ac209883b9aca003eebfde83ed398f83ea2cf183e59a0473e1071773c8f03713bde3fd3378c8b923fafaf80341807e93da2b5843f9ae3803f8769233ab5f58b4c5e5b843c9f1b913a77eee73f9025ff3b9a63c72d465dfe3d4e178e48acc50a4406121042256f194992b534507a21493db93f9b2d0a5c2a21ed65e02529e8352ea162913b89ac0341e6c870334b78f741a74d3f44ab0f054a3df42f3b9acd5e3b9aca00⟩,
    ⟨4,22156395,0x3d77129e3ea4ebd8430955b8433c71cd4362c6de4395e2f444a236664411bfa04351214242c0aa7b42000c1e3b9aca003d8d4c453dbf08bb3e2281a73eb7b7083f4cec6a425ec14a39da60813c79bc0641cd559f4145d2053609e819235e8ebf3d958eae3a0dd09b36abf0bc39c8dc13303e40eb3852fadd3b9ad1d518fca384397915b53aaf553c3e37ee3b3773cee42f8180d94360c9053ae0a13131271bcd359caa4b38737d0b41601af731e7b2413243157435ca719f3a1e205e52b979bf48864cf43b9ac9843b9aca00⟩,
    ⟨8,1667226,0x3ab25e8f424f274037658ab836e68f3d368752a136085726336daee333f08095349eed823521bf3435d02c213b9aca003bf3e5653beae36b3bd8df773bbdd9893ba2d39a3b14812b4305cb4a43f55072460aa2de3e1c14ee37d6213f35263b48347db75f372eb69a4564f7bc47db65aa34c85a0345f3a3813b9acc48571bcbda3cdf005a3c8998153bb212753ebd24944959fcd53babfa273fed37f53c95a44d3f6356de477444103afcec5f35986bc93875c4993a6c2d9d286c0c3a21c36cf7263175203b9ac9b33b9aca00⟩,
    ⟨3,5387892,0x3b4c2c2f3b6565133d0302f63d15cff53d23e9b43d36b6b33d996aec3d7980dd3d4ef3743d2f09663d047bfc3b9aca003916cca2394aa06139b247e03a4dc31d3ae93e5b3e1c1cc13ef216ee3a9403e44d22f0f81f4c1bf137fc86bc48dec14f35f7fb8d536867ff3013b10037f71797477bb68c3492337c3b9ade3b4e6b0d8c3a3b17353c7aa59c3acd0dff4451950744e060bb3de1cd003f99d0ed3ca8cc3d321a6b0f3b2b39414b415f9c4e55a7ed3bd52a6637eaef2b3d6100ae40fca8013fcc0bc63b9acb303b9aca00⟩,
    ⟨11,5133963,0x3c1f2dd1370c147338651f3f3874ce483880918f3890409838e29789390e1ab039481ee53973a20c39ada6413b9aca002fb3c3f53109696c33b4b45a37b5a4c03bb6952550cc984c38d6a2fc3bc6507f3b29a6d84b925beb4c9d28253ac5810c3ac1a22a4d48b8c8347b69c7492f5e59341ac451415b695d3b9acfb91f43a81a3a1bfa66398e75a23c9579cf3595c4883c62127f3e1436b142b504e352eadb6836526e3b3b5a4f0544ab044d3e5bb7bd4633fc5a372b74103b844e3435541a133e1a43673b9ad0b63b9aca00⟩,
    ⟨5,348657,0x3c2285b83b5489c43a4fece83a4414523a3b31e23a2f594d39f1283b3a0bc2573a2f3a7d3a49d4993a6d4cbf3b9aca0037f540fe383747fe38bb55fd39816afd3a477ffc3e5abb603d8a00993bb450eb39e45b7c3c1d72e95598b5ae3951a9103e78ace74e0dac872a5cfb9a3ce2898a17a73f164127bab13b9ac48b43e405783d7a8d903febe479366ea3a33d514e014256ccd53fedb3183e1942704c8f438343fe73e9315b68593ba9f0132f74405b3b44705234b6ac1b3e59527c38b3cbc939493c1f3b9acaac3b9aca00⟩,
    ⟨10,16005306,0x3aa02e2733c1fe4b352856593538a02b3544d7893555215b35aaa4ea359220a03571703e3558ebf435383b923422604e3708a5ce36dbe3b636825f8535fc193b3575d2f232b2a50a30b16f5b3ae0fa4838cd0a182b9c215532c38ad5471ccb483d2659c7430e23082c1649d747d9235e4aa1d0f73a9bfe40383651cc1e379f4b38cc2386398b81ff37aa10d0353d3ba93119b83a38ba5c5f4464748133c97abd4454090c2cbb4e6d3724f16d472bd8a346890a234052f91f3571a5e138757b602ddd894e3b9ac0c33b9aca00⟩,
    ⟨5,4735491,0x3b35be093d1489033e990fb43eaab8bd3eb7f7833ec9a08b3f2657f53f0de26e3eed45bb3ed4d0343eb433813d9eff8b3eeee2823eb2a3003e3a23fc3d8565763cd0a6f13918bb85304f0e9f3c9f5c99438b39ab411652cf3b7a8af946cc2bb94ab0022b29fd48bf33f02e5b3f82f207499f8ab43790ce5c3d755d8325b0c15238e32acc3b4adc7536f74460380239db3e7d0f5b365ff90639a2dbf91cc23cc534344f1b3f62880629ee52d7333223793b1cb2f244733fae49219f503f84aedd459068523b9acf9b3b9aca00⟩,
    ⟨2,13480188,0x3b5524d43ac3d12f39a72864399a37fd399083b13983934a393fa53139338163392351a639172dd83906fe1b387d68533f9260053f548a223ed8de5d3e1f5cb53d65db0d3994dadc3a3b08143a6b02184822a1393f168bc54160a31538f6753243f367db2e7b17273f5f7fe53624abf1409fbdb14911821f3a961307329adefa3ac5e60c3b9a6b47455187413b32ad252690fbd832d42fb23cb6801d4e55d1fa40e233fd3afcf40c516f007c35f443ac47ba776d3704d1b2368851422b65ceb31fdc81b53b9ab7bb3b9aca00⟩,
    ⟨0,22547154,0x3c712e9f49fc830f4037401c3fc58e863f7049553efe97be3ca9b3673c98c4d13c82315d3c7142c73c5aaf543b9aca003d7148363dcc59183e827adc3f93ad8240a4e0274643b7b34bc9c15744c10b783845587542f1999543c256ac4b33fcdf459c4db347417f603df5cb8d3ec23bf6419e113e44407a563fd2e1c727bf3ae33d29eb7d37e8e1f232a1520448fdf94b3eac74d73cf3b4f24343356c54d5db2d3c98a83a2a4176fa39675e214b96c96345245fa639f67a273384b92936bed47e3961b2b73b9abf8c3b9aca00⟩,
    ⟨3,19538811,0x3b5eccef3b6471843c061fcc3c0d792c3c12fc353c1a55953c40eacf3c3688c23c28b0b13c1e4ea43c1076933b9aca003ada50143ae73b503b0111c83b27d37c3b4e952f3c1ab37c34b97e4841f4ecb036721ddf413719b634ca5ab835a3e7ce40e5bcbd5645ff624427cbf230ca872942ecb81d45306b8a41d8472358fe6df5397e6df23b986cb838873b9041e9d30e41defc1f37efb2a441401f653bf7430625605033374d2e5c337604bc3b3c01b42bc6ac4b2adf11a231cc68dc3a48d67a3c12c15e3b9ac87f3b9aca00⟩,
    ⟨10,16829199,0x3d002270429900cc3b75dd013b22cfbe3ae485cb3a91788838dd72e6390948583943ba44396f8fb639aa01a33b9aca003b9cfb4d3bc7a4e93c1cf8203c9cf4f43d1cf1c73fbf0332491ab6404711c93f2fb0ec6344987bfd45ee15bb43723536385a66f034f8708d49f2d98e301b50cb380c543c4411f88c3fb4ca8d59027b033e53635f3e690eb0459ef92746d142664eb5ab3e3ccc2eb13b68858545ebc1ef3c1119872d7980db362e97643b87cab52b94539335972b1e3be62b32356aac2b4769fdab3b9acf4a3b9aca00⟩,
    ⟨3,33069090,0x3b61c48b3b6d9b343c03ae2b3c0a807c3c0f9e393c16708a3c3a40b33c3049483c22ff643c1907f83c0bbe143b9aca003adb9b7c3ae961093b04ec243b2e3ccd3b578d753c312531350665ca41076f703a9c55613d2b79c0393070de3aeb7d523bbe028f45a6271d354e8ced4b1f33fb3c709cb74497f15c4187702d51c4ff0e39a38fad3d7aed0f43e71dff40ada255280e10bf2867578c2ef7f6f53e20909344d3a5004dde203945764be84c3abb1b545fd0c33bc726eb41de077d3f85d2133c4e9f303b9acb663b9aca00⟩,
    ⟨2,7859700,0x3b3d3f133d990de03112f384308138233013eb9a2f8230392c85187a2d3ce4812e31f48a2ee9c0912fded09b3801d8ea3c79624f3c81f3883c9315fa3cacc9a63cc67d513d4dda3e362847e13331dee84134f6b23c834da338b11e323bf2db844660bf382e32aa424a870f37315f2a1438e4960948561c4c3b0667661cb2fed739d760503bbc969b406777684220c255315125253fea36b54122478e4a93c8d33c1cbfe6423829203c70632741b912194a3dea203739918e3d56214f27bc0c8c2bac13813b9ac7483b9aca00⟩,
    ⟨12,4130571,0x3b6fc3173726670736c673fd36c2177d36bed21d36ba759c36a38ffa3700b5b9377ce80e37da0dcd385640213c75ebef3aafb5893ac1b96b3ae5c12f3b1bccd63b51d87c3c6e7c3e3acfb2823bb198e746bbb1583d23fa403dce98b93f129fb5426ceca93557a83e2c3c7f043762f7ea3f6bfd4c4e82c4893b9ee23942ef39bd3b72f0a83b0a69673cbb168a399ed5a52fdb092f3669c42735117f3323804ca41f4bc2a93c5f6e2943c8bbf8283c53cf2d6d908b2dc809d23660181545a04a0c356383f03b9acd473b9aca00⟩,
    ⟨8,1099224,0x3bb2c783350e32b44640aa334708c6e8479edc6f4866f9234c818fd64b24676c4952dc3547f5b3cb4624289436af093d3b178fed3af0e1853aa384b53a2f797d39bb6e45375844402dbfb16736b9e76f3e0e731a2fcfa3ec418f7ce13e57c2a431c2cbcc30180f3f310e070b3f5c91cf3f6ee6062b40605c3a35a7ea1bcad8353949b2fc3ae3946c351f6b4b4014c20143d2ba3e4c643037373ed5394c32b665402f144f34e89b1d44c45b9a420b291734c5a281452240a63ccc890144a1b5a13d7f43e43b9ac3043b9aca00⟩,
    ⟨12,1293456,0x3bba358a3eeb645b3f455dfc3f4974f83f4c86353f509d313f6615da3f1ebeab3ebf9fc23e7848923e1929a93af0a2e93c5204293c436dfa3c26419c3bfa7f0f3bcebc833ae8446a3d289b223c25478746d4fd983d44da7d3c5f3d8439d49d4232b1894d453a391a4bf1de633733af692922e59a323a308f3b3c5840364111ad3b32bef03c8f26263ba11f8745421cb62d419c6a2f7dded93e98505a4eacd13e358f7f5c3174d88e3a7de30323d1a3d528395ffe478080034a289ab74948bcab35eb1d5e3b9ac4373b9aca00⟩,
    ⟨9,21640197,0x3b3aaece3b3a56363fbf0b003ff39edb401b0dbf404fa1994163a9d540e6c35440403aa83fc354273f1ccb7a399541c33c6f07f93c27ff463b99ede13ac4d3c939efb9b1358d637736534c373871e5573b452e563b90caee38537fb6434fb47d3b77bcda298f83a24835c2d12bf0d04c418428b14c159fe23cb416622e35346d3c64f8103afb7f1839dcb2003d68b8d5363ae2b939b7637e2eeb1284557ea29848122fc43bc2dfd83e255f2f3851edfd3a60c67c457cda034cf6521e4540c8ec546824193b9ad21c3b9aca00⟩,
    ⟨0,16441608,0x3adb43ad2e4deb7234c5eff9351135ff3549aa843594f08a3720202a3702397f36da5b4736bc749c369496633541b58039a3e0303952315338aed39a37b9c70536c4ba6f31ba22d23361471233b12f762f0d9727359de2753e92cfab324a85292ffa75f02c59c1bf42436a1d34e70fe42bfdb67335ab14f23b18b1254dd047653923ed1a38e69e3f35ab49653f81fdd035d13393389b74ca30bc85fd2ec63b313a8b9683463d46f73fa4a2353c773d3326d05f97335ae88b5415fca0451445a83faccedd3b9ad12a3b9aca00⟩,
    ⟨12,11922678,0x3b44e52b33f7234e37c2125e37ee3482380f4e1c383b70403923237b3985d2033a0965633a6c13eb3aefa74a3f4e0bf93c7ea0e23cac15ce3d06ffa73d8f5e6b3e17bd3040e5f4913e0b43d43956283b3b03e7af2d9621bc382711d43d004d7f3aeec2f032f0f4d232dd535a3364bf393f4af6c34ae7839e3b6826284651523a3a12e2103c7e50993fe3c5ef3305bbe93875441638432ba5373e936f248e263b25c429bd31fefdcb330495bc3962dd902e5b885a2f6f3949424567281cc4ecad38a536a03b9ac89b3b9aca00⟩,
    ⟨5,11001975,0x3b321a5d3bf1d79c3d3346fc3d41e3513d4cd8923d5b74e83da829aa3d7cbc6b3d42d56c3d17682e3cdd812f3af155bb3c954ec13c8d05383c7c72253c6395883c4ab8ec3bc7c8a43d6fbae338c38dd13f550f41372c069b451f8f35448e057a3f4fa02734511dbf3d2c72a941868923261228ea43108d633af8a5c93516ef0b3becb5ae3c76645b3d08fea23b72a35044526d2154bd563f3615219d4127c2e32d6d285036413dc92d732d83242f467c2b58a87b3ca9063d25997f5b307999ac41f8d5b23b9ac9e53b9aca00⟩,
    ⟨11,873324,0x3c1612283658d31b37b4509e37c41c2437cff4c937dfc04f3832acce38e4273d39d0ca7b3a8244e93b6ee828434a53b8392951e2390dd14938d6d01738844e4b3831cc80367f430c3a7978de41f24a0d3a66da45434e099134a6a8dd407983d743d2a76f44a7add7415c37634455646d39674a0140a26e093a2ee00624e6baf43c766ebe36fc7c4e331ec72f308ccf2f396bc0b9405970a84d132f28561245a53ebfd19f3abdd7bd4691176d4358c1d74de141413b5f91252c020b9b49f2194d2cd2c3563b9ace513b9aca00⟩,
    ⟨10,5557122,0x3cbe292540b5b13d3b42215e3b02b21a3ad31ea73a93af633946a73c396be968399d96f939c2d92539f486b53b9aca00429f407942d1f9f043376cdd43cf99404467c5a4478937f546046c2b3c293df13c58b3333ddc6824364fac67319627ac3d05cc834241ff9034ffc67e35954c694fa1837e452959443c9101265eefda733da8bcb73f732ae045125e5b35b2d1d232aeb64743d347933a3b167e2916c3964122f1954603a8fa32896880346a441032b82add33ac191d3e522245421eac7146748b853b9ad0013b9aca00⟩,
    ⟨11,5283957,0x3c284d30367f9a7e3810ac693822e768383093a73842cea638a2846138d208bb391163de3940e8373980435a3b9aca003193f64132690eb634133f9f369288fe3911d25c4638bb2b348b69b73a16b66d3d5146203e4df108363c5498471e27ec4d0596334a45fd7b3d721e3a4b3e32c6361c987943c8812e39f9740d1d2080d13c26c80836e7763c3503ba1837e9938c34b0c5b34429164f45022a6b3b18c8314236a18e3fe4c6433930d6a4516e741b38b2fdca3ff447d837c43fef2797be193889be503b9acedf3b9aca00⟩,
    ⟨3,10131633,0x3beca2763c4f27373b38dfdc3b2c39b53b22bd183b1616f13ad3aea43ae0205a3af0b7f73afd29ac3b0dc14a3b9aca003979a79c39af515a3a1aa4d63abba2113b5c9f4b3eac7fa13d0c34fb39fba7613df755593fabb9e63e5e8bdc353cd581312b056836d50b733d59f0df3d4f29dc415f4c3f4cf599a13de4343a1e22ad9c384605d83c53ef0b3944f6d030fbe8e3406693d943dcb19d397390753e7d7ee75028870843d999ab41f0b13d2b4cbccc28b7f3c7451a21464fb7078f4ae5d1973a88db533b9ac9ae3b9aca00⟩,
    ⟨0,32054040,0x3c3de1c44729bb0e3f66f5ac3f0ca6e23ec8ebca3e6e9d003c947f5a3c84e4043c7014e83c6079923c4baa753b9aca003f1a97ae3f7af683403bb42e415cd0ae427ded2d487094574336620742a123143f2260543ee6f3613788fb4b47e84d023cb1efb2479911d1411d9e8b4528330b47b7f84b38e6c3813c15acf42b81df6a3b948dc9375034693ab6e7c63af0d71f370cb60043a4276b4341ccda4901db274b3b61f548d43e0b43d9ad433fa493124225a0a93f5643a537c56b262817315a1c90b4283b9aa6a63b9aca00⟩,
    ⟨1,13818540,0x3bdbdb5d3bc881993b209b6c3b18f9b03b1340623b0b9ea63ae38d8a3aef01513afe465b3b09ba233b18ff2c3b9aca003cb345693caa9c323c9949c43c7f4e1e3c6552793bdc7a783a36bd3d38eb124a34866742477306b34589bec03343f7595472ce4a35c369f31d9499bb430083893e70ffae4a7f71a33c588f7938f65ab93a0d18a934a2b9d6371dd4863dd42a1f44730c17371c4d5b4a0e23a7567d82d93c578afb3ba4f0e73c861f6d3d2ce5c43507be553614aed735b4ce8d3cccaaa530bb98783b9ac4ee3b9aca00⟩,
    ⟨2,11317626,0x3b763a383d9fd0613cea522c3ce212413cdbe2513cd3a2653ca852d33c977a463c8104343c702ba73c59b5953b9aca003deeced73dc402a93d6e6a4e3cee05c43c6da13b39c96d9a3fcd17ab3efa038d3fc18e2936f9ef8b37c0596d355711fd3dde830b2fa3254c5636a7cf35547a7a3c10b47d420fec523b65797b317954293c9ba22f45fc96894629fee740f3f82e2c07bb973944c78a2e51cb1d2a6e6ae425d6bd7441b6470c44fa2aff3f36a118336f14204dba4ccf4a8f1a9c3a7f8ce648e2d7713b9ae7303b9aca00⟩,
    ⟨0,37535364,0x3c5d968c48d07b473fdb7d7b3f7343663f2517d73ebcddc23c99acd43c89bea73c7481153c6492e83c4f55563b9aca00404aea8340a8d9ac4164b7fe427e8579439852f549647c1740d67f623c705ffe3a8eebce43996d93435c798f4d5398c44348b3054a98db33346b7516490e56184dcb308a3f3d0e8c3f4fef7027d01d133e2305bd3f43dc81475ab5164433d7623e498eb4418fefde4c3b7b514d3f2b4a3d096a73395448962f55a12f3ef50edf393dba713ee3ae823bcde8e32965db1e42d61a4c3b9ac4ee3b9aca00⟩,
    ⟨3,4161543,0x3b5e606a3b5902113c01ede93c099b8a3c0f5dc33c170b643c3f5af23c3511e33c275b243c1d12153c0f5b563b9aca0043b98662434ecadb427953ce4139213a3ff8eea639628ef03a7655d73b8d4cbe23e0c42d371f4e2f3c9234a64f86557a3c4c5f3f490abe562bd540253d14d95a414c305a320223d642c3156061359c3e41db939b39c783fb3370b591406ec43b3be787923ac5586737775af0399b14813455e22440e8708c393ee5f13e64ce3a415c80e243b799d032dbe0423c2d3e0642e2d9673b9aca283b9aca00⟩,
    ⟨4,29416278,0x3ca220ca3e2043423a3fe2f73a12c75039f0f29439c3d6ed38d705c439034208393e3d0d396a795039a574563b9aca002d4808202e06293d2f826b7631bccecc33f732233fb33d4f3c75d6fc3bd8cf4b4ccfe3ff388214c93eefa86d2debab673f1fd7a4316cd5a337cc6d6f423fffae4727763e353c881c37bfe40d19bec6f8381b59f33b1d2a004aeb48bd3dbadc0437c5f84c3d50bc5043491d2035c9f4c3457972823046c2aa2d53712f328bc9f334b3ebdc3e3039f345e0cd9744e088c24913c1363b9acf063b9aca00⟩,
    ⟨5,3259653,0x3bc25d403b664dda3b2b8c4b3b28e0953b26dfce3b2434193b162ea23b1e78583b29854a3b31cf003b3cdbf33b9aca003bfca0093bf80dfc3beee9e23be133bb3bd37d933b8b46c53c72ebcb3b9344473823d8b83a832cd13d133d36424eb6203a1f5ab93d6b0a1f50af4fd4377e2ee81c8a752537c256943b414e713f5f65733b9a602d370dcec72f6fbdee3a0af94e3c1e33663db7e407422b5d4e3dd5d93c3e4b4abb360d623a22837be8321530b62bb00cea34f4d1f428ec715041b95bf14eafbbae3b9acf3a3b9aca00⟩,
    ⟨7,17568525,0x3a098373392db26d3df034be3e2797c13e5122043e8885083fab4cdb3f6a44ad3f138f1b3ed286ed3e7bd15b3b9aca0040adf0db406224e63fca8cfb3ee7291b3e03c53c39562eb237c14aae3d60d59c4a08fd22317ff4c540610cb1243a565f4508f59033524349228f6e6c46d52ebb3f05a18b30caaa973e327a7c28942f3a3dea1d343a318b8d2e63dc503924956c3a9ca5c5386581c12d0303a62ba1f7f3382f061b48a5d3e6330b37673632f34436570839307b996c3e86c8323ea43f1833370a823b9acc173b9aca00⟩,
    ⟨8,10859268,0x3beff6d436322a08382915fa383ff2283851174a3867f37838dff769390ba4923945e0ca39718df339abca2a3b9aca00426687a842228cf2419a978640cea7644002b7423bd0a46c33a19db13a223e1245e8fe2b26d45b2d3d2489062da2c24b3a840e8c46c84c662e85eec240ce03163160418c2ad68bf33941aefd216a96da39d0ba17356faa7f366a875d464f92e53cd0f5f637dfdfa42e0ce6f53081a576436ffb473d5dd0754c08dd063ed1cac130f332b735ac7af64038b0cb4919362243b05d0e3b9ace563b9aca00⟩,
    ⟨12,3663087,0x3bd6295240a147983d513d8e3d2ab1763d0dc8643ce73c4d3c1cdcd03c14bba33c09e4bc3c01c38f3bf6eca93b9aca0039153f9838ba9f5e38055ee936f57e3b35e59d8c304db9f53a0ea2fa3bf069fa3c3043a73eee7fae3d443fb73d00d3b63fe8afd542eb20b83b46cf8a55dae0a03b568e4d27f2c8a53d8cc75f344f300b3ce848fc3ba4bc494010bb7d3c6e0cd646f0a81f42f4c40e37dea2e84c3f01814d72394b5300d53536f023b94cd68bc74682234244291697449eb56d2ce8d3383c08f6db3b9ac2963b9aca00⟩,
    ⟨8,8364834,0x3b6acf1f3e0767653d3fe40b3d36d2703d30053b3d26f3a03cf757303ce18e5d3cc482993caeb9c63c91ae023b9aca0038cb7e4738ce0a0938d3218e38dac4d538e2681c390aa1e83ddfd9b73c7351da43db14c347ed4da73a67e81c335424a0362553724b6213e23514dd064f43012126a4c9a5436d7d9c3ccb479846d779b33c6a50083c5ae7953b798dba3a45c56f53b810c242b07f3d3a1a2aa929f5b5b4387a5db54cf170d23de6d1c13a8cbd023c3b113f33f4bcc142abf5ac2a81c94f2c5aed553b9abeb33b9aca00⟩,
    ⟨4,49185537,0x3b4390773f1d11db3bc71d1c3ba04c2b3b832f763b5c5e843a9095913a65478a3a2b8a2a3a003c2339c67ec337dbb51939f26bbf39d65c0e399e3cab394a0d9638f5de82373a802846947a4c3a758b9e3d6f3515253f6af543b661d756f4ba9536e269f142e8755e3b2359513932b1992f4ddf8d3f99f5dd3ce33e92560603af3eb56c3a3965d7b838528c523e42d83735deebda383e957c3421b1dd364755723eb528fa4ae52d504326bdca4c52ad5b4043d0b14453f45430cb293e2f5c13b13ee222b23b9ad0613b9aca00⟩,
    ⟨0,8247642,0x3be88bff41742e303e3d4d3e3e17e5ee3dfbd8713dd671203d1212b83d0c433a3d0483e73cfeb4683cf6f5153cb51ad33c427ddc3c5f18083c984c5f3cee1ae23d43e9643f07d3af3e8c3c473e23f0774a705ac43bff9a42414397bd495517f73856a2f145ac5e863e77a5be3e7a910a39f255fa32f834853b8d5cac33c755b63b94997c4099cd4c410004613adb2bcb41b59c8a42ad6f4f3be58b2c44be14ff511c551e4288a8ae2d9c785831dcfc662e1067be2f1f2c162174ed7c569bc4c13cb2c2c53b9ac80f3b9aca00⟩,
    ⟨3,21013263,0x3c266a683ce60c0d3a8477613a68c2133a53fa193a3844cc39a6ccf439ba1d6c39d3de0d39e72e853a00ef253adbd4783a88876a3afa51013bdde42e3d3340f23e889db6458e75373249bf44332a74ee3ce8d55451eef0fd312916b1286738e53db8e30a2da8a4483a68310138ba6a0c3ac8579f43e75ede3e5037fa1f06563e36523d423eadd24e4215bffa33fc258541fe0bbb3c2b929f3e2bb744414b7dfa3e12449047213a432b3aabc135021770325b07e7344a3d384a2db1a3482fec2f362343013b9ac7b13b9aca00⟩,
    ⟨10,34034658,0x3a5358a2389cd3c63aa9c2553ac19ea13ad383da3aeb60263b68a4b73b2774503ad0891d3a8f58b73a386d8337559e4f3b54dfcd3a9c5918392b4bae3701b78f34d8236f29749fdc3e0e5d543b8bd4e14a0bb354381f7ea3327305323bc02e0d3c4ef1a144dd8db53969d46b48d8331b2f1458082d2ca53339d5a0b11903dfcd36c629df3401333935fc79843c09a6eb3c842b01359d45252a9718af40c0362735ec314a40206a0041e5248c4ad199394711607d3365b3a43f60fc143ad1288c348a83983b9ac8783b9aca00⟩,
    ⟨8,14284803,0x3af3cc6e2d788b4738b82e2a393b12a8399d3e073a2022863ccf521f3cf719dd3d2c24313d53ebef3d88f6423f4bce053c4f97bd3bd8a2923aeab83b3985d8ba3820f93830c97126309be81935c4c24235cd46b4347d6033461ee2f83e0ae4063e199bde472ce43c3465792c3c32aa533fcf2d992d5aaf253ae284e52029533839e556123543dc583647903b457a4abb4857b4823e53b03b367982843d20981d456d650b400398ca4083dbc1291532a02996ed0028c4065b46a807f33ffb974540b976ed3b9ac5e33b9aca00⟩,
    ⟨6,12281451,0x3bc2b05d3ef9d6e43d2a4d9a3d153bb93d056e513cf05c703c81be963c7d9ed63c781f2c3c73ff6c3c6e7fc23c3fc29b3bcbc4f83bdecfb13c04e5223c3e054c3c7725773da40211302b09bd3d6ce41f416635d85330a4be3391741b25c470e22db187c1485a5177402cf1c1364769423d70470a38e424ab3c3996cd403151603b34a65d3b9116d23dfc45c93a3c11b84afeaa2452c2d3d9407d60433ffef3153ff8c9ff3d95964b38c2b5513a8e19a83eaa947b542e5aec46c1acb4473f7b5a45c8e3343b9adc9f3b9aca00⟩,
    ⟨7,7379202,0x3e54560e3dd23d4137cddbaf3787d740375353ec370d4f7d359db834361be42d36c41ece37424ac737ea85693d8077c43c28c22e3cc5a5273dff6b183fd6140241acbcec4b5b8bdf386fe26c2a6cdd643e8d54f94a1d6ab52e297c8b3b31d4632dc74c9f3dc112d24e63afde373b9f9e3b08e7774b6bcded3cff2d1b4eeab59e39bfb8cb3bf4bc603d185a193d82cd4533f230fb3b84151e4647f321555106512c4c08e7382286403fe7bc043f515f913c9771c53f94a4c538ec0fc540c1df0a4915772c3b9ace8b3b9aca00⟩,
    ⟨1,48077478,0x3eaede863d884ad03653df743600091e35c1285e356d520933b52cc73443b1743501b7b035903c5d364e42993c9d77973b7b7ce33c1d92a13d61be1e3f47ff59412e40944b2f31ba53ca52162bd4118637edab5e3e7f98d93b87f3a332d1899e4841e89d41d3afb94109642b3d339dd74198a5f54ed96dbd39e5297a2347ba4a3da471154514ddbc420545e742a6a32148c53f204721facb427e65073da1c98735367fea372907e32ccd2291390cb4e23b97a55842e9701347469c8941cd171b3828940e3b9ac75b3b9aca00⟩,
    ⟨5,19382268,0x39fb9d833bcaa3e63fa5f9183fd2da0f3ff482c8402163be410d00cd40bf706b4058053e400a74dc3fa309af3c33faaf3c73c82d3c36de203bbd0a053b064bdd3a4f8db5368d1bae4a2bb8d8404a5a483e51c43e1dd555323f34e0354f5da8494cbd1a002f6401173d3c103a43ba90e04288dd8e333b90cd39eaac062a9e40403bec27d03c22ab323d6bfc3638f410073ed0c02d3dbd61fd3277108231228d1133287af5358cafa13de64b1b295d22fb364a09433799c1e045f61f544a9cff223bb1c1c13b9acdfb3b9aca00⟩,
    ⟨2,999285,0x3bb529b9415f62873c4caaca3c11a2703be55c2d3baa53d33a7467fa3a57cb803a31a5883a15090e39eee31538aaa05839afd61c3a0cb2fc3ac66cbc3bdd035d3cf399fd42aed56b36e16bba37a0efea36b21782566256b830fbf12f255c7ee24888760e33304f02406b01f0364b5f623946c3ae459f28763b1fb8262b16e95a39734e8f3c30dd8e3ebd3d5b3cda732f37a34e783b44fa4e3c4f7d6b45d676343c87526f3cc9ecdd3bd5560236108dc742085d272ec0ee333a5031661c0ff5cb3663740f3b9ac4573b9aca00⟩,
    ⟨2,11132997,0x3b2af6a339a5213d35fc600835d1cb9d35b1dc4d358747e134a7bcaf34f939a03565e03735b75d28362403be39bf8bbf48f3a82d47f41f4c45f50d8a42f672e73ff7d844303265933f981ecd331053cb34522bd23f3193ab3ce16c8434c13eaa448bc3df3662de19449ff2bc3725484e3c582ed9482ef5013add41cd21cd98cd39ef4c913d498b933433c69a3fb4e7d92c023d8739c75c9643583ae93ed8b2283f8bbf3d34ecfe41385aadf93274c75640166c814f2923bb3c4d3e6b1ce9e99433f8a2073b9acf213b9aca00⟩,
    ⟨2,18565137,0x3bc4978f3c44f9be3da259043db23a703dbe23813dce04ed3e2164633e040ff33ddcf4b33dbfa0443d9885043c4c1d6639954de1399e8c0039b1083d39ccc29839e87cf43a7a85a33e923b193e54dae430a0d477331377d439ddf4333ffa1f0d3e77fa2f3bdae4113c757cf32dc5a5693ba6143e38359bb53be8e7d943e2cdbb3c18878939c2e3813aea9e4f2cc1c57f44a053243f2733dc392074303e4a438a3e73b8222b75256732915f4a431967363a4020d023e30020231d35591d64725e4a2da59f3b9ac6093b9aca00⟩,
    ⟨4,20564343,0x3c5889d1409152a343998b2a43bcd38d43d749d843fa923b44b3ce4444497e2143bbbdf243516dce42c3ad9f3e0ecc0f3941d5a939a43b123a6905e43b90361f3cb7665b42ca0f0a4044f65145b77613341ea88e41775993389492ac3abdfa8b3dcefc352b0f882f3c2dbe3837e7e71d41077b07320b58f539e2e6271df46ee3384958df3ba8a78d476d310f3f5151e42d75555b410baa383d7a47bb3f16847d3cfd87b530ce6154397d1fa8414ae67d308f347a4776d3f53c4e66ac583228f34a4d27fd3b9ac9513b9aca00⟩,
    ⟨10,5653329,0x3c8b682143c2098e44a6ffe344b1682c44b9366444c39ead44fa42304488f6d843f1e7b943809c6142e98d423de58cb73e1019243dacb0143ce5ddf43bbba2c53a916795346eb86744f2440e42f6095a3ac6438d46d8357745ed61d93f31a602433e80682ed4e8e34915f68429588e02476b944a48dd47813d37f9965abda89e3f0298b13d971e0c4465583a3863ac0d3106ccfb3aca00013fe380ef3cac1f7844024fc3477b6ce840c4e0e2474d6f23341f1055416c7eb33cf97aa445eb4a52464ac9473b9aceac3b9aca00⟩,
    ⟨5,18005091,0x3bc52f083aeb06333a34475d3a2bf8df3a25be003a1d6f8239f1d36c3a07b1643a24d95a3a3ab7523a57df483b4fb2f1397cc4d83992436039bd406f39fdbc063a3e379d3b91d3963bfa6b8f38ffd44e36e2d12242546caa3c82a65230cbcd5832da843045ee8e1035a70270330889923fd2d9333bfa328d3c92a2704637adf03d800e503f3446ca3e9879903d57332e2dfee65844556465471736264280d9955391741f54cdee6556b64b5342f6e5da3446d3b14e8371433f598600382f51d336a6b36a3b9ac4ec3b9aca00⟩,
    ⟨7,4276302,0x3c8a68073e540b533dd49e563dced3903dca7b7c3dc4b0b63da648283d95ef923d8024203d6fcb8a3d5a00183ca0becd3e6f6f4f3e2f51ed3daf17283ceebf023c2e66db3839636545e0dfdf44ac5c6239e1c48f4737786b34e2d8f635e8022e2030d5384a2fac932a38b0c73ed447b9345db9d644a208523d399ad85290320d3c79e2da3817f8bb3cc6ed83389690902996be613039b39d4ac3b97a2d5d38592e7cfd1c334afc193d14208d37bb63b03d3a56163bc92cae3ab047e13a14bcf43cf60fac3b9ac9053b9aca00⟩,
    ⟨10,6033003,0x3c22b21a4019f04c40b5149a40bc21e340c16bda40c8792440ed7ee540ad63514057e9374017cda43fc253893cebc5ab3d64cb8a3d2138ec3c9a13b03bcf5bd63b04a3fc36d8fdd64139186f401b35363ba690224034fa3e424d1bf24279d568456b094f3ce2b43432104f8f3aac76694175ac5a3b3e3e093c6319f44c39c4873e2809d63fb8e54f40c63da94aff793a519ec9804e994029379f6adb2d66005326c6bc932d9f40bf32bae04d2964743e393de2112897b0903e9a7c6a423d004e3b74242f3b9abd293b9aca00⟩,
    ⟨8,10730709,0x3b59d7843bd8650c37ca52ec379b238e3777c007374890a83650d7f8368ed60b36e17e24371f7c37377224503a30b9263b4560f93b8c155e3c197e293ced9b5a3dc1b88a421edacd41c8061f369c1f513140f01a414d83a33d6fba1a541ee5e841e24cd636f377a04b55b9f02cf5666a39efeeaf454cf1a03c46c5454b8a941f3caaf94d3aee956c35ca801c3d82a652269099eb24a04e2643572aee384178803523f8ab379e40463603707631052acb426b188f3ffa4cf638286b8c4fe11b253644a2f23b9ac3833b9aca00⟩,
    ⟨1,69692232,0x3c542a963c7866583b3d84453b2f342d3b24781b3b1628033acb03843adb88673af18eeb3b0213ce3b181a533bd351b64f0eb0104e0576704bf3033048d7565045bba96f355d1af546758edd3b50f626388fe9ec3d1cccfc3facc38236af59654c363eab42340316373fd3733d2c673c4519c1cd4d305ec73a3f994a25c773203a427dbc3e4f2f6e38c25dd445efd0dd48401a014c1e27cc508306b4396cb84935da34e739c6f85a2d1fcd9935f6f358326a8bce47df84f1446debc742997168314622e53b9ac6a03b9aca00⟩,
    ⟨9,5785071,0x3b8f2f113be092983d0afc403d188cb03d22b9053d3049753d777fc33d60a52a3d422c5f3d2b51c63d0cd8fa3c09d63839ebacd339fbdd9d3a1c3f313a4cd1903a7d63ee3b7d339a3b3a9bf23ffd866d38c6b21d39fa2b0735e097972ed6630f330ade483418106e314e391533dbec7e490ac8d045175a273c4fe67c34c071353c5bf3b03babcc3a3f269b334196699343fcb6572ff3aa6f28fb1b0b41b4d10356d9e6313a52b11f3a6a1d444064321841cde9914067edf0454372c4478c9eb51bf4cee73b9ac0ca3b9aca00⟩,
    ⟨6,4559130,0x3b8b15b83a8018ef3ac309b33ac614a53ac85cda3acb67cb3adb61403ae489f93af0c0453af9e8fe3b061f4a3b6decd13bef70693beb036d3be229763bd4e2843bc79b913b81ae713c1587593ace3d583a97ca9f371d9af93b973b9a44810a2e4142d8163d5cc7583717fad736982cdd4aeb3b775023bb8f3be210d639d288293a9e73193635125f340573ab408f311d4a768f5c3885e7164af363243193f1052193693b1c509a133d32d3b94d22720b3c75e4664117d58435db1a843b8a47783c7c18013b9ac71a3b9aca00⟩,
    ⟨11,48459,0x3b50a19240ce92df41db51c441e788fc41f0b26741fce9a0423d0b8b41d2e772414561fc40db3de3404db86d3b9aca003bed8f1b3bcff4073b94bde03b3beca53ae31b6b390f5602330a3a3f3fb79e09381091df3762d1e237e2ee733294f43530bbc401278130b72f6fd89f37cb3ad946f42b4b3c906eac39bc73725a566e893dab3c133caa243a352dba6c3dd0bb23453154fa455388133253c6dc3770178546e16ccd4c625f8e4beaa47638f891fe2f83e2693f9255e43fed740b4a661f09443598303b9aaab63b9aca00⟩,
    ⟨4,12971673,0x3c2f301f3cac8c003fbe6db53fe226833ffcf11d4020a9eb40dc342540881d834017ff553fc3e8b33f53ca853b9aca004934c42048d2464a480d4a9d46e5d11a45be57973faa2cf741af0d443d91403c3e388c1f399b505a3b26109239fb45d434dd92092c7e814f34aa48644bcaa67e4ff9b7f136e09826387bd0d51e2a736a39ba151f3d209c4b4c1c4b6e4b7cf5f037d32b1837878a0b4c62b33943c0770d3f441b3a40c081033ba3c37e33966d01369959ec3cb8a40e437ea8764a6851b34295b9103b9a9e343b9aca00⟩,
    ⟨8,8438877,0x3b94a6493f09b93c3a9a1e6d3a66801e3a3fc9623a0c2b1338fd2bf3392705d4395ed3003988ace039c07a0c3b9aca0037a623643815473438f38ed43a40fa453b8e65b5426a685b3ed244fd3c128fdc4155b31a4141b52b3c9a09c040e41ecc3df374f947bb5571536ecb93377f71df3172d2f03e4674073cc452934a36a2533da634d73c229019386e624436eb5ef7393eac7f413616d93f6758d548fa624b3c4742083e96fbeb2f186cd9371a2f9c2aa475041a7d94ff30a1e3482faad5702d45537b3b9acd8d3b9aca00⟩,
    ⟨12,941910,0x3bc37b563f8061b63e112d953e007cab3df3f7fb3de347113d8ba6433d6c987f3d4330cf3d24230a3cfabb5a3b9aca00368bc303361c58e5353d84a833ef464e32a107f32bc0ae7c36742df53d6efe4331f98a7741f42b8e392468513acbdb10318a431345767e6a3d49b24a4824327e452c786e351cc7503d22fc863557aafe39ebfeb7355a3c6a425dd9873fa803f64cf957af24914b1c3f4a87c347982cca49327ce231d292883eb7fb4b41cf0368517613003cf804855116a3fa41548708482396d93b9af0ed3b9aca00⟩,
    ⟨10,19563825,0x3a54ea553524bf2234ce844134ca98da34c7a84d34c3bce534af2907351de31735b185d636203fe636b3e2a53b9aca0037db47da382a507a38c861ba39b57b9a3aa2957a3f8350f33def6b3937f3089c4436bc4e376523c237d79b9a3eca949b381318fb3a5982cc3bb8fff83f55c5ac47daa5b3386354f535dd560e1afc36f738b77f9537b4060f33541bf42056cfcb2e63557d339b67d63c0810bb51c3a86b3e5240bf415323563ed9825d448b2576468b11483c85501c3f37d2c92e945c0a3f2dfb4a3b9aeadc3b9aca00⟩,
    ⟨9,2175216,0x3bada7913bb6e7073b2c639d3b2617d23b215efa3b1b13303afa05483b0411943b11774e3b1b83993b28e9533b9aca003ac74fc93ad768013af798713b27e1193b5829c03c5675343d7cc2083b06d6873ac2bc9c3a3a725634ee9e4b3abfdb732f9339641d9fc2533b4a1df53db0633551bb18d24d305e7e3c587e5f3e3646323b7277e53be65f0d28cfca582f28a57424c6004437b1d02c46aef8a0419a50dd3d362b6e4564171841198c1043cf2f983e7b4b6c441890f43da18c353324165a3221142e3b9ae5f03b9aca00⟩,
    ⟨5,23647713,0x3c574b903ae9b812391c3458390739fe38f77e3b38e283e13874618938a6c81038e9fb70391c61f7395f95563b9aca0036a07b9736cd345c3726a5e637acd0353832fa833af595113cd322153955aaea36e85e4f40766bdd37178392346e33303313141948ade8042e91fe5b2abbf35747b634af4164a62739ca88f44a3e0d533eca75213f270cb1338803fe468a51d52c82d903440b27553d4b01a34a3bf11646dafff634020d984076b321563bbbe450ca6cee40f949e339d1464d2e81b86339aa94703b9ae6693b9aca00⟩,
    ⟨3,6272691,0x3bd9b4c33c6a9f3b3c02143b3bfd53bb3bf9c35b3bf502db3bdc103b3bc9dad23bb1939c3b9f5e343b8716fe3ab8b9b33ac423d13ac8d9ab3ad245603ae066f03aee887f3b38f4fb3ac1bc313a2f0cc53b68a2ef3d353e523f52081c3e9a25a53e3a4f1d2a6c8e3546d0b20b381cebe132c875143785c8813cf7ca5129a635993c700cf03d43d2e54bc906ae32bebedf4183e98844f3ae083b6f8f103a2311de3c56014f228f8a9922fa8e842a49d79a37c8e5dc2b33cf64424a92562992188338d57afb3b9acd2c3b9aca00⟩,
    ⟨4,14533191,0x3bb1b9b63734911a3b37031a3b65ab313b88a9433bb7515a3cac43d43ca902fd3ca4ac893ca16bb23c9d153e3c78366544a328d4445622fd43bc174e42d505c841edf4423d2cfe5d3f08d096466dd8b43ca1f4923802146d2bfbcf623b283a453bc9ff3b3a2bec7636d3cf9d2cb6777c31bbf6c837fb9b3b3a92431f20b407dd389a3b503bd5f26a41baeabc3743d45135f460f13403555e3e8206792c3fc11341d287a7432c6eb72c8863a633435b313f77ec1547938ce74ba83f8d565edb3d42f4de373b9aadd93b9aca00⟩,
    ⟨1,24753600,0x39a5434e3a219ba73dde93dc3e0a13813e2ab33d3e5632e23f3a91063f18352c3eea655e3ec809833e9a39b63d14d36036401c86369b7093375218ad386414d4397610fa3f190dc73c9401ca2ca8d24d3836e87234897f234b493e2c41840aa034487629347d2b12354e129b3935e0dc399c986d2c6957883cff531a5001f95a3d0565af362352b32b1961993df611412f6c91bd2dd6896334ad62f4312534394fad66d74e336b673d5f21cc35c9cfc43a10fdd9373d10f133c270bc2fd7eaf74d2f9b6f3b9af75e3b9aca00⟩,
    ⟨9,17372850,0x3d0e86c43f9534243afaa1083ac50eb53a9ce0f73a674ea4394e0e723953a4ab395b17a23960addb396820d239a7720336899f0c372d4160387486073a5f6d023c4a53fd4663bf2736964daa36eee06541f6e08d4747c2534c0133cd2c89c6753b5501a63ca052224ce2fecf3c11399d40c213444c0075f538eb789657dfb6903a123edc41a72e1c497faa3d410dcc24335f3c8f4778e45d451407f93f48d69439568c463f0074023a0d902c2cb102702c56164d359fdf773c931b382e52ba043c8c81743b9ad2a23b9aca00⟩,
    ⟨0,44455539,0x3aee4e812d8259e43428c64c3476285134b031d434fd93d93693d67236d0664c3721261a375db5f537ae75c33a5cd419320c6b333204e9c431f5e6e631df629931c8de4c315247a638bb05982f1aa0cf38040bb93dca9d5334a7c79b227bcd1133d2291e2e7c307739b985703507d36f2cd366ac3fc416093abc80294ed81c4e38fd14be3586385634586eeb39e6d0fb37ca453d36f79d072a88da7f29abdd403efb67862e96e48936f8025845991328438b303c422c520e37ecbc183d0130734a1665703b9ac8cd3b9aca00⟩,
    ⟨4,18075408,0x3b84aadd3e3900673bb95f773b9c4c833b867e4d3b696b593ad0c7da3ad3c3f83ad7becb3adabae83adeb5bb3b0089b935a2248635dac665364c0a2336f5efbf379fd55c3b1e9fb73958cbdb315c268e33d410e2387b2ea94aec1c06452d5b9f33718bcd39b692e8311ed7f73309b99d35e4bac642f54c1e3c1f84d14a4acb413d49b1943a888c3c2e6fa3c236b7356b38d66c902e731a7f35361f9d281211c64d9f6aee519d926a4cfe65f246b3c4be4b91652845f9f61741ac53203e6a03ad3b7855153b9acc043b9aca00⟩,
    ⟨0,8788326,0x3be9b08f420afe2a3f1563013ef2f3393ed91f633eb6af9b3e01e4c33de50b283dbe93af3da1ba143d7b429c3c344b17400c3bd8401031d140181dc44023ffaf402fe19b406e76623cffee5040b4566e3835be2141c038d9405dba73453fc9383ff2217c3e0cdde439dd0dc73c383ba34c17c416537215873c630291330c910f3d79aff93c57aab94975cd8a47d0d7b0385db16d3b36de4b3ab1b3333925d7703bb5a4b8209388a23f8e38eb4cd2983a48c1f9ec47279e972ac6d91830e9acc94a5b1ef23b9acb9e3b9aca00⟩,
    ⟨7,20055075,0x3c0205693bf21b4d3af73cea3aebd5b63ae348503ad7e11d3a9c03513aab74453ac00adf3acf7bd33ae4126e3b93128f3caa78013c944e533c67faf83c257def3be300e63a84d4c73c915f49420237844076a0523a983f0132a71f723191577d2f2278d544c8fd3d20bb4caf43eb5eb142aa3cf24259ebcc3c0340e13eac641b3b5cca8c3be7cac03128f63f384d0b964497fea3409336ed314481611cc846994668460842d8b4195194bcb4443daf2d46825fbf3beefa063c773afb4017de253789876a3b9ac66f3b9aca00⟩,
    ⟨3,33567003,0x3affaf0b3a1aa0073abd15b33ac478243aca01f83ad164693af829383b2710b93b659aba3b94823b3bd30c3c3de6a1453d7776ef3d6930b53d4ca4423d21d1953cf6fee83c1576253d7ec5694177a1b4368b334635f50fb02ffbe1d936a47f2b46a18fd74c162e3e398a19573ab094e7453265c924fe56c8381d40fe595762f8398bd5003b604dbd36e35410417a678845d6b51b39072afb36d5e2963f20338d2ebbc8512d2e43b73911fc9533fefaa729014739281acf37398ab6de384088c73b1679343b9ac9e93b9aca00⟩,
    ⟨9,15823038,0x3c0d914040bf9ad43cf0b35b3cc463043ca326c33c76d66c3b8e30a33b88aa7d3b814cf63b7bc6d03b7469493b35ce49411e2ea440a5aa413fb4a17a3e4b14513ce1872735715b6f202ccf1e3ebfc7a93bc1dd3339a973cc2e3e3ae249fb723e36d385f1390d8cf73a972055386e029a3a66ff9c33de293b36b3902b1e53961d35b10ea8341b7a1d3a6b945f360f00e83591b60b31a71d63315d36563e64ed14469eba354f638945450ea1c63bc15a0348e01ba83ea7b9203ff4439545853c5334c042053b9acda83b9aca00⟩,
    ⟨5,10876938,0x3ba5b4b73c162b583bbf136a3bbb1df63bb825df3bb4306c3b9f67cd3b9ec3fd3b9de9913b9d45c13b9c6b563b952ac73b8672513b944f0d3bb008853bd99eba3c0334ee3cde3af13b77adc73bd5bd033fc9433136c991393bc0735c3f3d0ea73faaa5673f5e3a0a3888ae0d3b7d5acd2584ffa736f3a2343c017ae236ddab013bcd0df23d21b3f832dbb7251cd5c27941a4a626467a08653abdb47235e7c2133de80233368131d8297d2c2e28f565f13ac4ed0838c4a81b513ab14e50f69f2c33260cb83b9932853b9aca00⟩,
    ⟨10,12027147,0x3cb7528f49f265823f5d16d93ee1f05d3e8593803e0a6d043b83e2f93b7add523b6ed5c83b65d0203b59c8963af38881368fbe6336ff37f037de2b0a392c97b23a7b0459415c51a94ccad8543cbd7eec3fa816463dec454b413ff3133037a5e73ad7bf3f3bbcbc9c35d1baff319a6ac54b87566a4d87b14d3fd495a05af511e740684e7440d8b2754043c4cb3d06d91f37420d5f2ad9601b458841a63b6f5c63344124923cfdf28e2bbec70f37fc736d33c2958242ca02a046ab5a624144c8b735973a373b9a3ee73b9aca00⟩,
    ⟨3,3657600,0x3b71e19339cfc0783b09c6293b180c3c3b22c0cb3b3106df3b7bf6c63b7e292f3b8117103b83497a3b86375b3b9f1d573d9fcf073d58a0433cca42ba3bf4b66d3b1f2a2036ba7a68431278f23ae20c1639ffa6633d86ec8a3d8a9fdb3c69fe563650d02039288c223517adfa3a1c639b3d82bba43ba7ec3d35b30f971f15c6b333d756e4349869a3364dcb383e7ff9b34ccb10dd3f3d0acc37b6f20140ecf5e848ab76144eb240bf2a4812f2250c5d2a36b0ffd348388a2a40ef3a3846b1c2bd28f725833b990f4c3b9aca00⟩,
    ⟨7,3249231,0x3b67533e3957dd363afbf57e3b0f0dde3b1d60273b3078873b94b8813b980ad43b9c78983b9fcaeb3ba438af3bc9ddb038c460ce38bd186738ae879a3898ae663882d532380fc3a837af13b23cd8ea6e40539bed386ba6603db02e4a3476e04c412fe9412d7522873a8f7dee4778ba112f736a9d377dd6f53d7fee6a2d8791eb3e25c9d1451f59794e101a4d35c55e2b44a12f552866d3543f6ea9fa4a84a3224b0229c234f3956d428de177230b29f9415303a02a629851453dc653391422424855e8273b9a70c83b9aca00⟩,
    ⟨12,325542,0x3b6937b039139fab3aeddb553b0369af3b1394723b2922cb3b9a4e1f3b9bb3dd3b9d90d93b9ef6973ba0d3943bb0a9f93a724f633aa1b8653b008a693b8ec56e3c1d00743f0a152b40d5fb023a4b839f33cbfc103872891637b2f39039d1e09f2f07932a3ba4b7dc262750e5402e0b9d46d93b5c3c4970843a6b0a8a408bd4973af2bf413c2c16332b1f18ce2f550ddd3c2e4fec45323bdd39fec2b727e5f68330f6d13d43889d0e56f59657389860893e30c3b52fd7137829e65fef2b1eac683458228f3b9a7cc93b9aca00⟩,
    ⟨9,484014,0x3ba472c53c07f1033bb701853bb353ba3bb091613bace3963b9993293b990a9a3b9854873b97cbf83b9715e43b910a3d3c3634073c2934b93c0f361d3be838333bc13a493af3dedf39a277fe3bfa06453b43790e39b1de533859d9ec4489dda03ff0729c28c51edf449b096f375607d147425b113774db553b1fcb7939a720bf3b2745193c824a783a43aff5245a683727db87dc3c9e6d933df90cb04036ac60391c695d322c4b70330a856c45c697253ee07899541b266e334fa811244edb3c4ec93cbf3b9a78413b9aca00⟩,
    ⟨6,9934953,0x3bb1a8ac3cbe025a3be6cb943bdd03453bd5ad0a3bcbe4bb3b98891d3b984d9c3b97fe463b97c2c63b97736f3b94d1133c46fdbb3c4643633c44ceb23c429faa3c4070a13c34f0623b586bf83c2166e23c74356c3e8d1fc53cb56d703b3418dd4703b1764f21c7213f820d743a5682c13910a06839525ade3b2f4b653dcbbb883b4c8cd93aae749f2d1a60853ec2d65046cda1c85423a1e83ee4b2b13e5793923f929ef83a924b132633b2d240e28b593c2aecd75ac1a1ae50b704ab4494853d36528cb83b99ea953b9aca00⟩,
    ⟨0,14712534,0x3c085aee4100d0ae3d161cb33ce888e23cc65a053c98c6333ba97e293bae33c63bb47b423bb930df3bbf785b3bf4d7f9408ae40240a5248e40d9a5a64128674b417728ef4315f195447c34f23d1bacd12e12c27f44b7270f3ff082e73d6bf6854ab9d2f63cc83ea3390c981a465edee037064d223e4bafb43e7766d1314626673d98f0723d840f7029e462fd38beb1613b78bdbe4a2977b047cb920d4842c5de3efce5383c7d940b525d97f531f7eb5b39baeacd4b33335c363bc4692429bdb12ae2fb223b9e6ff63b9aca00⟩,
    ⟨3,4485969,0x3b6f1fe539b7bd5a3aff151a3b0df62e3b191efe3b2800123b761dbd3b78bb023b7c375e3b7ed4a33b8250ff3b9ff20d3e45625a3def04fd3d424a433c3f322c3b3c1a1535e78a25453035053ab18dfd46e6792033b6db6e40015e6645b6eabc2bc5369c40cae5cd2b7eb14438621f834b19ed063e294e24349b79ed20cbc6bf33186e754002bb68432e1d763463ef5f3b759ae943c62904406b6c2a43d765a13abe7bcc3f668f715048b60e49bf18fd45967d8432deb40e404e8f702deb1da9481b61813b9c5f4c3b9aca00⟩,
    ⟨9,10300101,0x3bd250573ca015863b0a2b9d3af7b8413ae9e1bc3ad76e603a7690bd3aca0fc43b3963ce3b8ce2d63bfc36e03fae81353a84001f3aa188173adc98063b352fed3b8dc7d43d605f4f3c5f97dd3bc0b8e53860db2341c9ddee43c7091d3e1cecfb407794e44407bc064907395736e2e9602b340bba366e40083e4a363b46b2f0d43a2c5cc63ac08dfc4041140157b288d4537483ab478f5b48427f25773a069ef33d4f002729a5812534d0a97d3850ca7c366405803ab924c44c6fb12b301cbe442ac95e563b9b69bf3b9aca00⟩,
    ⟨2,23282139,0x3bef6fee41b4331d3b70d7a83b27f6683af14d793aa86c393929cdac38cca6d03850730137f34c253777185633575ff33c57164d3c46f45e3c26b0823bf64ab63bc5e4ea3ac6ffff3db1ef6e3d9132b03bb533a740e741513dd2f6773a2f571e45e123dd2d95d03b4b06a0ed37d311fc3a2616da4a72a53538dfc05324f67e833a1c09573e7349e04380aeae3e09517824c672e2370d11be332b643544a9e3ee3b07d4d339b5114f35878d8b49c1d1fb4462dc884dec4a5b3b5c246a32707f51235998043b9cac5c3b9aca00⟩,
    ⟨8,9723987,0x3b32fe6134b13d733a67c8d13aaa43833adc1f8a3b1e9a3c3c7b9e673bd772b73afc8dcc3a58621c397d7d303238e3633b2ee3933b5814c53baa772a3c260ac13ca19e583f2c74743912fe4238c17a7143b158c737ea124f414513922b615a72319677c038e9a51a3319befa430afc74321ab82c38a0567539ca1f7328d313d73bdf89d2400f8f403e27182e50fd93625280e9e244975ad739f5270c4b07aa9e5262bd9642202437467f678530e0bdfa33c8a5da37979d8e3c415eb63aa71bd230a109d73b9aa0fb3b9aca00⟩,
    ⟨9,8537394,0x3bcfd3f23c8d44a93b0bc4603afa3e8b3aed1a2c3adb94573a7f95ba3ace6aa13b3786803b865b673bef77463f6ce42d3a8aa8e13aa72c503ae0332f3b35bd7e3b8b47cc3d4dcae13c2e85673bd4c7e137ed8cbc44e2ce9e3e1a06d841e4b2793e4f9fe049316c32539ec8793a9cd7b8368f860a2e52c6fd3e2db734454c2e9d3a92dc943d06b8703a0f9e83242313e9251616554689a6a9473663213b0b2cd623e5465931f47ac93dbf6618318fe4ee2dfaa50141b7188a3a949f4e3ec163b43cd222fb3b9ab0bc3b9aca00⟩,
    ⟨8,7802958,0x3c1d697b443cbae93d092b383cb55ede3c76859b3c22b9423a6ac86c3b3a5dda3c4f25173d1eba853e3381c347641f4c3c2dfea53bf9534b3b8ffc973af1fa893a53f87b3713cb863de980c63edb9b853e10768c48e7b2e73f2955d545657aaa46bdfe6e4674495a47d3051046b89c412bd636a948b84d783dec7ee0525325e73d665d3b3c8d0b783e55e6563d77a2904b81841838d545b743eb70b43a639247379aa8683e36e8984e23343b3a17a61a306aa3523238c0c83174d703310ac532275b54063b9af1d03b9aca00⟩,
    ⟨11,848634,0x3bfc2a9538efcb273820a2bd3817382d381028413806bdb037d54e3a3900b8293a8ff0133bbb5a023d4a91ec4a8bed2e421b0bed419b5ba7409bfb1b3f1cea493d9dd97635bc5ebd39ddc8fe3c8ef1d03c0812fc3713f28d3e27f9823fc18c554d8a24be461d78d02f60dd044cb18582305e7e1344b341053e1fac3121509792380d832c3398bb643ea3e72344c7b93039ab173c34f855473976d8c3557bc421420a0292383a94a24313b37e2fbecb5e3cf8a78d39f8a4092cbcde06383d25b936a9a6593b9b481b3b9aca00⟩,
    ⟨0,22301838,0x3b32e26531b6eb7732ef3d2532fd6f67330815193316475b3360cf36333aec00330867b732e2848132b0003831029bd0365f4ff7363216de35d7a4ac354ff96134c84e1731fdc7f338c27e33388ee47e356f4b01349edcaa39fcc8f8303d45a22fa1c14d3238f00e378f6bf62b098590357f4e48335c604035667fb34f5ccaf33c514ed440fd6ce0388a87cf3d00a9df3d220021203dc8c13411f2fd2dc74ed52d889a194210650a410a85af3b18600532b7f69c3778449f446023134f1b0c203b82d9933b99a3243b9aca00⟩,
    ⟨1,4469295,0x3bc07eb43bc566de3bbf3def3bbef6413bbec07f3bbe78d13bbd00813bb8cfdd3bb339ac3baf09083ba972d83b79f63c3c9685623c86e3a23c67a0233c38bae33c09d5a43b12da013b5e52783ba6dd513c12dc7c4384b3b53d73c74432e5b7c84a76a06a3f0029281d77fa043dcf625045f71d5f425450123c391b7637dadef2399a1b9931b1cfca36aa5a943760ab4f421681593393396f478c78f34a417ea34e17c1834c75a8a128d936043020052949131c8b36a904083b0783343280d02a321d9a793b9a9d163b9aca00⟩,
    ⟨3,10525083,0x3b9bf3b13bd33aee3c2832e93c2c0fa23c2ef52e3c32d1e83c4718b83c3c53cc3c2df7e83c2332fc3c14d7183b9aca003a47f3ca3a6079083a9183843adb133e3b24a2f83ca80f643a0adeaa407a623c3bc9aa263a3870c02b6dd6f935dab7d9375dc4ba691b9c842b45f2813643f2853572911b3980659e3e512e3747a8e7703d7504753b5680383898d01a3d403d6f3fa9aed33a0e32dd3608766b3d4ed4bc4a1416513a213ac22ec3859f3318d82a34a7604441aca1da3a68ddb238f87ec93580db0e3b9ac5073b9aca00⟩,
    ⟨7,3754854,0x3bbf9d513c5cadb93c8717db3c8905693c8a77923c8c65203c9684453c86c8a13c71ce703c6212cc3c4d189c3b9aca003bfcffcf3c08c9d83c205de93c43bc033c671a1e3d215f0e4292fefe42ee60383933af2d3c0c4c0c379d5a6848f5ce594151e48a3b4027b454cef1072f4f3dac3a3ed3773d68b6263a4dcd1f439b94ee3bba79723efc6fd444a8dec536d4af8c2de3ffe6492124dc46545b434d72b9254aca17bb341434762601b75e46ad5c5f361f082b336815043cb030e54ca42d962e8bf9f33b9ac6163b9aca00⟩,
    ⟨10,13631625,0x3c3c06d4430c0ada45313ffb454a36c3455cefd84575e6a045f8f636455313734475e51943d0025542f2d3fc3b9aca0036f92cf2374e36d237f84a9238f7683239f685d33f3621da4a52751d4563c8cf3af5c99f3d86e228338df37c2838a7aa325504e734263fcf3894c5ab2f2600533ec34fba458ba77d415595685b838a433f957b213f57d953472da35844c860ab389e26dd4e99f8c93e4d07973cff556e39039d394c6ed4f13935ec8741bc03473b6600ea426be3d941fcb82f3faa5c5543df71a73b9acc3c3b9aca00⟩,
    ⟨11,6870075,0x3b7cd69d3830564236556f86363fd966362fa8ce361a12ae35a8be873607df3f3686b58936e5d6403764ac8a3b9aca003ebe153f3e69926e3dc08ccb3cc304583bc57be4368e35c82fea1d40316069f8411c29594148d548379594b03e4f44d836be25fc4bcbbad438d9b76e3b649bc43919d3ad40ab644d3d95904025fa9cac3c5924a83aaba38b30ff7b1132813e182d5eec1739447ebe40f9c78233fbe1433e05b2ff28ba4e5e398c4b1a4fc189c84464afec2f411ea642a5a42a29e2fdd425802ae03b9ac30b3b9aca00⟩,
    ⟨8,11920407,0x3b9042c83b4c68393aad46083aa60a4c3aa09d7e3a9961c23a7368253a85de433a9e7bc03ab0f1dd3ac98f5a3b9aca003bcd7e2d3bc7c3a63bbc4e973bab1f013b99ef6b3b3f6c443a9474953bff72b744c2c6823f93cbc13af2fd4d3bd1a3743d995a6e3a1127eb40faf1a43f2ed4ea41ac585d3efb8c243bfad94c3f1f1cc33c77bb4c3d6838f539d5e8ab3c1ea2f658bc46a451c32eae3e4c5ac045fa7d184e4b27f33fbd2abb2bc678e0389a6c7f22328d58308020b32772c3f4336432a73edfd7293b9ad85a3b9aca00⟩,
    ⟨2,25253826,0x3c0f8f6a3fcc425643ecdf04441ce6244440eb7b4470f29a456d17fe44cff31e43fe6c9e436147be428fc13f3b9aca0033e95bd8345775553533a84f367df4c737c8413e3e93d3f7322d87ea4733986036689e7138636a412ab15bcc387640d82b9cec844ebc6da13eb2ef9d343ccad23e765c0d2ae8c41a3f9392ee589e3dfc3e3f7fef39b553b93729e04f3c1c0f833d7925013c7386a7362004b03a33960e354822f341653841340fb2a136674e7b348613af2d8117b92c23f7a840eb5c5a4b334ca93b9ac7713b9aca00⟩,
    ⟨5,7311879,0x3b86ad013cbb34e13da37a803dae094e3db5f4673dc083343df7f0e93dd21e7a3d9fb0923d79de233d47703a3b9aca0038735bd038c6bab8396d78883a6795413b61b1f94086f3e632fddb1c395d1d8143d65fb03d4a3d96452719bf39b9c50442a613c3317764293d7768794ad43ac9420b67c3337e875b3dec46d0291dc67d3c97fd4f3afa4a8437814c9039d747c4434fa25a333384172d52ddd721fb6cf24b98a82b427ae5b03275f1723f1382d925bee950310ae6304f37058f3a26c3e7356483df3b9ac95b3b9aca00⟩,
    ⟨8,3753510,0x3bc0df263cad55953eed22223f074e563f1aef7e3f351bb33fbe83c93f7c482c3f23f8b13ee1bd143e896d993b9aca003a554bce3a8570c83ae5babb3b7629a73c0698943eff472d364711f53907f07e3d103b1a33fbea743f725456208eac832692eea61b84e92c2d95de13300a7ebc489385813ac89ef03a3979632fd726f93b1b4c573b6919f43bc42c28409d1c553cdd040e434bca5c362326de40a9b10c3f4381223de66d9b41c630482a53320c3bb3aa6b3ecb053f4265a9a23d2735433f30b78e3b9ac5ff3b9aca00⟩,
    ⟨6,1368123,0x3ba037183bf9ccfe3bf0afce3bf045c03beff6353bef8c283bed5f5f3be836093be154413bdc2aeb3bd549233b9aca003b671c8b3b752b923b9149a13bbb76b73be5a3cd3cc3c473373d3a933c1c67a3442abb4f4095fac73c4700d73f42005c3a0ce0693a41406d3cab4dd63218fa803e48ac453aabc72e3b551c633c6f4d5c3b9a09f93c70feac32e7cf5634d4acda3fc9a7eb6119ef603bace0d03ffdfe893c3bf171418c700f34f415cc2671343340c5c91232953021564d57554f59280c382bff283b9ac9133b9aca00⟩,
    ⟨0,11125734,0x3b983f4a3b6f17bf3b743e4d3b747a3c3b74a72f3b74e31e3b761dc63b78688a3b7b76e43b7dc1a73b80d0023b9aca003bb68d713bb011f43ba31afb3b8fa8863b7c36103b15ca2d35f1a7343c5e0d9b337fdbf64db7a8c43b21a97c36ee06963a9ce62d37980f68366e1b4a3df158d645f2048445a64e7b3b7a78523bf8546f3bb9f6cb3bfcfba42ce5149936d646c936515c803988fa6f36261514397149a63874776030a5535e3449d8e44f1a007f53df8d564521405948acf5d91a242d07390630383b9aca643b9aca00⟩,
    ⟨8,2635557,0x3b3eb5e33925f45933b91c4a3379fb33334aa261330b814931c0138b325dbef2332ff8d133cda439349fde183b9aca003f22d22a3ea6e2753daf030a3c3b33e93ac764c9332132fd47761be042409d27440607164780c38e327c309a3b8c8ff63235815f2bebf72e43123005375595343a2d10c44dea25873f0711a454e033f83e50576d3fc3a4d542dc2e552a23572f325e24e03632468544c16c7f49ad636041deb0a83bd9f9cb3c2a121531e8fe474da0d0253c59f00930666dd4353e14703260874c3b9acbab3b9aca00⟩,
    ⟨5,7299174,0x3b93df163bec8a623c3261313c358ddd3c37ef5e3c3b1c0a3c4bc6933c40b6ca3c31f7133c26e74a3c1827933b9aca003a888bc23aa31d2f3ad8400a3b27f4523b77a89a3d1b6f25382160df3929ac5e3e1af9ac3d8c06eb43cd49673df9fe2f35e6c559289937fd36baa7c53f5fd3ca57699b98348cfa3d3c56762436e5df003c1b762b3b76e9ca42b413103837f9b7259cfc504299684b36dc477c3da23bdf3e00bdbc50ce0bab458885a43e8830195743ca3f41ec38bb429ffe5b46ff52ae39fa2f793b9ac4723b9aca00⟩,
    ⟨2,1050291,0x25e2b17e33ca40463c9534ac3cfb85993d48424b3dae93393fc7bc173fc037793fb631523faeacb43fa4a68c3f4f723c3dbee4513db95ce13dae4e023d9db7b23d8d21633d35c57c4557840e396f8319382ce0b53ac3c37e34f3bad43aaa217c30d0ecca414a95003cb88884320f20d23d260fd035351ccd3c8917fd60d75ddb3e5e07e03834dc56342e002f34c61d59430ecf7e371ae421360bef7f3416d6a73ecd1dac3e906cad3a15af3d3a1ce3103c5416b530a31df329f4df784b9a74f04820058a3b9aa16b3b9aca00⟩,
    ⟨11,9027183,0x403f5bfc33ea875e341bd99a341e1786341fc5f6342203e2342dc8f634caa982359bd4e63638b5723709e0d63dfbd1ae3c2452673c1a5ccc3c0671973be890c83bcaaff83b2d543b4ceaf37a3b25e9b13f41037f3cc26bd4394d525332dce7244214cb574ec76ca932d98d66413378e33178a4373a2a34bd39ee26761de1d9af3c87b7c43941add637339be32f745b8e30fc499d43413d0c496a73ee44d374182e3f3e44405080f34746b04b48653cf036dc554b419bc6ee307c376c3051f2ac32eae01f3b9ae8863b9aca00⟩,
    ⟨9,7752393,0x390c1af33f1204e939380fe438f3f91e38c0e80a387cd144371759b43783702038138e05387fa471390fc2563dd8c0723c2b2f563c4d92d03c9259c53cf984343d60aea33f8005953f0c1b7b37b877643e2d017d39e232033e44714a3527c3433aeded9f3fc3360b23324f7f453cf7e4562acf3c4b65d76e39bd675f4ebf854e4076036a3d4227e52993b423345f312b2fc555673cf36e513b0f679f3afe9b293bfd1b07392e30fb344b8d9d370587062c1769c32af1fe2b35cfb122359975ac48592af03b9ac5d53b9aca00⟩,
    ⟨4,7561122,0x33d9f0a53bff924b3b115c303b0688473afe69573af3956d3ababce13ac0e5323ac91af43acf43453ad779073b1d41f53a4122df3a7c8b503af35c313ba595843c57ced6400274323a33c8803bd80e1844590bde3990c4af3927cb683c15cd5235a649a64528e0772b765bd54dd33c514a34ad6d40c082223c464c5846283c6f3d35004d3f89036d3cd481054028b9b64c02d43a413d96084686d3fc39af14443e24e3ad44e26e983e9b2e442b446d48367d7ea9230e1c252454b39c368558752ad35f8b3b9b11b13b9aca00⟩,
    ⟨12,3809118,0x42252b6f437b40af412d2c6141125a0040fe3c3840e369d74056995c3ff6e5063f7749e93f1795943e97fa773a5b54013b9de0283b1c4c5a3a1924be38946955370fadeb2f105b6a35b94a2e3df6508c399eb1794262e4633c220114378881293de339dc43c1c8d24c8de65652912545480ebd242edaa6c33bbf35a230dedb4e3d96409f35d095552f4d88413386476544d8c8724ca44b0d3cc033d04a06727f49627ba854a5401840a5d0eb3fa7b8da40bae75c4027698731f175523aebc3fb3a2dfe423b9ac4fd3b9aca00⟩,
    ⟨5,13932924,0x3973698e3d0b175736452e7635f65e0f35bb41c2356c715a33ceab3c345b10bd351642bd35a2a83e365dda3f3c95034538ca6ddf391214ec39a163053a78582b3b4f4d513fbb69804106a10f38dbcb37369430103e661f423cc41af33e48efc627c973f2462a62e33bd6eea632604f053bdeba3b47d65dbd3d698eb54f213d003a9876e639bf68403be5658a3e2a46913e1e9d422e7dad124b3ba3c85e392d193dcec0c1313769353bcbe11146fad3e3489915df30be1d4d372c735d34cea90a361df6783b9ad5f13b9aca00⟩,
    ⟨9,6572106,0x3e15325f384c0d3b3e2ccb563e7131113ea47d5e3ee8e319404ff9313fde0e193f4629f83ed43ee03e3c5abf393147ab3b0733973ae1bbec3a96cc953a26659339b5fe9237660233388500b73fe96c353904666c35fd871e32c33e1c2b9422453288e5af4267ec662a282a18441f6b863ebc4b2339f5a7ec3da45d542a8c0f2535b7d45d3609504e31f784e836a685d13b1f804228f01e623bee086931e0abe4404887e9499c08ce48015d4b54dfcbf7480958b4363b4b1938e57b8d2c5b12a52cf05c1b3b9afd583b9aca00⟩,
    ⟨7,24095775,0x3c0ae0323ab395853c1278d63c226be63c2e62313c3e55403c9211513c87c5df3c7a0bf23c6fc07f3c6206923bed5a303b5314e83b6b08653b9aef5f3be2c9d53c2aa44c3da511ce3a664d3a3b9ee6d2361728893d6d765b3db8058248bc96ca429d9f2c295efc2a4b8078f52b5c322f41ab99793e20b5ba3a22870d3804386b3c7ffcb93e1bde0c45a09b5c2a73eba92dae2f252742c7aa3481dcd9460b38053dfe8f32324effe032e5deac26cc0dc73458ca5b26c545ad384861c33e568e8d317521d43b9acb3a3b9aca00⟩,
    ⟨6,5207940,0x39ffbee23d1382eb3c93ea3d3c8e1d7b3c89c3e93c83f7273c65842c3c5667533c4240dd3c3324053c1efd8f3b73b6a33ba282463b9b11973b8c303a3b75de2e3b5f8c223ae9fe283c16bb093bf8fe1b35366ce63da92f283d4fd5bb3c7ea793376959243871d6ae4339f21542bc1ef62fe729082f0ec3643b3d1d913d5d48693b9828c03f98a23641ca65e133c539d238da07b22d27cccc2fec5ae2468bab125a17777c3ccc6d4743b722c03cca36db2ea6ead53f5134171e3fd6483e90fcc0503aaeeb3b9adb7d3b9aca00⟩,
    ⟨3,18170340,0x3b4402273bba176a3bc251ef3bc2b1af3bc2f9803bc359403bc54ff13bc264873bbe7ff93bbb948f3bb7b0013b96994c3b5165b73b762d7f3bbfbd0e3c2e14653c9c6bbc3ee18d0e384e73ec3a97b7ae3b5c3b9a4049cede3b22d8073a8492b13a08ac954217fbf2228e184846985ec037890271410eba393b5168fd3dd7ad5f3c4fd0b83a909e3d3ce781c52da94eeb3f27eb0e45402e1927513e8342acf42e491d848b49ec1ecb38d6c54b4381c4d84c974d1856c65e2645b3f8d84d2db1cb3d0c7a1f3b9a8cc63b9aca00⟩,
    ⟨4,15112611,0x39347f8b3b31f1323a9a0f173a9327b83a8dfa323a8712d33a62d4243a7653823a9052a93aa3d2073abdd12f3b9aca0039fb7a9a39fea9e13a05086f3a0e96433a1824183a4a75783c8f00853be78e2b331e661d3badf8523a9bf49942e6066935818be83540d64b359f09e540170205539b73b3455602263cbaf0c74462dc6e3e01ee973fbabc7b3d315dd63dc53a674595853b3d932f0d4605176e45077e914de275c4379bc8c149a1623947bb13274f71bfed4efc3fb03fcb0c552d5e4be924de16003b9ab9123b9aca00⟩,
    ⟨10,5657997,0x3d0f423b3a68ebc53ada79643adfa2bd3ae381c03ae8ab183b03c42a3b0d34873b19ca593b233ab73b2fd0883b9aca003b34b4e83b33ad823b319eb63b2e88853b2b72533b1b30a43897e4c63b87fa43485398fa35c56a6936249fe2300a88252dbc199542e60f8e2745faad456877f2428d83ba3b184d8b3aa3436d3562fa703bcd8d0342f53966377b9f122c572c0f30abbde03c03138f32e25e0a2abe34602e50707551b931fc5210f1484c80b34138c473e4358b03da3bd218933da8efe34280683a3b9acdbb3b9aca00⟩,
    ⟨7,7650216,0x3bb4f3ab402c76513c638aa23c377fec3c1677e33bea6d2c3b0334ee3b0cae3f3b1950013b22c9523b2f6b133b9aca003e3625903e1a43d33de280583d8edb1f3d3b35e73b82ad9b467e88cd3e26b8123ac0469f3c27bd4832f0a9114459841730269a284ccac4164fb3b6b73f8efea235cdfa14427d9ab5383a5e735547b96c36ed49303391c82b3706485e3d043dc3375ec4173208f5bb44d3e67636d7f0f32a1041e22c04f7b03bba260b49e1313c4e6a6a93471215df442d350338a791a13accf2883b9ac8303b9aca00⟩,
    ⟨3,14995482,0x3a852cb83bae33e53c5e86b63c668a7a3c6c8d4d3c7491113c9ea4d43c8e67273c78bf953c6881e83c52da563b9aca003e1de40a3e1353523dfe31e33dde7fbd3dbecd963d17df0f36ab5e8c3afa88133b177029387dc8d63e1ad58a42a55d6c3b38a3fb41a5be1d3a70506c4bc0b4272bb43cd23157b51b4080f78c514183ab3fdc295c3b1ae8773c5d62de41bcd80b2f54f1ff2f3b82b338c586192f096cb4304301b7316e0b734c1547d847adf28452e5f60d4964ba2041fdf7434b21fd0c462816e13b9ace593b9aca00⟩,
    ⟨12,12210606,0x39a5a2d3368af3b036887e6f368861d536884c6136882fc73687999d36d8cca3374510ab379643b2380287ba3b9aca003be86ceb3bdea8483bcb1f013badd1163b90832c3af62d153d4c6f593b0f4b1a4366b92437235e323c118f183af43d7337a2a88439b745522911d8572d263c683abf4e3c4ec5dd083986731b42de129c3e65341e4c674732433528ed4226b28b2cc80d25431cd8273d7a570e28a2f4c821fedf644760745035d689c82f9a0fee35da2d3a2c8a67f633752fcc34a20fd2356367ab3b9ac8af3b9aca00⟩,
    ⟨10,6988236,0x40ea30b437abdfd0391974a2392a12ab393689323947273c399e64ee39be2b3f39e889013a084f523a32ad133b9aca003a160dac3a21777e3a384b223a5a88993a7cc60f3b311ad431e1a7cd3b4ae9cc3c764ccc351d425638d025bb459f63ce4055629e382cc55f401c33073e90e6e32918ad4c2a1fe76737f49af1289a04313ad327b53ef676e03ce77f3a42645d214fbb297836b407551f80e5873d21942e22747c793a5f5bde3b97f7ed3b2db56337a96971357db9313b0b7f0039c8d11f2d78b41d3b9ac0a43b9aca00⟩,
    ⟨11,11224248,0x3ddaf40236781a2d308f51b2304a8e673016fbee2fd238a32e6937572f3c50823055c7653128e090324257733b9aca003a66ed1f3a5840d03a3ae8333a0ee34639e2de5a38fb08b02f3c2a1e3ca463b04512ffb839b83d05376df6d734cf79c131a59ee95345f68030fcb76848416b8b3ee43bdb41e794eb3e2532e21f617a723d29fa6f3addd1bc2ed3ea793e6589ec2c5271e7464e640f46d34b873f84be1f34b4d32b3d1a65f44596b48f48cc5fa341f575553e80178f3a0688ce307c4f3a32a1eea33b9acd7c3b9aca00⟩,
    ⟨2,15032268,0x373c2a1439bb15643d4a31aa3d739bad3d92ab2f3dbc15323e9581c33e65d6473e2646f73df69b7a3db70c2a3b9aca0040dd8df240b99f104071c14c4005f4a73f9a28013d6269aa36fc54413a4e654632cda2a73aa6e8873e91c61b3d811ea52e353da941272d1e3cd0bfd5333fb9fa421a636c31b6a7593de929bc4ab87fe53c83973f344fcda72fc0320631bf493d35929abf4bbff47e3a2efd533fce37553eeefa0b40240b9135d053da31774d4a2f5e53df1e1a919929d90e3e263eaeb547fb85db3b9ac9fa3b9aca00⟩,
    ⟨3,9183879,0x3998bdd93bb84cb53ce505d93cf2b12c3cfcf1ab3d0a9cfe3d5260723d36e70b3d12452c3cf6cbc53cd229e63b9aca004020ad8f40091b8e3fd9f78c3f9341893f4c8b863dd822433136ef4f3ac1cd0932a530033ddf50933b4fae1c47dfd0c841700ffc3f61457b37f8e88043197659403fe8dd43cd92504562b0805b85521643f9a12a399590832ea32c1b3d55e61c3d48d32d35d7e3803754b93f42260b0d3754bd293d4fbd27216c324d2de67139409a32f529b812072ea424ba31d3a2943eaac7c73b9abf6c3b9aca00⟩,
    ⟨4,11683335,0x315491f03a5def1037cd094d37af2d673798c87a377aec9436de2a1d3729f41b378f016e37dacb6c383fd8bf3b9aca0034d6b32234e6515c35058dd03534687e3563432c365a07273c92be2b3ce38286361e261e378f84373952dcee36aaea4e3875d08c538613564066626d306044bf32154d104d16377f4113ef1058b786373ec3018c37e9df2a33e246473e3a45a2451007663d3199bc2fc4c80429c18ae03962438235155e744776ad883470963d44fc4dd52ef8ee653b5665f02fdca16d3c68d9283b9ad7c13b9aca00⟩,
    ⟨8,2379801,0x3bb44cdd3b86d1ce3b9f64803ba082713ba158e63ba276d73ba854073ba77b673ba65a913ba581f03ba4611a3b9aca003bb1361c3ba7d3a93b950ec23b78e7693b5cc00f3ac8795a3917a5ea3b84a8593fbcad7c415552403d438f452bcbc146362160134ea92a7b3ab572b544a232632f0fc210381c17c73bab18183b542b3b3b7bdd223e63cb3a45244bbc46022ad35599ebeb410882f53abd55cf3343d3dc49d4fa2048a6600d405f2b713523e44133b911851bbd76b63c671469346f061b42988b1b3b9ad9b43b9aca00⟩,
    ⟨6,2090238,0x3b94f2943bc9c4d63bb469553bb370cf3bb2b66b3bb1bde53baca5263baaf13d3ba8ac063ba6f81d3ba4b2e73b9166963b5c16523bcff4773cb7b0c03e134b2e3f6ee59b46959b773a083ccc3a088a083ea6b02240045a0c3e431cf63a41256a3a755889418787303c7172344398c8822e300932336b50143b8b1f083be0b41d3d28d54b41a0ecdd3fdb8aff32b4dba0387b79864c06697f35afe26142ba403b4fc07f122d19e41f413d21843d7667c92f44fe6e402c43ce6449fc3f3a4d948f43475a243b9ad4873b9aca00⟩,
    ⟨8,4180413,0x3d2534e43735c8933c57be4d3c9378043cc0434d3cfbfd043e358c053dbfb4a83d2295823cacbe263c0f9eff36d8163b3ab00cdf3a8a06fc3a3dfb3539cbe98c3959d7e237011476373617913a758c3a3b9f9acc3a22d1993e0e604939fe0bcd45785da451f5678f3b1ba917468de05d2ff7cfb332ec829c3a3a2c952dc972c13a989c0f39f3ca7e3b6f205c3dacc6d255c50c9247b37db43cfebc8a3242d05844aa5d3e29f03e13326d5f6b3a996e5629ffd52a263cfade40ce647c41ad91933226dd343b9abc6e3b9aca00⟩,
    ⟨4,3719823,0x3fc7742a37e5661a40014fa3405fabb540a670c24104ccd442f4303242ae8c984251b275420c0eda41af34b73e99f68d3a86636c3abe13463b2d72f93bd482863c7b92133feb6c834133a7e63d3529dd39e674533c97ae3a540ea281386426283815ff4e22995a7b2c22d96c37fbd77b3fc2e103369472ec36d7ffce1d078d043924d0893bf9396d3c6135de37eb964f3478ae753b3030943c5d9ba03d88f1c938e25f6741aafc0647a85e90401f1c263669ea173ab6a7f548f740a648cd42f14afcf5a03b9ad2af3b9aca00⟩,
    ⟨3,3836478,0x3b36d2323b2fb4363ce234533cf5f4553d04c4563d1884573d80345e3d5dccff3d2fedd63d0d86783cdfa74f3b59be733cc4f98d3cc2d9c13cbe9a283cb83ac33cb1db5e3c904b5a3ac6559a3dde63df3cd30f6a3a28cb6b2c9925533ac315cc3c2a1af04477583d3f75a9f43493e85a51790d0832589e043f96fd6d4858c8573dc127c53ad9b36e3799f6034d8fc1d43e95815e3de1dc9f4505199a39f62207339764092b56b48f4e15b826527497633a50ff8923575a633d6e69a43ce8f6e9495993903b9acc9b3b9aca00⟩,
    ⟨8,8994651,0x3dd47415363dcb683ce73f583d34c49d3d6ee8913dbc6dd63f5369813eafd3dc3dd5b7003d32215a3c58047e351a0f2e3a4a9daf3a195c3139b6d934392314ba388f503f35851242364e945b3a32f452330a84513866c4003c4d28a9313b531c4240aefc4baa6aa83c0554ad33fa71913a9bde212e1a0d6f399d06752c23f0f639f4930d37d05afd3269654042ead4e72242c57b2453706337d36c9a34d2870c3a20e730340817e538186f9249cf848a40c2394d3479287a41f8b60f407d8918541bc2c73b9ae0643b9aca00⟩,
    ⟨4,13259340,0x3ea3a23a393630b93eb0339d3eefedee3f1fb9aa3f5f73fa40ae061f407c5c78403a24ee40087b463fc643bc3d936ba73a4104bc3abc33633bb290b23d241ca83e95a89d462ff0233c5cc7503bd4d55340e66cef41acebad3c89514c2d5148ab4686cf0442458398365f1edb431c7a964c761cc132de0f3f3814feff29d0856438ee832a39d1368e43318d3741257ce14af2920a3bf2bad04043d5693c267de52d0648c0348593301e9292902de47766324993413b6f30e6277fa62e381cf719416c4f853b9ac4413b9aca00⟩,
    ⟨9,18385899,0x3ba11c993a7a54953d288f403d47c0763d5f255f3d7e56953e2218f23dbbe1913d3397bb3ccd605a3c45168337bea2e43aab736c3a9272533a6070213a156cd539ca698a383f583037056f1140e192543880098f34591d982e16be3031c25a2f327b908f3e0c0b762d43a80936bf030b51e897804bfa0a0d37fa4d1f313d034439d8e32e3d2571783472ddd32b25b20827cd712a3344a7ed32e194ef44780f184454f5e94aa56a9c40a48db23f3c18e437392d1833c9da3642e87d0b2cb289c64c6633733b9acea43b9aca00⟩,
    ⟨5,4410198,0x3ca4cfd73b93cb3a3627932235e8794f35b925f1357a0c1e342ec48d34c988f73597e4303632a89a370103d23ddb0b323a1ac47d3a1864173a13a34c3a0c821a3a0560e939dfd43a3eb9e8d9372e7ddd3822b2ca4295808f31dd0df630119bbf2940d4654e48943833be9c26384258df4455f42e4307ee9538bebe104e9ddc113c7d9777426392a33e19db693f18ce9837f2520a36854bdc47948f4d4b9fac46478155e140da4f945664b5d14a97fbbf3a58b78642928a703089fafa4074aaea31c864133b9ac5643b9aca00⟩,
    ⟨0,24808620,0x3e7d05d449c2248b451d615544e7587544bed1cd4488c8ee436d1a58436ebdcb4370ed0f437290824374bfc6438751873c344d343caa339a3d9600673ef7b399405966cc47a038b446da52c8421af3b93e116ea74436a4983dd0d0e646ca13984c065a3348289a8339915cee44076a75455dc503360565f24246a261293b9b0d3ac8bc152fb3ab523d780b2e424dacce3e0a04d4467abf32467c85f84e73eec250c888c4414dfa8b38b483c8398723d53204b9df34bdf80f304a22c03bb6fcd42ff010713b9aae7b3b9aca00⟩,
    ⟨7,849675,0x3d476ac83e69cca23bac4cc03b8c69d93b747fab3b549cc43aad35853a6d64b73a184e4e39d87d803983671736b0289e3b497ca03b7264f63bc435a33c3eeea63cb9a7a93f3ffe9739ff84983ba074c73fec777f42bd4c96385dde1347528bac320b27604b3cc800379622763eaa9f6c2e459f7a4875d66436e5e13f50bde04236d8552633b3a41c3e0c587332c9b4982a4ec7b831c879ea42be14f42a60dd0a310a8aea2ccb712f3237b74f3df72c724a233c723640ed7b289540654112038c2faf41123b9ac1503b9aca00⟩,
    ⟨11,8000475,0x3bf1b0733b06beb63a6337033a5bc81e3a5634f23a4ec60c3a27bfd93a58e28e3a9a66293acb88de3b0d0c7a3d39eb253bfaa6603be9a98e3bc7afe93b94b9723b61c2fb3a555b993c529bb53a833aff38fed8cc42c05d6745a46611419b30503743ef433de2fbd549a1362c3fcc7afa2e15487940cb96183c16dab337a14229394b90b83095fbb23b5bd7d941c17dc14c0028e92ab70a714a3081d64f45597c4d57e89d42e2feb038ceeb0832bef8f92fb03935340ad2963b167025339c593758c12f563b9ad8653b9aca00⟩,
    ⟨2,22926849,0x39e94d433885b9503df608203e3551873e64c8943ea411fb3ff053553fedd87d3fea8a083fe80f303fe4c0bc3fc8a5d93ce57a4a3c9965fe3c013d663b1d00823a38c39e3586b621421e74d73d453f693831c68e2cc0e90d3bb56c293fe0dcdf31068db84398b6083df037dc2f97e6f938cd8e4537bf1aba3db14f60477b9e863bc29b9c37ffe9e339b48e64374aec243c24059f3231f17e3b57051b3d2b2ff24a0bd6be4271baa53a7acdb530a090223dd0266b3084703115a6f982231e51ff3dc4958c3b9ac6b33b9aca00⟩,
    ⟨10,6050958,0x3ff80d343bfd799135c5938f357d37a63546f2b734fe96ce3382b4483541d2463795fa43395518413ba9403e4f7494263bd35ded3b7437a13ab5eb0a39987828387b0545329ba8363cd4d19a378fc92b3b8520b738d76d6438b1f746424032b644cb9eae42dcf49a37a41ebd50198ed536770d80271a5ee732e634e017e8ff833702d6fe374150fd316dd4753d27b96337c57db439470fcf33386a4f3c1d32393fdc62b43385a09c390176d1421d261e3d99f8b7426478e733cc3df9349e0de2379209233b9ac7323b9aca00⟩,
    ⟨12,85995,0x3b22516e396db1793a051c073a0bfdf63a1127693a1809583a3c2b803a6822443aa2c0a03aceb7643b0955bf3cfb97c73af9df063ac7ca9f3a63a1d139cd649b39372766361fe5083bd1ad0e3b3d86a444e8a9a93b841e99351b79163878bccf4eb073f032a822223a2cc17336c5e1be40e38b1c4dfbd0883a78fb713ea6a1513e6cc70a4a124466453e2e6b3ad175c92b60c3c33dff4b0d478b295c2b942b5824eafd9f31669c383da6068d30444860213c861f35630c1d4203e307406302203b1f0b0d3b9acf453b9aca00⟩,
    ⟨8,28963935,0x3f10638933cddb693dbe6e373e3217cc3e88d6fc3efc8091415bbadf40618b273f13f6323e19c67b3ccc318631b8bf643991adc4393fdc92389c3a2d37a6c69736b1530031a49ce73440860739a2059f34b33f9f2d5b668c3f510fd229396d8739f4446a26bb4c45330c3f1537eeae4e44a475f8356252b3387fe44f25d0c3993baf860c400676893e9e8d464804f138471833ef4cdf3c0f3853bfb24a016e1440d11a013cf550f24850e70540f3cc693ff116b249083ea846d73561445fa0db3d5eec093b9abd653b9aca00⟩,
    ⟨9,332211,0x3b9d685c3c3f70c63c203fa43c1ed4ae3c1dc4763c1c59803c14e7f53c0d46163c0318ec3bfb770d3bf149e33b9aca003b2fa5233b3048533b318eb23b3378403b3561cf3b3f74253b6f3dc33bd41e313e3e231f4222656c40705e82318fe37a3cc045ec4937f13c44d96ea44695e8e630622bdf31a583f63c384ec04c1a6b863df701a03b34ade138a409e43f4d751d48bbb8444d1ccff14aa8e21f3fc095401878a77d2d7f1be439672f772d896e6b3a31319436ccc798411405d4403670ae36b05d343b9ac88d3b9aca00⟩,
    ⟨8,865107,0x3ba6ba2b37a866dc3891c881389c643838a4590038aef4b638e6a6323911e86f394b96153976d85239b085f93b9aca003cefba653cdf26ca3cbdff953c8c44c53c5a89f53b54a1043b2d4d24384ffcb133c7d0a62f1e413f42d88e8e3eba13da33401c4634b47f1e3778b8d835dfd5583a95419227b958fb39c01adb1edecaa23a4158283747647b3e9ed15948c1081947e84ecc3eb727d23ae42efb39948e315174c3d045f76aee309281584191d49b26809caf38daaaff410318a349a74f4b43079d7d3b9ac78d3b9aca00⟩,
    ⟨3,2484366,0x3b9a8e523b66a1be3b6d2f143b6d7b523b6db4813b6e00bf3b6f91053b7244953b75deaa3b7892393b7c2c4e3b9aca003bcdd5e33bcadea23bc4f0213bbc0a5f3bb3249d3b84486b3bbf17883ba124f93354c70441e56bde39f744aa33858acd3dc44f3e497527c643bd8ca03d8bf9d23327565330cc98eb3c40286e496a68803e3b36633b4325da3a0bc6d842dfabc13cd5dfd23fca1fa1384d93c2398fa8e034ae3f8e47d43c7e103c6d0d31ba56d02ceed04935dbc52847ab6bac433d11b93914d8fc3b9ac8d73b9aca00⟩,
    ⟨10,340566,0x3b7446cd3bcc102b3c58e6ad3c5f4d843c641aa63c6a817d3c8c1d683c7d08323c68ebe93c59d6b23c45ba6a3b9aca003b5bd1793b53e9333b4418a63b2c5fd33b14a7003a97b7763b9978963b7e173d2cddee103d72d3784100af173b1de4ef2f51ffb83f6919fd45a533a933b14ea3260b36ff348258043ad51d85349d2d3f3a68b3ae39ea29993f6b3c7d442099ad38b9d05634237ad33776b078314b8a2d4ee621ec41b4881f48be7fbb448c60ab37791c8536d2255a2c6d86291c68a24d4a86dbaa3b9ad2813b9aca00⟩,
    ⟨3,1966818,0x3b9ae8833bff66473bf5d48a3bf5652f3bf511ac3bf4a2523bf259b93bece0bd3be594c33be01bc83bd8cfce3b9aca003b31e55b3b381abc3b44857f3b5725a23b69c5c63bcbddf93b68a6da3b4d48483d0eed8b40681f3e418194a130125b7c407a55032115f2e646bebad13bf5475b2eff36994253f53c3a4484eb21cc4475362ff82a3bec6be538f4fff9316fa7924bf3c55d40f7359a350cddfa2dc0817c4f78dbbb361c914434cb2ee02c1a534033aa73533d9a508d4813b80937a8427d37ab3c6f3b9acd403b9aca00⟩,
    ⟨9,1570569,0x3b9b56db3bf724953befdb243bef865a3bef46c13beef1f63bed34cd3be80e203be12fe43bdc09383bd52afc3b9aca003b4e8ae03b4ef7a13b4fd1243b5117673b525dab3b5913fe3b7cacf03bd3a7be3435898e3fd37d853a7ddced2d896d5732e22c743d1fd8aa4461fe732e6cc1d23a62f4a040ab202b3c0992824385c92f3d36a1ff3b11afda418a60fb4471b6044603792845cb3c62343e669241ead4b94eef9c413554d73528946971305b0e521cded6f934097e7436474dfd3eaf42ac51ea564f3b9ad1bc3b9aca00⟩,
    ⟨5,2896011,0x3b78d1f33ba5d49c3bfca1c23c0093cf3c0389593c077b673c1c322d3c141baa3c0952fc3c013c793bf673cb3b9aca003bb6bfaf3bb60b073bb4a1b73bb283be3bb065c63ba53f663b9d83b93b0a99b8373c627335e5c4d041c2e4a8452bf2e644277f533dd8ddaa34a9ab7128a74cc832a41640371d571b3bb5739d389f52ea3b521db43a7d7bc026a8acfe384f15e02e2728d2443b3fa735883aed365209552b26ccaf1fc8bb1032aaed5840a2d2134ff521ff454b649549f0049044d58ed6431e25253b9ac93d3b9aca00⟩,
    ⟨4,6426873,0x3c2e43cb39d76058382da922381a4f5a380bcc0437f8723b3792dae037d359d23829586a3869d75c38bfd5f43b9aca003d4ed21b3d5589b83d62f8f23d771fc83d8b469f3df568813b473ebc3ac9da5c3f42039338b731af36ab12623146e6a842f8f91335da73d83e28011747743e0c4095622b3749a98538c4584621a771a2376b7d7c3b3a92013d022d753cbc5d223b44cae23f5d4ac0397801972a0e5c52266f6d263ec520c64b93ea3130a782002500e43530cd00582cb85458458de8ca4c6cd9d93b9ad1fb3b9aca00⟩,
    ⟨12,3613032,0x3b99d4bc3b8754ff3b917c7d3b91f2a63b924b443b92c16d3b952dc23b9587863b95ff363b9658fa3b96d0a93b9aca003b9c89183b9c87f23b9c85a63b9c82343b9c7ec13b9c6c9b3b8494473b8cde462b1b4bd1421ef7103a8e395341af87cb2a31baa53d3d60d14461a9443c201511363e069b2710ce2e3b6019253bb897d73b0e04f839a5ce4a3788eeda40be08383d2b932a3818c012367821d04876ef4045aa29554694a2ba51370456382816422645276d4ddc09e14a5d91e24fba77dd3c7d447a3b9ad17a3b9aca00⟩,
    ⟨6,9900291,0x3bd556a740394cdc3dc551163da8c5a43d935d0f3d76d19d3ce0f5883ccc92d03cb164843c9d01cc3c81d3803b9aca003bd3f7e23bd6c5d63bdc61bf3be4cb9b3bed35783c1985243bd3b0c63d0a742b40983c6a44b68f4236708ebb31d818da300522d94787e79f360326252b2111b843671c4942159aa33acbe1d1425231ab3a65b3b13a89e7f3363b192b41b2db4c3e7ec7bb4a8c2e0041f49c1e3e86aecf39e244dc31223e832b3eb0ad3c7ba4f155c8482842a7c2485a4ea9b0430f35693149d8773b9ac6ae3b9aca00⟩,
    ⟨7,3538284,0x3beacfe23c4b40253b2e3da93b21492f3b1791d43b0a9d5a3ac699d93ad3dcdb3ae58b893af2ce8c3b047d3a3b9aca003baac9133bb052133bbb64123bcbff113bdc9a103c340ea33b8661dd3b72fea73e68e27342e19d0742af224c2fb1b3b4334ded153e0513813c4fd07441a1513929c9f748385f3d783b81165040388a3c3b0078ee3a6b0efb38cb3b1737cbf91c1cd419bb3706a42f44be090b48f2a4922dada2552f128437304c40682ae50bf029f1c3e63009b91a2d511e7a453459b53274fdc73b9abd943b9aca00⟩,
    ⟨11,526896,0x3ad43a6d40e9babf3fc6fd2c3fb9c6023fafdca33fa2a5793f5d43df3f211c413ed0e76e3e94bfd13e448afe3b9aca003ae02ffa3ae36baf3ae9e3183af396363afd49553b305f1639559d8639ba0dac32d476753ab997e8388107bd320c0cef308477e1296a88e649e2d4eb34341f8b385297d03748e5193cdc46c75859c8ff3ad4bc193e822b5d51f91b7239cd550853a8c59a473b1c1435086b143158321242862fb64292fffe43a8cc8133e06532412f69ba3aa42c7840a1eebd430cccd2422c1ea63b9a46493b9aca00⟩,
    ⟨7,2220747,0x3a8a320839c584763d21272d3d483a363d65887c3d8c9b843e59bf703e2dd0193df33ba53dc74c4e3d8cb7da3b9aca003b418fd83b4424c03b494e903b510d473b58cbff3b81964e3b0724ac3941c5f73fd1682f3b4d339d3e3bfcae2f600bdf2c6bcf742b0585e338b857804766ceaf40304e1b3e0d5a903a9848f22fbf083d3d6f98214032d58a4c77a8193d8d878355072af23b42b25936d84cac4682508e4f25093439aa227f2e3d1bea448ca9ce49babbcc32217ad442f103bb4f3ca27333859db23b9a3b713b9aca00⟩,
    ⟨8,2435673,0x3b3630a43cc2495b3d2c196e3d30e8b43d3484293d3953703d5293a33d3717093d1270e63cf6f44c3cd24e293b9aca003aeb24b03aee168d3af3fa483afccfdf3b05a5773b342c843b5f6c213e1746ba42419aac46da0d0e3dc462d030834fb325eab89b2cf028683bfef0514145649f2f073ff141eada203babfe504a6a06343c2fb3183e0e2c383bc9c1f04986b85f37a284ae30b7d3cc390522773301d9453acc45b7487792684cd40e4958ae146247c8dc143d91d38e3881995e31b694bf306bfa273b9af64e3b9aca00⟩,
    ⟨4,2407176,0x39e9bdfd39ac377d3eadd2c23ee814003f13c4ee3f4e062b407fdcad40318b823fc91f493f7ace1e3f1261e53b9aca003da866923db4903d3dcce3923df160923e15dd933ed609833e463e553e9c377136da88b637e11eaf362584b93c0be9a03ed1bb55565cb4603d564d50372ba5c62b84545d40b702073da9f55d587f167c3f263e9336e4dcca426d231830f5b0c445a4e36935bdcdad34f3cd922ea0aa1545e2258f3fe086c6465ff1eb374bd6e94dfa73944b1b36e033b9b6d439967df531416ad83b9bba393b9aca00⟩,
    ⟨0,11151516,0x3aa238712b5466d5367c0b4136fdd88c375f328437e0ffcf3a8a75973a9b7ade3ab22c913ac331d83ad9e38b3b9aca00376c927c375ff2443746b1d53720d12d36faf0863633737a384ffaa2381a25b942c5b1e732c3e8a833cc31922fc936a32a0aff7c3306861b3a5e6c102e05b7192f1c6efa38d9ac9f3a1fac964f7a1bac393ac4ea362dcfbc2600c6e031e8c45e41d053db320636a93027c05e284c434f32b38d2941afd4c33a33b10e3b133aad3703c86332490752490d95bd463c993238fdbb933b99fd783b9aca00⟩,
    ⟨9,2176773,0x3b9cbe8c3b9d92413b9161903b90d3b63b9069533b8fdb7a3b8cf2c43b8dd0383b8ef77d3b8fd4f03b90fc363b9aca003b4421203b4c36c43b5c620b3b74a2f73b8ce3e23c0ca0313b4d49903c3c3cfd399b3f9f35ff3aae3aa9f1034099af304a4ebd334e59bfc52ba4a6923fb58bc64a5539323406e17e3b54259a3fb062c23cc5cb1f3bb3740d38d38fb92cfce72a3f1b1a303a3d942d45e0c7103ab60fd026b233423e3a32462f99efc83e5707b3383663821e751b9a30804ef34f3bf4bf42ce09be3b99f3e33b9aca00⟩,
    ⟨12,2025282,0x3b6f844638c7648c3abd47dc3ad418023ae5341f3afc04463b73c9103b76391f3b7979333b7be9423b7f29563b9aca003b6eef173b7082ba3b73aa013b7864ea3b7d1fd43b96094c3b8ea10d3b11887e3edd981b3c64e1593d98a7e23b37927a46493fcc39f4611f23bdadc81e8c0dc033180666459e779b3bc3d7e03f05b0223c2a584f3d67d39434c496253feff9f12ae7280b32866a41412c5e6b2cbfb721280634862f12ddf6447a48d03b2742913d1a1c33295ff505349509a631a52eb1410561653b9b68443b9aca00⟩,
    ⟨7,2570547,0x3b78b4513b7101f63bd319e63bd78f5a3bdae7703bdf5ce43bf6c5833bf105cb3be95b803be39bc83bdbf17d3b9aca003b8fde453b9034123b90dfac3b91e1133b92e27a3b982e203ba3d4ef3b396d58398eeed139b3a1fa3c8e86363f7be32443d705263b96dfd233afdc2e3732f011383882fa377a7e653b713f333ab4ca7c3c4b4bd63f42a60f31240cac2cb1bcd52cdeee7c37e697ec3bd8bb833262e33d57b0f67e2027c8b2377608dd3339f182380f78ff37ef9aa529631150490ded4a24d052723b9b146d3b9aca00⟩,
    ⟨5,4827015,0x3b2f728c3bd500053ca52aac3caea0f93cb5b9b33cbf30013cf0dd173cdb7be63cbefa4e3ca9991d3c8d17863b9aca003b32b4513b3975973b46f8243b5b3bf73b6f7fcb3bda3a563a762d703a77f5364227b357363ee18c3c9de68b3b18c8053ce550c32cc767035e30579c4446d0fc3352f779302d6a0f3aef5a01374fa7233be75c1d3615003d338dc2f24487a6ed3cc4995c42843d0b3cb14a473cb0d51430af304a2a7c769634c5261c3b64f3cc2d417732247f5c672c76781934c9fa48438b2f953b9beb053b9aca00⟩,
    ⟨11,224394,0x3b8b67b33bd3ff5a3bd7d5a23bd802493bd823c53bd8506b3bd93ad43bd553c73bd01fb53bcc38a83bc704963b9aca003b8e6bab3b8ea3c83b8f14013b8fbc573b9064ad3b93db3e3b9955ac3b91adf93ef6eb793936f8583d4f8aec3ce2c3a03aa6217939ad8f533e9951962996b9612ed2755040f8b7493bbce31a3caf92ea3b6f21773c282f4039c733c44d988b4f2f71036a47123ffe3a8eee4c2ce8843945f02ece29d40d51277e329f38883f293b0ce51e4306d8104d5faeb44c9d7ef3218ec7b33b9d08233b9aca00⟩,
    ⟨10,122298,0x3d26e07a36ae58ec3952b6c2397175353988840b39a7427d3a48aa563a5dcc513a79f99f3a8f1b993aab48e83b9aca003c0bf4f13c10e5bd3c1ac7553c2999ba3c386c1e3c867beb3a0dc9053af2aef9372fd8f236197da33a56b5733e10f09d33eed7803d766c7d426a05322ef26ffd2fb690ba35d71aff38872d392820799038fee4ff3acb547d3df41a7e4081d6de2d78cb8a3a71fbca37db96193ad9b0a23aab7f133f463176504ade5054601a3d53ccd02b2fc989052b4a9399296b10e83bcafe673b9b20f63b9aca00⟩,
    ⟨2,5133990,0x3e934b1d3c6ace9d3948f1a539247ee0390928cc38e4b60738255b7a385cb26238a67b9838ddd28139279bb63b9aca0034bc49a634ee3410355208e435e7c821367d875f3992324f3b28a6df3fb4a8434c1e9ff633216ab33726ff9f36448c9e441e7efe2b48ee6846823ec345077c603ab5209349acf5d43797c3fd20631506397c6ca346789c5341058a4638dd527c301c800b4c2d42ba3b18217837acee1135c260e73eb1f0db384af8ed3996d96245f52fd43fa376365799241637ae697b396df9d03b9a8a4a3b9aca00⟩,
    ⟨4,12733167,0x36a5d96a387d5056388d8fe6388e4cf9388edac6388f97d83893787838c3ed90390489b13934feca39759aea3b9aca003912854c397b8b6c3a4d97ac3b88aa0b3cc3bc6b433f1d2f3b2e6c313c4fa6a445d48ccc3306b9a43c8456f44795d81831a26f5d3490b8cc36864c0648daceb93f93936348be49fd4068929c566e146a3eeacf733ca01cac3c714b9f3f94b5d1406f6f663df7c8693e6eb0ad3a2e478a3fad3aa4473aff7157252a2647dbff4237e4dbe428b735e52b37982b343d7d2d3749b0b83b9b8d7b3b9aca00⟩,
    ⟨11,28824489,0x3d1b51e334e362423283da0532683c8e325386753237e8fd31a6ee4c32462c07331a7e5633b9bc12348e0e603b9aca003e01acfa3dc120fa3d4008f93c7e64f83bbcc0f637c0e9bd407123cf3b4a11c83a3ba54b4508992c431ec52145f20d76447cac7f4d10a1813930a2a947f85bbd30a7856242e3463a3ef51d901e9bb04d3871963836cf09073bfb58624451c63536e819ed31fe63e74a6735a64df28abe38f41ce72aa9217a3e599ffc46bb438e3dab3e87407a5b4f3585046c35a88ded2c40ddcd3b9be0b63b9aca00⟩,
    ⟨9,4688226,0x3bb89ffe3b271e363e9789293ebf8e063edd91ab3f0596873fd7b00d3f93e1ac3f39792b3ef5aaca3e9b42493b9aca004574bcf7449c519242eb7ac7406238963dd8f666307d88bc364c81b93fe928183f949fe13d8090b439bc4f24393184ff2de9550545ce8d9a32be71b24120a410278952ae1cf6c74333fb81e9261004583d79cf40389224df3f7d355738d2aa0441ba5ea43c9ea94434a12c40353a68c5292dbd0836c686144a73ed8642fd3df9481a4e353b4c4b803c9192643f775b033c87ea6c3b9aa40b3b9aca00⟩,
    ⟨8,5964477,0x3b221ec73c0c7dd33b83110c3b7cd1eb3b7822933b71e3733b5118093b55b3283b5bd7523b6072723b66969c3b9aca003ae21ce93aea9cf03afb9cfe3b151d133b2e9d293bb4ea653973e12e3bfc16b045a1c4964cee85a444e43c5142b6d50a455a6dbb3f5b335a4d145c723962d9a7243e0cba3d1242083bee6f7b3e0448573cffc0253b21e0ea4190ea4946399c694076ff9731c92fe543c43ea146d6e5b541fd9d0d3871ab994b3180b85a4844053ee346ff37d100cc2b7703e5390d72e7425cc4ad3b9b31983b9aca00⟩,
    ⟨12,8398227,0x3b54d0f03a5bf4cd3ab8b7f13abcef5b3ac018eb3ac450563ada73443ae678b03af67fea3b0285563b128c903b9aca003b6750513b7465013b8e8e603bb5cc6f3bdd0a7e3cabb7bd3bd1ed1a3b39ce143a86d1d9391c0b1a408d42c83dd6667245afc93e3a2c4c86379f0b131fb116bd2b1c4c3e4e22f71d3afedc543d40a7393c82df3d3f7e60a23a789a3d3d2393e12b8444c344648cf64a6f247a344eeb6d24b6f9b735b513c62e4bb0983d5610ad2dbe48e72f51c29a404dc57748cd70b1323862b03b9a16253b9aca00⟩,
    ⟨7,877833,0x3b321abf3a90fb1d3bde37583bed5cfe3bf8b93a3c07dee03c5764853c4b9add3c3be3523c3019a93c20621e3b9aca003a7067a33a768dd93a82da453a954ce63aa7bf883b08e80e3b71ab1d3c85364d3da957a332477d603d883fc52e61349838d3d3c539a110be29f287d73a99410835993f923cdfb16b3cfdde42358d0c1139df3edc3d7e71233cdf12152af4e63c308634ff4435022b38b74d282d70d20a41dd2ab8357f77924e9987b83111dd774285822f23ed806d35a59b891c4a6c1937da4eda3b9bec403b9aca00⟩,
    ⟨1,2270697,0x3d51c1703c9638c039c7f2f839a74ce3398ed054396e2a3f38c2c25238f042cd392cee1b395a6e96399719e53b9aca0040d32d26408a36a53ff849a23f1d661f3e42829b39c1b23b3f1eb0c839d4372537381e15450844cb38d2c2b23a29251142dd45ab41b769362f6caaae3b3fd1d24e9034304c95b1703eaa09652c5c028b3a91934c3d637d003a71bef332035588466da46b52d4afd93a913ce945f82d3d38ddf6d22315388a36730d834f203c42365f4487350376974177709941a3dbab4ab22db93b9b4c123b9aca00⟩,
    ⟨4,3165903,0x3a6a50f43af945ee3aeecee43aee551e3aedf9c93aed80033aeb00b23af5fd473b04a3633b0f9ff83b1e46133b9aca003b1d06623b2fb8393b551be73b8d316c3bc546f13ceca7363cc2a0123be585f034de22c33d0e922a3c6adb48359f04be3c31649f39141e9c4a8910d939e0c4e22d522a8b3d637c993ccbe48940f087fa3cfe985f3b80258d3a641d4839bf9533319741b629abb1dc3a07fda63be9db8f418372bb5bcbb73b4b127a962ff3730b3e9b28ca465941d4490f10de4e47e138261f27d23b9ab4743b9aca00⟩,
    ⟨10,3361953,0x3e7041b0355356233881474338a6469638c2061438e7056739a941da39c85a5c39f1d0603a10e8e23a3a5ee53b9aca003c675f043c68a9573c6b3dfc3c6f1cf53c72fbed3c875f0a36bd576d3a7fa7383e37810546d096243ab7b1854adc80343d4c51653e2c35db3d04f3f1469e7ad137f263412f991bac35fb722025e00c343743bbaa356cffc6390bceb94e3ed9463770b1d2246c35b736cc51d2408a2be5360c55702e39a01d2a053a002bb367cd3def3718418e41f23c6073d6307ec2fb28811d083b9a26a53b9aca00⟩,
    ⟨9,7116966,0x3b8231683bf80d79393aae2a391accbd3902e3ac38e30240383ba2c73871953b38b9832a38ef759e3937638d3b9aca00335a8a61340e74f835764a27379209ee39adc9b444c877743f3af9ed37cd7b3137bef93440b21dc44666fce0323a92953e79d9cb478143f23dd9696944fb59972b42a8653180fb1841e11df54b36ca5639dec2903dfad41f465f1db648773c085391644a43da18a349ea588f2d7daca22ffa14153e8431fc2e6a89d52b24ca8532d362c835bce07638122e472f5300604039cccd3b9aee973b9aca00⟩,
    ⟨2,1199958,0x3c84b8a63bd16bc73aed32763ae2d2c43adb0afe3ad0ab4c3a9a34e43aaa3e363abf9ff83acfa94a3ae50b0c3b9aca003a02bfb03a06481c3a0d58f43a17f2383a228b7c3a5a5d5a3ba9ceab3d4b351437ca0954439ec44a394ff4f334adbb8f36cc43e53ce5b32141bdec2f3be89a9034800bda469043033a52e41b34fbd7303a28e98c3c44b3b93caae3fc38d2a6542bcb61532dfeb0eb3ddc4a9f45b453783768499a4475dd8856c6f8d82a9a28c3294b88e3425d89983417472b1d57b0c03175ec123b9d43103b9aca00⟩,
    ⟨11,2417922,0x3b9f1fd23b422c463b2943843b2821aa3b2748463b26266c3b2034b23b27de073b3215233b39be783b43f5933b9aca003b7a292d3b89ff323ba9ab3c3bd92d4a3c08af593d02e4d93b6bca923b75d77f3b73539f3b361ffb3a71ea483ce2e7093b9836283c31380939eb4a9a38321f0d3e8e9a964091e2f73b8782b639bb21b33b7ec9563b3642504188d30144118a4937dc570e1c9c9b8737b61e875011e2423acf002d2bc2c2b33d4bea523ae0714d4b5efe91331df56929b55696244d52cc52dd05a23b9a23a33b9aca00⟩,
    ⟨8,3220077,0x3b5f36b13f9d0ebd38842ab5383194b537f3a43437a10e3435ef7ab2364a2fa736c320ed371dd5e23796c7293b9aca003666da9736e736c637e7ef26396903b43aea184242d62f314383d049435b247b4266b97b4a7673ae43ca79eb37a155ea349fda6c3cb095673fec0f7d48bc0c3c2d5b04af477ad99a3ca420b055a1c9af3d4adffa3fe29d2348259bc747cdb66848e4f702334361a435e56ea951dc102135cf780b499a623a3e7e55023cd4b55c3b41b5623371953e39c57cd6354383092c2c4e323b9ac4103b9aca00⟩,
    ⟨11,3143664,0x3b54d125406e8d3442108fef4223900f4231d0264244d04642a890ed4237b47e41a1394041305cd14099e1933b9aca003e82065f3e5798033e02bb4b3d8370373d0425233a65bbdc3e2dbb733b9eb0ba3179e717452faf0f409a7ebe361b69eb22cd977930dab27a4ddaf36625cd594239a550e13d4360353cf4424a54e98a313b446b763c7df61c3c6d14fd471403e233790d85278b90a3368b143f33c4f9993b7ceb903c341d2b41e830663ca424b83211f0af459a327d426c724f42cf03f039184be43b9acd243b9aca00⟩,
    ⟨0,708219,0x3ba6c00d3c7817423c20daec3c1ce3d13c19ea7d3c15f3623c0122133bfabc923bf2353b3bebcfba3be348633b9aca003c39fef33c351eb13c2b5e2c3c1cbd663c0e1c9f3bc112233b5a036d3d408de6411dbee93c612e33366958093b00f0fc2ed0e6934802b3e340fb78393579de3e36e41fbe3680b39a3ac1a7fd3a52c3ad3b85392c3e3d50323bd7afc236316b8f40ba71c6450e4e163bd5340d37cfa9d33dce56db3975665d3820f94936cb021d5630020c1f9a2b891bdef9d54abe9a3e4674a4bd3b9a5f913b9aca00⟩,
    ⟨5,2025603,0x3b531d383c073e103cc0e85f3cc958d73ccfad313cd81da93d046c1f3cedd1fd3ccfaf253cb915033c9af22b3b9aca003c7a56ef3c69a7c33c48496b3c163be73be42e633adc91de3b142c413a9efa163a2ded623a576dbc41d06c8f4300302d41c1e9c53e84fd873bfec53d2ebb9350281b1abf337438c83b7ab43b33cf87e13b7b17fa39669c0932b01c02384a51824893362c3d4ece1643bb2717207a2d4c2f349e442b6727f031be2a1a3d18ca8d1eae39f238f9529a3d02205b48ceadf846e5272b3b9a9c0a3b9aca00⟩,
    ⟨4,1079826,0x3b2a75983a62ad6e389706113882215e387275d8385d912637efe07b382a8f133878cd3438b37bcc3901b9ec3b9aca003ae3e5683adf40583ad5f6393ac8070a3aba17db3a70b4b03c41654f3f9086ed3967846a3a3a66bc301cea053a403cf53e2110873958430845f6ac0642af04fb5c15855747f6ddd93c3a218c4a900c963d2b2c983bc27b653b285eb14a24fa724f84017333a29ba34033575933702b243e49251844016c464215c5f0303dbee24cfeaae23528069b343d0d9535c628d9294b32fb3b9b9ab03b9aca00⟩,
    ⟨3,1338324,0x3bd1bed33bc7212c39be75f539a6cb4439950b3f397d608e3901206d392abb06396233d2398bce6c39c347383b9aca0032c17d65334874c63456638635eb49a837802fca3fd4a78b40436770371069043ef515e33cf9acd84da0d17044d39d562e2bc6b32fe71a6d3bb9904330ce6716299dca68322e08153f4aacd714c14c483620deba3c14e3dd413af1e3366652733b657a66398afb3e3ac42a15356ba97d4695f1af3da2167d36f85b0e3768f99636b55bb734cd604349492e0539e1fff433f108113b9a67a93b9aca00⟩,
    ⟨10,962955,0x3abb69db36b99671367690743673848b36713b9d366e2fb4365e312f36b1fabc3721b22337757bb037e533173b9aca003780301637e4270238ac14db39d7f9a03b03de66412f4efd35b6d86239481bd84286a9673b4ffd283bb7a2264d9462314010ced3427dc48d3b784b403de3008a3449d0992ed2f1473a6690cb246b20d838d972443858627332a7cc9a3b9e83d53efb409a3a11b19b355783e437e80f9f33e747aa39f2607633185ea5485e439c43fbb1fe379a6d85204ae68c1d87d3b23f5cadff3b9b6a763b9aca00⟩,
    ⟨9,1015062,0x3bb69a7e3bae7c443a9b3a4c3a8eb74c3a85550d3a78d20d3a37224f3a4d5cca3a6b00193a813a943a9edde33b9aca003a88a1f13ab08dfd3b0066143b782a373befee5a3e66b3133d6e20f73b21f8ac40cffead3aa9b7bb3cae9a18394332273c19bd7f4357d6fa2c49a8e94717ee50463f0a1b3cf79f843aff41a841739dd23c683e953aa2ff2931634601308be1a41ff0df043088b6b247c907a12f6450d12bffeb293a4961983b24b786395570f83d5bdfd2249845df53cf28d44527a04e344c8ceb3b9ab04b3b9aca00⟩,
    ⟨6,2037504,0x3b93a8dc3b10c4e73b42163e3b4454203b4602883b4840693b5405473b5871933b5e574d3b62c3983b68a9523b9aca003b98f4573b9838863b96c0e53b948d723b925a003b86c2833a8ef55339beb5f144fce3e339cc07aa44bf086c3b90c72a3b9db28a350bd1ae3919ce1c530e83fa27d795f32b8421ab3b0fb4733ad759923bf77e523e1165993cc2bbcf35f19b0a240e43fb3b63ecaa387e82e9478bab9d46ea75d236b0913b408708b936e8e0b0230c659b2c8820483164f7304b0706be391c65223b9a8c743b9aca00⟩,
    ⟨5,1627764,0x3be27bd93b4156673a8db7c73a858da83a7f6e113a7743f23a4c66d23a614d053a7d2a9e3a9210d13aadee6a3b9aca003abe7f123acfb3e83af21d943b25bc173b595a993c6937033c26f5263b0472483af7ab103d3694db3e5f30e034e3213f3062aa8f463200d537ce31d03d6fcdf92bac1aa738b8fa493ca4c55141d3fa943b95ae163c17a8e148aee1e63393981f3fc0ae263fd101824ae7fee82d9c7dcc502a44c9558e5f38449715602219987538e130de3c6b75ad3ab7a9f731d2b3c54cffe87d3b9b5db43b9aca00⟩,
    ⟨10,5037315,0x3aafb883373584093669153e365fca643658d240364f8765361ebe6936767f2236eb801a374340d337b841ca3b9aca003738a9033702ffa53697acea35f6b0d23555b4b93205da5935d06a233b68a361437662043745b80b3766b5ae4a25c69d3cf7d13534d70b843fb13fec40d547fb3bfa44ce2bc463703ac4d3ef282cf7133898768934fbd8c33395ad7c2fc2ae1237038bca46b53b85374a065b55b5f6c03779ab5c34b56ec63d2164d93e932d5e412e4b594c9740aa49ed342a4f0d0e322be5c1e33b99c7ff3b9aca00⟩,
    ⟨1,867879,0x3c8beb6a3c4b085d3aba1a813aa7e1263a9a36213a87fcc63a284fa63a3f774c3a5e56d33a757e793a945e003b9aca003d48b32c3d3e66ed3d29ce6e3d0ae9b03cec04f23c49503c413930593d19fcae35cbe1363bebb50d377953f43d08b16f3eda2ec73dfd478f458191f33d95325e3aeda5a941bfd5623a83e5652f3e344d3cfc1be53f4d9e7f45051cf73ffcbaf4461ff2df3cb153415180535f1eab69af3f5865b33a2275a42ed3a68429fc2375415d0526488bcb383cc17d4b3f76af6c1dc539183b99017e3b9aca00⟩,
    ⟨7,1325673,0x3b4562793b218b983b837e553b87f2183b8b48ea3b8fbcac3ba71c6b3ba657443ba550663ba48b3f3ba384613b9aca003b796d033b7ade073b7dc00f3b82131b3b8666273b9d2c9a3b66e38c3b595506397846f4388dbafe3c24eaef3c198dcd3ec0d6bb3d0b781f385c970936aa316d39d9dfc4308140893b77d5b3382ffccd3b6fb8ef3aaa0eac2958578336930d8d27e73aee32d3fad345a86854277dc0e93836c09620091a5233eecf5e262002ed282be6982de743e6356a9ff937b6bab9462f9c073b9ad8063b9aca00⟩,
    ⟨0,8570037,0x3c59aea64983a7cd44aa6b244471ffa74447af0a440f438e42e70f4342724aef41d69a7f4161d62a40c625ba3b9aca00443580d54458e062449f9f7d4509be254573dcce47a2c2884438921c458a395a36af3c4847338b7336f659f553db66413a3183f7447c0c24436d64844251064f4e2c375f447cd3f13d01cc10291290903ee3b0f53e957c513b7f75323f5ea8673b915f714244ad2948ff5c0e45d335c13c67331532aa33e1370a10d14afeab2d447d8b94445f609e33098a1b31f1a1ff2eb69b323b9c45b43b9aca00⟩,
    ⟨12,737730,0x3b6455c537e755d93a6c1d163a896bf63a9f671e3abcb5fe3b5694153b5ad7743b60869d3b64c9fb3b6a79243b9aca003af609673aed16cf3adb31a03ac059d93aa582123a1822b73ab1cb5e39db7cc43e11dc4b3a88c7693bfa069e3aa4b00647d834bb2ec40e344452338549baecae4c74dcf941764c3e3a2ad88741c427df3bec11303d918aeb30253d3041407b8835c571f04c58e141361d463a29090c883f5a9662420d883f36c34a8c49a51a701efd2e7134e6ae8b328b52a92d67e5572a6aeda93b9ab5d03b9aca00⟩,
    ⟨0,2754954,0x3c290bba459951c93ee08f403e9257dd3e57ae533e0976ef3c6ed4263c6193843c4fe8003c42a75e3c30fbdb3b9aca003f45fcee3f8d0fc7401b357840f06e0241c5a68c46289d1f3f97c36b40706aa43af7a08d408861a23ff81f034439be4c44bb6e2449115bd53557597f476404c1471b396d369095113f98f5792c5fa82e3b35389e3bb1d3a23db9154a42b19f8f39f9db20492700d23c28694d53165a4441caf9f83ae233123950684b309ccc035320619727d8296a27e1771437c2a53b3f9bd4af3b9ac7303b9aca00⟩,
    ⟨10,828264,0x3c2feeca3b1cbb4a3a264f4a3a1b1bd63a12b53e3a0781ca39ccb3a739e9950d3a1016e93a2cf84f3a537a2c3b9aca003b92f7c53b3007923a6a272c39415694381885fb31fd4c713d0415894061a4543b6c03f5451c83244473fec939a6f3bd43bd73bb3d0e5c5949cfec1d346d81fc3f3723c23bfe09bd3f5add364f9036673c8d8db83ff1f4da46ef1d0339534a3438615fa538ec569e3a1992524aa920d6478054153db4d9ba1f4ba1d24165de1934a5faf03311acdd328fbbf3570f691048ce2f833b9ad3793b9aca00⟩,
    ⟨9,693426,0x3ba8a1a83b6d4eeb3b72f4843b73363a3b7367823b73a9373b7502303b775ead3b7a84a93b7ce1263b8007223b9aca003bd1a0453b975a343b22ce113a73fbde39c529aa362c70333c2e093f3f30044937fc86ed3a9914d4368b2feb36852aba322df623487f4fd23220b17c3406ea96479226e34779c8633937c36833a3f3763b632b093a6a69ae3c11cc4643bf426b3c29a5043a7978de30f501bb41a7be705161de5948d7e9142f902154312c4aea3b7288c428a474cf57b9d1544f5285f5366e2bfd3b9ac0ca3b9aca00⟩,
    ⟨8,3887052,0x3bd6fb0d3a037cbd3a5245dd3a55daa43a588a3a3a5c1f013a6eec173a81a9f63a9aa71e3aad64fd3ac662263b9aca003c0254683b87d9183a92e2793923708a37b3fe9b3024c8af35cd223d3578508d37f2e4b1330812334167d1a1375733303bad25fb47ada81f302d67ca42a1d5953dab3cad2d1e440538afbe9c2424e8723b8d2104398894d6394957a541578a40474590a04bd1669f3246fa0c4bbbec4741b82aa23926e8852bad43702e727013270bb97e34bfb8dd3f4c371b435d97924d18a4313b9ad0013b9aca00⟩,
    ⟨5,124959,0x3bd8fa413b70dd303afe74e33af941993af55b223af027d93ad4da983ae1398e3af1b82c3afe17233b0e95c13b9aca003aa4fa483ab4d1363ad47f123b0403dc3b3388a73c2dcc8b3be9703d3a7515c93a5bb3833cb44e9a3b4afbb538f61ba23987d6754b5037943c8c6f7b37235e03306f13783a5986903af594b3400ca07f3ba6cd2737d8e1463b946d7341d6807f523d65793d62d5a13e5d0b413904efda346404e9449826d13b2415cc3416729b15ed3369303a108256ff5fa137b6a9d235c3b3fd3b9ac3683b9aca00⟩,
    ⟨6,2973282,0x3b9220063b03b1133b69deeb3b6e83e93b71ffa73b76a4a63b8f06dc3b8fc30e3b90bdfc3b917a2e3b92751c3b9aca003b5dcbef3b67571a3b7a6d6f3b970eee3bb3b06e3c4a7a753b7e797f3ab25df638f9cab03a609af63d09bdd539a8d1c23e812040355ef4b145d766fe45524258259af59d29847a2b3be832223acb3a033d824d3940e60d5e3750d9184243eb322e73b32b27a191b23975f5a3495d1baa44b42e0e4821bea94c5e144131e257d839233bfb30c621fa26643fd933cd833e4ece55373b9adbd23b9aca00⟩,
    ⟨1,1064724,0x3af7746b3b1ec7e43cc522843cd8552e3ce6bb2d3cf9edd83d5eb7d53d4278f83d1ccfd13d0090f33cdae7cc3b9aca00394500243958c6f73980549e39bba91839f6fd923b2f763839bd24c83c90285535df076d42764e8d3ce3ac082f2b3cc24a774d1d32cb2e6a26316d1b3f4ec5d144b6df844112da2939eea22e4403088e38d2bb052fc271d62f797b7537490eb73007bcb533cca7e5459b0e1a54fc8d9c50fd3ff73e20b65048562c2b3df9d340372dfdd92cca2bcb36f66888313d6cbd31f25ff03b9ac3473b9aca00⟩,
    ⟨2,1575354,0x3b16a2ab3c9701f23d27ab943d2e3eec3d332d6f3d39c0c83d5c465a3d402e943d1ab98d3cfea1c73cd92cc03b9aca003c97a1c03c2b817a3b5340ee3a0ee01d38ca7f4b321e1afb3fafb46a40c73b3e382003383a637b6f38f845af3725065e3dc0e9053602197d3f20edd53608f2772f0455af483e860737f8fc3a27ee0fd3385fe6923ba0b9bd3c5c40c444fd0be337d99acd2becc6ac455b51064a66f6e547a155c23d52ca063f52b21d31e98e1f40da7dec2fef425736f8e7cc172883f0300a480e3b9af4323b9aca00⟩,
    ⟨0,3764235,0x3bc4259e3e776c953c8a8a673c7423073c6355803c4cee213bd74f6d3bd387163bce7bf83bcab3a13bc5a8833b9aca003aa3c5b73afca54a3bae646e3cb903263dc3a1de433fd4b53c1ee8803b8ab4c536c7e1b941c042163db524bd352431d34f2b60793226835635903f6f428f125a46929deb4bdc45093d1fccdd37bf3da53d85bff83d23e37b328001af42352ee236a622e03e284be44431ef8f3b64b921352ec2bb3928d4d84b689b8547635f9a3c8fec4649d3a27e40dc8b4315389654352bc44e3b9adf913b9aca00⟩,
    ⟨7,8278641,0x3988deae37fdcb393e6e0c2f3eb8f7dd3ef128a03f3c144e40c569a04072bfa6400487ae3fb1ddb43f43a5bc3b9aca003712a0913765923d380b759539044a9939fd1f9c3f1ba39f3810243d39e528613d43ea2e29ee55c942f4e7c533f5acc748456772270df91234d3f85b3f6cc6ae4227c2ac2d22a0a24167eee32483781d3d1d5065456d2f56472921233c48e8494b34026e4a1c16812cd2d3a84f4a3436432df6fa464fe4293f87fde33c59459437c9007334c53b723be211303b9c2d3336424dc33b9ad0f73b9aca00⟩,
    ⟨5,5005701,0x3c7d0b503b1f9f1f396fe0ab395c40bd394d88ca3939e8dc38d2e13b38ff5fc7393ab32d396731b939a2851f3b9aca003841c1b1387a1da438ead58a3993e9633a3cfd3c3db776d43c64e1b9371c4357374e79233f0e37813d2661523053eedc327dc49e4665fd273a94671b3dba57d12b4ab7d8438bb6c3394aceac489fc7033f5a87f74221cb7c334b09133ac5a1653cdea0b44002391a40eb463859de647048a096eb4fefecb3440053a828bd3ca3418cdfb33455c06327cdbcc3373e28dc356ea4e33b9ad0573b9aca00⟩,
    ⟨12,22500000,0x3b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca0077359400773594003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca00⟩,
    ⟨0,12600000,0x3b9aca003b9aca003b9aca0000000000000000003b9aca003b9aca003b9aca0077359400773594003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca00⟩]

def amplitude (n : ℕ) : ℝ := ((n % 4294967296 : ℕ) - (1000000000 : ℝ))/1000000000

def interpolate (x : ℝ) (n : ℕ) : List ℕ → ℝ
  | a :: b :: t =>
    let m := n / 4294967296
    if x ≤ (b : ℝ)/1000000 then
      amplitude n + (amplitude m-amplitude n) * (1000000*x-a)/((b:ℝ)-a)
    else interpolate x m (b :: t)
  | _ => amplitude n

def spline (i : Fin 633) (x : ℝ) :=
  interpolate x (splines i).packed (if i.val < 333 then knotsA else knotsB)

def placement (i : Fin 48) : Anchor :=
  let t := anchors i
  let w : ℂ := ⟨t.ux/1000000000,t.uy/1000000000⟩
  ⟨t.lo/1000000,t.hi/1000000,t.rad/1000000000,
    fun a => ⟨(t.bx+a*t.sx)/1000000000,(t.by₀+a*t.sy)/1000000000⟩,
    fun _ => w / ‖w‖⟩

/-! ### Checking the 48 placements

Both endpoints of each affine path lie in the same open ball with
a margin of 1/1000. In this test we use the given axis before normalization
and 1.73205 for √3. The two changes together cost at most 6/100000. -/

namespace AnchorRow

def target : Fin 48 → ℤ × ℤ :=
  ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),
    (0,0),(0,0),(2,0),(0,0),(2,0),(2,0),(0,0),(2,0),
    (2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),
    (2,0),(2,0),(2,0),(2,0),(3,1),(2,0),(3,1),(2,0),
    (3,1),(2,0),(4,0),(4,0),(3,1),(3,1),(4,0),(3,1),
    (4,0),(4,0),(4,0),(2,0),(2,0),(2,0),(2,0),(2,0)]

def check (r : AnchorRow) (u v m n : ℤ) (a : ℕ) : Prop :=
  (1000000*r.bx + (a:ℤ)*(r.sx+u) - 1000000000000000*m)^2 +
  (1000000*r.by₀ + (a:ℤ)*(r.sy+v) - 1732050000000000*n)^2 <
  (1000000*(999000000-(r.rad:ℤ)))^2

instance (r : AnchorRow) (u v m n : ℤ) (a : ℕ) : Decidable (check r u v m n a) := by
  unfold check; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem verified : ∀ i,
    let r := anchors i
    let z := target i
    0 < r.rad ∧ r.rad < 999000000 ∧ r.hi ≤ 5000000 ∧
    (999990000:ℤ)^2 ≤ r.ux^2+r.uy^2 ∧ r.ux^2+r.uy^2 ≤ 1000010000^2 ∧
    (z.1+z.2)%2 = 0 ∧ (z.2 = 0 ∨ z.2 = 1) ∧
    r.check 0 0 0 0 r.lo ∧ r.check 0 0 0 0 r.hi ∧
    r.check r.ux r.uy z.1 z.2 r.lo ∧ r.check r.ux r.uy z.1 z.2 r.hi := by
  decide +kernel

def raw (u v : ℤ) : ℂ := ⟨u/1000000000,v/1000000000⟩
def start (r : AnchorRow) (a : ℝ) : ℂ :=
  ⟨(r.bx+a*r.sx)/1000000000,(r.by₀+a*r.sy)/1000000000⟩
def path (r : AnchorRow) (u v : ℤ) (a : ℝ) := r.start a + raw u v * a
def approx (m n : ℤ) : ℂ := ⟨m,173205*n/100000⟩

theorem at_end {r : AnchorRow} {u v m n : ℤ} {a : ℕ}
    (hr : r.rad < 999000000) (h : r.check u v m n a) :
    r.path u v (a/1000000) ∈ ball (approx m n) (999/1000 - r.rad/1000000000) := by
  have hrad : (r.rad : ℝ) < 999000000 := by exact_mod_cast hr
  rw [mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by linarith)]
  unfold check at h
  have hh := Int.cast_lt (R := ℝ) |>.mpr h
  push_cast at hh
  simp only [Complex.sq_norm,Complex.normSq_apply,path,start,raw,approx,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [hh]

theorem path_inside {r : AnchorRow} {u v m n : ℤ} {a : ℝ}
    (hr : r.rad < 999000000) (hl : r.check u v m n r.lo) (hh : r.check u v m n r.hi)
    (ha : a ∈ Set.Ico ((r.lo:ℝ)/1000000) ((r.hi:ℝ)/1000000)) :
    ‖r.path u v a - approx m n‖ < 999/1000 - r.rad/1000000000 := by
  let l := (r.lo:ℝ)/1000000
  let h := (r.hi:ℝ)/1000000
  have e : 0 < h-l := sub_pos.mpr (ha.1.trans_lt ha.2)
  have b := convex_ball (approx m n) (999/1000 - r.rad/1000000000)
    (at_end hr hl) (at_end hr hh)
    (div_nonneg (sub_nonneg.mpr (show a ≤ h from ha.2.le)) e.le)
    (div_nonneg (sub_nonneg.mpr (show l ≤ a from ha.1)) e.le)
    (by rw [← add_div,sub_add_sub_cancel,div_self e.ne'])
  have eq : ((h-a)/(h-l)) • r.path u v l + ((a-l)/(h-l)) • r.path u v h = r.path u v a := by
    apply Complex.ext <;>
      simp only [path,start,raw,Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im] <;> field_simp <;> ring
  rw [← dist_eq_norm,← mem_ball,← eq]
  exact b

theorem raw_axis {u v : ℤ} (hl : (999990000:ℤ)^2 ≤ u^2+v^2)
    (hh : u^2+v^2 ≤ 1000010000^2) :
    ‖raw u v / ‖raw u v‖‖ = 1 ∧ ‖raw u v / ‖raw u v‖ - raw u v‖ ≤ 1/100000 := by
  let w := raw u v
  have h₁ := Int.cast_le (R := ℝ) |>.mpr hl
  have h₂ := Int.cast_le (R := ℝ) |>.mpr hh
  push_cast at h₁ h₂
  have hw : ‖w‖^2 = ((u:ℝ)^2 + (v:ℝ)^2)/1000000000000000000 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp only [w,raw]; ring
  have lo : 99999/100000 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hi : ‖w‖ ≤ 100001/100000 := by nlinarith [norm_nonneg w]
  have pos : 0 < ‖w‖ := by linarith
  have unit : ‖w / ‖w‖‖ = 1 := by rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,div_self pos.ne']
  refine ⟨unit,?_⟩
  have eq : w / ‖w‖ - w = w / ‖w‖ * ((1-‖w‖ : ℝ) : ℂ) := by
    push_cast
    rw [mul_sub,mul_one,div_mul_cancel₀ _ (by exact_mod_cast pos.ne')]
  change ‖w / ‖w‖ - w‖ ≤ _
  rw [eq,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end AnchorRow

open AnchorRow in
theorem placements (i : Fin 48) : (placement i).Valid := by
  let r := anchors i
  let m := (target i).1
  let n := (target i).2
  obtain ⟨hr,hb,hh,hl,hu,he,hn,h₀,h₁,h₂,h₃⟩ := verified i
  have hr' : (0:ℝ) < r.rad := by exact_mod_cast hr
  refine ⟨div_pos hr' (by norm_num),?_⟩
  intro a ha
  change a ∈ Set.Ico ((r.lo:ℝ)/1000000) ((r.hi:ℝ)/1000000) at ha
  obtain ⟨unit,err⟩ := raw_axis hl hu
  refine ⟨unit,?_,?_⟩
  · have h := path_inside hb h₀ h₁ ha
    have hz : approx 0 0 = 0 := by apply Complex.ext <;> simp [approx]
    have hw : raw 0 0 = 0 := by apply Complex.ext <;> simp [raw]
    rw [hz,path,hw,zero_mul,add_zero,sub_zero] at h
    change d (r.start a) < 1 - r.rad/1000000000
    exact (d_norm _).trans_lt (by linarith)
  · have h := path_inside hb h₂ h₃ ha
    let g : ℂ := ⟨m,√3*n⟩
    have hg : g ∈ lattice := by
      apply (lattice_swap 0 _).mpr
      refine ⟨⟨(n,m),?_⟩,?_⟩
      · change Even (n+m)
        rw [Int.even_iff,add_comm]
        exact he
      · simp [moved,basePt,swapXY,g]
    have eg : ‖approx m n - g‖ ≤ 1/100000 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),Complex.sq_norm,Complex.normSq_apply]
      have eb : 173205/100000 ≤ √3 := by nlinarith [root_sq,root_bounds.1]
      change n = 0 ∨ n = 1 at hn
      rcases hn with hn|hn <;> simp [approx,g,hn]
      nlinarith [root_sq]
    have ha₀ : 0 ≤ a := le_trans (by positivity) ha.1
    have ha₅ : a ≤ 5 := by
      have hhi : (r.hi:ℝ) ≤ 5000000 := by exact_mod_cast hh
      linarith [ha.2]
    let w := raw r.ux r.uy
    let v := w / (‖w‖ : ℂ)
    have hv : ‖(v-w) * a‖ ≤ 5/100000 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha₀]
      exact (mul_le_mul err ha₅ ha₀ (by norm_num)).trans (by norm_num)
    change d (r.start a + v * a) < 1 - r.rad/1000000000
    refine (d_le _ ⟨g,hg⟩).trans_lt ?_
    have eq : r.start a + v * a - g = (v-w)*a + (r.path r.ux r.uy a - approx m n) +
        (approx m n - g) := by unfold path w; ring
    change ‖r.start a + v * a - g‖ < _
    rw [eq]
    exact (norm_add_le _ _).trans_lt (by
      have e := (norm_add_le _ _).trans (add_le_add hv h.le)
      linarith only [e,eg])

def starProfile (i : Fin 633) :=
  starTerm (spline i) (splines i).order ((splines i).weight/4000000000)

def anchorProfile (i : Fin 48) :=
  anchorTerm (placement i) ((anchors i).weight/4000000000)

def Phi (a b c : ℝ) :=
  Phi₀ a b c + (∑ i, starProfile i a b c) + ∑ i, anchorProfile i a b c

theorem eval_sum {ι : Type} [Fintype ι] (p : Sites) (f : ι → Profile) :
    triples (evaluate p (fun a b c => ∑ i, f i a b c)) =
      ∑ i, triples (evaluate p (f i)) := by
  unfold triples evaluate
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun j _ => sum_comm

theorem obstruction (ht : TileBound) (he : Denominators) (hw : WeightBounds)
    (ha : ∀ i, (placement i).Valid) {p : Sites} (inj : Function.Injective p) (hp : Bad p) :
    0 ≤ avg3 (evaluate p Phi) := by
  have h (f : Profile) (e : 0 ≤ avg3 (evaluate p f)) : 0 ≤ triples (evaluate p f) :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 4080)).mp e |>.trans' (by simp)
  unfold avg3
  refine div_nonneg ?_ (by norm_num)
  unfold Phi evaluate
  rw [triples_add,triples_add]
  refine add_nonneg (add_nonneg (h Phi₀ (triangle_II ht he hw inj hp)) ?_) ?_
  · refine le_of_le_of_eq ?_ (eval_sum p starProfile).symm
    exact sum_nonneg fun i _ => h (starProfile i) (star_side_nonneg inj (spline i) (splines i).order
      (ρ := (splines i).weight/4000000000) (by positivity))
  · refine le_of_le_of_eq ?_ (eval_sum p anchorProfile).symm
    exact sum_nonneg fun i _ => h (anchorProfile i) (anchor_nonneg inj hp (ha i)
      (ρ := (anchors i).weight/4000000000) (by positivity))

/-! ## The marked sixteen-index lemma (Appendix B)

Index zero needs extra clearance. The remaining indices may repeat.
The annulus contributes to both the miss count and the auxiliary z sum,
so h, r and the repair weights are still the ordinary ones. -/

namespace Marked

abbrev Index := Fin 16
abbrev Family := Index → ℂ

def rad (i : Index) : ℝ := if i = 0 then 3995/4000 else 1
theorem rad_lo (i : Index) : 3995/4000 ≤ rad i := by unfold rad; split <;> norm_num
theorem rad_hi (i : Index) : rad i ≤ 1 := by unfold rad; split <;> norm_num

def Fits (p c : Family) := (∀ i, dist (p i) (c i) < rad i) ∧
  ∀ i j, c i = c j ∨ 2 ≤ dist (c i) (c j)
def Bad (p : Family) := ¬ ∃ c, Fits p c

theorem Bad.map {p : Family} (hp : Bad p) {f : ℂ → ℂ} (hf : Isometry f)
    (hs : Function.Surjective f) : Bad (fun i => f (p i)) := by
  rintro ⟨c,hc,ha⟩
  refine hp ⟨fun i => Function.invFun f (c i),?_,?_⟩
  · intro i
    rw [← hf.dist_eq (p i),Function.rightInverse_invFun hs]
    exact hc _
  · intro i j
    rw [← hf.injective.eq_iff,← hf.dist_eq,Function.rightInverse_invFun hs,
      Function.rightInverse_invFun hs]
    exact ha _ _

theorem Bad.add {p : Family} (hp : Bad p) (z : ℂ) : Bad (fun i => z + p i) :=
  hp.map (isometry_add_left z) (fun x => ⟨x-z,by abel⟩)

theorem Bad.rotate {p : Family} (hp : Bad p) (θ : ℝ) : Bad (fun i => u θ * p i) := by
  apply hp.map
  · apply Isometry.of_dist_eq; intro x y
    rw [dist_eq_norm,← mul_sub,norm_mul,u_norm,one_mul,dist_eq_norm]
  · exact fun z => ⟨z / u θ,mul_div_cancel₀ _ (norm_pos_iff.mp (by rw [u_norm]; norm_num))⟩

theorem Bad.swap {p : Family} (hp : Bad p) : Bad (fun i => swapXY (p i)) :=
  hp.map swap_iso (fun x => ⟨swapXY x,rfl⟩)

def miss (i : Index) (x : ℂ) : ℝ := if rad i ≤ d x then 1 else 0
def countMiss (p : Family) := ∑ i, miss i (p i)
def single (p : Family) : ℝ := if countMiss p = 1 then 1 else 0
def row (p : Family) (i : Index) := H (p i) * single p

theorem missBM (i : Index) : BM (miss i) :=
  ⟨Measurable.ite (measurableSet_le measurable_const d_cont.measurable)
    measurable_const measurable_const,1,fun _ => by unfold miss; split <;> simp⟩

theorem binary (i : Index) (x : ℂ) : miss i x = 0 ∨ miss i x = 1 := by
  unfold miss; split <;> simp

theorem miss_nn (i : Index) (x : ℂ) : 0 ≤ miss i x := by unfold miss; split <;> simp

theorem miss_ge (i : Index) (x : ℂ) : H x ≤ miss i x := by
  rw [H_eq]; unfold miss
  split_ifs <;> linarith [rad_hi i]

theorem Bad.lower {p : Family} (hp : Bad p) : 1 ≤ countMiss p := by
  obtain ⟨i,h⟩ : ∃ i, rad i ≤ d (p i) := by
    by_contra! e
    choose c hc using fun i => nearest (p i)
    refine hp ⟨fun i => c i,fun i => by rw [dist_eq_norm,← hc]; exact e i,?_⟩
    intro i j
    by_cases t : c i = c j
    · exact .inl (congrArg Subtype.val t)
    · exact .inr (lattice_sep t)
  exact (show 1 ≤ miss i (p i) by simp [miss,h]).trans
    (single_le_sum (f := fun j => miss j (p j)) (fun _ _ => miss_nn _ _) (mem_univ i))

def high (x : ℂ) := miss 0 x
def TileBound := ∀ x : ℂ, 1200000000 * high x +
  (∑ t : Tile, massTick t * (high (offset t+x) - 1/16)) ≤ 16798972080/16

theorem Bad.upper (ht : TileBound) {p : Family} (hp : Bad p) : countMiss p ≤ 13 := by
  have le (i : Index) (x : ℂ) : miss i x ≤ high x := by
    unfold high miss
    have h : rad 0 ≤ rad i := by simpa [rad] using rad_lo i
    split_ifs <;> linarith
  have aux : 0 ≤ ∑ i, ∑ t : Tile, massTick t * (high (offset t+p i) - 1/16) := by
    rw [sum_comm]
    apply sum_nonneg
    intro t _
    rw [← mul_sum,sum_sub_distrib]
    apply mul_nonneg (by unfold massTick; positivity)
    have a := (hp.add (offset t)).lower.trans (sum_le_sum fun i _ => le i (offset t+p i))
    simpa [Index] using a
  have hi := sum_le_sum (s := univ) (fun i _ => ht (p i))
  rw [sum_add_distrib,← mul_sum] at hi
  have h : countMiss p < 14 := by
    simp only [sum_const,card_univ,Fintype.card_fin,Index,nsmul_eq_mul,Nat.cast_ofNat] at hi
    exact lt_of_le_of_lt (sum_le_sum fun i _ => le i (p i)) (by linarith only [hi,aux])
  obtain ⟨n,hn⟩ := binary_sum univ (fun i => miss i (p i)) (fun _ => binary _ _)
  unfold countMiss at *
  rw [hn] at h ⊢
  exact_mod_cast (Nat.le_of_lt_succ (show n < 14 by exact_mod_cast h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
local instance markedData : Data 0 where
  bias := 1190401447
  rTable := ![![-70357661, 75299547, 185903639, 227968913, 327217674, 355020009, 403788873, 439391893, 480180589, 532239181, 587900381, 613434698, 621620045, 621136975, 556623562, 469816211],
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
  zTable := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13252, 135489, 12208903, 108746394, 233305507],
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
  le := by decide +kernel
  taps := ![⟨0,0,0,0,0,47274239⟩, ⟨1,0,0,0,0,114685167⟩, ⟨1,1,0,0,0,41281520⟩, ⟨2,0,0,0,0,61998845⟩,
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

def place (p : Family) (t : ℂ) (z : Pose) : Family := fun i => z.2 + (t + u z.1 * p i)
theorem place_cont (p : Family) (t : ℂ) (i : Index) : Continuous fun z => place p t z i :=
  continuous_snd.add (continuous_const.add ((u_cont.comp continuous_fst).mul continuous_const))

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {p : X → Family}

theorem count_meas (hp : ∀ i, Measurable fun x => p x i) :
    Measurable fun x => countMiss (p x) :=
  Finset.measurable_sum _ (fun i _ => (missBM i).meas.comp (hp i))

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

theorem row_int (hp : ∀ i, Measurable fun x => p x i) (i : Index) :
    Integrable (fun x => row (p x) i) ν :=
  (single_int hp).bdd_mul (H_meas.comp (hp i)).aestronglyMeasurable
    (Eventually.of_forall fun _ => H_le _)

end
/-- Ordered pairs, with all sixteen diagonal terms removed. -/
def pairs (f : Index → Index → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem split_pairs (f : Index → Index → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + pairs f := by
  rw [pairs,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase univ (f i) (mem_univ i)).symm

theorem pairs_const (r : ℝ) : pairs (fun _ _ => r) = 240*r := by
  simp [pairs,card_erase_of_mem,Index]; ring

theorem pairs_linear (f g : Index → Index → ℝ) (a b : ℝ) :
    pairs (fun i j => a*f i j + b*g i j) = a*pairs f + b*pairs g := by
  simp only [pairs,sum_add_distrib,mul_sum]

def radius (p : Family) (i j : Index) := ‖p j - p i‖
def pairTotal (p : Family) (f : ℝ → ℝ) := pairs fun i j => f (radius p i j)
/-! ## Plane waves -/

theorem plane_wave (v : Index → ℝ) :
    ‖∑ i, Complex.exp ((v i : ℂ) * Complex.I)‖^2 =
      ∑ i, ∑ j, Real.cos (v j - v i) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sum_mul_sum,
    Real.cos_sub,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (Real.cos (v i)),mul_comm (Real.sin (v i))]

/-- The real projection of u θ * z is the dot
product with the unit vector of angle -θ. -/
theorem wave_positive (p : Family) (f : ℝ) :
    0 ≤ 1/15 + pairTotal p (fun r => wave (f*r)) / 240 := by
  have hc (i j : Index) : Integrable (fun θ => Real.cos (f * (u θ * (p j-p i)).re)) rot := by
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
    Index,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  unfold pairTotal radius
  linarith

def avg (p : Family) (f : ℝ → ℝ) := pairTotal p f / 240

theorem avg_add (p : Family) (f g : ℝ → ℝ) :
    avg p (fun r => f r + g r) = avg p f + avg p g := by
  simp only [avg,pairTotal,pairs,sum_add_distrib,add_div]

theorem avg_affine (p : Family) (a b : ℝ) (f : ℝ → ℝ) :
    avg p (fun r => a + b*f r) = a + b*avg p f := by
  have h := pairs_linear (fun _ _ => a) (fun i j => f (radius p i j)) 1 b
  simp only [one_mul,pairs_const] at h
  rw [avg,pairTotal,h,avg,pairTotal]; ring

theorem avg_weighted {ι : Type} [Fintype ι] (p : Family) (w : ι → ℝ) (f : ι → ℝ → ℝ)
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

/-! ### The ordinary motion table, with marked stopping radii -/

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

def Valid (p : ℕ × ℕ) : Prop :=
  (proj p.1 18 + proj p.2 18 = 1440 ∧ |proj p.1 18 - proj p.2 18| ≤ 360) ∧
  (∀ h, bounds p h) ∧ ∀ i j : Fin 13, test p (i.val-6 : ℤ) (j.val-6 : ℤ)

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

def uv (m : Motion) (h : Fin 49) :=
  flow (proj (fields m).1 h / 720) (proj (fields m).2 h / 720)
def velocity (m : Motion) (i j : ℤ) := uv m (label ((i+j)/2) ((i-j)/2))
def moved (m : Motion) (t : ℝ) (z : Node) :=
  basePt z.val.1 z.val.2 + t • velocity m z.val.1 z.val.2

theorem speed (a : Motion) (i j : ℤ) : ‖velocity a i j‖ ≤ 19/12 := by
  let k := label ((i+j)/2) ((i-j)/2)
  obtain ⟨h,g,f⟩ := (checked a).2.1 k
  have aux (x : ℤ) (hx : |x| ≤ 1140) : |(x : ℝ)/720| ≤ 19/12 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<720)]
    have : |(x : ℝ)| ≤ 1140 := by exact_mod_cast hx
    linarith
  exact speed_bound (aux _ h) (aux _ g) (by rw [← sub_div,← Int.cast_sub]; exact aux _ f)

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

theorem travel (a : Motion) {t : ℝ} (ht : 0 ≤ t) (z : Node) :
    dist (basePt z.val.1 z.val.2) (moved a t z) ≤ t * (19/12) := by
  rw [moved,dist_self_add_right,norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (speed _ _ _) ht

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

def Served (a : Motion) (t : ℝ) (i : Index) (x : ℂ) := ∃ z, dist x (moved a t z) < rad i

theorem occupied (a : Motion) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (42/95)) (p : Family)
    (h : ∀ i, Served a t i (p i)) : ∃ c, Fits p c := by
  choose f hf using h
  refine ⟨fun i => moved a t (f i),hf,?_⟩
  intro i j
  by_cases e : f j = f i
  · exact .inl (congrArg _ e.symm)
  · have h := clearance a ht e
    right
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (moved a t (f i)-moved a t (f j))]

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

def tau (i : Index) (a : Motion) (x : ℂ) :=
  let v := originV a
  let B := dot (swapXY x) v
  (B - √(B^2-‖v‖^2*(‖x‖^2-(rad i)^2))) / ‖v‖^2

theorem tau_meas (i : Index) (a : Motion) : Measurable (tau i a) := by
  unfold tau dot swapXY; fun_prop

theorem contact (i : Index) {x : ℂ} (hx : x ∈ sector) (a : Motion) :
    0 ≤ tau i a x ∧ tau i a x < 42/95 ∧
    ‖swapXY x - tau i a x • originV a‖^2 = (rad i)^2 ∧
    0 < dot (swapXY x - tau i a x • originV a) (originV a) := by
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
  have hr := rad_lo i
  have hr' := rad_hi i
  have hr₂ : (3995/4000)^2 ≤ (rad i)^2 := by nlinarith
  obtain ⟨hn,ht,he,hp⟩ := contact_root (A := ‖v‖^2) (B := dot (swapXY x) v)
    (C := ‖x‖^2-(rad i)^2) (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  change ‖v‖^2 * tau i a x ^ 2 - 2 * dot (swapXY x) v * tau i a x + (‖x‖^2-(rad i)^2) = 0 at he
  change 0 < dot (swapXY x) v - ‖v‖^2 * tau i a x at hp
  refine ⟨hn,ht.trans (by norm_num),?_,?_⟩
  · simp only [Complex.sq_norm,Complex.normSq_apply,dot,swapXY,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,v] at he ⊢
    linarith only [he]
  · simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,v] at hp ⊢
    linarith only [hp]

open scoped Topology in
theorem strict_repair (a : Motion) (p : Family) (i : Index) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (42/95))
    (he : ‖p i - t • originV a‖^2 = (rad i)^2) (hin : 0 < dot (p i - t • originV a) (originV a))
    (h : ∀ j, j ≠ i → Served a t j (p j)) :
    ∃ ε > 0, t + ε < 42/95 ∧ (∃ c, Fits p c) := by
  have keep : ∀ᶠ r in 𝓝 t, ∀ j, j ≠ i → Served a r j (p j) := by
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
    rw [hj,origin,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by linarith [rad_lo i] : 0 ≤ rad i)]
    have eq : ‖p i - r • originV a‖^2 = ‖p i - t • originV a‖^2 +
        (r-t)*((r-t)*‖v‖^2-2*dot y v) := by
      simp only [y,v,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
        Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,dot]
      ring
    rw [eq,he]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sub_pos.mpr hr) (sub_neg.mpr hi))
  · exact hk _ hj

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

def charge (i j : Index) (a : Motion) (x y : ℂ) : ℝ :=
  if miss j y = 0 ∧ ¬ Served a (tau i a x) j (swapXY y) then 1 else 0

def blend (c : Cell) (f : Motion → ℝ) :=
  let m := policy c.1 c.2
  wc c * (m.weight * f m.left + (1-m.weight) * f m.right)

def payoff (i j : Index) (x y : ℂ) := blend (square x) (fun a => charge i j a x y)

theorem charge_meas (i j : Index) (a : Motion) : Measurable fun p : ℂ × ℂ => charge i j a p.1 p.2 := by
  have hs : MeasurableSet {p : ℂ × ℂ | Served a (tau i a p.1) j (swapXY p.2)} := by
    unfold Served
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    apply measurableSet_lt _ measurable_const
    have hc := swap_iso.continuous
    have ht := tau_meas i a
    unfold moved
    fun_prop
  exact Measurable.ite ((measurableSet_eq_fun ((missBM j).meas.comp measurable_snd)
    measurable_const).inter hs.compl) measurable_const measurable_const

theorem payoff_meas (i j : Index) : Measurable fun p : ℂ × ℂ => payoff i j p.1 p.2 := by
  apply lookup_meas (fun p : ℂ × ℂ => square p.1) (square_meas.comp measurable_fst)
    (fun c p => blend c (fun a => charge i j a p.1 p.2))
  intro c
  exact measurable_const.mul ((measurable_const.mul (charge_meas i j _)).add
    (measurable_const.mul (charge_meas i j _)))

theorem charge_bound (i j : Index) (a : Motion) (x y : ℂ) : ‖charge i j a x y‖ ≤ 1 := by
  rw [charge]; split <;> simp

theorem payoff_bound (i j : Index) (x y : ℂ) : ‖payoff i j x y‖ ≤ payBound := by
  let c := square x
  let m := policy c.1 c.2
  change ‖wc c * (m.weight * charge i j m.left x y + (1-m.weight) * charge i j m.right x y)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((norm_add_le _ _).trans ?_)).trans (wc_le c)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg m.unit.1,Real.norm_of_nonneg (sub_nonneg.mpr m.unit.2)]
  linarith [mul_le_of_le_one_right m.unit.1 (charge_bound i j m.left x y),
    mul_le_of_le_one_right (sub_nonneg.mpr m.unit.2) (charge_bound i j m.right x y)]

def Z (f : ℂ → ℝ) (p : Family) := ∑ i, f (p i)
def S (f : ℂ → ℝ) (p : Family) := single p * Z f p
def U (p : Family) := 2*countMiss p - 2 - Z h p
def T (p : Family) := U p + S h p
def Vaux (p : Family) := U p + 1 - (countMiss p - 1)/12
def C (p : Family) := Z r p - b

theorem miss_one {i : Index} {x : ℂ} (e : H x = 1) : miss i x = 1 := by
  rcases binary i x with a|a
  · linarith [miss_ge i x]
  · exact a

theorem other_hits {p : Family} (hm : countMiss p = 1) {i : Index} (hi : miss i (p i) = 1)
    {j : Index} (hj : j ≠ i) : miss j (p j) = 0 := by
  have e := sum_erase_add univ (fun j => miss j (p j)) (mem_univ i)
  change _ + miss i (p i) = countMiss p at e
  have l := single_le_sum (f := fun k => miss k (p k)) (fun _ _ => miss_nn _ _)
    (mem_erase.mpr ⟨hj,mem_univ j⟩)
  linarith [miss_nn j (p j)]

theorem pointwise {p : Family} (lo : 1 ≤ countMiss p) (hi : countMiss p ≤ 13) :
    0 ≤ T p ∧ 0 ≤ Vaux p - T p := by
  have h₁ : 0 ≤ Z h p := sum_nonneg fun i _ => sub_nonneg.mpr (z_bounds _).2
  have h₂ : Z h p ≤ countMiss p := sum_le_sum fun i _ =>
    (sub_le_self _ (z_bounds _).1).trans (miss_ge _ _)
  have hc : countMiss p = 1 ∨ 2 ≤ countMiss p := by
    obtain ⟨n,hn⟩ := binary_sum univ (fun i => miss i (p i)) (fun _ => binary _ _)
    change countMiss p = n at hn
    rw [hn] at lo ⊢
    have h' : 1 ≤ n := by exact_mod_cast lo
    exact_mod_cast (show n = 1 ∨ 2 ≤ n by omega)
  unfold Vaux T U S single
  split <;> constructor <;> grind

theorem pointwise_identity (p : Family) :
    T p ^ 2 - 2 * T p * (C p + U p) = S omega p - U p ^ 2 - 2 * U p * C p := by
  have key : S h p ^ 2 - 2 * S h p * C p = S omega p := by
    by_cases hm : countMiss p = 1
    · obtain ⟨i,hi⟩ : ∃ i, miss i (p i) = 1 := by
        by_contra! hn
        have he (i) : miss i (p i) = 0 := (binary _ _).resolve_right (hn i)
        simp [countMiss,he] at hm
      have eq (f : ℂ → ℝ) (hf : ∀ x, H x = 0 → f x = 0) : Z f p = f (p i) := by
        exact sum_eq_single_of_mem i (mem_univ i) fun j _ hj => hf _
          (by linarith [H_nonneg (p j),miss_ge j (p j),other_hits hm hi hj])
      simp only [S,single,hm,ite_true,one_mul,C,eq h (by simp +contextual [h,z]),
        eq r (by simp +contextual [r]),eq omega (by simp +contextual [omega,h,z])]
      unfold omega; ring
    · simp [S,single,hm]
  unfold T
  linear_combination key

theorem repair_failure {p : Family} (hp : Bad p) (i : Index) (hx : p i ∈ sector)
    (a : Motion) : ∃ j ∈ univ.erase i, ¬Served a (tau i a (p i)) j (swapXY (p j)) := by
  by_contra! h
  obtain ⟨hn,ht,he,hi⟩ := contact i hx a
  obtain ⟨_,_,_,hc⟩ := strict_repair a (fun j => swapXY (p j)) i ⟨hn,ht⟩ he hi
    (fun j hj => h _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact hp.swap hc

theorem charge_row {p : Family} (hp : Bad p) (i : Index) (hx : p i ∈ sector) (a : Motion) :
    row p i ≤ ∑ j ∈ univ.erase i, charge i j a (p i) (p j) := by
  have hi : H (p i) = 1 := by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hx.1.2)]
  have hnn (j : Index) (_ : j ∈ univ.erase i) : 0 ≤ charge i j a (p i) (p j) := by
    rw [charge]; split <;> norm_num
  rw [row,hi,one_mul,single]
  split
  · rename_i hs
    obtain ⟨j,hj,hl⟩ := repair_failure hp i hx a
    apply le_trans _ (single_le_sum hnn hj)
    rw [charge,ite_eq_left ⟨other_hits hs (miss_one hi) (mem_erase.mp hj).1,hl⟩]
  · exact sum_nonneg hnn

theorem policy_row (hw : ∀ c, 0 ≤ wc c) {p : Family} (hp : Bad p) (i : Index) (hx : p i ∈ sector) :
    wc (localCell (p i)) * row p i ≤ ∑ j ∈ univ.erase i, payoff i j (p i) (p j) := by
  rw [local_eq hx]
  simp only [payoff,blend,sum_add_distrib,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  let m := policy (square (p i)).1 (square (p i)).2
  have hl := mul_le_mul_of_nonneg_left (charge_row hp i hx m.left) m.unit.1
  have hr := mul_le_mul_of_nonneg_left (charge_row hp i hx m.right) (sub_nonneg.mpr m.unit.2)
  linarith only [hl,hr]

/-! ## Changing the origin to one designated site -/

def pivot (p : Family) (i : Index) (z : Pose) : Family :=
  fun j => z.2 + u z.1 * (p j-p i)

def singletonMean (p : Family) (i : Index) (x : ℂ) :=
  ∫ θ, row (pivot p i (θ,x)) i ∂rot

theorem pivot_self (p : Family) (i : Index) (z : Pose) : pivot p i z i = z.2 := by
  simp [pivot]

theorem Bad.pivot_bad {p : Family} (hp : Bad p) (i : Index) (z : Pose) : Bad (pivot p i z) := by
  unfold pivot
  simp only [sub_eq_neg_add]
  exact (((hp.add (-p i)).rotate z.1).add z.2)

theorem pivot_cont (p : Family) (i j : Index) : Continuous fun z => pivot p i z j :=
  continuous_snd.add ((u_cont.comp continuous_fst).mul continuous_const)

theorem pivot_int (p : Family) (i : Index) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Integrable (fun z => row (pivot p i z) i) (rot.prod ν) :=
  row_int (fun j => (pivot_cont p i j).measurable) _

theorem row_congr {p p' : Family} (i : Index) (he : ∀ j, d (p j) = d (p' j)) :
    row p i = row p' i := by
  simp only [row,single,countMiss,H_eq,miss,he]; rfl

theorem singleton_turn (p : Family) (i : Index) (x : ℂ) :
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

def mirror (p : Family) : Family := fun j => conj (p j)

theorem Bad.mirror_bad {p : Family} (hp : Bad p) : Bad (mirror p) :=
  hp.map Complex.conjLIE.isometry Complex.conjLIE.surjective

theorem singleton_conj (p : Family) (i : Index) (x : ℂ) :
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

def weighted (p : Family) (i : Index) := wc (cellAt (p i)) * row p i
def folded (p : Family) (i : Index) (x : ℂ) := wc (localCell x) * singletonMean p i x

theorem weighted_int (p : Family) (i : Index) :
    Integrable (fun t => weighted (place p 0 t) i) law :=
  (row_int (fun j => (place_cont p 0 j).measurable) i).bdd_mul
    (((measurable_of_countable wc).comp (cell_meas.comp
      (place_cont p 0 i).measurable))).aestronglyMeasurable
    (Eventually.of_forall fun _ => wc_le _)

theorem folded_int (p : Family) (i : Index) (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Integrable (fun t : Pose => wc (localCell t.2) * row (pivot p i t) i) (rot.prod ν) :=
  (pivot_int p i ν).bdd_mul ((measurable_of_countable wc).comp
    (local_meas.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun _ => wc_le _)

theorem recenter (p : Family) (i : Index) (θ : ℝ) :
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

theorem mean_row (p : Family) (i : Index) :
    (∫ z, weighted (place p 0 z) i ∂law) = (∫ x, folded p i x ∂inHoles) / area := by
  rw [integral_prod _ (weighted_int p i)]
  simp_rw [shiftLaw_integral,recenter]
  rw [integral_div,← integral_prod _ (folded_int p i inHoles),
    integral_prod_symm _ (folded_int p i inHoles)]
  simp only [integral_const_mul,folded,singletonMean]

theorem fold_row (p : Family) (i : Index) :
    (∫ x, folded p i x ∂inHoles) =
      6*((∫ x, folded p i x ∂inSector) + ∫ x, folded (mirror p) i x ∂inSector) := by
  have hi : Integrable (folded p i) inHoles :=
    (pivot_int p i inHoles).integral_prod_right.bdd_mul
      ((measurable_of_countable wc).comp local_meas).aestronglyMeasurable
      (Eventually.of_forall fun _ => wc_le _)
  rw [fold_integral hi (by intro x; simp [folded,localCell,low_turn,singleton_turn,turn_norm])]
  simp only [folded,localCell,low_conj,Complex.norm_conj,singleton_conj]

def directionCost (i j : Index) (r : ℝ) (x : ℂ) := ∫ θ, payoff i j x (x + r • u θ) ∂rot
def sectorCost (i j : Index) (r : ℝ) := ∫ x, directionCost i j r x ∂inSector
def D (i j : Index) (r : ℝ) := 240 * (12/area) * sectorCost i j r

theorem payoff_int (i j : Index) (v : ℂ) :
    Integrable (fun z : Pose => payoff i j z.2 (z.2 + u z.1 * v)) (rot.prod inSector) := by
  have hm : Measurable fun z : Pose => (z.2,z.2+u z.1*v) :=
    measurable_snd.prodMk (measurable_snd.add
      ((u_cont.measurable.comp measurable_fst).mul measurable_const))
  exact Integrable.of_bound ((payoff_meas i j).comp hm).aestronglyMeasurable
    payBound (Eventually.of_forall fun _ => payoff_bound i j _ _)

theorem sector_cost_mean (i j : Index) (v : ℂ) :
    (∫ z : Pose, payoff i j z.2 (z.2 + u z.1 * v) ∂rot.prod inSector) = sectorCost i j ‖v‖ := by
  rw [integral_prod_symm _ (payoff_int i j v)]
  apply integral_congr_ae
  filter_upwards with x
  exact shift_mean (fun y => payoff i j x (x+y)) v

theorem sector_row (hw : ∀ c, 0 ≤ wc c) {p : Family} (hp : Bad p) (i : Index) :
    (∫ x, folded p i x ∂inSector) ≤ ∑ j ∈ univ.erase i, sectorCost i j (radius p i j) := by
  simp only [folded,singletonMean,← integral_const_mul]
  rw [← integral_prod_symm _ (folded_int p i inSector)]
  unfold radius
  simp_rw [← sector_cost_mean]
  rw [← integral_finsetSum _ fun j _ => payoff_int i j (p j-p i)]
  refine integral_mono_ae (folded_int p i inSector)
    (integrable_finsetSum _ fun j _ => payoff_int i j (p j-p i)) ?_
  have hz : ∀ᵐ z ∂rot.prod inSector, z.2 ∈ sector :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd sector_meas)).mpr
      (Eventually.of_forall fun _ => ae_restrict_mem sector_meas)
  filter_upwards [hz] with z hx
  have hb := policy_row hw (hp.pivot_bad i z) i (by rw [pivot_self]; exact hx)
  rw [pivot_self] at hb
  exact hb

theorem row_bound (hw : ∀ c, 0 ≤ wc c) {p : Family} (hp : Bad p) (i : Index) :
    (∫ z, weighted (place p 0 z) i ∂law) ≤ (∑ j ∈ univ.erase i, D i j (radius p i j)) / 240 := by
  have h₁ := sector_row hw hp i
  have h₂ := sector_row hw hp.mirror_bad i
  have he (j : Index) : radius (mirror p) i j = radius p i j := by
    simp only [radius,mirror,← map_sub,Complex.norm_conj]
  simp_rw [he] at h₂
  rw [mean_row,fold_row]
  simp only [D,← mul_sum]
  have := area_pos
  field_simp
  linarith only [h₁,h₂]

theorem weighted_sum (p : Family) : S omega p = ∑ i, weighted p i := by
  simp only [S,Z,omega_eq,weighted,row,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem singleton_int (p : Family) : Integrable (fun t => S omega (place p 0 t)) law := by
  simp_rw [weighted_sum]
  exact integrable_finsetSum _ fun i _ => weighted_int p i
def waves : Fin 4 → ℕ × ℕ :=
  ![(101,479017223),(102,57900872),(226,2490183),(227,142082737)]
def planeWeight (i : Fin 4) : ℝ := (waves i).2/1000000000
def waveTerm (f d : ℝ) := 1/15 + wave (f*d)
def W (d : ℝ) := ∑ i, planeWeight i * waveTerm ((waves i).1/20) d

theorem wave_avg (p : Family) (f : ℝ) : 0 ≤ avg p (waveTerm f) := by
  rw [show waveTerm f = fun r => 1/15 + 1*wave (f*r) by funext r; simp [waveTerm],
    avg_affine p _ _ (fun r => wave (f*r)),one_mul]
  exact wave_positive p f

theorem W_positive (p : Family) : 0 ≤ avg p W :=
  avg_weighted p planeWeight (fun i => waveTerm ((waves i).1/20))
    (by intro i; unfold planeWeight; positivity) (fun i => wave_avg p _)

/-! ### Site-dependent signals

The bilinear form is expanded before averaging rotations. Thus a mixed pair
keeps both ordered entries, including the two different stopping radii. -/

def N₁ (i : Index) (x : Tor) := miss i (rep x) - 1/16
def C₁ (_ : Index) (x : Tor) := r (rep x) - b/16
def U₁ (i : Index) (x : Tor) := 2*miss i (rep x) - 2/16 - h (rep x)
def V₁ (i : Index) (x : Tor) := U₁ i x + 1/16 - N₁ i x * (1/12)
def L₁ (_ : Index) := oneD
def Y₁ (i : Index) := B Q (C₁ i) (U₁ i) (F (N₁ i) (L₁ i)) (V₁ i)

theorem nGood (i) : BM (N₁ i) := ((missBM i).comp rep_meas).sub (BM.const _)
theorem cGood (i) : BM (C₁ i) := (bmR.comp rep_meas).sub (BM.const _)
theorem uGood (i) : BM (U₁ i) :=
  (((BM.const _).mul ((missBM i).comp rep_meas)).sub (BM.const _)).sub
    ((bmH.sub bmZ).comp rep_meas)
theorem vGood (i) : BM (V₁ i) :=
  ((uGood i).add (BM.const _)).sub ((nGood i).mul (BM.const _))
theorem lGood (i) : BM (L₁ i) := bmD
theorem yGood (i) : BM (Y₁ i) :=
  B_good _ (cGood i) (uGood i) (F_good (nGood i) (lGood i)) (vGood i)

def family (p : Family) (f : Index → Signal) (x : Tor) := ∑ i, tr (f i) (wrap (p i)) x
def poses (p : Family) (x : Tor) : Family := fun i => rep x + p i

theorem family_good (p : Family) {f : Index → Signal} (hf : ∀ i, BM (f i)) :
    BM (family p f) := BM.sum (F := fun i => tr (f i) (wrap (p i))) (fun i => (hf i).trn _)

theorem family_hat (p : Family) {f : Index → Signal} (hf : ∀ i, BM (f i)) (k : Mode) :
    hat (family p f) k = ∑ i, chi k (wrap (p i)) * hat (f i) k := by
  rw [show family p f = fun x => ∑ i, tr (f i) (wrap (p i)) x from rfl,
    hat_sum (fun i => tr (f i) (wrap (p i))) (fun i => (hf i).trn _) k]
  simp only [hat_tr]

theorem family_values (p : Family) (x : Tor) :
    family p N₁ x = countMiss (poses p x) - 1 ∧
    family p C₁ x = C (poses p x) ∧ family p U₁ x = U (poses p x) ∧
    family p V₁ x = Vaux (poses p x) := by
  have eq (i : Index) : ∃ g : lattice, rep (x+wrap (p i)) = g + poses p x i := by
    have a := rep_wrap (rep x+p i)
    rwa [wrap_add,wrap_rep] at a
  choose g hg using eq
  simp only [family,tr,N₁,C₁,U₁,V₁,hg,r,h,z,miss,H_add,d_add,cell_add,C,U,Vaux,countMiss,Z,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    Index,nsmul_eq_mul,Nat.cast_ofNat]
  constructor
  · ring
  refine ⟨?_,?_,?_⟩ <;> ring

theorem poses_meas (p : Family) (i : Index) : Measurable (fun x => poses p x i) :=
  rep_meas.add measurable_const

theorem T_good (p : Family) : BM (fun x => T (poses p x)) := by
  have hu : BM (fun x => U (poses p x)) := by
    simpa only [funext fun x => (family_values p x).2.2.1] using family_good p uGood
  have hs : BM (fun x => single (poses p x)) :=
    ⟨single_meas (poses_meas p),1,fun x => by unfold single; split <;> simp⟩
  exact hu.add (hs.mul (BM.sum (F := fun i x => h (poses p x i))
    fun i => (bmH.sub bmZ).comp (poses_meas p i)))

theorem S_meas (p : Family) : Measurable fun x => S omega (poses p x) := by
  unfold S Z
  simp_rw [omega_eq]
  exact (single_meas (poses_meas p)).mul (Finset.measurable_sum _ fun i _ =>
    (H_meas.comp (poses_meas p i)).mul
      ((measurable_of_countable wc).comp (cell_meas.comp (poses_meas p i))))

def total (p : Family) := spectral P Q (family p C₁) (family p U₁)
  (F (family p N₁) (family p L₁)) (family p V₁)

theorem fixed (ht : TileBound) (he : ∀ k, 0 < ell P Q k) {p : Family} (hp : Bad p) :
    0 ≤ (∫ x, S omega (fun i => x+p i) ∂shiftLaw) + ∑' k, total p k := by
  have lo (x) : 1 ≤ countMiss (poses p x) := (hp.add (rep x)).lower
  have a x := pointwise (lo x) (Bad.upper ht (hp.add (rep x)))
  have hv : ∀ᵐ x, 0 ≤ family p V₁ x - T (poses p x) := by
    filter_upwards with x
    rw [(family_values p x).2.2.2]
    exact (a x).2
  have hn : ∀ᵐ x, 0 ≤ family p N₁ x := Eventually.of_forall fun x => by
    rw [(family_values p x).1]; exact sub_nonneg.mpr (lo x)
  have hl : ∀ᵐ x, 0 ≤ family p L₁ x := Eventually.of_forall fun x => by
    unfold family tr L₁ oneD disk
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have h := two_operator P Q he (s := fun x => S omega (poses p x)) (T_good p)
    (family_good p cGood) (family_good p uGood) (F_good (family_good p nGood) (family_good p lGood))
    (family_good p vGood) (Eventually.of_forall fun x => (a x).1)
    (Eventually.of_forall (F_nonneg hn hl)) hv (fun x => by
      rw [(family_values p x).2.1,(family_values p x).2.2.1]; exact pointwise_identity _)
  have eq : (∫ x, S omega (poses p x)) = ∫ x, S omega (fun i => x+p i) ∂shiftLaw := by
    rw [← wrap_law,integral_map wrap_meas.aemeasurable (S_meas p).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    obtain ⟨g,hg⟩ := rep_wrap x
    simp only [poses,hg,S,omega_eq,single,miss,countMiss,Z,add_assoc,H_add,cell_add,d_add]; rfl
  rw [eq] at h
  exact h

theorem y_family (p : Family) (k : Mode) :
    hat (B Q (family p C₁) (family p U₁)
      (F (family p N₁) (family p L₁)) (family p V₁)) k = hat (family p Y₁) k := by
  rw [B_hat _ (family_good p cGood) (family_good p uGood)
    (F_good (family_good p nGood) (family_good p lGood)) (family_good p vGood),
    F_hat (family_good p nGood) (family_good p lGood),family_hat p yGood,
    family_hat p cGood,family_hat p uGood,family_hat p nGood,family_hat p lGood,family_hat p vGood]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Y₁,B_hat _ (cGood i) (uGood i) (F_good (nGood i) (lGood i)) (vGood i),
    F_hat (nGood i) (lGood i)]
  ring

def realMode (f : Signal) (k : Mode) := (hat f k).re

theorem inputs (i : Index) (k : Mode) :
    hat (C₁ i) k = (realMode (C₁ i) k : ℂ) ∧
    hat (U₁ i) k = (realMode (U₁ i) k : ℂ) ∧
    hat (Y₁ i) k = (realMode (Y₁ i) k : ℂ) := by
  have hc : ∀ y, C₁ i (-y) = C₁ i y := by
    apply even_lift
    intro x
    obtain ⟨g,hg⟩ := rep_wrap x
    obtain ⟨t,ht⟩ := rep_wrap (-x)
    simp only [C₁,r,hg,ht,cell_add,cell_neg,H_eq,d_add,d_neg]
  have hu : ∀ y, U₁ i (-y) = U₁ i y := by
    apply even_lift
    intro x
    obtain ⟨g,hg⟩ := rep_wrap x
    obtain ⟨t,ht⟩ := rep_wrap (-x)
    simp only [U₁,h,z,hg,ht,cell_add,cell_neg,H_eq,miss,d_add,d_neg]
  have hn : ∀ y, N₁ i (-y) = N₁ i y := by
    apply even_lift
    intro x
    obtain ⟨g,hg⟩ := rep_wrap x
    obtain ⟨t,ht⟩ := rep_wrap (-x)
    simp only [N₁,miss,hg,ht,d_add,d_neg]
  have hv : ∀ y, V₁ i (-y) = V₁ i y := by simp only [V₁,hn,hu,implies_true]
  have hl : ∀ y, L₁ i (-y) = L₁ i y := small_even _
  refine ⟨hat_even hc k,hat_even hu k,?_⟩
  unfold realMode Y₁
  rw [B_hat _ (cGood i) (uGood i) (F_good (nGood i) (lGood i)) (vGood i),
    F_hat (nGood i) (lGood i),hat_even hc,hat_even hu,hat_even hn,hat_even hl,hat_even hv]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]

def entry (i j : Index) (k : Mode) :=
  realMode (Y₁ i) k * realMode (Y₁ j) k / ell P Q k -
  realMode (U₁ i) k * realMode (U₁ j) k -
  2 * (realMode (U₁ i) k * realMode (C₁ j) k)

theorem entry_sum (i j : Index) : Summable (entry i j) := by
  have prod {f g : Signal} (hf : BM f) (hg : BM g)
      (a : ∀ k, hat f k = (realMode f k : ℂ)) (b : ∀ k, hat g k = (realMode g k : ℂ)) :
      Summable fun k => realMode f k * realMode g k := by
    apply (parseval hf hg).summable.congr
    intro k
    rw [a,b,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.ofReal_re]
  have hu := fun l k => (inputs l k).2.1
  have hy := fun l k => (inputs l k).2.2
  have s := prod (yGood i) (yGood j) (hy i) (hy j)
  have a : Summable fun k => realMode (Y₁ i) k * realMode (Y₁ j) k / ell P Q k := by
    apply Summable.of_norm_bounded_eventually (s.norm.mul_left 2)
    filter_upwards [(ell_limit P Q).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with k hk
    change 1/2 < ell P Q k at hk
    have he : 0 < ell P Q k := by linarith
    rw [norm_div,Real.norm_of_nonneg he.le,div_le_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left hk.le (norm_nonneg
      (realMode (Y₁ i) k * realMode (Y₁ j) k))]
  exact (a.sub (prod (uGood i) (uGood j) (hu i) (hu j))).sub
    ((prod (uGood i) (cGood j) (hu i) (fun k => (inputs j k).1)).mul_left 2)

def rotated (p : Family) (θ : ℝ) : Family := fun i => u θ * p i
def osc (p : Family) (k : Mode) (θ : ℝ) (i j : Index) :=
  Real.cos (u θ * (dual k * (p j-p i))).re

theorem expand_hat (p : Family) (k : Mode) (θ : ℝ) (f g : Index → Signal)
    (hf : ∀ i, BM (f i)) (hg : ∀ i, BM (g i))
    (ef : ∀ i, hat (f i) k = (realMode (f i) k : ℂ))
    (eg : ∀ i, hat (g i) k = (realMode (g i) k : ℂ)) :
    (conj (hat (family (rotated p θ) f) k) * hat (family (rotated p θ) g) k).re =
    ∑ i, ∑ j, realMode (f i) k * realMode (g j) k * osc p k θ i j := by
  rw [family_hat _ hf,family_hat _ hg,map_sum,sum_mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have aux (z w : ℂ) (a b : ℝ) :
      (conj (z*a)*(w*b)).re = a*b*(conj z*w).re := by
    rw [map_mul,Complex.conj_ofReal]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  rw [ef,eg,aux,← chi_neg,← chi_add,← wrap_neg,← wrap_add,← sub_eq_neg_add]
  simp only [character,Complex.exp_ofReal_mul_I_re,rotated,osc,← mul_sub,mul_left_comm (dual k)]

theorem decompose (p : Family) (θ : ℝ) (k : Mode) :
    total (rotated p θ) k = ∑ i, ∑ j, entry i j k * osc p k θ i j := by
  have e (z : ℂ) : ‖z‖^2 = (conj z * z).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hy := fun i => (inputs i k).2.2
  have hu := fun i => (inputs i k).2.1
  unfold total spectral
  rw [y_family,e,e,expand_hat p k θ _ _ yGood yGood hy hy,
    expand_hat p k θ _ _ uGood uGood hu hu,
    expand_hat p k θ _ _ uGood cGood hu (fun i => (inputs i k).1)]
  simp only [sum_div,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold entry; ring

def radial (i j : Index) (d : ℝ) :=
  ∑' k, entry i j k * wave (‖dual k‖*d)

def terms (p : Family) (i j : Index) (θ : ℝ) :=
  ∑' k, entry i j k * osc p k θ i j

theorem term_bound (p : Family) (i j : Index) (k : Mode) (θ : ℝ) :
    ‖entry i j k * osc p k θ i j‖ ≤ ‖entry i j k‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem term_sum (p : Family) (i j : Index) (θ : ℝ) :
    HasSum (fun k => entry i j k * osc p k θ i j) (terms p i j θ) :=
  (Summable.of_norm_bounded (entry_sum i j).norm fun k => term_bound p i j k θ).hasSum

theorem average_term (p : Family) (i j : Index) :
    Integrable (terms p i j) rot ∧ (∫ θ, terms p i j θ ∂rot) = radial i j (radius p i j) := by
  let f := fun k θ => entry i j k * osc p k θ i j
  have hg := (entry_sum i j).norm
  have hm (k) : Measurable (f k) := by unfold f osc; have := u_cont; fun_prop
  constructor
  · apply Integrable.of_bound (Measurable.tsum hm).aestronglyMeasurable (∑' k, ‖entry i j k‖)
    exact Eventually.of_forall fun θ =>
      (norm_tsum_le_tsum_norm (term_sum p i j θ).summable.norm).trans
        ((term_sum p i j θ).summable.norm.tsum_le_tsum (fun k => term_bound p i j k θ) hg)
  · have ha : HasSum (fun k => ∫ θ, f k θ ∂rot) (∫ θ, terms p i j θ ∂rot) :=
      hasSum_integral_of_dominated_convergence (fun k _ => ‖entry i j k‖)
        (fun k => (hm k).aestronglyMeasurable) (fun k => Eventually.of_forall (term_bound p i j k))
        (Eventually.of_forall fun _ => hg) (integrable_const _)
        (Eventually.of_forall fun θ => term_sum p i j θ)
    rw [← ha.tsum_eq,radial]
    apply tsum_congr
    intro k
    unfold f osc
    rw [integral_const_mul]
    have hw := wave_mean 1 (dual k * (p j-p i))
    simp only [one_mul,norm_mul] at hw
    rw [hw]; rfl

def diag := ∑ i, radial i i 0
def directed (i j : Index) (x : ℝ) := D i j x + 240 * radial i j x
def comparison (i j : Index) (x : ℝ) :=
  diag + W x + (directed i j x + directed j i x)/2

/-- For each k outside the smoothing support the bilinear entries,
averaged in the two directions, are independent of both thresholds. -/
theorem tail (i j : Index) (k : Mode) (hk : 176*π < ‖dual k‖) :
    (entry i j k + entry j i k)/2 = (moment rc k)^2 := by
  have h : k ≠ 0 := by
    rintro rfl
    rw [show dual 0 = 0 by apply Complex.ext <;> simp [dual], norm_zero] at hk
    linarith [Real.pi_pos]
  have a : 2*π*76 < ‖dual k‖ := by linarith [Real.pi_pos]
  have he : ell P Q k = 1 := by simp [ell,P,Q,high_mode _ k a]
  have c (l : Index) : realMode (C₁ l) k = moment rc k := by
    have e : hat (fun x => r (rep x)) k = (moment rc k : ℂ) := tile_hat _ _
    unfold realMode C₁
    rw [hat_sub (bmR.comp rep_meas) (BM.const _),e,constant_hat,ite_eq_right h,
      sub_zero,Complex.ofReal_re]
  have y (l : Index) : realMode (Y₁ l) k = moment rc k + realMode (U₁ l) k := by
    unfold realMode Y₁
    rw [B_hat _ (cGood l) (uGood l) (F_good (nGood l) (lGood l)) (vGood l),
      F_hat (nGood l) (lGood l)]
    simp only [Q,coreOp,excessOp,high_mode _ k a,Complex.ofReal_zero,zero_mul,add_zero,
      Complex.add_re]
    rw [← c l]; rfl
  simp only [entry,he,y,c]
  ring

theorem necessary (ht : TileBound) (he : ∀ k, 0 < ell P Q k) (hw : ∀ c, 0 ≤ wc c)
    {p : Family} (hp : Bad p) :
    0 ≤ pairs (fun i j => comparison i j (radius p i j)) := by
  have hs : (∫ t, S omega (place p 0 t) ∂law) ≤ pairs (fun i j => D i j (radius p i j))/240 := by
    simp_rw [weighted_sum]
    rw [integral_finsetSum _ fun i _ => weighted_int p i,pairs,sum_div]
    exact sum_le_sum fun i _ => row_bound hw hp i
  have ha : 0 ≤ (∫ t, S omega (place p 0 t) ∂law) +
      ∑ i, ∑ j, radial i j (radius p i j) := by
    have hi := singleton_int p
    have hr (i : Index) : Integrable (fun θ => ∑ j, terms p i j θ) rot := integrable_finsetSum univ fun j _ => (average_term p i j).1
    have h : 0 ≤ ∫ θ, (∫ x, S omega (place p 0 (θ,x)) ∂shiftLaw) +
        ∑ i, ∑ j, terms p i j θ ∂rot := by
      apply integral_nonneg
      intro θ
      have hsum : HasSum (total (rotated p θ)) (∑ i, ∑ j, terms p i j θ) := by
        apply (hasSum_sum fun i _ => hasSum_sum fun j _ => term_sum p i j θ).congr_fun
        exact fun k => decompose p θ k
      have eq (x : ℂ) : place p 0 (θ,x) = fun i => x + rotated p θ i := by
        funext i; simp only [place,rotated,zero_add]
      simp_rw [eq]
      rw [← hsum.tsum_eq]
      exact fixed ht he (p := rotated p θ) (hp.rotate θ)
    rw [integral_add hi.integral_prod_left (integrable_finsetSum _ fun i _ => hr i),
      ← integral_prod _ hi,integral_finsetSum _ fun i _ => hr i] at h
    simp_rw [integral_finsetSum _ fun j _ => (average_term p _ j).1,(average_term p _ _).2] at h
    exact h
  rw [split_pairs] at ha
  simp only [radius,sub_self,norm_zero] at ha
  have w := W_positive p
  let f := fun i j => directed i j (radius p i j)
  have swap : pairs (fun i j => directed j i (radius p i j)) = pairs f := by
    rw [← show pairs (fun i j => f j i) = pairs f from swap_sum univ f]
    unfold pairs
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [f,radius,norm_sub_rev]
  have eq : pairs (fun i j => comparison i j (radius p i j)) =
      240*diag + pairTotal p W + pairs f := by
    unfold comparison
    have a : pairs (fun i j => (directed i j (radius p i j) + directed j i (radius p i j))/2) =
        (pairs f + pairs (fun i j => directed j i (radius p i j)))/2 := by
      simp only [pairs,f,sum_div,sum_add_distrib,add_div]
    rw [swap,add_self_div_two] at a
    simp only [pairs,pairTotal,sum_add_distrib] at a ⊢
    have e := pairs_const diag
    unfold pairs at e
    rw [e]
    linarith only [a]
  rw [eq]
  unfold avg pairTotal at w
  simp only [f,directed,pairs,radius,sum_add_distrib,← mul_sum,diag,pairTotal] at hs ha w ⊢
  linarith only [hs,ha,w]

/-- Writing the common upper threshold as t absorbs the marked diagonal
change and the redistribution of the zero mode. In the C++ convention
t = -3/64 + Δ - 30 e₀, where e₀ is the additional coefficient per mixed
ordered pair at zero in the per-site convention used here. -/
def RadialBounds := ∃ t : ℝ, ∀ i j : Index, j ≠ i → ∀ x ∈ Set.Icc (0:ℝ) 60,
  comparison i j x < if i = 0 ∨ j = 0 then -7*t else t

def EllBound := ∀ k, ‖dual k‖ ≤ 176*π → 0 < ell P Q k
def CellBound := ∀ c, 0 ≤ wc c

theorem cell_bound : CellBound := by
  have h : ∀ i j, 0 ≤ weightTicks markedData i j := by decide +kernel
  rintro ⟨i,j⟩
  rw [weight_eq]
  exact div_nonneg (by exact_mod_cast h i j) (by norm_num)

theorem pair_classes (t : ℝ) :
    pairs (fun i j => if i = 0 ∨ j = 0 then -7*t else t) = 0 := by
  let g := fun i : Index => if i = 0 then 8*t else 0
  have a : pairs (fun i _ => g i) = 120*t := by
    simp [pairs,card_erase_of_mem,Index,g]; ring
  have b : pairs (fun _ j => g j) = 120*t :=
    (swap_sum univ (fun i _ => g i)).trans a
  have e : pairs (fun i j => if i = 0 ∨ j = 0 then -7*t else t) =
      pairs (fun i j => t - g i - g j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have h := (mem_erase.mp hj).1
    simp only [g]; split_ifs <;> first | ring1 | grind
  rw [e]
  have c := pairs_const t
  simp only [pairs,sum_sub_distrib] at a b c ⊢
  linarith

theorem cover (ht : TileBound) (he : EllBound) (hw : CellBound) (hr : RadialBounds)
    (p : Family) (hd : ∀ i j, dist (p i) (p j) ≤ 60) : ∃ c, Fits p c := by
  by_contra hp
  have h := necessary ht (ell_of_cutoff he) hw (p := p) hp
  obtain ⟨t,hb⟩ := hr
  apply h.not_gt
  rw [← pair_classes t]
  refine sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    sum_lt_sum_of_nonempty (card_pos.mp (by simp [card_erase_of_mem,Index])) fun j hj => ?_
  exact hb i j (mem_erase.mp hj).1 _ ⟨norm_nonneg _,by rw [radius,← dist_eq_norm]; exact hd j i⟩

end Marked

/-! ## The sixteen-site input and strict midpoint clearance -/

def Clear16 := ∀ p : Marked.Family, (∀ i j, dist (p i) (p j) ≤ 60) → ∃ c, Marked.Fits p c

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

theorem sixteen (hc : Clear16) : DiskCover.Universal 16 := by
  intro s hs
  by_contra bad
  obtain ⟨t,ht,hm⟩ := exists_minimalBad_subset bad
  have hcard := (card_le_card ht).trans hs
  let : Nonempty t := hm.nonempty.to_subtype
  let e := t.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let p : Marked.Family := fun i => (Function.invFun e i : t).val
  have hd (i j : Marked.Index) : dist (p i) (p j) ≤ 60 := by
    have h : (t.card : ℝ) ≤ 16 := by exact_mod_cast hcard
    exact ((connected hm (Function.invFun e i).property _ (Function.invFun e j).property).2).trans
      (by linarith)
  obtain ⟨c,hc',ha⟩ := hc p hd
  let idx (z : ℂ) := if hz : z ∈ t then e ⟨z,hz⟩ else 0
  have he (z : ℂ) (hz : z ∈ t) : p (idx z) = z := by
    simp only [idx,dite_eq_left hz,p,Function.leftInverse_invFun e.injective _]
  refine hm.1 ⟨fun z => c (idx z),?_,fun _ _ _ _ => ha _ _⟩
  intro z hz
  have h := (hc' (idx z)).trans_le (Marked.rad_hi _)
  rwa [he z hz] at h

theorem minimal17 (h : DiskCover.Universal 16) {s : Finset ℂ} (hm : MinimalBad s)
    (hs : s.card ≤ 17) : s.card = 17 ∧ ∃ p : Sites, Function.Injective p ∧ Bad p := by
  have eq : s.card = 17 := by
    by_contra he; exact hm.1 (h _ (by omega))
  let e := s.equivFin.trans (finCongr eq)
  refine ⟨eq,fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  intro hc
  refine hm.1 (hc.mono ?_)
  intro x hx
  exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp⟩

theorem midpoint_dist (x y : ℂ) : dist x ((x+y)/2) = dist x y / 2 := by
  rw [dist_eq_norm,dist_eq_norm,show x-(x+y)/2 = (x-y)/2 by ring,norm_div]
  simp

/-- Replacing the two sites by one marked site uses exactly the available
clearance. The last inequality is strict even when the pair is at the cut. -/
theorem marked_midpoint (hc : Clear16) {p : Sites}
    (hd : ∀ i j, radius p i j < 147/5) {i j : Site} (hj : j ≠ i)
    (close : dist (p i) (p j) ≤ 1/400) : Coverable (univ.image p) := by
  let m := (p i + p j)/2
  have hi : dist (p i) m ≤ 1/800 := by unfold m; rw [midpoint_dist]; linarith
  have hj' : dist (p j) m ≤ 1/800 := by
    unfold m; rw [add_comm,midpoint_dist,dist_comm]; linarith
  let s := rest i j
  let e := s.equivFin.trans (finCongr (rest_card (mem_erase.mpr ⟨hj,mem_univ _⟩)))
  let q : Marked.Family := Fin.cases m (fun k => p (e.symm k).val)
  have near (u : Marked.Index) : dist (p i) (q u) < 147/5 := by
    refine Fin.cases (by change dist (p i) m < _; linarith) (fun k => ?_) u
    simpa [q,radius_dist] using hd i (e.symm k).val
  obtain ⟨f,hf,sep⟩ := hc q (fun a b => by
    linarith [near a,near b,dist_triangle_left (q a) (q b) (p i)])
  have h0 : dist m (f 0) < 3995/4000 := by simpa [q,Marked.rad] using hf 0
  have all (x : ℂ) (hx : x ∈ univ.image p) : ∃ l, dist x (f l) < 1 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    by_cases a : k = i
    · subst k; exact ⟨0,by linarith [dist_triangle (p i) m (f 0)]⟩
    by_cases b : k = j
    · subst k; exact ⟨0,by linarith [dist_triangle (p j) m (f 0)]⟩
    let t : s := ⟨k,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ k⟩⟩⟩
    refine ⟨(e t).succ,?_⟩
    simpa [q,t,Marked.rad] using hf (e t).succ
  let idx (x : ℂ) := if hx : x ∈ univ.image p then (all x hx).choose else 0
  refine ⟨fun x => f (idx x),?_,fun _ _ _ _ => sep _ _⟩
  intro x hx
  simp only [idx,dite_eq_left hx]
  exact (all x hx).choose_spec

def Domain (a b c : ℝ) :=
  a ∈ Set.Icc (1/400 : ℝ) (147/5) ∧ b ∈ Set.Icc (1/400 : ℝ) (147/5) ∧
  c ∈ Set.Icc (1/400 : ℝ) (147/5) ∧ a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b

theorem ranges (hc : Clear16) (cap : Projection.CapBounds) {p : Sites} (hp : Bad p)
    (i j : Site) (hj : j ≠ i) : 1/400 < radius p i j ∧ radius p i j < 147/5 := by
  have hd := Projection.diameter (sixteen hc) cap hp
  exact ⟨lt_of_not_ge fun e => hp (marked_midpoint hc hd hj (by rwa [← radius_dist])),hd i j⟩

theorem avg3_negative {f : Tri} (h : ∀ i j k, j ≠ i → k ≠ i → k ≠ j → f i j k < 0) :
    avg3 f < 0 := by
  unfold avg3 triples
  refine div_neg_of_neg_of_pos ?_ (by norm_num)
  rw [← sum_const_zero (s := (univ : Finset Site))]
  refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
  rw [← sum_const_zero (s := univ.erase i)]
  refine sum_lt_sum_of_nonempty (card_pos.mp (by simp [card_erase_of_mem,Site])) fun j hj => ?_
  rw [← sum_const_zero (s := rest i j)]
  refine sum_lt_sum_of_nonempty (card_pos.mp (by rw [rest_card hj]; norm_num)) fun k hk => ?_
  simp only [rest,mem_erase] at hj hk
  exact h i j k hj.1 hk.2.1 hk.1

theorem negative (f : Profile) (hc : Clear16) (cap : Projection.CapBounds)
    (hn : ∀ a b c, Domain a b c → f a b c < 0) {p : Sites} (hp : Bad p) :
    avg3 (evaluate p f) < 0 := by
  have h i j (hj : j ≠ i) : radius p i j ∈ Set.Icc (1/400 : ℝ) (147/5) :=
    ⟨(ranges hc cap hp i j hj).1.le,(ranges hc cap hp i j hj).2.le⟩
  refine avg3_negative (f := evaluate p f) fun i j k hj hk hkj => hn (radius p i j) (radius p i k) (radius p j k) ?_
  refine ⟨h i j hj,h i k hk,h j k hkj,?_⟩
  simp only [radius_dist]
  exact ⟨dist_triangle_right _ _ _,dist_triangle _ _ _,dist_triangle_left _ _ _⟩

theorem reduction (f : Profile) (hc : Clear16) (cap : Projection.CapBounds)
    (hn : ∀ a b c, Domain a b c → f a b c < 0)
    (h : ∀ p, Function.Injective p → Bad p → 0 ≤ avg3 (evaluate p f)) : DiskCover.Universal 17 := by
  intro s hs
  by_contra bad
  obtain ⟨t,ht,hm⟩ := exists_minimalBad_subset bad
  obtain ⟨_,p,inj,hp⟩ := minimal17 (sixteen hc) hm ((card_le_card ht).trans hs)
  exact (negative f hc cap hn hp).not_ge (h p inj hp)

end Seventeen

open Seventeen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Each premise is an interval bound on the specified release data.
The marked and ordinary tile bounds refer to the one-site test in cap.cpp.
The marked spectral and repair estimates use spectrum16.cpp and repair16.cpp.
The projection and the two operator denominators use radial17.cpp.
Lean checks the cell weights, finite count inequalities and all anchor placements.
The final inequality is on the closed side domain, including degenerate triangles. -/
theorem seventeen_coverable
    (H_marked_tile : Marked.TileBound)
    (H_marked_ell : Marked.EllBound)
    (H_marked_radial : Marked.RadialBounds)
    (H_projection : Projection.CapBounds)
    (H_tile : TileBound)
    (H_ell : Denominators)
    (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) :
    DiskCover.Universal 17 := by
  have hc : Clear16 := Marked.cover H_marked_tile H_marked_ell Marked.cell_bound H_marked_radial
  exact reduction Phi hc H_projection H_phi_neg
    (@Seventeen.obstruction H_tile H_ell weights_valid placements)

#print axioms seventeen_coverable

/-! # Discharging the numerical premises inside Lean -/

namespace Seventeen
namespace Projection

/-! ## Milestone 1: the eight circular segment inequalities -/

theorem rect_volume {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    volume.real {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c e} = (b-a)*(e-c) := by
  have h : {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c e} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c e) := by
    ext z; simp [Complex.measurableEquivRealProd]; tauto
  rw [h, Measure.real, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- A bounding rectangle for the part of the cap to the left of `y`. -/
theorem cap_step {x y h : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hsq : 1 - x^2 ≤ h^2) : cap x ≤ 2*(y-x)*h + cap y := by
  have sub : capSet x ⊆ {z : ℂ | z.re ∈ Set.Icc x y ∧ z.im ∈ Set.Icc (-h) h} ∪ capSet y := by
    intro z hz
    have hn : ‖z‖ < 1 := by simpa using hz.1
    have hre : x ≤ z.re := hz.2
    by_cases c : z.re ≤ y
    · left
      have e : z.re^2 + z.im^2 < 1 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg z]
      have i : z.im^2 ≤ h^2 := by nlinarith
      exact ⟨⟨hre,c⟩,abs_le.mp (abs_le_of_sq_le_sq' i hh |> fun t => abs_le.mpr t)⟩
    · right
      exact ⟨hz.1,(not_le.mp c).le⟩
  calc cap x ≤ volume.real ({z : ℂ | z.re ∈ Set.Icc x y ∧ z.im ∈ Set.Icc (-h) h} ∪ capSet y) :=
        measureReal_mono sub (by
          refine (measure_union_lt_top ?_ (cap_fin y).lt_top).ne
          refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0:ℂ) (|x|+|y|+h+1)) ?_)
            measure_closedBall_lt_top
          intro z hz
          rw [mem_closedBall_zero_iff]
          have h1 : |z.re| ≤ |x|+|y| := abs_le.mpr
            ⟨by linarith [hz.1.1, neg_abs_le x, abs_nonneg y],
              by linarith [hz.1.2, le_abs_self y, abs_nonneg x]⟩
          have h2 : |z.im| ≤ h := abs_le.mpr hz.2
          have := Complex.norm_le_abs_re_add_abs_im z
          linarith)
    _ ≤ volume.real {z : ℂ | z.re ∈ Set.Icc x y ∧ z.im ∈ Set.Icc (-h) h} + cap y :=
        measureReal_union_le _ _
    _ = 2*(y-x)*h + cap y := by rw [rect_volume hxy (by linarith)]; ring

theorem cap_rect {x h : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hh : 0 ≤ h)
    (hsq : 1 - x^2 ≤ h^2) : cap x ≤ 2*(1-x)*h := by
  have := cap_step hx1 hx hh hsq
  rwa [cap_zero le_rfl, add_zero] at this

theorem root_upper : √3 < 17321/10000 := by
  nlinarith [root_sq, Real.sqrt_nonneg 3]

theorem capBounds : CapBounds := by
  intro k h2 h9
  have hp := Real.pi_gt_d4
  have hr := root_upper
  have hr0 := Real.sqrt_nonneg 3
  unfold area slack
  interval_cases k
  · -- k = 2
    have a := cap_step (x := 124/1000) (y := 6/10) (h := 9923/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have b := cap_rect (x := 6/10) (h := 8/10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have c := cap_rect (x := 512/1000) (h := 859/1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at a b c ⊢
    linarith
  · have a := cap_rect (x := 236/1000) (h := 9718/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_rect (x := 624/1000) (h := 7815/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 348/1000) (h := 9375/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_rect (x := 736/1000) (h := 677/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 46/100) (h := 888/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_rect (x := 848/1000) (h := 53/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 572/1000) (h := 8203/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_rect (x := 96/100) (h := 28/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 684/1000) (h := 7295/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_zero (x := 684/1000+388/1000) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 796/1000) (h := 6054/10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_zero (x := 796/1000+388/1000) (by norm_num)
    norm_num at a c ⊢
    linarith
  · have a := cap_rect (x := 908/1000) (h := 419/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have c := cap_zero (x := 908/1000+388/1000) (by norm_num)
    norm_num at a c ⊢
    linarith

end Projection
end Seventeen

namespace Seventeen
namespace TileCheck

/-! ## Milestone 2: the integer tile test, proved sound

Fine coordinates: `pos X Y` is the point `(X, Y/√3)/1248`. The translation
periods are `2496` and `7488`, and the lattice points are `(1248 m, 3744 n)`
with `m ≡ n` modulo two. -/

def pos (X Y : ℝ) : ℂ := ⟨X/1248, Y/(1248*√3)⟩

/-- Miss indicator for a disk of radius `R`. -/
def missR (R : ℝ) (x : ℂ) : ℝ := if R ≤ d x then 1 else 0

theorem missR_nonneg (R : ℝ) (x : ℂ) : 0 ≤ missR R x := by unfold missR; split <;> norm_num
theorem missR_le (R : ℝ) (x : ℂ) : missR R x ≤ 1 := by unfold missR; split <;> norm_num
theorem missR_zero {R : ℝ} {x : ℂ} (h : d x < R) : missR R x = 0 := by
  unfold missR
  split
  · linarith
  · rfl
theorem missR_add (R : ℝ) (g : lattice) (x : ℂ) : missR R (g+x) = missR R x := by
  unfold missR; rw [d_add]
theorem missR_turn (R : ℝ) (x : ℂ) : missR R (turn*x) = missR R x := by
  unfold missR; rw [d_turn]
theorem missR_conj (R : ℝ) (x : ℂ) : missR R (conj x) = missR R x := by
  unfold missR; rw [d_conj]

theorem latt_mem (m n : ℤ) (h : Even (m-n)) : (⟨m, n*√3⟩ : ℂ) ∈ lattice := by
  obtain ⟨k,hk⟩ := h
  have e : (n:ℝ) = m - 2*k := by
    have : (m:ℝ) - n = k + k := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hk
    linarith
  have := column_mem m k
  have t : (m:ℝ)*√3 - (k:ℝ)*period = n*√3 := by rw [e,period]; ring
  rwa [t] at this

/-- The far corner test for one lattice point. -/
theorem d_lt_of_near {A B h δ ε R : ℝ} {m n : ℤ} (hmn : Even (m-n))
    (hδ : |δ| ≤ h) (hε : |ε| ≤ h) (hR : 0 < R)
    (hlt : 3*(|A - 1248*m| + h)^2 + (|B - 3744*n| + h)^2 < 3*1248^2*R^2) :
    d (pos (A+δ) (B+ε)) < R := by
  let g : lattice := ⟨_,latt_mem m n hmn⟩
  refine lt_of_le_of_lt (d_le _ g) ?_
  have hh : 0 ≤ h := (abs_nonneg δ).trans hδ
  have r3 := root_sq
  have r0 : 0 < √3 := by positivity
  have a1 : (A+δ-1248*m)^2 ≤ (|A - 1248*m| + h)^2 := by
    apply sq_le_sq'
    · have := neg_abs_le (A - 1248*m); have := neg_abs_le δ; linarith
    · have := le_abs_self (A - 1248*m); have := le_abs_self δ; linarith
  have a2 : (B+ε-3744*n)^2 ≤ (|B - 3744*n| + h)^2 := by
    apply sq_le_sq'
    · have := neg_abs_le (B - 3744*n); have := neg_abs_le ε; linarith
    · have := le_abs_self (B - 3744*n); have := le_abs_self ε; linarith
  have e : 3*1248^2*‖pos (A+δ) (B+ε) - (g:ℂ)‖^2 = 3*(A+δ-1248*m)^2 + (B+ε-3744*n)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [g,pos,Complex.sub_re,Complex.sub_im]
    have t : (B+ε)/(1248*√3) - n*√3 = (B+ε-3744*n)/(1248*√3) := by
      rw [eq_div_iff (by positivity)]
      field_simp
      rw [r3]; ring
    have s3 : (1248*√3)*(1248*√3) = 1248^2*3 := by nlinarith
    rw [t,div_mul_div_comm,s3]
    field_simp
  have f : ‖pos (A+δ) (B+ε) - (g:ℂ)‖^2 < R^2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hR.le f

/-- Folding a natural coordinate to the two lattice classes. -/
theorem fold_spec (c : ℕ) (hc : 0 < c) (A : ℕ) :
    let r := A % (2*c)
    let u := (r - c) + (c - r)
    u ≤ c ∧ (∃ m : ℤ, Odd m ∧ |(A:ℝ) - c*m| = u) ∧
      (∃ m : ℤ, Even m ∧ |(A:ℝ) - c*m| = ((c-u : ℕ) : ℝ)) := by
  intro r u
  have hr : r < 2*c := Nat.mod_lt _ (by omega)
  have hA : (A:ℝ) = 2*c*(A/(2*c) : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod A (2*c)).symm
  set q : ℕ := A/(2*c)
  by_cases h : r ≤ c
  · have hu : u = c - r := by unfold u; omega
    have hu' : (u:ℝ) = c - r := by rw [hu]; exact Nat.cast_sub h
    have hcu : ((c-u : ℕ) : ℝ) = r := by
      rw [show c - u = r by omega]
    refine ⟨by omega,⟨2*q+1,by simp,?_⟩,⟨2*q,by simp,?_⟩⟩
    · rw [hA,hu']; push_cast
      rw [show 2*(c:ℝ)*q + r - c*(2*q+1) = -(c - r) by ring,abs_neg,abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast h)
    · rw [hA,hcu]; push_cast
      rw [show 2*(c:ℝ)*q + r - c*(2*q) = r by ring,abs_of_nonneg (Nat.cast_nonneg r)]
  · have h' : c ≤ r := by omega
    have hu : u = r - c := by unfold u; omega
    have hu' : (u:ℝ) = r - c := by rw [hu]; exact Nat.cast_sub h'
    have hcu : ((c-u : ℕ) : ℝ) = 2*c - r := by
      rw [show c - u = 2*c - r by omega,Nat.cast_sub hr.le]; push_cast; ring
    refine ⟨by omega,⟨2*q+1,by simp,?_⟩,⟨2*q+2,by simp,?_⟩⟩
    · rw [hA,hu']; push_cast
      rw [show 2*(c:ℝ)*q + r - c*(2*q+1) = r - c by ring,abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast h')
    · rw [hA,hcu]; push_cast
      rw [show 2*(c:ℝ)*q + r - c*(2*q+2) = -(2*c - r) by ring,abs_neg,abs_of_nonneg]
      have : (r:ℝ) ≤ 2*c := by exact_mod_cast hr.le
      linarith


/-! ### The checker

All definitions are written with recursors and primitive natural number
operations: this is the form the kernel evaluates quickly. `scan` is the
inlined version of `scanSpec`. -/

abbrev Term := ℕ × ℕ × ℕ
abbrev Res := ℕ × ℕ × List Term

def fu (A : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mod A 2496) 1248) (Nat.sub 1248 (Nat.mod A 2496))
def fv (B : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mod B 7488) 3744) (Nat.sub 3744 (Nat.mod B 7488))
def near (M h a b : ℕ) : Bool :=
  Nat.ble (Nat.succ (Nat.add (Nat.mul 3 (Nat.pow (Nat.add a h) 2)) (Nat.pow (Nat.add b h) 2))) M
def far (M h a b : ℕ) : Bool :=
  Nat.ble M (Nat.add (Nat.mul 3 (Nat.pow (Nat.sub a h) 2)) (Nat.pow (Nat.sub b h) 2))
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  @Nat.rec (fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def step (M h ca cb : ℕ) (t : Term) (ih : ℕ → ℕ → List Term → Res)
    (worst fixed : ℕ) (kept : List Term) : Res :=
  (fun u v =>
    @Bool.rec (fun _ => Res)
      (@Bool.rec (fun _ => Res)
        (@Bool.rec (fun _ => Res)
          (force (Nat.add worst t.2.2) fun w => ih w fixed (t :: kept))
          (@Bool.rec (fun _ => Res)
            (force (Nat.add worst t.2.2) fun w => ih w fixed (t :: kept))
            (force (Nat.add worst t.2.2) fun w => force (Nat.add fixed t.2.2) fun f => ih w f kept)
            (far M h (Nat.sub 1248 u) (Nat.sub 3744 v)))
          (far M h u v))
        (ih worst fixed kept)
        (near M h (Nat.sub 1248 u) (Nat.sub 3744 v)))
      (ih worst fixed kept)
      (near M h u v))
  (fu (Nat.add ca t.1)) (fv (Nat.add cb t.2.1))

def scanSpec (M h ca cb : ℕ) (l : List Term) : ℕ → ℕ → List Term → Res :=
  @List.rec Term (fun _ => ℕ → ℕ → List Term → Res) (fun worst fixed kept => (worst, fixed, kept))
    (fun t _ ih => step M h ca cb t ih) l

/-- `step` with all auxiliary definitions inlined. -/
def stepFast (M h ca cb : ℕ) (t : Term) (ih : ℕ → ℕ → List Term → Res)
    (worst fixed : ℕ) (kept : List Term) : Res :=
  (fun u v =>
    @Bool.rec (fun _ => Res)
      (@Bool.rec (fun _ => Res)
        (@Bool.rec (fun _ => Res)
          (@Nat.rec (fun _ => Res) (ih 0 fixed (t :: kept))
            (fun m _ => ih (Nat.succ m) fixed (t :: kept)) (Nat.add worst t.2.2))
          (@Bool.rec (fun _ => Res)
            (@Nat.rec (fun _ => Res) (ih 0 fixed (t :: kept))
              (fun m _ => ih (Nat.succ m) fixed (t :: kept)) (Nat.add worst t.2.2))
            (@Nat.rec (fun _ => Res)
              (@Nat.rec (fun _ => Res) (ih 0 0 kept) (fun n _ => ih 0 (Nat.succ n) kept)
                (Nat.add fixed t.2.2))
              (fun m _ => @Nat.rec (fun _ => Res) (ih (Nat.succ m) 0 kept)
                (fun n _ => ih (Nat.succ m) (Nat.succ n) kept) (Nat.add fixed t.2.2))
              (Nat.add worst t.2.2))
            (Nat.ble M (Nat.add (Nat.mul 3 (Nat.pow (Nat.sub (Nat.sub 1248 u) h) 2))
              (Nat.pow (Nat.sub (Nat.sub 3744 v) h) 2))))
          (Nat.ble M (Nat.add (Nat.mul 3 (Nat.pow (Nat.sub u h) 2)) (Nat.pow (Nat.sub v h) 2))))
        (ih worst fixed kept)
        (Nat.ble (Nat.succ (Nat.add (Nat.mul 3 (Nat.pow (Nat.add (Nat.sub 1248 u) h) 2))
          (Nat.pow (Nat.add (Nat.sub 3744 v) h) 2))) M))
      (ih worst fixed kept)
      (Nat.ble (Nat.succ (Nat.add (Nat.mul 3 (Nat.pow (Nat.add u h) 2))
        (Nat.pow (Nat.add v h) 2))) M))
  (Nat.add (Nat.sub (Nat.mod (Nat.add ca t.1) 2496) 1248)
    (Nat.sub 1248 (Nat.mod (Nat.add ca t.1) 2496)))
  (Nat.add (Nat.sub (Nat.mod (Nat.add cb t.2.1) 7488) 3744)
    (Nat.sub 3744 (Nat.mod (Nat.add cb t.2.1) 7488)))

theorem stepFast_eq : @stepFast = @step := rfl

/-- The unfolding of `stepFast` at each element keeps the kernel's reduction chains short. -/
def scan (M h ca cb : ℕ) (l : List Term) : ℕ → ℕ → List Term → Res :=
  @List.rec Term (fun _ => ℕ → ℕ → List Term → Res) (fun worst fixed kept => (worst, fixed, kept))
    (fun t _ ih => stepFast M h ca cb t ih) l

theorem scan_eq : @scan = @scanSpec := rfl

def tileStep (M sites lim h a b fixed : ℕ) (v : List Term) (cont : ℕ → List Term → Bool) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool)
      (@Prod.rec ℕ (ℕ × List Term) (fun _ => Bool) (fun worst rest =>
        @Bool.rec (fun _ => Bool)
          (@Prod.rec ℕ (List Term) (fun _ => Bool) (fun fixed' u => cont fixed' u) rest)
          true
          (Nat.ble (Nat.mul sites worst) lim))
        (scan M h (Nat.add a h) (Nat.add b h) v fixed fixed []))
      true
      (Nat.ble (Nat.succ (Nat.add a (Nat.mul 2 h))) b))
    true
    (Nat.ble 1249 a)

def go (M sites lim : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → List Term → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → List Term → Bool)
    (fun a b fixed v => tileStep M sites lim 1 a b fixed v (fun _ _ => false))
    (fun k ih a b fixed v => tileStep M sites lim (Nat.pow 2 (Nat.succ k)) a b fixed v
      (fun f u => and (ih a b f u) (and (ih (Nat.add a (Nat.pow 2 (Nat.succ k))) b f u)
        (and (ih a (Nat.add b (Nat.pow 2 (Nat.succ k))) f u)
          (ih (Nat.add a (Nat.pow 2 (Nat.succ k))) (Nat.add b (Nat.pow 2 (Nat.succ k))) f u)))))
    k

def orbit (t : Term) : List Term :=
  [(Nat.mul 16 t.1, Nat.mul 16 t.2.1, t.2.2),
   (Nat.mul 16 t.1, Nat.sub 7488 (Nat.mul 16 t.2.1), t.2.2),
   (Nat.sub 2496 (Nat.mul 16 t.1), Nat.mul 16 t.2.1, t.2.2),
   (Nat.sub 2496 (Nat.mul 16 t.1), Nat.sub 7488 (Nat.mul 16 t.2.1), t.2.2),
   (Nat.mul 8 (Nat.sub t.1 t.2.1), Nat.mul 8 (Nat.add (Nat.mul 3 t.1) t.2.1), t.2.2),
   (Nat.mul 8 (Nat.sub t.1 t.2.1), Nat.sub 7488 (Nat.mul 8 (Nat.add (Nat.mul 3 t.1) t.2.1)), t.2.2),
   (Nat.sub 2496 (Nat.mul 8 (Nat.sub t.1 t.2.1)), Nat.mul 8 (Nat.add (Nat.mul 3 t.1) t.2.1), t.2.2),
   (Nat.sub 2496 (Nat.mul 8 (Nat.sub t.1 t.2.1)),
     Nat.sub 7488 (Nat.mul 8 (Nat.add (Nat.mul 3 t.1) t.2.1)), t.2.2),
   (Nat.mul 8 (Nat.add t.1 t.2.1), Nat.mul 8 (Nat.sub (Nat.mul 3 t.1) t.2.1), t.2.2),
   (Nat.mul 8 (Nat.add t.1 t.2.1), Nat.sub 7488 (Nat.mul 8 (Nat.sub (Nat.mul 3 t.1) t.2.1)), t.2.2),
   (Nat.sub 2496 (Nat.mul 8 (Nat.add t.1 t.2.1)), Nat.mul 8 (Nat.sub (Nat.mul 3 t.1) t.2.1), t.2.2),
   (Nat.sub 2496 (Nat.mul 8 (Nat.add t.1 t.2.1)),
     Nat.sub 7488 (Nat.mul 8 (Nat.sub (Nat.mul 3 t.1) t.2.1)), t.2.2)]

set_option maxRecDepth 8192 in
def tilesL : List Term :=
  [(28,0,1333422), (28,2,573251), (29,1,2821586), (30,0,1994860), (30,2,1490943), (31,1,1292302),
   (34,0,342979), (42,0,1002034), (42,2,374451), (43,1,827156), (44,0,534966), (44,2,1029761),
   (45,1,4468133), (45,3,1154980), (46,0,497848), (46,2,1111140), (47,1,888324), (47,3,957545),
   (48,0,1728989), (48,2,6168544), (48,4,1370004), (49,1,3112116), (49,3,1848527), (50,0,4212748),
   (50,2,3713231), (50,4,1374323), (51,1,8679736), (51,3,2464785), (52,0,2387350), (52,2,9362205),
   (52,4,1570929), (53,1,14002088), (53,3,11988997), (53,5,1248307), (54,0,3897094),
   (54,2,5986347), (54,4,505642), (54,8,816351), (55,1,5100762), (55,3,2616276), (55,5,566982),
   (55,7,2361629), (55,9,675303), (56,0,491536), (56,2,2867589), (56,8,1319125), (57,1,5154213),
   (57,3,4169298), (57,7,927911), (57,11,1205257), (58,2,4200266), (58,6,67027), (58,12,2679416),
   (58,14,2897495), (59,1,5449740), (59,3,2234153), (59,7,3603112), (59,9,5402801), (59,11,281598),
   (59,13,2073723), (59,15,515970), (60,0,2200278), (60,2,4486724), (60,4,4860841), (60,8,93669),
   (60,14,3425778), (60,16,1540670), (61,1,4364103), (61,3,1952097), (61,5,1096684), (61,9,44252),
   (61,11,5869866), (61,13,2688994), (61,15,534901), (61,21,2254035), (62,2,4193208),
   (62,4,3753927), (62,6,2163325), (62,10,1279191), (62,12,3452148), (62,14,2396944),
   (62,18,2260434), (62,20,929220), (62,22,1627743), (63,1,3456765), (63,3,4746413),
   (63,5,2779420), (63,11,4004313), (63,13,818808), (63,15,1875638), (63,17,2932173),
   (63,19,2155255), (63,21,1683354), (63,23,1962848), (63,25,1574414), (64,0,1251324),
   (64,4,2809908), (64,6,3743977), (64,10,1154572), (64,12,2558379), (64,14,1121489),
   (64,16,3076574), (64,18,5200430), (64,20,1313826), (64,22,3535996), (64,24,3469020),
   (64,26,1819603), (64,28,865352), (65,1,1805866), (65,3,3148889), (65,5,4563394), (65,7,2851233),
   (65,9,3151721), (65,11,2462582), (65,13,1681728), (65,15,4604411), (65,17,2778707),
   (65,19,5355246), (65,21,2849328), (65,23,5863177), (65,25,3651770), (65,27,3816345),
   (66,0,243786), (66,2,684969), (66,4,1300073), (66,6,4227541), (66,8,3169358), (66,10,3340798),
   (66,12,2301255), (66,14,4063094), (66,16,4115817), (66,18,3217023), (66,20,1648060),
   (66,22,5282993), (66,24,4089559), (66,26,2154950), (67,1,2366977), (67,3,2501914),
   (67,5,3994728), (67,7,3792469), (67,9,3467172), (67,11,1812642), (67,13,680830),
   (67,19,5146151), (67,21,4067607), (67,23,6270029), (67,25,1166136), (67,27,1242650),
   (68,0,1313362), (68,4,3632767), (68,6,3734387), (68,8,2675186), (68,10,1531292), (68,12,537153),
   (68,14,2131916), (68,20,4599370), (68,22,3554045), (68,24,4757386), (68,26,1343024),
   (68,28,648881), (68,54,496447), (68,56,580893), (68,64,764918), (68,68,602075), (69,3,2640830),
   (69,7,5604343), (69,9,6961230), (69,11,3542761), (69,13,4568878), (69,19,3388732),
   (69,21,2733974), (69,23,3776755), (69,27,44252), (69,57,739208), (69,59,1205822),
   (69,61,1928442), (69,63,1215730), (69,65,1187713), (69,67,1099246), (69,69,1060573),
   (70,0,521175), (70,6,2503831), (70,8,4620123), (70,10,1825693), (70,12,5532350),
   (70,14,3472011), (70,20,3284474), (70,22,2663357), (70,24,3261941), (70,26,2399507),
   (70,28,90443), (70,50,1958486), (70,52,1508670), (70,56,2331808), (70,58,2600473),
   (70,60,1851318), (70,62,1705086), (70,64,2837912), (70,66,844110), (70,68,658024),
   (71,1,2376022), (71,3,24029), (71,9,419314), (71,11,495346), (71,13,3254641), (71,15,1490794),
   (71,21,2641327), (71,25,4558454), (71,27,2861004), (71,33,412380), (71,49,1525782),
   (71,53,479049), (71,55,1490040), (71,57,1113231), (71,59,2357797), (71,63,2782463),
   (71,65,1713027), (71,67,1128863), (71,71,100972), (72,2,1578208), (72,4,5139678), (72,6,577299),
   (72,8,3918197), (72,10,3646435), (72,12,4528986), (72,14,6486236), (72,22,399800),
   (72,24,5769244), (72,26,6786227), (72,48,2180928), (72,50,820192), (72,52,1690769),
   (72,56,1330309), (72,58,1381701), (72,60,432833), (72,62,1258330), (72,64,128037),
   (72,66,926658), (72,68,1757755), (72,72,1069415), (73,1,2378543), (73,3,8308540),
   (73,5,2115010), (73,7,1887739), (73,9,6039459), (73,13,3614864), (73,15,1106055),
   (73,17,101366), (73,19,1336895), (73,25,4826509), (73,27,4259684), (73,43,385330),
   (73,47,2300286), (73,49,144766), (73,51,656101), (73,53,1497736), (73,55,1668601),
   (73,57,591325), (73,65,234914), (73,71,1081522), (73,73,43379), (74,0,2118109), (74,2,3084130),
   (74,4,3169921), (74,8,4797585), (74,10,2337741), (74,12,1134216), (74,14,2693002),
   (74,16,4938564), (74,18,2048584), (74,26,1400665), (74,42,594780), (74,44,1760235),
   (74,46,923402), (74,48,787945), (74,52,820731), (74,54,1295632), (74,64,889828),
   (74,66,1949732), (74,70,652307), (75,1,2747593), (75,3,2819579), (75,7,3436496),
   (75,11,4274818), (75,13,3967868), (75,15,4412873), (75,17,5158197), (75,27,510716),
   (75,33,1044426), (75,35,1318694), (75,39,323273), (75,43,2060433), (75,45,1287333),
   (75,49,1593450), (75,51,493165), (75,55,221495), (75,59,1299641), (75,61,852780),
   (75,67,204863), (75,69,385907), (75,71,1125767), (75,73,775154), (76,0,2718830), (76,8,3815351),
   (76,10,3045761), (76,12,3410793), (76,14,4309034), (76,16,2494674), (76,18,3080594),
   (76,26,404847), (76,30,1351782), (76,34,912456), (76,36,2159222), (76,38,1617494),
   (76,40,2464676), (76,42,3097928), (76,44,446346), (76,46,2404778), (76,50,1794781),
   (76,54,709756), (76,56,1494805), (76,66,507640), (76,70,1992472), (77,1,4740830),
   (77,3,2561908), (77,5,5541130), (77,11,2198739), (77,13,841833), (77,15,4205894),
   (77,17,3603112), (77,21,192443), (77,31,2842521), (77,33,3748449), (77,35,3397280),
   (77,37,1776803), (77,39,2929687), (77,41,1299636), (77,43,2162421), (77,47,1272562),
   (77,51,993394), (77,53,1318278), (77,71,1319213), (77,75,1931381), (78,0,1518185),
   (78,2,1737679), (78,6,1103709), (78,16,2336840), (78,18,355585), (78,20,409669), (78,22,472065),
   (78,24,207084), (78,26,606462), (78,28,680322), (78,30,668909), (78,32,2112612), (78,34,600452),
   (78,36,564432), (78,38,1463696), (78,40,1260409), (78,44,598810), (78,48,833475), (78,60,998225)]

def terms : List Term := (0,0,1200000000) :: tilesL.flatMap orbit


/-! ### Soundness of the scan -/

theorem fu_eq (A : ℕ) : fu A = (A % (2*1248) - 1248) + (1248 - A % (2*1248)) := rfl
theorem fv_eq (B : ℕ) : fv B = (B % (2*3744) - 3744) + (3744 - B % (2*3744)) := rfl

theorem near_iff {M h a b : ℕ} : near M h a b = true ↔ 3*(a+h)^2 + (b+h)^2 < M := by
  unfold near
  rw [Nat.ble_eq]
  exact Nat.succ_le_iff

/-- A successful far corner test produces a lattice point. -/
theorem near_lattice {M h A B : ℕ}
    (hn : near M h (fu A) (fv B) = true ∨ near M h (1248 - fu A) (3744 - fv B) = true) :
    ∃ m n : ℤ, Even (m-n) ∧
      3*(|(A:ℝ) - 1248*m| + h)^2 + (|(B:ℝ) - 3744*n| + h)^2 < M := by
  obtain ⟨-,⟨m1,hm1,e1⟩,⟨m2,hm2,e2⟩⟩ := fold_spec 1248 (by norm_num) A
  obtain ⟨-,⟨n1,hn1,f1⟩,⟨n2,hn2,f2⟩⟩ := fold_spec 3744 (by norm_num) B
  rw [← fu_eq] at e1 e2
  rw [← fv_eq] at f1 f2
  rcases hn with hn | hn
  · refine ⟨m1,n1,hm1.sub_odd hn1,?_⟩
    have := near_iff.mp hn
    push_cast at e1 f1
    rw [e1,f1]
    exact_mod_cast this
  · refine ⟨m2,n2,hm2.sub hn2,?_⟩
    have := near_iff.mp hn
    push_cast at e2 f2
    rw [e2,f2]
    exact_mod_cast this

theorem step_eq (M h ca cb : ℕ) (t : Term) (ih : ℕ → ℕ → List Term → Res)
    (worst fixed : ℕ) (kept : List Term) :
    step M h ca cb t ih worst fixed kept =
      if near M h (fu (ca+t.1)) (fv (cb+t.2.1)) = true ∨
          near M h (1248 - fu (ca+t.1)) (3744 - fv (cb+t.2.1)) = true then ih worst fixed kept
      else if far M h (fu (ca+t.1)) (fv (cb+t.2.1)) = true ∧
          far M h (1248 - fu (ca+t.1)) (3744 - fv (cb+t.2.1)) = true then
        ih (worst+t.2.2) (fixed+t.2.2) kept
      else ih (worst+t.2.2) fixed (t :: kept) := by
  unfold step
  simp only [force_eq,Nat.add_eq,Nat.sub_eq]
  cases near M h (fu (ca+t.1)) (fv (cb+t.2.1)) <;>
  cases near M h (1248 - fu (ca+t.1)) (3744 - fv (cb+t.2.1)) <;>
  cases far M h (fu (ca+t.1)) (fv (cb+t.2.1)) <;>
  cases far M h (1248 - fu (ca+t.1)) (3744 - fv (cb+t.2.1)) <;> simp

theorem scanSpec_nil (M h ca cb worst fixed : ℕ) (kept : List Term) :
    scanSpec M h ca cb [] worst fixed kept = (worst,fixed,kept) := rfl

theorem scanSpec_cons (M h ca cb : ℕ) (t : Term) (ts : List Term) (worst fixed : ℕ)
    (kept : List Term) :
    scanSpec M h ca cb (t :: ts) worst fixed kept =
      step M h ca cb t (scanSpec M h ca cb ts) worst fixed kept := rfl

/-- Total weight of a list. -/
def wsum (l : List Term) : ℝ := (l.map fun t => (t.2.2 : ℝ)).sum

/-- Weighted miss count of a list of translates at the point `pos X Y`. -/
def sumv (R : ℝ) (l : List Term) (X Y : ℝ) : ℝ :=
  (l.map fun t => (t.2.2 : ℝ) * missR R (pos (X+t.1) (Y+t.2.1))).sum

theorem sumv_cons (R : ℝ) (t : Term) (l : List Term) (X Y : ℝ) :
    sumv R (t :: l) X Y = (t.2.2 : ℝ) * missR R (pos (X+t.1) (Y+t.2.1)) + sumv R l X Y := by
  simp [sumv]

theorem wsum_cons (t : Term) (l : List Term) : wsum (t :: l) = (t.2.2 : ℝ) + wsum l := by
  simp [wsum]

theorem sumv_le_wsum (R : ℝ) (l : List Term) (X Y : ℝ) : sumv R l X Y ≤ wsum l := by
  induction l with
  | nil => simp [sumv,wsum]
  | cons t l ih =>
    rw [sumv_cons,wsum_cons]
    have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t.2.2) (missR_le R (pos (X+t.1) (Y+t.2.1)))
    linarith

/-- The radius condition encoded by the integer threshold `M`. -/
def Threshold (M : ℕ) (R : ℝ) := 0 < R ∧ (M : ℝ) ≤ 3*1248^2*R^2

theorem inside_zero {M h ca cb : ℕ} {R : ℝ} (hM : Threshold M R) {t : Term} {X Y : ℝ}
    (hX : |X - ca| ≤ h) (hY : |Y - cb| ≤ h)
    (hn : near M h (fu (ca+t.1)) (fv (cb+t.2.1)) = true ∨
      near M h (1248 - fu (ca+t.1)) (3744 - fv (cb+t.2.1)) = true) :
    missR R (pos (X+t.1) (Y+t.2.1)) = 0 := by
  obtain ⟨m,n,hmn,hlt⟩ := near_lattice hn
  apply missR_zero
  have e1 : X + (t.1:ℝ) = ((ca+t.1 : ℕ) : ℝ) + (X - ca) := by push_cast; ring
  have e2 : Y + (t.2.1:ℝ) = ((cb+t.2.1 : ℕ) : ℝ) + (Y - cb) := by push_cast; ring
  rw [e1,e2]
  exact d_lt_of_near hmn hX hY hM.1 (hlt.trans_le hM.2)

theorem scan_sound {M h ca cb : ℕ} {R : ℝ} (hM : Threshold M R) (l : List Term) :
    ∀ (worst fixed : ℕ) (kept : List Term),
      ((worst:ℝ) = fixed + wsum kept →
        ((scanSpec M h ca cb l worst fixed kept).1 : ℝ) =
          (scanSpec M h ca cb l worst fixed kept).2.1 +
            wsum (scanSpec M h ca cb l worst fixed kept).2.2) ∧
      ∀ X Y : ℝ, |X - ca| ≤ h → |Y - cb| ≤ h →
        fixed + sumv R kept X Y + sumv R l X Y ≤
          (scanSpec M h ca cb l worst fixed kept).2.1 +
            sumv R (scanSpec M h ca cb l worst fixed kept).2.2 X Y := by
  induction l with
  | nil =>
    intro worst fixed kept
    simp [scanSpec_nil,sumv]
  | cons t ts ih =>
    intro worst fixed kept
    rw [scanSpec_cons,step_eq]
    split_ifs with h1 h2
    · refine ⟨(ih worst fixed kept).1,fun X Y hX hY => ?_⟩
      rw [sumv_cons,inside_zero hM hX hY h1,mul_zero,zero_add]
      exact (ih worst fixed kept).2 X Y hX hY
    · refine ⟨fun e => (ih _ _ kept).1 (by push_cast; linarith),fun X Y hX hY => ?_⟩
      have a := (ih (worst+t.2.2) (fixed+t.2.2) kept).2 X Y hX hY
      rw [sumv_cons]
      have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t.2.2)
        (missR_le R (pos (X+t.1) (Y+t.2.1)))
      push_cast at a
      linarith
    · refine ⟨fun e => (ih _ _ _).1 (by rw [wsum_cons]; push_cast; linarith),fun X Y hX hY => ?_⟩
      have a := (ih (worst+t.2.2) fixed (t :: kept)).2 X Y hX hY
      rw [sumv_cons] at a ⊢
      linarith

/-- What one tile test establishes. -/
theorem tileStep_sound {M sites lim h a b fixed : ℕ} {R : ℝ} (hM : Threshold M R)
    {v : List Term} {cont : ℕ → List Term → Bool}
    (ht : tileStep M sites lim h a b fixed v cont = true) {X Y : ℝ}
    (hX : (a:ℝ) ≤ X) (hX' : X ≤ a + 2*h) (hY : (b:ℝ) ≤ Y) (hY' : Y ≤ b + 2*h)
    (tri : Y ≤ X) (hL : X ≤ 1248) :
    (sites:ℝ) * (fixed + sumv R v X Y) ≤ lim ∨
      ∃ (f : ℕ) (u : List Term), cont f u = true ∧
        (fixed:ℝ) + sumv R v X Y ≤ f + sumv R u X Y := by
  unfold tileStep at ht
  rw [scan_eq] at ht
  cases c1 : Nat.ble 1249 a
  case true =>
    have : (1249:ℝ) ≤ a := by exact_mod_cast Nat.ble_eq.mp c1
    linarith
  cases c2 : Nat.ble (Nat.succ (Nat.add a (Nat.mul 2 h))) b
  case true =>
    have := Nat.ble_eq.mp c2
    simp only [Nat.add_eq,Nat.mul_eq,Nat.succ_eq_add_one] at this
    have : (a:ℝ) + 2*h + 1 ≤ b := by exact_mod_cast this
    linarith
  rw [c1,c2] at ht
  simp only at ht
  have key := scan_sound (R := R) hM (h := h) (ca := a+h) (cb := b+h) v fixed fixed []
  simp only [Nat.add_eq] at ht
  set r := scanSpec M h (a+h) (b+h) v fixed fixed [] with hr
  obtain ⟨worst,fixed',u⟩ := r
  simp only at ht key
  have k1 := key.1 (by simp [wsum])
  have k2 := key.2 X Y (by rw [abs_le]; push_cast; constructor <;> linarith)
    (by rw [abs_le]; push_cast; constructor <;> linarith)
  simp only [sumv,List.map_nil,List.sum_nil,add_zero] at k2
  change (fixed:ℝ) + sumv R v X Y ≤ fixed' + sumv R u X Y at k2
  cases c3 : Nat.ble (Nat.mul sites worst) lim
  case true =>
    left
    have := Nat.ble_eq.mp c3
    simp only [Nat.mul_eq] at this
    have e : (sites:ℝ) * worst ≤ lim := by exact_mod_cast this
    have le := sumv_le_wsum R u X Y
    have : (fixed:ℝ) + sumv R v X Y ≤ worst := by linarith
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg sites)).trans e
  case false =>
    rw [c3] at ht
    exact .inr ⟨fixed',u,ht,k2⟩

theorem go_zero (M sites lim a b fixed : ℕ) (v : List Term) :
    go M sites lim 0 a b fixed v = tileStep M sites lim 1 a b fixed v (fun _ _ => false) := rfl

theorem go_succ (M sites lim k a b fixed : ℕ) (v : List Term) :
    go M sites lim (k+1) a b fixed v = tileStep M sites lim (2^(k+1)) a b fixed v
      (fun f u => go M sites lim k a b f u && (go M sites lim k (a+2^(k+1)) b f u &&
        (go M sites lim k a (b+2^(k+1)) f u && go M sites lim k (a+2^(k+1)) (b+2^(k+1)) f u))) :=
  rfl

theorem go_sound {M sites lim : ℕ} {R : ℝ} (hM : Threshold M R) :
    ∀ (k a b fixed : ℕ) (v : List Term), go M sites lim k a b fixed v = true →
      ∀ X Y : ℝ, (a:ℝ) ≤ X → X ≤ a + 2*2^k → (b:ℝ) ≤ Y → Y ≤ b + 2*2^k → Y ≤ X → X ≤ 1248 →
        (sites:ℝ) * (fixed + sumv R v X Y) ≤ lim := by
  intro k
  induction k with
  | zero =>
    intro a b fixed v hg X Y hX hX' hY hY' tri hL
    rw [go_zero] at hg
    rcases tileStep_sound hM hg hX (by simpa using hX') hY (by simpa using hY') tri hL with h | h
    · exact h
    · obtain ⟨f,u,hc,-⟩ := h
      exact absurd hc (by simp)
  | succ k ih =>
    intro a b fixed v hg X Y hX hX' hY hY' tri hL
    rw [go_succ] at hg
    rcases tileStep_sound hM hg hX (by push_cast; linarith) hY (by push_cast; linarith) tri hL
      with h | h
    · exact h
    · obtain ⟨f,u,hc,hle⟩ := h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨c00,c10,c01,c11⟩ := hc
      have p : (2:ℝ)^(k+1) = 2*2^k := by ring
      have fin : (sites:ℝ) * (f + sumv R u X Y) ≤ lim := by
        by_cases x : X ≤ a + 2^(k+1)
        · by_cases y : Y ≤ b + 2^(k+1)
          · exact ih a b f u c00 X Y hX (by linarith) hY (by linarith) tri hL
          · exact ih a _ f u c01 X Y hX (by linarith) (by push_cast; linarith)
              (by push_cast; linarith) tri hL
        · by_cases y : Y ≤ b + 2^(k+1)
          · exact ih _ b f u c10 X Y (by push_cast; linarith) (by push_cast; linarith)
              hY (by linarith) tri hL
          · exact ih _ _ f u c11 X Y (by push_cast; linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) tri hL
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg sites)).trans fin


/-! ### From the table `tiles` to the list of translates -/

theorem pos_add (X Y X' Y' : ℝ) : pos (X+X') (Y+Y') = pos X Y + pos X' Y' := by
  apply Complex.ext <;> simp [pos] <;> ring

theorem turn_pos (X Y : ℝ) : turn * pos X Y = pos ((X-Y)/2) ((3*X+Y)/2) := by
  have r3 := root_sq
  have r0 : (√3:ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [turn,pos,Complex.mul_re]
    field_simp
  · simp only [turn,pos,Complex.mul_im]
    field_simp
    rw [r3]; ring

theorem conj_pos (X Y : ℝ) : conj (pos X Y) = pos X (-Y) := by
  apply Complex.ext <;> simp [pos]
  ring

theorem turn_cube : turn^3 = -1 := by
  have h := turn_sq
  calc turn^3 = turn*turn*turn := by ring
    _ = -1 := by rw [h]; linear_combination h

theorem turn_six : turn^6 = 1 := by
  rw [show (6:ℕ) = 3*2 by rfl,pow_mul,turn_cube]; norm_num

theorem turn_conj : conj turn = turn^5 := by
  have h : turn * conj turn = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,turn_norm]; norm_num
  have t : turn ≠ 0 := by
    intro e; rw [e] at h; simp at h
  apply mul_left_cancel₀ t
  rw [h,← pow_succ',turn_six]

/-- The six rotations in fine coordinates. -/
theorem turn_pows (X Y : ℝ) :
    turn^0 * pos X Y = pos X Y ∧
    turn^1 * pos X Y = pos ((X-Y)/2) ((3*X+Y)/2) ∧
    turn^2 * pos X Y = pos (-(X+Y)/2) ((3*X-Y)/2) ∧
    turn^3 * pos X Y = pos (-X) (-Y) ∧
    turn^4 * pos X Y = pos (-(X-Y)/2) (-(3*X+Y)/2) ∧
    turn^5 * pos X Y = pos ((X+Y)/2) (-(3*X-Y)/2) := by
  have a : turn^1 * pos X Y = pos ((X-Y)/2) ((3*X+Y)/2) := by rw [pow_one,turn_pos]
  have b : turn^2 * pos X Y = pos (-(X+Y)/2) ((3*X-Y)/2) := by
    rw [pow_succ',mul_assoc,a,turn_pos]; congr 1 <;> ring
  have c : turn^3 * pos X Y = pos (-X) (-Y) := by
    rw [pow_succ',mul_assoc,b,turn_pos]; congr 1 <;> ring
  have e : turn^4 * pos X Y = pos (-(X-Y)/2) (-(3*X+Y)/2) := by
    rw [pow_succ',mul_assoc,c,turn_pos]; congr 1 <;> ring
  have f : turn^5 * pos X Y = pos ((X+Y)/2) (-(3*X-Y)/2) := by
    rw [pow_succ',mul_assoc,e,turn_pos]; congr 1 <;> ring
  exact ⟨by simp,a,b,c,e,f⟩

/-- Translation by the two rectangular periods. -/
theorem shift_pos {G : ℂ → ℝ} (hG : ∀ (g : lattice) z, G (g+z) = G z) {X Y X' Y' : ℝ}
    (m n : ℤ) (hx : X' = X + 2496*m) (hy : Y' = Y + 7488*n) : G (pos X Y) = G (pos X' Y') := by
  have mem := latt_mem (2*m) (2*n) (by rw [← mul_sub]; exact even_two_mul _)
  rw [← hG ⟨_,mem⟩ (pos X Y)]
  congr 1
  have r3 := root_sq
  have r0 : (√3:ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [pos,Complex.add_re,hx]; push_cast; ring
  · simp only [pos,Complex.add_im,hy]; push_cast
    field_simp
    rw [r3]; ring

theorem base_pos (a b s : ℝ) : (⟨a/78, s*b/(78*√3)⟩ : ℂ) = pos (16*a) (16*(s*b)) := by
  have r0 : (√3:ℝ) ≠ 0 := by positivity
  apply Complex.ext <;> simp only [pos] <;> field_simp <;> ring

/-- The twelve images of one entry, as a list sum. -/
theorem orbit_sum {G : ℂ → ℝ} (hG : ∀ (g : lattice) z, G (g+z) = G z) (t : Term)
    (hb : t.2.1 ≤ t.1) (ha : t.1 ≤ 78) :
    ∑ j : Fin 6, ∑ f : Bool, (t.2.2:ℝ) *
        G (turn^j.val * (⟨t.1/78, (if f then -1 else 1) * t.2.1/(78*√3)⟩ : ℂ)) =
      ((orbit t).map fun e => (e.2.2:ℝ) * G (pos e.1 e.2.1)).sum := by
  obtain ⟨a,b,w⟩ := t
  simp only at hb ha
  have hb' : (b:ℝ) ≤ a := by exact_mod_cast hb
  have c1 : ((a - b : ℕ) : ℝ) = a - b := Nat.cast_sub hb
  have c2 : ((3*a - b : ℕ) : ℝ) = 3*a - b := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s1 : ((2496 - 16*a : ℕ) : ℝ) = 2496 - 16*a := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s2 : ((7488 - 16*b : ℕ) : ℝ) = 7488 - 16*b := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s3 : ((2496 - 8*(a-b) : ℕ) : ℝ) = 2496 - 8*(a-b) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [c1]
  have s4 : ((7488 - 8*(3*a+b) : ℕ) : ℝ) = 7488 - 8*(3*a+b) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s5 : ((2496 - 8*(a+b) : ℕ) : ℝ) = 2496 - 8*(a+b) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s6 : ((7488 - 8*(3*a-b) : ℕ) : ℝ) = 7488 - 8*(3*a-b) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [c2]
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := turn_pows (16*(a:ℝ)) (16*((1:ℝ)*b))
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := turn_pows (16*(a:ℝ)) (16*((-1:ℝ)*b))
  simp only [Fin.sum_univ_six,Fintype.sum_bool,orbit,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.mul_eq,Nat.sub_eq,Nat.add_eq,ite_true,ite_false,Bool.false_eq_true,
    Fin.val_zero,Fin.val_one,Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 from rfl,show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl]
  rw [base_pos a b 1,base_pos a b (-1),p0,p1,p2,p3,p4,p5,q0,q1,q2,q3,q4,q5]
  rw [shift_pos hG 0 0 (X' := ((16*a : ℕ) : ℝ)) (Y' := ((16*b : ℕ) : ℝ))
      (X := 16*(a:ℝ)) (Y := 16*((1:ℝ)*b)) (by push_cast; ring) (by push_cast; ring),
    shift_pos hG 0 0 (X' := ((8*(a-b) : ℕ) : ℝ)) (Y' := ((8*(3*a+b) : ℕ) : ℝ))
      (X := (16*(a:ℝ) - 16*((1:ℝ)*b))/2) (Y := (3*(16*(a:ℝ)) + 16*((1:ℝ)*b))/2)
      (by push_cast; rw [c1]; ring) (by push_cast; ring),
    shift_pos hG 1 0 (X' := ((2496 - 8*(a+b) : ℕ) : ℝ)) (Y' := ((8*(3*a-b) : ℕ) : ℝ))
      (X := -(16*(a:ℝ) + 16*((1:ℝ)*b))/2) (Y := (3*(16*(a:ℝ)) - 16*((1:ℝ)*b))/2)
      (by rw [s5]; push_cast; ring) (by push_cast; rw [c2]; ring),
    shift_pos hG 1 1 (X' := ((2496 - 16*a : ℕ) : ℝ)) (Y' := ((7488 - 16*b : ℕ) : ℝ))
      (X := -(16*(a:ℝ))) (Y := -(16*((1:ℝ)*b)))
      (by rw [s1]; push_cast; ring) (by rw [s2]; push_cast; ring),
    shift_pos hG 1 1 (X' := ((2496 - 8*(a-b) : ℕ) : ℝ)) (Y' := ((7488 - 8*(3*a+b) : ℕ) : ℝ))
      (X := -(16*(a:ℝ) - 16*((1:ℝ)*b))/2) (Y := -(3*(16*(a:ℝ)) + 16*((1:ℝ)*b))/2)
      (by rw [s3]; push_cast; ring) (by rw [s4]; push_cast; ring),
    shift_pos hG 0 1 (X' := ((8*(a+b) : ℕ) : ℝ)) (Y' := ((7488 - 8*(3*a-b) : ℕ) : ℝ))
      (X := (16*(a:ℝ) + 16*((1:ℝ)*b))/2) (Y := -(3*(16*(a:ℝ)) - 16*((1:ℝ)*b))/2)
      (by push_cast; ring) (by rw [s6]; push_cast; ring),
    shift_pos hG 0 1 (X' := ((16*a : ℕ) : ℝ)) (Y' := ((7488 - 16*b : ℕ) : ℝ))
      (X := 16*(a:ℝ)) (Y := 16*((-1:ℝ)*b)) (by push_cast; ring) (by rw [s2]; push_cast; ring),
    shift_pos hG 0 0 (X' := ((8*(a+b) : ℕ) : ℝ)) (Y' := ((8*(3*a-b) : ℕ) : ℝ))
      (X := (16*(a:ℝ) - 16*((-1:ℝ)*b))/2) (Y := (3*(16*(a:ℝ)) + 16*((-1:ℝ)*b))/2)
      (by push_cast; ring) (by push_cast; rw [c2]; ring),
    shift_pos hG 1 0 (X' := ((2496 - 8*(a-b) : ℕ) : ℝ)) (Y' := ((8*(3*a+b) : ℕ) : ℝ))
      (X := -(16*(a:ℝ) + 16*((-1:ℝ)*b))/2) (Y := (3*(16*(a:ℝ)) - 16*((-1:ℝ)*b))/2)
      (by rw [s3]; push_cast; ring) (by push_cast; ring),
    shift_pos hG 1 0 (X' := ((2496 - 16*a : ℕ) : ℝ)) (Y' := ((16*b : ℕ) : ℝ))
      (X := -(16*(a:ℝ))) (Y := -(16*((-1:ℝ)*b)))
      (by rw [s1]; push_cast; ring) (by push_cast; ring),
    shift_pos hG 1 1 (X' := ((2496 - 8*(a+b) : ℕ) : ℝ)) (Y' := ((7488 - 8*(3*a-b) : ℕ) : ℝ))
      (X := -(16*(a:ℝ) - 16*((-1:ℝ)*b))/2) (Y := -(3*(16*(a:ℝ)) + 16*((-1:ℝ)*b))/2)
      (by rw [s5]; push_cast; ring) (by rw [s6]; push_cast; ring),
    shift_pos hG 0 1 (X' := ((8*(a-b) : ℕ) : ℝ)) (Y' := ((7488 - 8*(3*a+b) : ℕ) : ℝ))
      (X := (16*(a:ℝ) + 16*((-1:ℝ)*b))/2) (Y := -(3*(16*(a:ℝ)) - 16*((-1:ℝ)*b))/2)
      (by push_cast; rw [c1]; ring) (by rw [s4]; push_cast; ring)]
  ring


/-! ### Symmetries of the weighted count -/

/-- The weighted number of misses among the origin and its translates. -/
def S (R : ℝ) (x : ℂ) : ℝ :=
  1200000000 * missR R x + ∑ t : Tile, massTick t * missR R (offset t + x)

theorem S_def (R : ℝ) (x : ℂ) : S R x =
    1200000000 * missR R x + ∑ t : Tile, massTick t * missR R (offset t + x) := rfl

theorem S_add (R : ℝ) (g : lattice) (x : ℂ) : S R (g+x) = S R x := by
  rewrite [S_def,S_def,missR_add]
  have e (t : Tile) : massTick t * missR R (offset t + ((g:ℂ)+x)) =
      massTick t * missR R (offset t + x) := by
    rw [show offset t + ((g:ℂ)+x) = g + (offset t + x) by ring,missR_add]
  rw [sum_congr rfl fun t _ => e t]

theorem turn_succ (j : Fin 6) : turn^(j+1).val = turn * turn^j.val := by
  have h6 := turn_six
  fin_cases j
  · show turn^1 = turn * turn^0; ring
  · show turn^2 = turn * turn^1; ring
  · show turn^3 = turn * turn^2; ring
  · show turn^4 = turn * turn^3; ring
  · show turn^5 = turn * turn^4; ring
  · show turn^0 = turn * turn^5; rw [← pow_succ',h6,pow_zero]

theorem turn_neg (j : Fin 6) : turn^(-j).val = (turn^5)^j.val := by
  have red (n k : ℕ) : turn^(n+6*k) = turn^n := by
    rw [pow_add,pow_mul,turn_six,one_pow,mul_one]
  fin_cases j
  · show turn^0 = (turn^5)^0; simp
  · show turn^5 = (turn^5)^1; simp
  · show turn^4 = (turn^5)^2; rw [← pow_mul]; exact (red 4 1).symm
  · show turn^3 = (turn^5)^3; rw [← pow_mul]; exact (red 3 2).symm
  · show turn^2 = (turn^5)^4; rw [← pow_mul]; exact (red 2 3).symm
  · show turn^1 = (turn^5)^5; rw [← pow_mul]; exact (red 1 4).symm

theorem offset_turn (i : Fin 362) (j : Fin 6) (f : Bool) :
    offset (i,j+1,f) = turn * offset (i,j,f) := by
  simp only [offset,capOffset]
  rw [turn_succ,mul_assoc]

theorem offset_conj (i : Fin 362) (j : Fin 6) (f : Bool) :
    offset (i,-j,!f) = conj (offset (i,j,f)) := by
  simp only [offset,capOffset]
  rw [map_mul,map_pow,turn_conj,turn_neg]
  congr 1
  apply Complex.ext <;> cases f <;> simp <;> ring

theorem S_turn (R : ℝ) (x : ℂ) : S R (turn*x) = S R x := by
  rewrite [S_def,S_def,missR_turn]
  have e : ∑ t : Tile, massTick t * missR R (offset t + turn*x) =
      ∑ t : Tile, massTick t * missR R (offset t + x) := by
    let e : Tile ≃ Tile :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun t => fun _ => ?_
    obtain ⟨i,j,f⟩ := t
    change massTick (i,j+1,f) * missR R (offset (i,j+1,f) + turn*x) = _
    rw [offset_turn,← mul_add,missR_turn]
    rfl
  rw [e]

theorem S_conj (R : ℝ) (x : ℂ) : S R (conj x) = S R x := by
  rewrite [S_def,S_def,missR_conj]
  have e : ∑ t : Tile, massTick t * missR R (offset t + conj x) =
      ∑ t : Tile, massTick t * missR R (offset t + x) := by
    let e : Tile ≃ Tile :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.neg _)
        (Function.Involutive.toPerm not Bool.not_not))
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun t => fun _ => ?_
    obtain ⟨i,j,f⟩ := t
    change massTick (i,-j,!f) * missR R (offset (i,-j,!f) + conj x) = _
    rw [offset_conj,← map_add,missR_conj]
    rfl
  rw [e]

/-- Reduction to the triangle with vertices `0`, `1` and `(1, 1/√3)`. -/
theorem tri_reduce {P : ℂ → Prop} (h1 : ∀ (g : lattice) x, P x → P (g+x))
    (h2 : ∀ x, P x → P (turn*x)) (h3 : ∀ x, P x → P (conj x))
    (hT : ∀ x : ℂ, 0 ≤ x.im → √3*x.im ≤ x.re → x.re ≤ 1 → P x) : ∀ x, P x := by
  have r3 : √3*√3 = 3 := by rw [← sq]; exact root_sq
  have r0 : 0 < √3 := by positivity
  have tc : turn * conj turn = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,turn_norm]; norm_num
  have Vt (y : ℂ) (hy : y ∈ V) : turn*y ∈ V := by
    change d (turn*y) = ‖turn*y‖
    rw [d_turn,norm_mul,turn_norm,one_mul]; exact hy
  have Vc (y : ℂ) (hy : y ∈ V) : conj y ∈ V := by
    change d (conj y) = ‖conj y‖
    rw [d_conj,Complex.norm_conj]; exact hy
  have Vi (y : ℂ) (hy : y ∈ V) : conj turn*y ∈ V := by
    change d (conj turn*y) = ‖conj turn*y‖
    rw [← d_turn (conj turn*y),← mul_assoc,tc,one_mul,norm_mul,Complex.norm_conj,turn_norm,
      one_mul]
    exact hy
  have reI (y : ℂ) : (conj turn*y).re = (y.re + √3*y.im)/2 := by
    simp [turn,Complex.mul_re]; ring
  have imI (y : ℂ) : (conj turn*y).im = (y.im - √3*y.re)/2 := by
    simp [turn,Complex.mul_im]; ring
  have back (y : ℂ) : y = turn*(conj turn*y) := by rw [← mul_assoc,tc,one_mul]
  have L1 : ∀ y ∈ V, 0 ≤ y.im → y.im ≤ √3*y.re → P y := by
    intro y hy h0 hs
    by_cases c : √3*y.im ≤ y.re
    · exact hT y h0 c (V_re hy)
    · have hy' : turn*conj y ∈ V := Vt _ (Vc _ hy)
      have re' : (turn*conj y).re = (y.re + √3*y.im)/2 := by
        simp [turn,Complex.mul_re]; ring
      have im' : (turn*conj y).im = (√3*y.re - y.im)/2 := by
        simp [turn,Complex.mul_im]; ring
      have p' : P (turn*conj y) := hT _ (by rw [im']; linarith)
        (by rw [re',im']; nlinarith) (V_re hy')
      have e : y = turn*conj (turn*conj y) := by
        rw [map_mul,Complex.conj_conj,← mul_assoc,tc,one_mul]
      rw [e]
      exact h2 _ (h3 _ p')
  have L2 : ∀ y ∈ V, 0 ≤ y.im → -(√3*y.re) ≤ y.im → P y := by
    intro y hy h0 hs
    by_cases c : y.im ≤ √3*y.re
    · exact L1 y hy h0 c
    · have p' := L1 _ (Vi y hy) (by rw [imI]; linarith) (by rw [imI,reI]; nlinarith)
      rw [back y]
      exact h2 _ p'
  have L3 : ∀ y ∈ V, 0 ≤ y.im → P y := by
    intro y hy h0
    by_cases c : -(√3*y.re) ≤ y.im
    · exact L2 y hy h0 c
    · have p' := L2 _ (Vi y hy) (by rw [imI]; linarith) (by rw [imI,reI]; nlinarith)
      rw [back y]
      exact h2 _ p'
  have L4 : ∀ y ∈ V, P y := by
    intro y hy
    by_cases c : 0 ≤ y.im
    · exact L3 y hy c
    · have p' := L3 _ (Vc y hy) (by rw [Complex.conj_im]; linarith)
      have := h3 _ p'
      rwa [Complex.conj_conj] at this
  intro x
  obtain ⟨g,hg⟩ := nearest x
  have hy : x - (g:ℂ) ∈ V := by
    change d (x - (g:ℂ)) = ‖x - (g:ℂ)‖
    rw [← hg,show x - (g:ℂ) = ((-g : lattice) : ℂ) + x by push_cast; ring,d_add]
  have := h1 g _ (L4 _ hy)
  rwa [add_sub_cancel] at this

/-! ### The two bounds -/

theorem tiles_list : List.ofFn tiles = tilesL := by decide +kernel

theorem tiles_ok : ∀ t ∈ tilesL, t.2.1 ≤ t.1 ∧ t.1 ≤ 78 := by decide +kernel

theorem weight_total : (tilesL.map fun t => t.2.2).sum = 846341600 := by decide +kernel

/-- The ordinary test: seventeen sites, unit radius. -/
theorem ordinary_check : go 4672512 17 26955153709 10 0 0 0 terms = true := by decide +kernel

/-- The marked test: sixteen sites, radius `3995/4000`. -/
theorem marked_check : go 4660838 16 26955071280 10 0 0 0 terms = true := by decide +kernel


theorem tiles_mem (i : Fin 362) : tiles i ∈ tilesL := by
  rw [← tiles_list]; exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem sum_tiles (F : Term → ℝ) : ∑ i : Fin 362, F (tiles i) = (tilesL.map F).sum := by
  rw [← tiles_list,List.map_ofFn,List.sum_ofFn]
  rfl

theorem sum_flatMap_map (l : List Term) (f : Term → List Term) (ψ : Term → ℝ) :
    ((l.flatMap f).map ψ).sum = (l.map fun t => ((f t).map ψ).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons,ih]

theorem S_eq_sumv (R X Y : ℝ) : S R (pos X Y) = sumv R terms X Y := by
  let G : ℂ → ℝ := fun z => missR R (z + pos X Y)
  have hG (g : lattice) (z : ℂ) : G (g+z) = G z := by
    simp only [G]; rw [add_assoc,missR_add]
  have e (t : Term) : (t.2.2:ℝ) * missR R (pos (X+t.1) (Y+t.2.1)) = t.2.2 * G (pos t.1 t.2.1) := by
    simp only [G]; rw [← pos_add,add_comm X,add_comm Y]
  rewrite [S_def]
  unfold terms
  rw [sumv_cons]
  have a : (1200000000:ℝ) * missR R (pos X Y) =
      (((0,0,1200000000) : Term).2.2 : ℝ) *
        missR R (pos (X + (((0,0,1200000000) : Term).1 : ℝ))
          (Y + (((0,0,1200000000) : Term).2.1 : ℝ))) := by
    norm_num
  have b : ∑ t : Tile, massTick t * missR R (offset t + pos X Y) =
      sumv R (tilesL.flatMap orbit) X Y := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have step (i : Fin 362) : (∑ j : Fin 6, ∑ f : Bool, massTick (i,j,f) *
        missR R (offset (i,j,f) + pos X Y)) =
        ((orbit (tiles i)).map fun e => (e.2.2:ℝ) * G (pos e.1 e.2.1)).sum := by
      have ok := tiles_ok _ (tiles_mem i)
      rw [← orbit_sum hG (tiles i) ok.1 ok.2]
      rfl
    simp_rw [step]
    rw [sum_tiles (fun t => ((orbit t).map fun e => (e.2.2:ℝ) * G (pos e.1 e.2.1)).sum)]
    unfold sumv
    rw [sum_flatMap_map]
    simp_rw [e]
  rw [a,b]

theorem mass_total : ∑ t : Tile, massTick t = 10156099200 := by
  rw [Fintype.sum_prod_type]
  simp only [massTick,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul]
  rw [← mul_sum,sum_tiles (fun t => (t.2.2:ℝ))]
  have h := congrArg (Nat.cast (R := ℝ)) weight_total
  rw [Nat.cast_list_sum,List.map_map] at h
  change (tilesL.map fun t => (t.2.2:ℝ)).sum = _ at h
  rw [h]; norm_num

theorem S_bound {M sites lim : ℕ} {R : ℝ} (hM : Threshold M R)
    (hgo : go M sites lim 10 0 0 0 terms = true) (x : ℂ) : (sites:ℝ) * S R x ≤ lim := by
  have r3 : √3*√3 = 3 := by rw [← sq]; exact root_sq
  have r0 : 0 < √3 := by positivity
  revert x
  apply tri_reduce
  · intro g x h; rwa [S_add]
  · intro x h; rwa [S_turn]
  · intro x h; rwa [S_conj]
  · intro x h0 h1 h2
    have e : x = pos (1248*x.re) (1248*√3*x.im) := by
      apply Complex.ext <;> simp only [pos] <;> field_simp
    rw [e,S_eq_sumv]
    have := go_sound hM 10 0 0 0 terms hgo (1248*x.re) (1248*√3*x.im)
      (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; positivity)
      (by push_cast; nlinarith) (by nlinarith) (by linarith)
    simpa using this

end TileCheck

open TileCheck in
theorem tileBound : TileBound := by
  intro x
  have key := S_bound (R := 1) ⟨by norm_num,by norm_num⟩ ordinary_check x
  have eH (y : ℂ) : H y = missR 1 y := by rw [H_eq]; rfl
  unfold tileSum
  simp only [eH,mul_sub,sum_sub_distrib,← sum_mul,mass_total]
  rw [S_def] at key
  push_cast at key
  linarith

open TileCheck in
theorem Marked.tileBound : Marked.TileBound := by
  intro x
  have key := S_bound (R := 3995/4000) ⟨by norm_num,by norm_num⟩ marked_check x
  have eH (y : ℂ) : Marked.high y = missR (3995/4000) y := by
    simp [Marked.high,Marked.miss,Marked.rad,missR]
  simp only [eH,mul_sub,sum_sub_distrib,← sum_mul,mass_total]
  rw [S_def] at key
  push_cast at key
  linarith

namespace TileCheck
end TileCheck
end Seventeen

namespace Seventeen
namespace Spectral

/-! ## Milestone 3: the Fourier denominators

`ell P Q k = 1 - smoothing k * M k`, where `M k` is the average of a weighted cosine sum
over the three rotations of `k`. The sum depends on `k` modulo 144 only. An integer
computation shows `M k ≤ 1.0005` on all classes, and the smoothing factor is at most
`0.9989` away from the origin. -/

section Reduce
variable {o : Fin 2} [Data o]

/-- The weighted cosine sum at one frequency, in units of `10⁻⁹`. -/
def Gk (k : Mode) : ℝ :=
  ∑ i, (((shifts i).alpha : ℝ) - 2*(shifts i).beta) * cosinePair (shifts i) k

theorem ell_eq (k : Mode) : ell P Q k =
    1 - smoothing k * ((Gk k + Gk (nextK k) + Gk (nextK (nextK k)))/3)/1000000000 := by
  have e : (average Shift.alpha).mult k - 2*(average Shift.beta).mult k =
      smoothing k * ((Gk k + Gk (nextK k) + Gk (nextK (nextK k)))/3)/1000000000 := by
    rw [multiplier_formula,multiplier_formula]
    simp only [Gk,shift_formula,← sum_add_distrib,mul_sum,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold ell P Q
  linarith

end Reduce

theorem taper_zero : taperCoef 0 = 1 := by simp [taperCoef]

theorem taper_nonneg (n : ℤ) : 0 ≤ taperCoef n := by
  have h : taperCoef n = taperCoef (n.natAbs : ℤ) := by simp [taperCoef]
  rw [h,← sine_progression]
  refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => ?_)
  have hi' := mem_range.mp hi
  have pos (j : ℕ) (hj : j ≤ 76) : 0 ≤ sineWeight j := by
    unfold sineWeight
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (j:ℝ) ≤ 76 := by exact_mod_cast hj
    calc π/76*j ≤ π/76*76 := by gcongr
      _ = π := by ring
  exact mul_nonneg (pos _ (by omega)) (pos _ (by omega))

theorem smoothing_nonneg (k : Mode) : 0 ≤ smoothing k := by
  unfold smoothing
  have := taper_nonneg (k 0); have := taper_nonneg (k 1); have := taper_nonneg (k 0 - k 1)
  positivity

theorem smoothing_zero : smoothing 0 = 1 := by
  simp [smoothing,taper_zero]
  norm_num

theorem smoothing_le {c : ℝ} (hc : ∀ n : ℤ, n ≠ 0 → taperCoef n ≤ c) (h1 : c ≤ 1)
    {k : Mode} (hk : k ≠ 0) : smoothing k ≤ (c^2+2*c)/3 := by
  have le1 (n : ℤ) : taperCoef n ≤ 1 := by
    by_cases h : n = 0
    · rw [h,taper_zero]
    · exact (hc n h).trans h1
  have a0 := taper_nonneg (k 0); have a1 := taper_nonneg (k 1)
  have a2 := taper_nonneg (k 0 - k 1)
  have b0 := le1 (k 0); have b1 := le1 (k 1); have b2 := le1 (k 0 - k 1)
  have c0 : 0 ≤ c := (taper_nonneg 1).trans (hc 1 one_ne_zero)
  unfold smoothing
  simp only
  by_cases h0 : k 0 = 0
  · have h1' : k 1 ≠ 0 := by
      intro e; apply hk; funext i; fin_cases i <;> simpa
    have d1 := hc (k 1) h1'
    have d2 := hc (k 0 - k 1) (by rw [h0]; simpa using h1')
    nlinarith [mul_nonneg a0 a1,mul_nonneg a0 a2,mul_nonneg a1 a2]
  · have d0 := hc (k 0) h0
    by_cases h1' : k 1 = 0
    · have d2 := hc (k 0 - k 1) (by rw [h1']; simpa using h0)
      nlinarith [mul_nonneg a0 a1,mul_nonneg a0 a2,mul_nonneg a1 a2]
    · have d1 := hc (k 1) h1'
      nlinarith [mul_nonneg a0 a1,mul_nonneg a0 a2,mul_nonneg a1 a2]

section Reduce
variable {o : Fin 2} [Data o]

set_option maxRecDepth 4096 in
/-- The two numerical facts that make every denominator positive. -/
theorem ell_pos {c : ℝ} (hc : ∀ n : ℤ, n ≠ 0 → taperCoef n ≤ c) (hc1 : c ≤ 99916/100000)
    (h0 : Gk (0 : Mode) < 1000000000)
    (hM : ∀ k : Mode, Gk k + Gk (nextK k) + Gk (nextK (nextK k)) ≤ 3001500000) (k : Mode) :
    0 < ell P Q k := by
  rewrite [ell_eq]
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    have n0 : nextK (0 : Mode) = 0 := by
      funext i; fin_cases i <;> simp [nextK]
    rw [n0,n0,smoothing_zero]
    linarith
  · have s0 := smoothing_nonneg k
    have c0 : 0 ≤ c := (taper_nonneg 1).trans (hc 1 one_ne_zero)
    have s1 : smoothing k ≤ 99889/100000 :=
      (smoothing_le hc (hc1.trans (by norm_num)) hk).trans (by nlinarith)
    have m := hM k
    set T := Gk k + Gk (nextK k) + Gk (nextK (nextK k)) with hT
    by_cases t : T ≤ 0
    · have : smoothing k * (T/3)/1000000000 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
        exact mul_nonpos_of_nonneg_of_nonpos s0 (by linarith)
      linarith
    · have t' : 0 < T := lt_of_not_ge t
      have : smoothing k * (T/3) ≤ 99889/100000 * (3001500000/3) :=
        mul_le_mul s1 (by linarith) (by linarith) (by norm_num)
      have : smoothing k * (T/3)/1000000000 ≤ 99889/100000 * (3001500000/3)/1000000000 :=
        div_le_div_of_nonneg_right this (by norm_num)
      have : (99889:ℝ)/100000 * (3001500000/3)/1000000000 < 1 := by norm_num
      linarith

end Reduce


/-! ### Rational approximations of a point on the unit circle and its powers -/

theorem taylor8 (t : ℝ) : ∑ m ∈ range 8, (Complex.I*t)^m/(m.factorial : ℂ) =
    ((1 - t^2/2 + t^4/24 - t^6/720 : ℝ) : ℂ) +
      ((t - t^3/6 + t^5/120 - t^7/5040 : ℝ) : ℂ) * Complex.I := by
  have i2 : Complex.I^2 = -1 := Complex.I_sq
  have i3 : Complex.I^3 = -Complex.I := by rw [pow_succ,i2]; ring
  have i4 : Complex.I^4 = 1 := by rw [pow_succ,i3]; ring_nf; rw [i2]; ring
  have i5 : Complex.I^5 = Complex.I := by rw [pow_succ,i4]; ring
  have i6 : Complex.I^6 = -1 := by rw [pow_succ,i5,← sq,i2]
  have i7 : Complex.I^7 = -Complex.I := by rw [pow_succ,i6]; ring
  simp only [sum_range_succ,sum_range_zero,mul_pow,pow_zero,pow_one,i2,i3,i4,i5,i6,i7,
    Nat.factorial]
  push_cast
  ring

theorem exp_near (x t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp (Complex.I*x) - (((1 - t^2/2 + t^4/24 - t^6/720 : ℝ) : ℂ) +
      ((t - t^3/6 + t^5/120 - t^7/5040 : ℝ) : ℂ) * Complex.I)‖ ≤
      |x - t| + |t|^8 * (9/322560) := by
  rw [← taylor8]
  have h1 : ‖Complex.exp (Complex.I*x) - Complex.exp (Complex.I*t)‖ ≤ |x - t| := by
    have e : Complex.exp (Complex.I*x) - Complex.exp (Complex.I*t) =
        Complex.exp (Complex.I*t) * (Complex.exp (Complex.I*((x - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub,mul_one,← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))
  have h2 := Complex.exp_bound (x := Complex.I*t) (by simpa using ht) (n := 8) (by norm_num)
  have e2 : ‖Complex.I*(t:ℂ)‖^8 * (((8:ℕ).succ : ℝ) * (((8:ℕ).factorial : ℝ) * (8:ℕ))⁻¹) =
      |t|^8 * (9/322560) := by
    simp [Nat.factorial]; norm_num
  rw [e2] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (Complex.I*t)) _).trans
    (add_le_add h1 h2)

theorem norm_real_add_le (a b : ℝ) : ‖(a:ℂ) + (b:ℂ)*Complex.I‖ ≤ |a| + |b| :=
  (Complex.norm_le_abs_re_add_abs_im _).trans (by simp)

/-- `(c + s i)/S` lies in the closed unit disk within `e` of `exp (i x)`. -/
structure Approx (x : ℝ) (c s S : ℕ) (e : ℝ) : Prop where
  near : ‖Complex.exp (Complex.I*x) - ((c:ℂ) + (s:ℂ)*Complex.I)/(S:ℂ)‖ ≤ e
  inside : c^2 + s^2 ≤ S^2
  pos : 0 < S

theorem approx_of {x t e : ℝ} {c s S : ℕ} (hS : 0 < S) (ht : |t| ≤ 1) (hin : c^2+s^2 ≤ S^2)
    (h : |x - t| + |t|^8*(9/322560) + (|(1 - t^2/2 + t^4/24 - t^6/720) - c/S| +
      |(t - t^3/6 + t^5/120 - t^7/5040) - s/S|) ≤ e) : Approx x c s S e := by
  refine ⟨?_,hin,hS⟩
  have h1 := exp_near x t ht
  set T : ℂ := ((1 - t^2/2 + t^4/24 - t^6/720 : ℝ) : ℂ) +
      ((t - t^3/6 + t^5/120 - t^7/5040 : ℝ) : ℂ) * Complex.I with hT
  have hS' : (S:ℝ) ≠ 0 := by positivity
  have h2 : ‖T - ((c:ℂ) + (s:ℂ)*Complex.I)/(S:ℂ)‖ ≤
      |(1 - t^2/2 + t^4/24 - t^6/720) - c/S| + |(t - t^3/6 + t^5/120 - t^7/5040) - s/S| := by
    have e : T - ((c:ℂ) + (s:ℂ)*Complex.I)/(S:ℂ) =
        (((1 - t^2/2 + t^4/24 - t^6/720) - c/S : ℝ) : ℂ) +
          (((t - t^3/6 + t^5/120 - t^7/5040) - s/S : ℝ) : ℂ) * Complex.I := by
      rw [hT]; push_cast; field_simp; ring
    rw [e]
    exact norm_real_add_le _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ T _).trans (by linarith)

/-- Integer powers of `c + s i`. -/
def zpow (c s : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | m+1 => ((zpow c s m).1*c - (zpow c s m).2*s, (zpow c s m).1*s + (zpow c s m).2*c)

theorem zpow_eq (c s m : ℕ) :
    (((zpow c s m).1 : ℂ) + ((zpow c s m).2 : ℂ)*Complex.I) = ((c:ℂ) + s*Complex.I)^m := by
  induction m with
  | zero => simp [zpow]
  | succ m ih =>
    rw [pow_succ,← ih]
    simp only [zpow]
    push_cast
    linear_combination (-((zpow c s m).2 : ℂ) * (s:ℂ)) * Complex.I_sq

theorem zpow_norm {c s S : ℕ} (hin : c^2+s^2 ≤ S^2) (m : ℕ) :
    (zpow c s m).1^2 + (zpow c s m).2^2 ≤ ((S:ℤ)^m)^2 := by
  induction m with
  | zero => simp [zpow]
  | succ m ih =>
    have e : (zpow c s (m+1)).1^2 + (zpow c s (m+1)).2^2 =
        ((zpow c s m).1^2 + (zpow c s m).2^2) * ((c:ℤ)^2 + (s:ℤ)^2) := by
      simp only [zpow]; ring
    have hin' : (c:ℤ)^2 + (s:ℤ)^2 ≤ (S:ℤ)^2 := by exact_mod_cast hin
    have t : ((S:ℤ)^(m+1))^2 = ((S:ℤ)^m)^2 * (S:ℤ)^2 := by ring
    rw [e,t]
    exact mul_le_mul ih hin' (by positivity) (by positivity)

theorem norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖z^m - w^m‖ ≤ m * ‖z - w‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : z^(m+1) - w^(m+1) = z^m*(z - w) + (z^m - w^m)*w := by ring
    rw [e]
    have a : ‖z^m*(z - w)‖ ≤ ‖z - w‖ := by
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have b : ‖(z^m - w^m)*w‖ ≤ m * ‖z - w‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ih
    push_cast
    linarith [norm_add_le (z^m*(z - w)) ((z^m - w^m)*w)]

theorem Approx.pow {x e : ℝ} {c s S : ℕ} (h : Approx x c s S e) (m : ℕ) :
    ‖Complex.exp (Complex.I*((m*x : ℝ) : ℂ)) -
      (((zpow c s m).1 : ℂ) + ((zpow c s m).2 : ℂ)*Complex.I)/((S:ℂ)^m)‖ ≤ m*e := by
  have hS : (S:ℝ) ≠ 0 := by have := h.pos; positivity
  have hz : ‖Complex.exp (Complex.I*x)‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal x).le
  have hw : ‖((c:ℂ) + (s:ℂ)*Complex.I)/(S:ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_one (by have := h.pos; positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm,Complex.normSq_apply]
    have := h.inside
    have : (c:ℝ)^2 + (s:ℝ)^2 ≤ (S:ℝ)^2 := by exact_mod_cast this
    simp
    nlinarith
  have e1 : Complex.exp (Complex.I*((m*x : ℝ) : ℂ)) = Complex.exp (Complex.I*x)^m := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e1,zpow_eq,← div_pow]
  exact (norm_pow_sub_pow_le hz hw m).trans (mul_le_mul_of_nonneg_left h.near (Nat.cast_nonneg m))

theorem Approx.cos {x e : ℝ} {c s S : ℕ} (h : Approx x c s S e) (m : ℕ) :
    |Real.cos (m*x) - (zpow c s m).1/(S:ℝ)^m| ≤ m*e := by
  have hS : (S:ℝ) ≠ 0 := by have := h.pos; positivity
  refine le_trans ?_ (h.pow m)
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  congr 1
  rw [Complex.sub_re,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
  congr 1
  rw [show ((S:ℂ)^m) = (((S:ℝ)^m : ℝ) : ℂ) by push_cast; rfl,Complex.div_ofReal_re]
  simp

theorem Approx.sin {x e : ℝ} {c s S : ℕ} (h : Approx x c s S e) (m : ℕ) :
    |Real.sin (m*x) - (zpow c s m).2/(S:ℝ)^m| ≤ m*e := by
  have hS : (S:ℝ) ≠ 0 := by have := h.pos; positivity
  refine le_trans ?_ (h.pow m)
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
  congr 1
  rw [Complex.sub_im,mul_comm Complex.I,Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [show ((S:ℂ)^m) = (((S:ℝ)^m : ℝ) : ℂ) by push_cast; rfl,Complex.div_ofReal_im]
  simp


theorem approx72 : Approx (π/72) 999048221581857 43619387365335 1000000000000000
    (1/100000000000000) := by
  have hp := Real.pi_gt_d20
  have hq := Real.pi_lt_d20
  apply approx_of (t := 314159265358979323846/7200000000000000000000) (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h1 : |π/72 - 314159265358979323846/7200000000000000000000| ≤ 1/10^21 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(314159265358979323846/7200000000000000000000 : ℝ)|^8 * (9/322560) ≤ 1/10^15 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have h3 : |(1 - (314159265358979323846/7200000000000000000000 : ℝ)^2/2 +
      (314159265358979323846/7200000000000000000000 : ℝ)^4/24 -
      (314159265358979323846/7200000000000000000000 : ℝ)^6/720) -
      ((999048221581857 : ℕ) : ℝ)/((1000000000000000 : ℕ) : ℝ)| ≤ 2/10^15 := by
    rw [abs_le]; constructor <;> norm_num
  have h4 : |((314159265358979323846/7200000000000000000000 : ℝ) -
      (314159265358979323846/7200000000000000000000 : ℝ)^3/6 +
      (314159265358979323846/7200000000000000000000 : ℝ)^5/120 -
      (314159265358979323846/7200000000000000000000 : ℝ)^7/5040) -
      ((43619387365335 : ℕ) : ℝ)/((1000000000000000 : ℕ) : ℝ)| ≤ 2/10^15 := by
    rw [abs_le]; constructor <;> norm_num
  calc _ ≤ 1/10^21 + 1/10^15 + (2/10^15 + 2/10^15) := by linarith
    _ ≤ (1:ℝ)/100000000000000 := by norm_num

theorem approx76 : Approx (π/76) 999145758387301 41324974248813 1000000000000000
    (1/100000000000000) := by
  have hp := Real.pi_gt_d20
  have hq := Real.pi_lt_d20
  apply approx_of (t := 314159265358979323846/7600000000000000000000) (by norm_num)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  have h1 : |π/76 - 314159265358979323846/7600000000000000000000| ≤ 1/10^21 := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(314159265358979323846/7600000000000000000000 : ℝ)|^8 * (9/322560) ≤ 1/10^15 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have h3 : |(1 - (314159265358979323846/7600000000000000000000 : ℝ)^2/2 +
      (314159265358979323846/7600000000000000000000 : ℝ)^4/24 -
      (314159265358979323846/7600000000000000000000 : ℝ)^6/720) -
      ((999145758387301 : ℕ) : ℝ)/((1000000000000000 : ℕ) : ℝ)| ≤ 2/10^15 := by
    rw [abs_le]; constructor <;> norm_num
  have h4 : |((314159265358979323846/7600000000000000000000 : ℝ) -
      (314159265358979323846/7600000000000000000000 : ℝ)^3/6 +
      (314159265358979323846/7600000000000000000000 : ℝ)^5/120 -
      (314159265358979323846/7600000000000000000000 : ℝ)^7/5040) -
      ((41324974248813 : ℕ) : ℝ)/((1000000000000000 : ℕ) : ℝ)| ≤ 2/10^15 := by
    rw [abs_le]; constructor <;> norm_num
  calc _ ≤ 1/10^21 + 1/10^15 + (2/10^15 + 2/10^15) := by linarith
    _ ≤ (1:ℝ)/100000000000000 := by norm_num

/-! ### Fixed point values with denominator `Q`, shifted by `Q` to be natural numbers -/

def fix (A : ℤ) (T Q : ℕ) : ℕ := ((A + (T:ℤ)).toNat * Q) / T
def cfix (c s S Q m : ℕ) : ℕ := fix (zpow c s m).1 (S^m) Q
def sfix (c s S Q m : ℕ) : ℕ := fix (zpow c s m).2 (S^m) Q

theorem fix_near {A : ℤ} {T Q : ℕ} (hT : 0 < T) (hQ : 0 < Q) (hA : |A| ≤ (T:ℤ)) :
    |(A:ℝ)/T - ((fix A T Q : ℝ) - Q)/Q| ≤ 1/Q ∧ fix A T Q ≤ 2*Q := by
  have h0 : 0 ≤ A + (T:ℤ) := by have := neg_abs_le A; linarith
  have hN : (((A + (T:ℤ)).toNat : ℕ) : ℝ) = A + T := by
    have := Int.toNat_of_nonneg h0
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  set N := (A + (T:ℤ)).toNat with hNdef
  have hle : N ≤ 2*T := by
    have : (N:ℤ) ≤ 2*T := by rw [hNdef,Int.toNat_of_nonneg h0]; have := le_abs_self A; linarith
    exact_mod_cast this
  have lo : (fix A T Q : ℝ) * T ≤ N*Q := by
    exact_mod_cast Nat.div_mul_le_self (N*Q) T
  have hi : (N:ℝ)*Q < ((fix A T Q : ℝ) + 1) * T := by
    have := Nat.lt_succ_iff.mpr (le_refl (N*Q/T))
    have := (Nat.div_lt_iff_lt_mul hT).mp this
    exact_mod_cast this
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  refine ⟨?_,Nat.div_le_of_le_mul (by nlinarith)⟩
  rw [hN] at lo hi
  have key : (A:ℝ)/T - ((fix A T Q : ℝ) - Q)/Q =
      (((A:ℝ)+T)*Q - (fix A T Q : ℝ)*T)/(T*Q) := by
    field_simp; ring
  rw [key,abs_le]
  constructor
  · exact le_trans (by rw [neg_nonpos]; positivity)
      (div_nonneg (by linarith) (by positivity))
  · rw [div_le_div_iff₀ (by positivity) hQ']
    nlinarith

theorem Approx.cfix {x e : ℝ} {c s S : ℕ} (h : Approx x c s S e) {Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    |Real.cos (m*x) - ((cfix c s S Q m : ℝ) - Q)/Q| ≤ m*e + 1/Q ∧ cfix c s S Q m ≤ 2*Q := by
  have n := zpow_norm h.inside m
  have hA : |(zpow c s m).1| ≤ (((S^m : ℕ)) : ℤ) := by
    push_cast
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (zpow c s m).2]) (by positivity) |>
      fun t => abs_le.mpr t
  obtain ⟨a,b⟩ := fix_near (Q := Q) (pow_pos h.pos m) hQ hA
  refine ⟨?_,b⟩
  have c' := h.cos m
  push_cast at a
  have := abs_sub_le (Real.cos (m*x)) ((zpow c s m).1/(S:ℝ)^m)
    (((Spectral.cfix c s S Q m : ℝ) - Q)/Q)
  unfold Spectral.cfix at this ⊢
  linarith

theorem Approx.sfix {x e : ℝ} {c s S : ℕ} (h : Approx x c s S e) {Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    |Real.sin (m*x) - ((sfix c s S Q m : ℝ) - Q)/Q| ≤ m*e + 1/Q ∧ sfix c s S Q m ≤ 2*Q := by
  have n := zpow_norm h.inside m
  have hA : |(zpow c s m).2| ≤ (((S^m : ℕ)) : ℤ) := by
    push_cast
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (zpow c s m).1]) (by positivity) |>
      fun t => abs_le.mpr t
  obtain ⟨a,b⟩ := fix_near (Q := Q) (pow_pos h.pos m) hQ hA
  refine ⟨?_,b⟩
  have c' := h.sin m
  push_cast at a
  have := abs_sub_le (Real.sin (m*x)) ((zpow c s m).2/(S:ℝ)^m)
    (((Spectral.sfix c s S Q m : ℝ) - Q)/Q)
  unfold Spectral.sfix at this ⊢
  linarith

/-! ### Packed tables -/

/-- Entries of width `w` bits packed into one natural number. -/
def tableOf (f : ℕ → ℕ) (w n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2^(w*i)

def lookup (T w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul w i)) (Nat.pow 2 w)

theorem tableOf_lt (f : ℕ → ℕ) (w n : ℕ) (hf : ∀ i < n, f i < 2^w) :
    tableOf f w n < 2^(w*n) := by
  induction n with
  | zero => simp [tableOf]
  | succ n ih =>
    have a := ih fun i hi => hf i (by omega)
    have b := hf n (by omega)
    unfold tableOf at a ⊢
    rw [sum_range_succ,mul_add,mul_one,pow_add]
    have : (f n + 1) * 2^(w*n) ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ b
    rw [mul_comm (2^(w*n))]
    nlinarith

theorem lookup_tableOf (f : ℕ → ℕ) (w n : ℕ) (hf : ∀ i < n, f i < 2^w) {j : ℕ} (hj : j < n) :
    lookup (tableOf f w n) w j = f j := by
  change (tableOf f w n >>> (w*j)) % 2^w = f j
  rw [Nat.shiftRight_eq_div_pow]
  induction n with
  | zero => omega
  | succ n ih =>
    have hf' : ∀ i < n, f i < 2^w := fun i hi => hf i (by omega)
    have e : tableOf f w (n+1) = tableOf f w n + f n * 2^(w*n) := by
      unfold tableOf; rw [sum_range_succ]
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have d : w*n = w*j + w*(n-j-1) + w := by
        have : n = j + (n-j-1) + 1 := by omega
        calc w*n = w*(j + (n-j-1) + 1) := by rw [← this]
          _ = _ := by ring
      have p : f n * 2^(w*n) = 2^(w*j) * (f n * 2^(w*(n-j-1)) * 2^w) := by
        rw [d,pow_add,pow_add]; ring
      rw [p,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_right]
      exact ih hf' h
    · subst h
      rw [Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (tableOf_lt f w j hf'),zero_add]
      exact Nat.mod_eq_of_lt (hf j (by omega))


/-! ### Evaluation helpers for the kernel -/

/-- Evaluate a natural number before continuing. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  @Nat.rec (fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

def forceInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  @Int.rec (fun _ => α) (fun n => force n fun n' => k (Int.ofNat n'))
    (fun n => force n fun n' => k (Int.negSucc n')) z

theorem forceInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt,force_eq]

def allLt (n : ℕ) (p : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun m ih => and (p m) ih) n

theorem allLt_spec {n : ℕ} {p : ℕ → Bool} (h : allLt n p = true) : ∀ m < n, p m = true := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    have e : allLt (n+1) p = (p n && allLt n p) := rfl
    rw [e,Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with q | q
    · exact ih h.2 m q
    · rw [q]; exact h.1

/-- The packed table of `cfix` values, by repeated multiplication. -/
def cosTab (c s S Q w : ℕ) : ℕ → ℤ → ℤ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | n+1, A, B, T, pw, acc =>
    forceInt (A*c - B*s) fun A' => forceInt (A*s + B*c) fun B' => force (T*S) fun T' =>
      force (pw * 2^w) fun pw' => force (acc + fix A T Q * pw) fun acc' =>
        cosTab c s S Q w n A' B' T' pw' acc'

theorem cosTab_eq (c s S Q w : ℕ) (n : ℕ) : ∀ m acc : ℕ,
    cosTab c s S Q w n (zpow c s m).1 (zpow c s m).2 (S^m) (2^(w*m)) acc =
      acc + ∑ i ∈ range n, cfix c s S Q (m+i) * 2^(w*(m+i)) := by
  induction n with
  | zero => intro m acc; simp [cosTab]
  | succ n ih =>
    intro m acc
    unfold cosTab
    simp only [forceInt_eq,force_eq]
    have e1 : (zpow c s m).1*c - (zpow c s m).2*s = (zpow c s (m+1)).1 := rfl
    have e2 : (zpow c s m).1*s + (zpow c s m).2*c = (zpow c s (m+1)).2 := rfl
    have e3 : S^m*S = S^(m+1) := (pow_succ S m).symm
    have e4 : 2^(w*m) * 2^w = 2^(w*(m+1)) := by rw [← pow_add]; congr 1
    rw [e1,e2,e3,e4,ih (m+1),sum_range_succ',add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show m+1+i = m+(i+1) by ring]

theorem cosTab_table (c s S Q w n : ℕ) :
    cosTab c s S Q w n 1 0 1 1 0 = tableOf (cfix c s S Q) w n := by
  have := cosTab_eq c s S Q w n 0 0
  simpa [zpow,tableOf] using this

/-- One taper inequality in integers. `Cj`, `Sj` are shifted fixed point values. -/
def taperOK (C1 S1 E Q : ℤ) (j : ℕ) (Cj Sj : ℕ) : Bool :=
  decide (0 < S1 - E - Q ∧
    100000*((76 - (j:ℤ))*((Cj:ℤ) + E - Q)*(S1 - E - Q) + ((Sj:ℤ) + E - Q)*(C1 + E - Q)) ≤
      76*99916*Q*(S1 - E - Q))

def taperLoop (c s S Q : ℕ) (C1 S1 E : ℤ) : ℕ → ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, j, A, B, T =>
    taperOK C1 S1 E Q j (fix A T Q) (fix B T Q) &&
      forceInt (A*c - B*s) fun A' => forceInt (A*s + B*c) fun B' => force (T*S) fun T' =>
        taperLoop c s S Q C1 S1 E n (j+1) A' B' T'

theorem taperLoop_spec (c s S Q : ℕ) (C1 S1 E : ℤ) (n : ℕ) : ∀ j : ℕ,
    taperLoop c s S Q C1 S1 E n j (zpow c s j).1 (zpow c s j).2 (S^j) = true →
      ∀ i < n, taperOK C1 S1 E Q (j+i) (cfix c s S Q (j+i)) (sfix c s S Q (j+i)) = true := by
  induction n with
  | zero => intro j _ i hi; omega
  | succ n ih =>
    intro j h i hi
    unfold taperLoop at h
    simp only [forceInt_eq,force_eq,Bool.and_eq_true] at h
    have e1 : (zpow c s j).1*c - (zpow c s j).2*s = (zpow c s (j+1)).1 := rfl
    have e2 : (zpow c s j).1*s + (zpow c s j).2*c = (zpow c s (j+1)).2 := rfl
    have e3 : S^j*S = S^(j+1) := (pow_succ S j).symm
    rw [e1,e2,e3] at h
    rcases Nat.eq_zero_or_pos i with z | z
    · subst z; exact h.1
    · have := ih (j+1) h.2 (i-1) (by omega)
      rwa [show j+1+(i-1) = j+i by omega] at this

/-! ### The weighted cosine sums -/

abbrev Tap := ℕ × ℕ × ℕ × ℕ
abbrev Row := ℕ × ℕ × ℕ

/-- First stage: one tap at fixed `b`, as a difference of two natural numbers. -/
def tapRow (U Q b : ℕ) (t : Tap) : Row :=
  (t.1, Nat.add (Nat.mul t.2.2.1 (lookup U 42 (Nat.mod (Nat.mul b t.2.1) 144)))
      (Nat.mul (Nat.mul 2 t.2.2.2) Q),
    Nat.add (Nat.mul t.2.2.1 Q)
      (Nat.mul (Nat.mul 2 t.2.2.2) (lookup U 42 (Nat.mod (Nat.mul b t.2.1) 144))))

def mergeAux : Row → List Row → List Row
  | cur, [] => [cur]
  | cur, x :: l =>
    if cur.1 = x.1 then mergeAux (cur.1, cur.2.1 + x.2.1, cur.2.2 + x.2.2) l
    else cur :: mergeAux x l

def merge : List Row → List Row
  | [] => []
  | x :: l => mergeAux x l

def forceRows {β : Type} : List Row → (List Row → β) → β
  | [], k => k []
  | r :: l, k => force r.1 fun i => force r.2.1 fun p => force r.2.2 fun n =>
      forceRows l fun l' => k ((i,p,n) :: l')

theorem forceRows_eq {β : Type} (l : List Row) : ∀ k : List Row → β, forceRows l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons r l ih => intro k; simp only [forceRows,force_eq,ih]

/-- Second stage: the two accumulated sums at fixed `a`. -/
def rowStep (U Q a : ℕ) (r : Row) (ih : ℕ → ℕ → ℕ × ℕ) (pos neg : ℕ) : ℕ × ℕ :=
  (fun u => force (Nat.add pos (Nat.add (Nat.mul u r.2.1) (Nat.mul Q r.2.2))) fun pos' =>
    force (Nat.add neg (Nat.add (Nat.mul u r.2.2) (Nat.mul Q r.2.1))) fun neg' => ih pos' neg')
  (lookup U 42 (Nat.mod (Nat.mul (Nat.mul 3 a) r.1) 144))

def rowAcc (U Q a : ℕ) (rows : List Row) : ℕ → ℕ → ℕ × ℕ :=
  @List.rec Row (fun _ => ℕ → ℕ → ℕ × ℕ) (fun pos neg => (pos,neg))
    (fun r _ ih => rowStep U Q a r ih) rows

def Dval (U Q BIG a : ℕ) (rows : List Row) : ℕ :=
  @Prod.rec ℕ ℕ (fun _ => ℕ) (fun pos neg => Nat.sub (Nat.add pos BIG) neg) (rowAcc U Q a rows 0 0)

/-- Rows at a fixed `b`. -/
def rowsAt (tl : List Tap) (U Q b : ℕ) : List Row := merge (tl.map (tapRow U Q b))

/-- Table entry with index `25 b + a`. -/
def Df (tl : List Tap) (U Q BIG : ℕ) (idx : ℕ) : ℕ :=
  Dval U Q BIG (idx % 25) (rowsAt tl U Q (idx / 25))

def blockG (U Q BIG wG : ℕ) (rows : List Row) (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, a, acc =>
    force (acc + Dval U Q BIG a rows * 2^(wG*(25*b+a))) fun acc' =>
      blockG U Q BIG wG rows b n (a+1) acc'

theorem blockG_eq (U Q BIG wG : ℕ) (rows : List Row) (b n : ℕ) : ∀ a acc : ℕ,
    blockG U Q BIG wG rows b n a acc =
      acc + ∑ i ∈ range n, Dval U Q BIG (a+i) rows * 2^(wG*(25*b+(a+i))) := by
  induction n with
  | zero => intro a acc; simp [blockG]
  | succ n ih =>
    intro a acc
    unfold blockG
    simp only [force_eq]
    rw [ih,sum_range_succ',add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show a+1+i = a+(i+1) by ring]

def buildG (tl : List Tap) (U Q BIG wG : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, b, acc =>
    forceRows (rowsAt tl U Q b) fun rows =>
      force (blockG U Q BIG wG rows b 25 0 acc) fun acc' => buildG tl U Q BIG wG n (b+1) acc'

theorem buildG_eq (tl : List Tap) (U Q BIG wG n : ℕ) : ∀ b acc : ℕ,
    buildG tl U Q BIG wG n b acc =
      acc + ∑ i ∈ range (25*n), Df tl U Q BIG (25*b+i) * 2^(wG*(25*b+i)) := by
  induction n with
  | zero => intro b acc; simp [buildG]
  | succ n ih =>
    intro b acc
    unfold buildG
    simp only [forceRows_eq,force_eq]
    rw [ih,blockG_eq,show 25*(n+1) = 25 + 25*n by ring,sum_range_add]
    have e1 : ∑ i ∈ range 25, Dval U Q BIG (0+i) (rowsAt tl U Q b) * 2^(wG*(25*b+(0+i))) =
        ∑ x ∈ range 25, Df tl U Q BIG (25*b+x) * 2^(wG*(25*b+x)) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have hm : (25*b+i) % 25 = i := by omega
      have hd : (25*b+i) / 25 = b := by omega
      change _ = Dval U Q BIG ((25*b+i) % 25) (rowsAt tl U Q ((25*b+i)/25)) * _
      rw [hm,hd,zero_add]
    have e2 : ∑ i ∈ range (25*n), Df tl U Q BIG (25*(b+1)+i) * 2^(wG*(25*(b+1)+i)) =
        ∑ x ∈ range (25*n), Df tl U Q BIG (25*b+(25+x)) * 2^(wG*(25*b+(25+x))) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show 25*(b+1)+i = 25*b+(25+i) by ring]
    rw [e1,e2,add_assoc]

theorem buildG_table (tl : List Tap) (U Q BIG wG n : ℕ) :
    buildG tl U Q BIG wG n 0 0 = tableOf (Df tl U Q BIG) wG (25*n) := by
  have := buildG_eq tl U Q BIG wG n 0 0
  simpa [tableOf] using this

/-- All entries fit into `wG` bits. -/
def boundG (tl : List Tap) (U Q BIG wG : ℕ) : Bool :=
  allLt 73 fun b => forceRows (rowsAt tl U Q b) fun rows =>
    allLt 25 fun a => Nat.blt (Dval U Q BIG a rows) (Nat.pow 2 wG)

theorem boundG_spec {tl : List Tap} {U Q BIG wG : ℕ} (h : boundG tl U Q BIG wG = true) :
    ∀ idx < 25*73, Df tl U Q BIG idx < 2^wG := by
  intro idx hidx
  have h1 := allLt_spec h (idx/25) (by omega)
  simp only [forceRows_eq] at h1
  have h2 := allLt_spec h1 (idx%25) (Nat.mod_lt _ (by norm_num))
  rw [Nat.blt_eq] at h2
  exact h2

/-- Nearest residues: `fa r = min r (48-r)` and `fb r = min r (144-r)`. -/
def fa (r : ℕ) : ℕ := Nat.sub 24 (Nat.add (Nat.sub r 24) (Nat.sub 24 r))
def fb (r : ℕ) : ℕ := Nat.sub 72 (Nat.add (Nat.sub r 72) (Nat.sub 72 r))

/-- The three table entries of a class and the comparison. -/
def classOK (G wG off lim : ℕ) (r0 r1 : ℕ) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (lookup G wG (Nat.add (Nat.mul 25 (fb (Nat.mod (Nat.sub (Nat.add (Nat.mul 2 r1) 144) r0) 144)))
        (fa (Nat.mod r0 48))))
      (Nat.add (lookup G wG (Nat.add (Nat.mul 25 (fb (Nat.mod (Nat.sub (Nat.add (Nat.mul 2 r0) 144) r1) 144)))
          (fa (Nat.mod (Nat.sub 144 r1) 48))))
        (lookup G wG (Nat.add (Nat.mul 25 (fb (Nat.mod (Nat.sub (Nat.sub 288 r0) r1) 144)))
          (fa (Nat.mod (Nat.sub (Nat.add r1 144) r0) 48)))))) off)
    lim

def wsumTaps (tl : List Tap) : ℕ := (tl.map fun t => t.2.2.1 + 2*t.2.2.2).sum

/-- The cosine table at multiples of `π/72`: entry `m` is `(cos (m π/72) + 1) 10¹²`. -/
def cosU : ℕ :=
  cosTab 999048221581857 43619387365335 1000000000000000 1000000000000 42 144 1 0 1 1 0

/-- The complete test for one list of taps, given the evaluated cosine table. -/
def spectralCheck (U : ℕ) (tl : List Tap) : Bool :=
  boundG tl U 1000000000000 (2^120) 128 &&
    (force (buildG tl U 1000000000000 (2^120) 128 73 0 0) fun G =>
      force (3*(3*3*1000000000000*wsumTaps tl)) fun off =>
        allLt 144 fun r0 => allLt 144 fun r1 =>
          classOK G 128 off (3*2^120 + 3001500000*1000000000000^2) r0 r1) &&
    decide ((tl.map fun t => t.2.2.1).sum < 1000000000 + 2*(tl.map fun t => t.2.2.2).sum)

/-- The taper test at `π/76`. -/
def taperCheck : Bool :=
  taperLoop 999145758387301 41324974248813 1000000000000000 1000000000000
    ((fix ((999145758387301 : ℕ) : ℤ) 1000000000000000 1000000000000 : ℕ) : ℤ)
    ((fix ((41324974248813 : ℕ) : ℤ) 1000000000000000 1000000000000 : ℕ) : ℤ) ((2 : ℕ) : ℤ) 75 1
    ((999145758387301 : ℕ) : ℤ) ((41324974248813 : ℕ) : ℤ) 1000000000000000

theorem taper_check : taperCheck = true := by decide +kernel

/-! ### From the integer tests to the analytic statements -/

theorem taper_le {c s S Q E : ℕ} {e : ℝ} (h : Approx (π/76) c s S e) (hQ : 0 < Q)
    (hE : (Q:ℝ)*(76*e) + 1 ≤ E)
    (hloop : taperLoop c s S Q ((fix (c:ℤ) S Q : ℕ) : ℤ) ((fix (s:ℤ) S Q : ℕ) : ℤ) (E:ℤ) 75 1
      (c:ℤ) (s:ℤ) S = true) (n : ℤ) (hn : n ≠ 0) : taperCoef n ≤ 99916/100000 := by
  have hnat : taperCoef n = taperCoef (n.natAbs : ℤ) := by simp [taperCoef]
  rw [hnat]
  set j := n.natAbs with hj
  have hj1 : 1 ≤ j := Int.natAbs_pos.mpr hn
  by_cases hj76 : j < 76
  swap
  · have : ¬ ((j:ℤ) < 76) := by omega
    simp only [taperCoef,Nat.abs_cast,this,ite_false]
    norm_num
  have z1 : (zpow c s 1).1 = (c:ℤ) := by simp [zpow]
  have z2 : (zpow c s 1).2 = (s:ℤ) := by simp [zpow]
  have hl : taperLoop c s S Q ((fix (c:ℤ) S Q : ℕ) : ℤ) ((fix (s:ℤ) S Q : ℕ) : ℤ) (E:ℤ) 75 1
      (zpow c s 1).1 (zpow c s 1).2 (S^1) = true := by rw [z1,z2,pow_one]; exact hloop
  have ok := taperLoop_spec c s S Q _ _ _ 75 1 hl (j-1) (by omega)
  rw [show 1+(j-1) = j by omega] at ok
  unfold taperOK at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨hL,hI⟩ := ok
  have e0 : 0 ≤ e := by
    have := h.near; exact (norm_nonneg _).trans this
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hjr : (j:ℝ) ≤ 76 := by exact_mod_cast hj76.le
  have err (m : ℕ) (hm : (m:ℝ) ≤ 76) : (m:ℝ)*e + 1/Q ≤ (E:ℝ)/Q := by
    rw [le_div_iff₀ hQ',add_mul,one_div,inv_mul_cancel₀ hQ'.ne']
    nlinarith [mul_le_mul_of_nonneg_right hm e0]
  -- the four enclosures
  have cj := (h.cfix hQ j).1
  have sj := (h.sfix hQ j).1
  have c1 := (h.cfix hQ 1).1
  have s1 := (h.sfix hQ 1).1
  have C1eq : cfix c s S Q 1 = fix (c:ℤ) S Q := by unfold cfix; rw [z1,pow_one]
  have S1eq : sfix c s S Q 1 = fix (s:ℤ) S Q := by unfold sfix; rw [z2,pow_one]
  rw [C1eq] at c1
  rw [S1eq] at s1
  simp only [Nat.cast_one,one_mul] at c1 s1
  set φ := π/76 with hφ
  set Cj : ℝ := (cfix c s S Q j : ℝ)
  set Sj : ℝ := (sfix c s S Q j : ℝ)
  set C1 : ℝ := (fix (c:ℤ) S Q : ℝ)
  set S1 : ℝ := (fix (s:ℤ) S Q : ℝ)
  have ej := err j hjr
  have e1 := err 1 (by norm_num)
  simp only [Nat.cast_one,one_mul] at e1
  have a1 : Real.cos (j*φ) ≤ (Cj + E - Q)/Q := by
    have := (abs_le.mp cj).2
    rw [show (Cj + E - Q)/Q = (Cj - Q)/Q + E/Q by ring]; linarith
  have a2 : Real.sin (j*φ) ≤ (Sj + E - Q)/Q := by
    have := (abs_le.mp sj).2
    rw [show (Sj + E - Q)/Q = (Sj - Q)/Q + E/Q by ring]; linarith
  have a3 : Real.cos φ ≤ (C1 + E - Q)/Q := by
    have := (abs_le.mp c1).2
    rw [show (C1 + E - Q)/Q = (C1 - Q)/Q + E/Q by ring]; linarith
  have a4 : (S1 - E - Q)/Q ≤ Real.sin φ := by
    have := (abs_le.mp s1).1
    rw [show (S1 - E - Q)/Q = (S1 - Q)/Q - E/Q by ring]; linarith
  have hLr : (0:ℝ) < S1 - E - Q := by
    have : ((0:ℤ):ℝ) < ((((fix (s:ℤ) S Q : ℕ) : ℤ) - (E:ℤ) - (Q:ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr hL
    push_cast at this; exact this
  have hIr : 100000*((76 - (j:ℝ))*(Cj + E - Q)*(S1 - E - Q) + (Sj + E - Q)*(C1 + E - Q)) ≤
      76*99916*Q*(S1 - E - Q) := by
    have := Int.cast_le (R := ℝ) |>.mpr hI
    push_cast at this; linarith
  have pφ : 0 < φ := by rw [hφ]; positivity
  have s0 : 0 ≤ Real.sin (j*φ) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    calc (j:ℝ)*φ ≤ 76*φ := by gcongr
      _ = π := by rw [hφ]; ring
  have c0 : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by rw [hφ]; linarith [Real.pi_pos]⟩
  have sφ : 0 < Real.sin φ := lt_of_lt_of_le (div_pos hLr hQ') a4
  have val : taperCoef (j:ℤ) =
      ((76 - (j:ℝ))*Real.cos (j*φ) + Real.sin (j*φ)*Real.cos φ/Real.sin φ)/76 := by
    have : (j:ℤ) < 76 := by omega
    simp only [taperCoef,Nat.abs_cast,this,ite_true]
    push_cast
    rw [mul_comm (π/76) (j:ℝ)]
  rw [val,div_le_iff₀ (by norm_num)]
  have b1 : (76 - (j:ℝ))*Real.cos (j*φ) ≤ (76 - (j:ℝ))*((Cj + E - Q)/Q) :=
    mul_le_mul_of_nonneg_left a1 (by linarith)
  have b2 : Real.sin (j*φ)*Real.cos φ/Real.sin φ ≤
      ((Sj + E - Q)/Q)*((C1 + E - Q)/Q)/((S1 - E - Q)/Q) :=
    div_le_div₀ (mul_nonneg (s0.trans a2) (c0.le.trans a3))
      (mul_le_mul a2 a3 c0.le (s0.trans a2)) (div_pos hLr hQ') a4
  have b3 : (76 - (j:ℝ))*((Cj + E - Q)/Q) + ((Sj + E - Q)/Q)*((C1 + E - Q)/Q)/((S1 - E - Q)/Q) =
      ((76 - (j:ℝ))*(Cj + E - Q)*(S1 - E - Q) + (Sj + E - Q)*(C1 + E - Q))/(Q*(S1 - E - Q)) := by
    field_simp
  have b4 : ((76 - (j:ℝ))*(Cj + E - Q)*(S1 - E - Q) + (Sj + E - Q)*(C1 + E - Q))/(Q*(S1 - E - Q)) ≤
      99916/100000*76 := by
    rw [div_le_iff₀ (mul_pos hQ' hLr)]
    nlinarith
  linarith

theorem taper_bound (n : ℤ) (hn : n ≠ 0) : taperCoef n ≤ 99916/100000 :=
  taper_le approx76 (by norm_num) (by norm_num) taper_check n hn


/-! ### Soundness of the cosine sums -/

/-- Weighted cosine sum of a list of taps at integer frequencies, in units of `10⁻⁹`. -/
def Greal (tl : List Tap) (a b : ℤ) : ℝ :=
  (tl.map fun t => ((t.2.2.1:ℝ) - 2*t.2.2.2) *
    (Real.cos (π*a*t.1/24) * Real.cos (π*b*t.2.1/72))).sum

theorem cos_shift {x y : ℝ} (q : ℤ) (h : x = y + q*(2*π) ∨ x = -y + q*(2*π)) :
    Real.cos x = Real.cos y := by
  rcases h with h | h
  · rw [h,Real.cos_add_int_mul_two_pi]
  · rw [h,Real.cos_add_int_mul_two_pi,Real.cos_neg]

theorem Greal_congr (tl : List Tap) {a a' b b' : ℤ}
    (ha : (48:ℤ) ∣ a - a' ∨ (48:ℤ) ∣ a + a') (hb : (144:ℤ) ∣ b - b' ∨ (144:ℤ) ∣ b + b') :
    Greal tl a b = Greal tl a' b' := by
  unfold Greal
  have e1 (i : ℕ) : Real.cos (π*a*i/24) = Real.cos (π*a'*i/24) := by
    rcases ha with ⟨q,hq⟩ | ⟨q,hq⟩
    · have : (a:ℝ) = a' + 48*q := by
        have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this; linarith
      exact cos_shift (q*i) (.inl (by rw [this]; push_cast; ring))
    · have : (a:ℝ) = -a' + 48*q := by
        have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this; linarith
      exact cos_shift (q*i) (.inr (by rw [this]; push_cast; ring))
  have e2 (j : ℕ) : Real.cos (π*b*j/72) = Real.cos (π*b'*j/72) := by
    rcases hb with ⟨q,hq⟩ | ⟨q,hq⟩
    · have : (b:ℝ) = b' + 144*q := by
        have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this; linarith
      exact cos_shift (q*j) (.inl (by rw [this]; push_cast; ring))
    · have : (b:ℝ) = -b' + 144*q := by
        have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this; linarith
      exact cos_shift (q*j) (.inr (by rw [this]; push_cast; ring))
  simp_rw [e1,e2]

/-- Shifted table value, as a real number minus the shift. -/
def xval (U Q m : ℕ) : ℝ := (lookup U 42 (m % 144) : ℝ) - Q

/-- Hypotheses on the cosine table at `π/72`. -/
structure CosTable (U Q E : ℕ) : Prop where
  posQ : 0 < Q
  le : E ≤ Q
  near : ∀ m : ℕ, |Real.cos (m*(π/72)) - xval U Q m/Q| ≤ (E:ℝ)/Q

theorem cosTable_of {c s S Q E : ℕ} {e : ℝ} (h : Approx (π/72) c s S e) (hQ : 0 < Q)
    (hw : 2*Q < 2^42) (hE : (Q:ℝ)*(144*e) + 1 ≤ E) (hEQ : E ≤ Q) :
    CosTable (cosTab c s S Q 42 144 1 0 1 1 0) Q E := by
  refine ⟨hQ,hEQ,fun m => ?_⟩
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have e0 : 0 ≤ e := (norm_nonneg _).trans h.near
  have hr : m % 144 < 144 := Nat.mod_lt _ (by norm_num)
  have look : lookup (cosTab c s S Q 42 144 1 0 1 1 0) 42 (m % 144) = cfix c s S Q (m % 144) := by
    rw [cosTab_table]
    exact lookup_tableOf _ _ _ (fun i _ => lt_of_le_of_lt (h.cfix hQ i).2 hw) hr
  have per : Real.cos (m*(π/72)) = Real.cos ((m % 144 : ℕ)*(π/72)) := by
    obtain ⟨q,hq⟩ : ∃ q : ℕ, q = m/144 := ⟨_,rfl⟩
    have hm : (m:ℝ) = (m % 144 : ℕ) + 144*(q:ℝ) := by
      rw [hq]; exact_mod_cast (Nat.mod_add_div m 144).symm
    exact cos_shift (q:ℤ) (.inl (by rw [hm]; push_cast; ring))
  unfold xval
  rw [look,per]
  refine (h.cfix hQ (m % 144)).1.trans ?_
  rw [le_div_iff₀ hQ',add_mul,one_div,inv_mul_cancel₀ hQ'.ne']
  have : ((m % 144 : ℕ) : ℝ) ≤ 144 := by exact_mod_cast hr.le
  nlinarith [mul_le_mul_of_nonneg_right this e0]

theorem tap_le {Q E w v c1 c2 x y : ℝ} (hQ : 0 < Q) (hE0 : 0 ≤ E) (hEQ : E ≤ Q) (hw : |w| ≤ v)
    (h1 : |c1 - x/Q| ≤ E/Q) (h2 : |c2 - y/Q| ≤ E/Q) (hc1 : |c1| ≤ 1) (hc2 : |c2| ≤ 1) :
    Q^2*(w*(c1*c2)) ≤ w*(x*y) + 3*E*Q*v := by
  have he0 : 0 ≤ E/Q := div_nonneg hE0 hQ.le
  have he1 : E/Q ≤ 1 := (div_le_one hQ).mpr hEQ
  have hp : |x/Q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (x/Q) c1
    rw [abs_sub_comm] at this
    linarith
  have hd : |c1*c2 - (x/Q)*(y/Q)| ≤ 3*(E/Q) := by
    have e : c1*c2 - (x/Q)*(y/Q) = (c1 - x/Q)*c2 + (x/Q)*(c2 - y/Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have a := mul_le_mul h1 hc2 (abs_nonneg _) he0
    have b := mul_le_mul hp h2 (abs_nonneg _) (by norm_num)
    linarith
  have key : Q^2*(w*(c1*c2)) = w*(x*y) + Q^2*(w*(c1*c2 - (x/Q)*(y/Q))) := by
    field_simp; ring
  rw [key]
  have v0 : 0 ≤ v := (abs_nonneg _).trans hw
  have b0 : abs w * abs (c1*c2 - (x/Q)*(y/Q)) ≤ v*(3*(E/Q)) :=
    mul_le_mul hw hd (abs_nonneg _) v0
  have b : w*(c1*c2 - (x/Q)*(y/Q)) ≤ v*(3*(E/Q)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact b0
  have c : Q^2*(w*(c1*c2 - (x/Q)*(y/Q))) ≤ Q^2*(v*(3*(E/Q))) :=
    mul_le_mul_of_nonneg_left b (by positivity)
  have d : Q^2*(v*(3*(E/Q))) = 3*E*Q*v := by field_simp
  linarith

theorem wsumTaps_cons (t : Tap) (tl : List Tap) :
    wsumTaps (t :: tl) = (t.2.2.1 + 2*t.2.2.2) + wsumTaps tl := by simp [wsumTaps]

theorem Greal_le {U Q E : ℕ} (h : CosTable U Q E) (tl : List Tap) (a b : ℕ) :
    (Q:ℝ)^2 * Greal tl a b ≤
      (tl.map fun t => xval U Q (3*a*t.1) *
        (((t.2.2.1:ℝ) - 2*t.2.2.2) * xval U Q (b*t.2.1))).sum + 3*E*Q*(wsumTaps tl : ℝ) := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast h.posQ
  induction tl with
  | nil => simp [Greal,wsumTaps]
  | cons t tl ih =>
    have e : Greal (t :: tl) a b = ((t.2.2.1:ℝ) - 2*t.2.2.2) *
        (Real.cos (π*(a:ℤ)*t.1/24) * Real.cos (π*(b:ℤ)*t.2.1/72)) + Greal tl a b := by
      simp [Greal]
    rw [e,List.map_cons,List.sum_cons,wsumTaps_cons,mul_add]
    have c1 : Real.cos (π*(a:ℤ)*t.1/24) = Real.cos ((3*a*t.1 : ℕ)*(π/72)) := by
      congr 1; push_cast; ring
    have c2 : Real.cos (π*(b:ℤ)*t.2.1/72) = Real.cos ((b*t.2.1 : ℕ)*(π/72)) := by
      congr 1; push_cast; ring
    have key := tap_le (w := (t.2.2.1:ℝ) - 2*t.2.2.2) (v := (t.2.2.1:ℝ) + 2*t.2.2.2) hQ
      (Nat.cast_nonneg E) (by exact_mod_cast h.le)
      (by rw [abs_le]; constructor <;>
        linarith [Nat.cast_nonneg (α := ℝ) t.2.2.1,Nat.cast_nonneg (α := ℝ) t.2.2.2])
      (h.near (3*a*t.1)) (h.near (b*t.2.1)) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    rw [← c1,← c2] at key
    push_cast at key ⊢
    linarith [key,ih]

/-- Value of a list of rows against a function of the first index. -/
def rowVal (F : ℕ → ℝ) (rows : List Row) : ℝ :=
  (rows.map fun r => F r.1 * ((r.2.1:ℝ) - r.2.2)).sum

theorem rowVal_cons (F : ℕ → ℝ) (r : Row) (rows : List Row) :
    rowVal F (r :: rows) = F r.1 * ((r.2.1:ℝ) - r.2.2) + rowVal F rows := by simp [rowVal]

theorem tapRow_fst (U Q b : ℕ) (t : Tap) : (tapRow U Q b t).1 = t.1 := rfl

theorem tapRow_val (U Q b : ℕ) (t : Tap) :
    ((tapRow U Q b t).2.1 : ℝ) - (tapRow U Q b t).2.2 =
      ((t.2.2.1:ℝ) - 2*t.2.2.2) * xval U Q (b*t.2.1) := by
  have e1 : (tapRow U Q b t).2.1 = t.2.2.1 * lookup U 42 ((b*t.2.1) % 144) + 2*t.2.2.2*Q := rfl
  have e2 : (tapRow U Q b t).2.2 = t.2.2.1*Q + 2*t.2.2.2*lookup U 42 ((b*t.2.1) % 144) := rfl
  rw [e1,e2]
  unfold xval
  push_cast
  ring

theorem rowVal_taps (F : ℕ → ℝ) (U Q b : ℕ) (tl : List Tap) :
    rowVal F (tl.map (tapRow U Q b)) =
      (tl.map fun t => F t.1 * (((t.2.2.1:ℝ) - 2*t.2.2.2) * xval U Q (b*t.2.1))).sum := by
  induction tl with
  | nil => simp [rowVal]
  | cons t tl ih =>
    rw [List.map_cons,rowVal_cons,ih,tapRow_fst,tapRow_val,List.map_cons,List.sum_cons]

theorem mergeAux_val (F : ℕ → ℝ) (l : List Row) : ∀ cur : Row,
    rowVal F (mergeAux cur l) = F cur.1 * ((cur.2.1:ℝ) - cur.2.2) + rowVal F l := by
  induction l with
  | nil => intro cur; simp [mergeAux,rowVal]
  | cons x l ih =>
    intro cur
    unfold mergeAux
    split_ifs with hc
    · rw [ih,rowVal_cons,← hc]
      push_cast
      ring
    · rw [rowVal_cons,ih,rowVal_cons]

theorem merge_val (F : ℕ → ℝ) (l : List Row) : rowVal F (merge l) = rowVal F l := by
  cases l with
  | nil => rfl
  | cons x l => rw [merge,mergeAux_val,rowVal_cons]

theorem rowAcc_cons (U Q a : ℕ) (r : Row) (rows : List Row) (pos neg : ℕ) :
    rowAcc U Q a (r :: rows) pos neg =
      rowAcc U Q a rows (pos + (lookup U 42 ((3*a*r.1) % 144) * r.2.1 + Q*r.2.2))
        (neg + (lookup U 42 ((3*a*r.1) % 144) * r.2.2 + Q*r.2.1)) := by
  change rowStep U Q a r (rowAcc U Q a rows) pos neg = _
  unfold rowStep
  simp only [force_eq]
  rfl

theorem rowAcc_val (U Q a : ℕ) (rows : List Row) : ∀ pos neg : ℕ,
    ((rowAcc U Q a rows pos neg).1 : ℝ) - (rowAcc U Q a rows pos neg).2 =
      (pos:ℝ) - neg + rowVal (fun i => xval U Q (3*a*i)) rows := by
  induction rows with
  | nil => intro pos neg; simp [rowAcc,rowVal]
  | cons r rows ih =>
    intro pos neg
    rw [rowAcc_cons,ih,rowVal_cons]
    unfold xval
    push_cast
    ring

theorem Dval_ge (U Q BIG a : ℕ) (rows : List Row) :
    rowVal (fun i => xval U Q (3*a*i)) rows + BIG ≤ (Dval U Q BIG a rows : ℝ) := by
  have h := rowAcc_val U Q a rows 0 0
  have e : Dval U Q BIG a rows =
      ((rowAcc U Q a rows 0 0).1 + BIG) - (rowAcc U Q a rows 0 0).2 := rfl
  rw [e]
  simp only [Nat.cast_zero,sub_zero,zero_add] at h
  rcases le_total (rowAcc U Q a rows 0 0).2 ((rowAcc U Q a rows 0 0).1 + BIG) with c | c
  · rw [Nat.cast_sub c]; push_cast; linarith
  · have : (((rowAcc U Q a rows 0 0).1 + BIG : ℕ) : ℝ) ≤ (rowAcc U Q a rows 0 0).2 := by
      exact_mod_cast c
    push_cast at this
    have := Nat.cast_nonneg (α := ℝ) ((rowAcc U Q a rows 0 0).1 + BIG - (rowAcc U Q a rows 0 0).2)
    linarith

theorem Df_ge {U Q E : ℕ} (h : CosTable U Q E) (tl : List Tap) (BIG a b : ℕ) (ha : a < 25) :
    (Q:ℝ)^2 * Greal tl a b + BIG ≤ (Df tl U Q BIG (25*b+a) : ℝ) + 3*E*Q*(wsumTaps tl : ℝ) := by
  have e : Df tl U Q BIG (25*b+a) = Dval U Q BIG a (rowsAt tl U Q b) := by
    unfold Df
    rw [show (25*b+a) % 25 = a by omega,show (25*b+a)/25 = b by omega]
  have g := Dval_ge U Q BIG a (rowsAt tl U Q b)
  unfold rowsAt at g
  rw [merge_val,rowVal_taps] at g
  rw [e]
  unfold rowsAt
  linarith [Greal_le h tl a b]


/-! ### Residue classes -/

theorem fa_le (r : ℕ) : fa r ≤ 24 := Nat.sub_le _ _
theorem fb_le (r : ℕ) : fb r ≤ 72 := Nat.sub_le _ _

theorem fa_dvd (x : ℤ) (r : ℕ) (hr : (48:ℤ) ∣ x - r) :
    (48:ℤ) ∣ x - (fa (r % 48) : ℕ) ∨ (48:ℤ) ∣ x + (fa (r % 48) : ℕ) := by
  have e : fa (r % 48) = 24 - ((r % 48 - 24) + (24 - r % 48)) := rfl
  rw [e]
  omega

theorem fb_dvd (x : ℤ) (r : ℕ) (hr : (144:ℤ) ∣ x - r) :
    (144:ℤ) ∣ x - (fb (r % 144) : ℕ) ∨ (144:ℤ) ∣ x + (fb (r % 144) : ℕ) := by
  have e : fb (r % 144) = 72 - ((r % 144 - 72) + (72 - r % 144)) := rfl
  rw [e]
  omega

/-- The class test bounds the sum over the three rotations of a frequency. -/
theorem class_bound {G off lim U Q E BIG : ℕ} (tl : List Tap) (h : CosTable U Q E)
    (hG : ∀ idx < 25*73, lookup G 128 idx = Df tl U Q BIG idx)
    (hoff : off = 3*(3*E*Q*wsumTaps tl))
    (hall : allLt 144 (fun r0 => allLt 144 fun r1 => classOK G 128 off lim r0 r1) = true)
    (k0 k1 : ℤ) :
    (Q:ℝ)^2*(Greal tl k0 (2*k1 - k0) + Greal tl (-k1) (2*k0 - k1) + Greal tl (k1 - k0) (-k0 - k1))
      + 3*BIG ≤ lim := by
  obtain ⟨r0,hr0⟩ : ∃ r0 : ℕ, r0 = (k0 % 144).toNat := ⟨_,rfl⟩
  obtain ⟨r1,hr1⟩ : ∃ r1 : ℕ, r1 = (k1 % 144).toNat := ⟨_,rfl⟩
  have l0 : r0 < 144 := by omega
  have l1 : r1 < 144 := by omega
  have ok := allLt_spec (allLt_spec hall r0 l0) r1 l1
  have ek : classOK G 128 off lim r0 r1 = Nat.ble
      (lookup G 128 (25*fb ((2*r1 + 144 - r0) % 144) + fa (r0 % 48)) +
        (lookup G 128 (25*fb ((2*r0 + 144 - r1) % 144) + fa ((144 - r1) % 48)) +
          lookup G 128 (25*fb ((288 - r0 - r1) % 144) + fa ((r1 + 144 - r0) % 48))) + off) lim := rfl
  rw [ek,Nat.ble_eq] at ok
  have i1 : 25*fb ((2*r1 + 144 - r0) % 144) + fa (r0 % 48) < 25*73 := by
    have := fb_le ((2*r1 + 144 - r0) % 144); have := fa_le (r0 % 48); omega
  have i2 : 25*fb ((2*r0 + 144 - r1) % 144) + fa ((144 - r1) % 48) < 25*73 := by
    have := fb_le ((2*r0 + 144 - r1) % 144); have := fa_le ((144 - r1) % 48); omega
  have i3 : 25*fb ((288 - r0 - r1) % 144) + fa ((r1 + 144 - r0) % 48) < 25*73 := by
    have := fb_le ((288 - r0 - r1) % 144); have := fa_le ((r1 + 144 - r0) % 48); omega
  rw [hG _ i1,hG _ i2,hG _ i3] at ok
  have d1 := Df_ge h tl BIG (fa (r0 % 48)) (fb ((2*r1 + 144 - r0) % 144))
    (by have := fa_le (r0 % 48); omega)
  have d2 := Df_ge h tl BIG (fa ((144 - r1) % 48)) (fb ((2*r0 + 144 - r1) % 144))
    (by have := fa_le ((144 - r1) % 48); omega)
  have d3 := Df_ge h tl BIG (fa ((r1 + 144 - r0) % 48)) (fb ((288 - r0 - r1) % 144))
    (by have := fa_le ((r1 + 144 - r0) % 48); omega)
  have g1 : Greal tl k0 (2*k1 - k0) =
      Greal tl (fa (r0 % 48) : ℕ) (fb ((2*r1 + 144 - r0) % 144) : ℕ) :=
    Greal_congr tl (fa_dvd _ _ (by omega)) (fb_dvd _ _ (by omega))
  have g2 : Greal tl (-k1) (2*k0 - k1) =
      Greal tl (fa ((144 - r1) % 48) : ℕ) (fb ((2*r0 + 144 - r1) % 144) : ℕ) :=
    Greal_congr tl (fa_dvd _ _ (by omega)) (fb_dvd _ _ (by omega))
  have g3 : Greal tl (k1 - k0) (-k0 - k1) =
      Greal tl (fa ((r1 + 144 - r0) % 48) : ℕ) (fb ((288 - r0 - r1) % 144) : ℕ) :=
    Greal_congr tl (fa_dvd _ _ (by omega)) (fb_dvd _ _ (by omega))
  rw [g1,g2,g3]
  have okr : ((Df tl U Q BIG (25*fb ((2*r1 + 144 - r0) % 144) + fa (r0 % 48)) : ℝ) +
      ((Df tl U Q BIG (25*fb ((2*r0 + 144 - r1) % 144) + fa ((144 - r1) % 48)) : ℝ) +
        (Df tl U Q BIG (25*fb ((288 - r0 - r1) % 144) + fa ((r1 + 144 - r0) % 48)) : ℝ)) +
      (off:ℝ)) ≤ lim := by exact_mod_cast ok
  have ho : (off:ℝ) = 3*(3*E*Q*(wsumTaps tl : ℝ)) := by rw [hoff]; push_cast; ring
  rw [ho] at okr
  linarith

theorem Greal_zero (tl : List Tap) :
    Greal tl 0 0 = (((tl.map fun t => t.2.2.1).sum : ℕ) : ℝ) -
      2*(((tl.map fun t => t.2.2.2).sum : ℕ) : ℝ) := by
  induction tl with
  | nil => simp [Greal]
  | cons t tl ih =>
    have e : Greal (t :: tl) 0 0 = ((t.2.2.1:ℝ) - 2*t.2.2.2) + Greal tl 0 0 := by
      simp [Greal]
    rw [e,ih]
    simp only [List.map_cons,List.sum_cons]
    push_cast
    ring

theorem sum_filter_zero (l : List Tap) (p : Tap → Bool) (F : Tap → ℝ)
    (h : ∀ t, p t = false → F t = 0) : ((l.filter p).map F).sum = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    cases c : p t
    · rw [List.filter_cons_of_neg (by simp [c]),ih,List.map_cons,List.sum_cons,h t c,zero_add]
    · rw [List.filter_cons_of_pos c,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]

def tapOf (s : Shift) : Tap := (s.i, s.j, s.alpha, s.beta)

section Operator
variable {o : Fin 2} [Data o]

/-- The translations with a nonzero weight in `P` or in `Q`. -/
def tapList : List Tap :=
  ((List.ofFn shifts).map tapOf).filter fun t => !(t.2.2.1 == 0 && t.2.2.2 == 0)

theorem Gk_eq (k : Mode) : Gk k = Greal tapList (k 0) (2*k 1 - k 0) := by
  unfold Gk Greal tapList
  rw [sum_filter_zero,List.map_map,List.map_ofFn,List.sum_ofFn]
  · refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp,tapOf,cosinePair]
    push_cast
    ring
  · intro t ht
    have : t.2.2.1 = 0 ∧ t.2.2.2 = 0 := by simpa using ht
    rw [this.1,this.2]; simp

set_option maxRecDepth 4096 in
/-- Positivity of every denominator from the integer test on the list of translations. -/
theorem spectral_pos {U : ℕ} (hU : cosU = U) (tl : List Tap) (htl : tapList = tl)
    (hc : spectralCheck U tl = true) (k : Mode) : 0 < ell P Q k := by
  simp only [spectralCheck,force_eq,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hb,hall⟩,hmass⟩ := hc
  have hT : CosTable U 1000000000000 3 := by
    rw [← hU]
    exact cosTable_of approx72 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG : ∀ idx < 25*73, lookup (buildG tl U 1000000000000 (2^120) 128 73 0 0) 128 idx =
      Df tl U 1000000000000 (2^120) idx := by
    intro idx hidx
    rw [buildG_table]
    exact lookup_tableOf _ _ _ (boundG_spec hb) hidx
  generalize buildG tl U 1000000000000 (2^120) 128 73 0 0 = G at hall hG
  refine ell_pos taper_bound le_rfl ?_ (fun k => ?_) k
  · rw [Gk_eq,htl]
    have z : (0 : Mode) 0 = 0 := rfl
    have z1 : (0 : Mode) 1 = 0 := rfl
    rw [z,z1,show (2:ℤ)*0 - 0 = 0 by norm_num,Greal_zero]
    have : (((tl.map fun t => t.2.2.1).sum : ℕ) : ℝ) <
        1000000000 + 2*(((tl.map fun t => t.2.2.2).sum : ℕ) : ℝ) := by exact_mod_cast hmass
    linarith
  · have n0 : (nextK k) 0 = -k 1 := by simp [nextK]
    have n1 : (nextK k) 1 = k 0 - k 1 := by simp [nextK]
    have m0 : (nextK (nextK k)) 0 = k 1 - k 0 := by simp [nextK]
    have m1 : (nextK (nextK k)) 1 = -k 0 := by simp [nextK]; ring
    rw [Gk_eq,Gk_eq,Gk_eq,htl,n0,n1,m0,m1,
      show 2*(k 0 - k 1) - -k 1 = 2*k 0 - k 1 by ring,
      show 2*(-k 0) - (k 1 - k 0) = -k 0 - k 1 by ring]
    have key := class_bound (BIG := 2^120) tl hT hG rfl hall (k 0) (k 1)
    have q : (0:ℝ) < ((1000000000000 : ℕ) : ℝ)^2 := by positivity
    push_cast at key
    nlinarith

end Operator


/-! ### The three lists of translations and their tests -/

def taps0 : List Tap :=
  [(7,0,118,0), (7,4,160,0), (8,0,19091242,0), (8,1,15929509,0), (8,2,8217564,0), (8,3,2374375,0),
   (8,4,195,0), (8,5,1195070,0), (8,7,1841838,0), (8,8,178226,0), (9,0,30318160,0),
   (9,1,28323417,0), (9,2,22568889,0), (9,3,14583640,0), (9,4,9423190,0), (9,5,4625878,0),
   (9,6,947128,0), (9,7,14145050,0), (10,0,33019325,0), (10,1,39279752,0), (10,2,28510472,0),
   (10,3,19597045,0), (10,4,8490210,0), (10,5,661853,0), (11,0,25447885,0), (11,1,25277270,0),
   (11,2,21706515,0), (11,3,12067197,0), (11,4,4268325,0), (11,5,3144452,0), (11,6,1574729,0),
   (12,0,14259103,0), (12,1,15023900,0), (12,2,14882083,0), (12,3,10975130,0), (12,4,3061118,0),
   (13,0,14091298,0), (13,1,15283657,0), (13,2,16532506,0), (13,3,16161608,0), (13,4,12680127,0),
   (13,5,5762305,0), (14,0,25493510,0), (14,1,26207074,0), (14,2,26731738,0), (14,3,25401102,0),
   (14,4,21446442,0), (14,5,13875173,0), (14,6,1377385,0), (15,0,25967961,0), (15,1,27734577,0),
   (15,2,30491925,0), (15,3,30785684,0), (15,4,27142260,0), (15,5,19573891,0), (15,6,8009601,0),
   (16,0,17918531,0), (16,1,20190930,0), (16,2,24289752,0), (16,3,26641334,0), (16,4,25510548,0),
   (16,5,20515044,0), (16,6,13944881,0), (16,7,7096352,0), (16,9,1416211,0), (17,0,10953161,0),
   (17,1,13139462,0), (17,2,17640309,0), (17,3,21745318,0), (17,4,22969818,0), (17,5,20129954,0),
   (17,6,15785935,0), (17,7,13481779,0), (17,8,14184784,0), (17,9,15577457,0), (17,10,14159096,0),
   (17,12,7191405,0), (18,0,4155327,0), (18,1,6150694,0), (18,2,10993853,0), (18,3,16826606,0),
   (18,4,20079997,0), (18,5,17191077,0), (18,6,11032956,0), (18,7,7561599,0), (18,8,10559140,0),
   (18,9,20707354,0), (18,10,33583447,0), (18,11,26382637,0), (18,12,8648833,0), (18,14,9812114,0),
   (19,0,1026399,0), (19,2,3970019,0), (19,3,8777174,0), (19,4,11317971,0), (19,5,8374254,0),
   (19,6,4834224,0), (19,7,2823297,0), (19,8,7108760,0), (19,9,21516277,0), (19,10,34148047,0),
   (19,11,42015459,0), (19,12,27537228,0), (19,13,9707073,0), (20,0,779178,0), (20,1,991574,0),
   (20,2,1862948,0), (20,3,834275,0), (20,4,1452294,0), (20,5,2861249,0), (20,6,3419988,0),
   (20,7,3613480,0), (20,8,6632954,0), (20,9,15053326,0), (20,10,31654005,0), (20,11,41455936,0),
   (20,12,32947614,0), (20,13,15969895,0), (21,0,937424,0), (21,1,866043,0), (21,2,762806,0),
   (21,3,606977,0), (21,4,986725,0), (21,5,3328276,0), (21,6,4935884,0), (21,7,4905480,0),
   (21,8,6456381,0), (21,9,12359214,0), (21,10,24529245,0), (21,11,41613562,0), (21,12,35146667,0),
   (21,13,18933564,0), (22,0,866320,0), (22,1,918294,0), (22,2,1222781,0), (22,3,1290120,0),
   (22,4,4325317,0), (22,5,5868379,0), (22,6,7476211,0), (22,7,6755878,0), (22,8,7400958,0),
   (22,9,12236814,0), (22,10,23582199,0), (22,11,47076702,0), (22,12,42141991,0),
   (22,13,24177116,0), (23,0,4674894,0), (23,1,4374596,0), (23,2,4280886,0), (23,3,4121270,0),
   (23,4,7127581,0), (23,5,6769830,0), (23,6,7528558,0), (23,7,5185514,0), (23,8,3588342,0),
   (23,9,6447230,0), (23,10,18152410,0), (23,11,38487554,0), (23,12,40733366,0),
   (23,13,22179280,0), (23,14,1246727,0), (23,22,0,178507115), (23,23,0,257169292),
   (24,0,6800553,0), (24,1,6367195,0), (24,2,5713256,0), (24,3,5164658,0), (24,4,7573724,0),
   (24,5,6265252,0), (24,6,6382996,0), (24,7,2939980,0), (24,8,2282710,0), (24,9,2017738,0),
   (24,10,11267070,0), (24,11,31781153,0), (24,12,38445524,0), (24,13,23905760,0),
   (24,14,2505539,0), (24,22,0,156148825), (24,23,0,98013900), (24,24,0,26476323)]

def taps1 : List Tap :=
  [(10,0,17898358,0), (10,1,12957456,0), (11,0,24239272,0), (11,1,22023457,0), (11,2,10281086,0),
   (12,0,12244147,0), (12,1,14021061,0), (12,2,12985688,0), (13,0,18258592,0), (13,1,21566391,0),
   (13,2,24283272,0), (13,3,15738766,0), (14,0,32819670,0), (14,1,34116685,0), (14,2,33196417,0),
   (14,3,21133690,0), (14,4,73129,0), (15,2,2559150,0), (20,10,10310502,0), (20,11,14559400,0),
   (21,10,37750524,0), (21,11,66571868,0), (21,12,9429877,0), (22,9,8548175,0), (22,10,59212892,0),
   (22,11,99997522,0), (22,12,52209677,0), (23,7,13664,0), (23,9,10164024,0), (23,10,49878595,0),
   (23,11,90792918,0), (23,12,52865826,0), (23,23,0,38427764), (24,6,2350779,0), (24,7,2459703,0),
   (24,8,38915,0), (24,9,3606211,0), (24,10,36807388,0), (24,11,77054119,0), (24,12,43518908,0),
   (24,23,0,70162), (24,24,0,770961)]

def tapsM : List Tap :=
  [(8,0,386,0), (8,1,392,0), (8,2,393,0), (8,3,359,0), (8,4,315,0), (8,5,339,0), (8,6,20,0),
   (8,7,285,0), (9,0,76073,0), (9,1,69567,0), (9,2,66216,0), (9,3,14743,0), (9,4,5083,0),
   (9,5,5046,0), (9,6,533,0), (9,7,276,0), (10,0,63968562,0), (10,1,67526389,0), (10,2,48363012,0),
   (10,3,6102111,0), (10,4,2841321,0), (10,5,1006203,0), (10,6,7877,0), (10,7,53,0),
   (11,0,6808828,0), (11,1,25417254,0), (11,2,49011443,0), (11,3,44731846,0), (11,4,35415483,0),
   (11,5,25008967,0), (11,6,1190824,0), (11,7,1671,0), (12,0,489697,5076), (12,1,1282146,2590),
   (12,2,8260692,0), (12,3,36287863,0), (12,4,43668067,0), (12,5,72567316,0), (12,6,81149831,0),
   (12,7,9696867,0), (12,8,1433,0), (13,0,480482,14373234), (13,1,781440,3664105),
   (13,2,15559391,20465), (13,3,62494506,0), (13,4,75943196,0), (13,5,54922702,0),
   (13,6,9113911,0), (13,7,17295,0), (14,0,21796684,20494406), (14,1,36204140,6503712),
   (14,2,52668894,98919), (14,3,50525754,0), (14,4,12152873,0), (14,5,1148421,0), (14,6,112453,0),
   (14,7,2,0), (15,0,34638782,148617), (15,1,43265632,78805), (15,2,45082702,69),
   (15,3,36203443,0), (15,4,20889601,0), (15,5,16769086,0), (15,6,712431,0), (15,7,473,0),
   (15,8,40,0), (16,0,11112518,113328), (16,1,12777240,35560), (16,2,10969673,23263),
   (16,3,15644758,1291), (16,4,28877125,0), (16,5,39409013,0), (16,6,49592884,0),
   (16,7,30679809,0), (16,8,1048564,0), (16,9,2164,0), (16,10,36,0), (17,0,938733,11369461),
   (17,1,899262,12215599), (17,2,839441,12703713), (17,3,820316,4999458), (17,4,1189129,638993),
   (17,5,944585,232), (17,6,1426270,0), (17,7,5368007,0), (17,8,1056226,0), (17,9,144782,0),
   (17,10,1268,0), (18,0,301503,19496666), (18,1,477646,21352022), (18,2,297110,24133289),
   (18,3,316755,20465440), (18,4,498896,9524955), (18,5,422830,671622), (18,6,523326,7624),
   (18,7,528790,0), (18,8,203009,0), (18,9,373614,0), (18,10,4762,0), (18,11,27,0), (18,17,0,1197),
   (18,18,0,19615), (19,0,1036281,2234969), (19,1,459963,3698241), (19,2,179712,8677739),
   (19,3,319892,12007128), (19,4,1830052,8982313), (19,5,5640538,1519957), (19,6,956119,56730),
   (19,7,455739,1), (19,8,559631,0), (19,9,215428,0), (19,10,583313,0), (19,11,71,0),
   (19,17,0,3260), (19,18,0,281250), (19,19,0,1434312), (20,0,2160462,354894),
   (20,1,1810349,460889), (20,2,577179,1422072), (20,3,1128214,4673328), (20,4,18295450,4194875),
   (20,5,27367944,1373406), (20,6,11729861,274639), (20,7,968987,61850), (20,8,1955925,19372),
   (20,9,4291619,8269), (20,10,85738156,0), (20,11,1651949,0), (20,18,0,76890), (20,19,0,3198904),
   (20,20,0,11204744), (21,0,579882,345791), (21,1,463634,297756), (21,2,382909,685735),
   (21,3,358511,1340746), (21,4,10273166,1321668), (21,5,22731421,1164291),
   (21,6,10561782,1587734), (21,7,473938,4682972), (21,8,687388,4387691), (21,9,1397035,149435),
   (21,10,113334312,0), (21,11,167684066,0), (21,12,11152,0), (21,18,0,102253), (21,19,0,3501022),
   (21,20,0,17514519), (21,21,0,19803434), (22,0,22504,8568191), (22,1,28637,7775953),
   (22,2,38825,3260977), (22,3,93158,537160), (22,4,158536,562176), (22,5,577938,488475),
   (22,6,911152,7081602), (22,7,164122,28209897), (22,8,48825,43344954), (22,9,47367,1730925),
   (22,10,66737621,257), (22,11,239944187,0), (22,12,479798,0), (22,18,0,33938), (22,19,0,1111099),
   (22,20,0,8087705), (22,21,0,10315820), (22,22,0,9677897), (23,0,13997,11426798),
   (23,1,31925,10751781), (23,2,28376,8112458), (23,3,240343,2659552), (23,4,139488,411394),
   (23,5,105336,457367), (23,6,470991,3820629), (23,7,256746,34723445), (23,8,51661,59341710),
   (23,9,254482,21650720), (23,10,38766041,1220), (23,11,253761640,233), (23,12,2690774,0),
   (23,18,0,7152), (23,19,0,471700), (23,20,0,11380652), (23,21,0,25724196), (23,22,0,21958010),
   (23,23,0,19600235), (24,0,32165,4608690), (24,1,42202,6544841), (24,2,68674,9038768),
   (24,3,12317,5906040), (24,4,10463,1138416), (24,5,39225,739853), (24,6,274110,1656110),
   (24,7,1230404,20915286), (24,8,1512080,48235452), (24,9,181208,25723935),
   (24,10,23461335,164743), (24,11,218095070,369), (24,12,3245879,0), (24,18,0,5737),
   (24,19,0,404247), (24,20,0,14234912), (24,21,0,33511010), (24,22,0,28090364),
   (24,23,0,19111250), (24,24,0,17086207)]

theorem taps0_eq : @tapList 0 list0 = taps0 := by decide +kernel
theorem taps1_eq : @tapList 1 list1 = taps1 := by decide +kernel
theorem tapsM_eq : @tapList 0 Marked.markedData = tapsM := by decide +kernel

/-- The value of `cosU`. -/
def cosUval : ℕ :=
  193632043262152482952548918242404706891396346161419047699157137512117455568907276931015367067182594053501601917740261565815237919305087806133070891251646843338357224288206002760722451391221502854051834626039944634748869475021423164422531110248925564341709974219020074185135672171248774920071675371976435102761734318976633094339179938644998238491551351896261640198222335668364371903773098991327803073767809397838328134276785445470822547558262495098592957056124719083221413597212458718889767672758068853642000568641783103522032192832909308967143740282144835425252095749754320685693625815225170480920142142313259826932773099057912372518407463112492796160484856027556339653728477255497761923536224562955385870761961605450568471047987559214052183654236612578710147281815247908916327510162777630371041970072142930584710790066400321878311934561780260130392012188911718672672687679567436644888763076715471913430573789420710259652618299641246743320692586480082414289588882231562005924786938352097853311256243502892616751760272438371324599077836365356297053692177875452833462498884945886885085122333226067780687689522515367956803260387576822353440792641053962858737863918671015302902375133440593212444633315842888239139641204119629667165143812046507553522672671197443209316747514142785823407011588965399731798428817631351672553166128780679560129777012462132798114961464699704812628595052517880276725583507781291968346004852981910356287169432520858911454568876940146842410692438001019726390435815518002670556290010979219801443196347793158913647957082890172468346634427619857644405897544191664526066322728149465657473501894804364254831612035233155700201694372829812665460868065967071907580949332140724417906525661709995721671185118032685986790767768676302816746905896044172082560023004884362108460249169084757486753457405591160496128

theorem cosU_eq : cosU = cosUval := by decide +kernel

theorem check0 : spectralCheck cosUval taps0 = true := by decide +kernel
theorem check1 : spectralCheck cosUval taps1 = true := by decide +kernel
theorem checkM : spectralCheck cosUval tapsM = true := by decide +kernel

end Spectral

theorem denominators : Denominators := by
  intro o k _
  fin_cases o
  · exact @Spectral.spectral_pos 0 list0 _ Spectral.cosU_eq _ Spectral.taps0_eq Spectral.check0 k
  · exact @Spectral.spectral_pos 1 list1 _ Spectral.cosU_eq _ Spectral.taps1_eq Spectral.check1 k

theorem Marked.ellBound : Marked.EllBound :=
  fun k _ => @Spectral.spectral_pos 0 Marked.markedData _ Spectral.cosU_eq _ Spectral.tapsM_eq Spectral.checkM k

end Seventeen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The seventeen-point theorem with five of the seven numerical premises discharged in Lean:
the projection caps, both tile bounds and both families of Fourier denominators. The two
remaining premises are the marked radial bound and the final triangle inequality. -/
theorem seventeen_coverable_uncond
    (H_marked_radial : Marked.RadialBounds)
    (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) :
    DiskCover.Universal 17 :=
  seventeen_coverable Marked.tileBound Marked.ellBound H_marked_radial Projection.capBounds
    tileBound denominators H_phi_neg

#print axioms seventeen_coverable_uncond
