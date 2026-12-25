import Universal

/-!
# Fifteen points and disjoint open unit disks

The main result is `fifteen_coverable`. Its sole assumption consists of the
two scalar estimates in Section 3 of Proof.md. All weights are given below.

* `connected` and `pad` reduce to fifteen indices of diameter at most 56.
* `clearance` and `strict_repair` handle the moving packing.
* `four_sum`, `moment`, `excess_pair` and `wave_positive` give (1)–(3).
* `fold_integral` and `sector_row` give the singleton bound. `D_formula`
  identifies its radial term with the unit-square integral.
* `obstruction` is (4), before any numerical bound is used.

We use complex coordinates and the lattice of DiskCover.Area. The
isometry `swapXY` converts to the coordinates of the velocity field.
All pair sums are ordered. Distinct indices may have identical positions.
-/

noncomputable section
open scoped Classical Real ENNReal ComplexConjugate
open MeasureTheory Metric Finset Filter
open DiskCover DiskCover.Area DiskCover.Loss.Geometry

namespace Fifteen

/-! ## Localization and indexed configurations -/

abbrev Site := Fin 15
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

theorem pad {s : Finset ℂ} (h : MinimalBad s) (hs : s.card ≤ 15) :
    ∃ p : Sites, Bad p ∧ ∀ i j, dist (p i) (p j) ≤ 56 := by
  let : Nonempty s := h.nonempty.to_subtype
  let e := s.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
  let p : Sites := fun i => (Function.invFun e i : s).val
  refine ⟨p, fun hc => h.1 (hc.mono ?_), ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Function.invFun_surjective e.injective (⟨x,hx⟩ : s)
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro i j
    have hc : (s.card : ℝ) ≤ 15 := by exact_mod_cast hs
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

/-! ## The two-parameter motion

In these coordinates the long coordinate is the real part. Reflection
exchanges the two oblique directions and the parameters. -/

structure Motion where
  F : ℝ
  B : ℝ
  front : F ∈ Set.Icc (0 : ℝ) 1
  back : B ∈ Set.Icc (0 : ℝ) 1

abbrev Node := {ij : ℤ × ℤ // Even (ij.1 + ij.2)}

def zeroNode : Node := ⟨(0,0), by simp⟩

def basePt (i j : ℤ) : ℂ := ⟨√3 * i, j⟩

def along (F B : ℝ) (i j : ℤ) : ℝ :=
  if i < 0 ∨ i = 0 ∧ j ≠ 0 then 0
  else if i < j then F else if j < -i then 0 else if j = i then 1 else 1 - B

def velocity (a : Motion) (i j : ℤ) : ℂ :=
  let r := along a.F a.B i j
  let s := along a.B a.F i (-j)
  ⟨(r + s)/2, √3 * (r - s)/2⟩

theorem velocity_continuous (i j : ℤ) :
    Continuous fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      velocity ⟨p.1,p.2,p.1.property,p.2.property⟩ i j := by
  have hc (k l : ℤ) : Continuous fun b : ℝ × ℝ => along b.1 b.2 k l := by
    unfold along
    split_ifs <;> fun_prop
  have hr := (hc i j).comp (show Continuous fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      ((p.1 : ℝ),(p.2 : ℝ)) by fun_prop)
  have hs := (hc i (-j)).comp (show Continuous fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      ((p.2 : ℝ),(p.1 : ℝ)) by fun_prop)
  simp only [Function.comp_def] at hr hs
  simp only [velocity,Complex.mk_eq_add_mul_I]
  fun_prop

def moved (a : Motion) (t : ℝ) (z : Node) : ℂ :=
  basePt z.val.1 z.val.2 + t • velocity a z.val.1 z.val.2

theorem root_sq : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)

theorem root_bounds : 3/2 < √3 ∧ √3 < 2 := by
  constructor <;> nlinarith [root_sq, Real.sqrt_nonneg 3]

theorem along_mem {F B : ℝ} (hf : F ∈ Set.Icc (0 : ℝ) 1) (hb : B ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℤ) : along F B i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold along
  split_ifs <;> first | assumption | constructor <;> linarith [hb.1,hb.2]

theorem speed (a : Motion) (i j : ℤ) : ‖velocity a i j‖ ≤ 1 := by
  let r := along a.F a.B i j
  let s := along a.B a.F i (-j)
  obtain ⟨hr,hr'⟩ : r ∈ Set.Icc (0 : ℝ) 1 := along_mem a.front a.back _ _
  obtain ⟨hs,hs'⟩ : s ∈ Set.Icc (0 : ℝ) 1 := along_mem a.back a.front _ _
  have he : ‖velocity a i j‖^2 = r^2 - r*s + s^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (r+s)/2 * ((r+s)/2) + √3*(r-s)/2 * (√3*(r-s)/2) = _
    linear_combination (r-s)^2/4 * root_sq
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, he]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hs')]

theorem along_mono {F B : ℝ} (hf : F ∈ Set.Icc (0 : ℝ) 1) (hb : B ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℤ) : along F B i j ≤ along F B (i+1) (j+1) := by
  unfold along
  split_ifs <;> first | omega | exact le_rfl | linarith [hf.1,hb.2]

def vertical (a : Motion) (i j : ℤ) := along a.F a.B i j - along a.B a.F i (-j)

theorem vertical_eq (a : Motion) (i j : ℤ) : vertical a i j =
    if i ≤ 0 then 0 else if j ≤ -i then -a.B else if i ≤ j then a.F else a.F - a.B := by
  unfold vertical along
  split_ifs <;> first | omega | ring

theorem vertical_mono (a : Motion) (i j : ℤ) : vertical a i j ≤ vertical a i (j+2) := by
  rw [vertical_eq,vertical_eq]
  split_ifs <;> first | omega | exact le_rfl | linarith [a.front.1,a.back.1]

def dot (z v : ℂ) := z.re * v.re + z.im * v.im

theorem oblique_up (a : Motion) (i j : ℤ) :
    dot ⟨√3,1⟩ (velocity a i j) = √3 * along a.F a.B i j := by
  simp only [dot, velocity]; ring

theorem oblique_down (a : Motion) (i j : ℤ) :
    dot ⟨√3,-1⟩ (velocity a i j) = √3 * along a.B a.F i (-j) := by
  simp only [dot, velocity]; ring

theorem upright (a : Motion) (i j : ℤ) :
    dot ⟨0,2⟩ (velocity a i j) = √3 * vertical a i j := by
  simp only [dot, velocity, vertical]; ring

def Forward (i j k l : ℤ) :=
  (k = i+1 ∧ l = j+1) ∨ (k = i+1 ∧ l = j-1) ∨ (k = i ∧ l = j+2)

theorem neighbor_mono (a : Motion) {i j k l : ℤ} (h : Forward i j k l) :
    dot (basePt k l - basePt i j) (velocity a i j) ≤
    dot (basePt k l - basePt i j) (velocity a k l) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨he,rfl⟩
  · rw [show basePt (i+1) (j+1) - basePt i j = ⟨√3,1⟩ by
          apply Complex.ext <;> simp [basePt]; ring,oblique_up,oblique_up]
    exact mul_le_mul_of_nonneg_left (along_mono a.front a.back i j) (by positivity)
  · rw [show basePt (i+1) (j-1) - basePt i j = ⟨√3,-1⟩ by
          apply Complex.ext <;> simp [basePt]; ring,oblique_down,oblique_down,
        show -(j-1) = -j+1 by omega]
    exact mul_le_mul_of_nonneg_left (along_mono a.back a.front i (-j)) (by positivity)
  · subst k
    rw [show basePt i (j+2) - basePt i j = ⟨0,2⟩ by
          apply Complex.ext <;> simp [basePt],upright,upright]
    exact mul_le_mul_of_nonneg_left (vertical_mono a i j) (by positivity)

theorem step_sq (i j k l : ℤ) :
    ‖basePt k l - basePt i j‖^2 = ((3*(k-i)^2 + (l-j)^2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [basePt, Complex.sub_re, Complex.sub_im]
  push_cast
  linear_combination ((k : ℝ)-i)^2 * root_sq

theorem neighbor_clearance (a : Motion) {t : ℝ} (ht : 0 ≤ t)
    {i j k l : ℤ} (h : Forward i j k l) :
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
    (mul_nonneg (by positivity) (sub_nonneg.mpr (neighbor_mono a h)))) (sq_nonneg _)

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
    dist (basePt z.val.1 z.val.2) (moved a t z) ≤ t := by
  rw [moved,dist_self_add_right,norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_of_le_one_right ht (speed _ _ _)

/-- All centers, including arbitrarily distant ones, stay separated. -/
theorem clearance (a : Motion) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1/2))
    {z w : Node} (hne : z ≠ w) : 4 ≤ ‖moved a t w - moved a t z‖^2 := by
  by_cases hf : Forward z.val.1 z.val.2 w.val.1 w.val.2
  · exact neighbor_clearance a ht.1 hf
  by_cases hr : Forward w.val.1 w.val.2 z.val.1 z.val.2
  · rw [norm_sub_rev]; exact neighbor_clearance a ht.1 hr
  have far := next_shell z.property w.property (fun he => hne (Subtype.ext he)) hf hr
  rw [← dist_eq_norm] at far ⊢
  have gap : 2 < dist (moved a t w) (moved a t z) := by
    linarith [dist_triangle4_right (basePt w.val.1 w.val.2) (basePt z.val.1 z.val.2)
      (moved a t w) (moved a t z), travel a ht.1 w, travel a ht.1 z, ht.2, root_bounds.1]
  nlinarith

/-! ## A strict repair, using only occupied centers -/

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

theorem origin (a : Motion) (t : ℝ) : moved a t zeroNode = ⟨t,0⟩ := by
  apply Complex.ext <;> norm_num [moved,zeroNode,basePt,velocity,along]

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

theorem occupied (a : Motion) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1/2)) (p : Sites)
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

open scoped Topology in
/-- At t = s w the origin disk is tangent. One common positive increment
puts the designated site inside while preserving every other strict hit. -/
theorem strict_repair (a : Motion) (p : Sites) (i : Site) {y t : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) (1/2)) (ht : t ∈ Set.Icc 0 (widthAt y))
    (hi : p i = ⟨chord y + t,y⟩) (h : ∀ j, j ≠ i → Served a t (p j)) :
    ∃ ε > 0, t + ε < 1/2 ∧ OccupiedCover a (t+ε) p := by
  obtain ⟨hc,hl,_,_,hw,hb⟩ := chord_facts hy
  have ht' := lt_of_le_of_lt (ht.2.trans hw) hb
  have keep : ∀ᶠ r in 𝓝 t, ∀ j, j ≠ i → Served a r (p j) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hne => (hne hj).elim
    obtain ⟨z,hz⟩ := h j hj
    have cont : Continuous (fun r => dist (p j) (moved a r z)) := by unfold moved; fun_prop
    filter_upwards [cont.continuousAt.eventually_lt continuousAt_const hz] with r hr _
    exact ⟨z,hr⟩
  obtain ⟨r,hr,hr',hk⟩ := ((show ∀ᶠ r in 𝓝[>] t, t < r from self_mem_nhdsWithin).and
    (((eventually_lt_nhds ht').and keep).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r-t,sub_pos.mpr hr,?_⟩
  rw [add_sub_cancel]
  refine ⟨hr',occupied a ⟨ht.1.trans hr.le,hr'⟩ p fun j => ?_⟩
  by_cases hj : j = i
  · refine ⟨zeroNode,?_⟩
    rw [hj,hi,origin,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    dsimp
    nlinarith [ht.1, root_bounds.1, mul_pos (sub_pos.mpr hr)
      (show 0 < 2 * chord y + t - r by linarith [ht.1,root_bounds.1])]
  · exact hk _ hj

theorem width_decreasing : AntitoneOn widthAt (Set.Icc (0 : ℝ) (1/2)) := by
  intro x hx y hy hxy
  obtain ⟨cx,lx,dx,_⟩ := chord_facts hx
  obtain ⟨cy,ly,dy,_⟩ := chord_facts hy
  have hpos : 0 < chord x + chord y := by linarith [root_bounds.1]
  have h : (chord x - chord y)*√3 ≤ y - x := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = (y-x)*(√3*x+√3*y) := by linear_combination √3 * (cx - cy)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add dx dy) (sub_nonneg.mpr hxy)
  unfold widthAt edge
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √3)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  linarith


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

/-- In the side-two triangle the three failures of these strict
barycentric inequalities are precisely the corner triangles. -/
theorem central {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 2)
    (hx : 1 < d (a • (1 : ℂ) + b • turn)) : a < 1 ∧ b < 1 ∧ 1 < a+b := by
  let x := a • (1 : ℂ) + b • turn
  have far (z : ℂ) (hz : z ∈ lattice) : 1 < ‖x-z‖ := hx.trans_le (d_le x ⟨z,hz⟩)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have h₁ := (corner (sub_nonneg.mpr h) hb (by linarith)).2.1
    rw [sub_smul,one_smul,show a • (1 : ℂ)-1+b • turn-1 = x-2 by unfold x; ring] at h₁
    exact (far 2 (by simpa using axis_one.2.1)).not_ge h₁
  · by_contra! h
    have h₂ := (corner ha (sub_nonneg.mpr h) (by linarith)).2.2
    rw [sub_smul,one_smul,show a • (1 : ℂ)+(b • turn-turn)-turn = x-2*turn by
      unfold x; ring] at h₂
    exact (far _ twoTurn).not_ge h₂
  · by_contra! h
    exact (hx.trans_le (d_norm x)).not_ge (corner ha hb h).1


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
    countMiss (fun i => x+turn+p i) + countMiss (fun i => x+1+turn+p i) ≤ 15 := by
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
    ∀ᵐ x : ℂ, countMiss (fun i => x+p i) ≤ 12 := by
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

theorem moment_pointwise {p : Sites} (lo : 1 ≤ countMiss p) (hi : countMiss p ≤ 12) :
    let m := countMiss p
    let t := max (m-2) 0
    single p - t = 2-m ∧ m*(m-1)-m+single p = m*t ∧ m*t ≤ 12*t := by
  dsimp only
  let s := univ.filter fun i => 1 ≤ d (p i)
  have he : countMiss p = (s.card : ℝ) := by
    simp [countMiss,H_eq,s]
  unfold single
  split
  · rename_i h; rw [h]; norm_num
  · rename_i hn
    have hn' : 2 ≤ countMiss p := by
      rw [he] at lo hn ⊢
      have h₁ : 1 ≤ s.card := by exact_mod_cast lo
      have h₂ : s.card ≠ 1 := by exact_mod_cast hn
      exact_mod_cast (show 2 ≤ s.card by omega)
    rw [max_eq_left (sub_nonneg.mpr hn')]
    exact ⟨by ring,by ring,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hn')⟩

/-! ## Pose averages -/

def area : ℝ := 2*√3
def q : ℝ := 1 - π/area
def mu : ℝ := 15*q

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
def S (p : Sites) := ∫ z, single (place p 0 z) ∂law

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

theorem upper_ae {p : Sites} (hp : Bad p) : ∀ᵐ z ∂law, misses p 0 z ≤ 12 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (count_meas fun i => (place_cont p 0 i).measurable) measurable_const)).mpr ?_
  filter_upwards with θ
  apply Measure.ae_smul_measure
  exact ae_restrict_of_ae (((hp.rotate θ).add 0).upper)

/-- Ordered pairs, with all fifteen diagonal terms removed. -/
def pairs (f : Site → Site → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem split_pairs (f : Site → Site → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + pairs f := by
  rw [pairs,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (add_sum_erase univ (f i) (mem_univ i)).symm

theorem pairs_const (r : ℝ) : pairs (fun _ _ => r) = 210*r := by
  simp [pairs,card_erase_of_mem,Site]; ring

theorem pairs_linear (f g : Site → Site → ℝ) (a b : ℝ) :
    pairs (fun i j => a*f i j + b*g i j) = a*pairs f + b*pairs g := by
  simp only [pairs,sum_add_distrib,mul_sum]

def corr (t v : ℂ) := ∫ x in V, H x * H (x + (t+v))
def g (t : ℂ) (r : ℝ) := (∫ θ, corr t (r • u θ) ∂rot) / area
def radius (p : Sites) (i j : Site) := ‖p j - p i‖

theorem pair_int (p : Sites) (t : ℂ) (i j : Site) :
    Integrable (fun z => H (place p 0 z i) * H (place p t z j)) law :=
  (hit_int p t j).bdd_mul (H_meas.comp (place_cont p 0 i).measurable).aestronglyMeasurable
    (Eventually.of_forall fun _ => H_le _)

theorem pair_mean (p : Sites) (t : ℂ) (i j : Site) :
    (∫ z, H (place p 0 z i) * H (place p t z j) ∂law) = g t (radius p i j) := by
  rw [integral_prod _ (pair_int p t i j),g,radius,← shift_mean,← integral_div]
  apply integral_congr_ae
  filter_upwards with θ
  rw [shiftLaw_integral]
  congr 1
  simp only [place, zero_add]
  rw [transport (-(u θ*p i)) (fun l x => by simp only [add_assoc,H_add])]
  unfold corr
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(u θ*p i)+x+u θ*p i = x by abel,
    show -(u θ*p i)+x+(t+u θ*p j) = x + (t+u θ*(p j-p i)) by ring]

def pairTotal (p : Sites) (f : ℝ → ℝ) := pairs fun i j => f (radius p i j)
def G (p : Sites) := pairTotal p (g 0)

theorem cross_int (p : Sites) (t : ℂ) :
    Integrable (fun z => misses p 0 z * misses p t z) law := by
  simp only [misses,countMiss,sum_mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => pair_int p t i j

theorem cross_mean (p : Sites) (t : ℂ) :
    (∫ z, misses p 0 z * misses p t z ∂law) = 15*g t 0 + pairTotal p (g t) := by
  simp only [misses,countMiss,sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => pair_int p t i j]
  simp_rw [integral_finsetSum _ fun j _ => pair_int p t _ j, pair_mean]
  rw [split_pairs]
  simp [pairTotal,radius,Site]

theorem diagonal : g 0 0 = q := by
  have h := pair_mean (fun _ => 0) 0 0 0
  have hh (x : ℂ) : H x * H x = H x := by rcases H_binary x with hx|hx <;> simp [hx]
  rw [integral_prod _ (pair_int _ _ _ _)] at h
  simpa [place,hh,radius,show (∫ x, H x ∂shiftLaw) = q by simpa using mean_H 0] using h.symm

theorem factorial_mean (p : Sites) :
    (∫ z, misses p 0 z * (misses p 0 z - 1) ∂law) = G p := by
  simp only [mul_sub,mul_one]
  rw [integral_sub (cross_int _ _) (misses_int _ _),cross_mean,diagonal,mean_misses,G,mu]
  ring

def T (p : Sites) := ∫ z, max (misses p 0 z - 2) 0 ∂law

theorem tail_moments {p : Sites} (hp : Bad p) :
    S p - T p = 2 - mu ∧ G p - mu + S p ≤ 12*T p := by
  have hM := misses_int p 0
  have hS : Integrable (fun z => single (place p 0 z)) law :=
    single_int fun i => (place_cont _ _ i).measurable
  have hG : Integrable (fun z => misses p 0 z * (misses p 0 z - 1)) law := by
    simp only [mul_sub,mul_one]
    exact (cross_int _ _).sub' hM
  have hT : Integrable (fun z => max (misses p 0 z - 2) 0) law :=
    (hM.sub' (integrable_const _)).sup (integrable_const _)
  unfold S T
  constructor
  · rw [← integral_sub hS hT,← mean_misses p 0]
    have h2 : (∫ _ : Pose, (2 : ℝ) ∂law) = 2 := by simp
    rw [← h2,← integral_sub (integrable_const _) hM,h2]
    apply integral_congr_ae
    filter_upwards [upper_ae hp] with z hz
    exact (moment_pointwise (hp.place_bad 0 z).lower hz).1
  · rw [← factorial_mean,← mean_misses p 0,← integral_sub hG hM,
      ← integral_add (hG.sub' hM) hS,← integral_const_mul]
    apply integral_mono_ae ((hG.sub' hM).fun_add hS) (hT.const_mul 12)
    filter_upwards [upper_ae hp] with z hz
    obtain ⟨_,he,hle⟩ := moment_pointwise (hp.place_bad 0 z).lower hz
    exact he.trans_le hle

/-- Inequality (1). -/
theorem moment {p : Sites} (hp : Bad p) :
    2 - mu ≤ 11/12*S p + (mu-G p)/12 := by
  obtain ⟨he,hle⟩ := tail_moments hp
  linarith

/-- Inequality (2), retaining all diagonal terms. -/
theorem excess_pair {p : Sites} (hp : Bad p) (t : ℂ) :
    0 ≤ 15*g t 0 + pairTotal p (g t) - 2*mu + 1 := by
  have h : 0 ≤ ∫ z, (misses p 0 z - 1) * (misses p t z - 1) ∂law :=
    integral_nonneg fun z => mul_nonneg (sub_nonneg.mpr (hp.place_bad _ z).lower)
      (sub_nonneg.mpr (hp.place_bad _ z).lower)
  simp only [sub_mul,mul_sub,mul_one,one_mul] at h
  rw [integral_sub ((cross_int _ _).sub' (misses_int _ _))
      ((misses_int _ _).sub' (integrable_const _)),integral_sub (cross_int _ _) (misses_int _ _),
    integral_sub (misses_int _ _) (integrable_const _),cross_mean,mean_misses,mean_misses] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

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

/-- Inequality (3). The real projection of u θ * z is the dot
product with the unit vector of angle -θ. -/
theorem wave_positive (p : Sites) (f : ℝ) :
    0 ≤ 1/14 + pairTotal p (fun r => wave (f*r)) / 210 := by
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

theorem tangent {z : ℂ} (hz : z ∈ sector) (a : Motion) :
    dist (swapXY z) (moved a (timeAt z) zeroNode) = 1 ∧ ¬Served a (timeAt z) (swapXY z) := by
  have hy := ((sector_iff _).mp hz).1
  have hc := chord_facts hy
  have ht := time_mem hz
  have he : dist (swapXY z) (moved a (timeAt z) zeroNode) = 1 := by
    rw [origin,dist_eq_norm,Complex.norm_def,Complex.normSq_apply]
    simp only [swapXY,Complex.sub_re,Complex.sub_im, timeAt, sub_sub_cancel,sub_zero,
      ← sq,hc.1,Real.sqrt_one]
  refine ⟨he,?_⟩
  rintro ⟨w,hw⟩
  by_cases h : w = zeroNode
  · rw [h,he] at hw; exact lt_irrefl _ hw
  have hs := clearance a ⟨ht.1,lt_of_le_of_lt (ht.2.trans hc.2.2.2.2.1) hc.2.2.2.2.2⟩ h
  rw [← dist_eq_norm] at hs
  nlinarith [dist_triangle_left (moved a (timeAt z) zeroNode) (moved a (timeAt z) w)
    (swapXY z), dist_nonneg (x := moved a (timeAt z) zeroNode) (y := moved a (timeAt z) w)]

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

/-! ## The policy in weights.txt

Columns are numbered from zero. Column 14 is the count bound. Each
of the 196 rows has at most two nonzero entries, stored as a convex
combination with the first numerator in millionths. -/

def twentieth (n : Fin 21) : ℝ := (n.val : ℝ)/20

theorem twentieth_mem (n : Fin 21) : twentieth n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (n.val : ℝ) ≤ 20 := by exact_mod_cast (show n.val ≤ 20 by omega)
  unfold twentieth
  exact ⟨by positivity,by linarith⟩

def motion (i j : Fin 21) : Option Motion :=
  some ⟨twentieth i,twentieth j,twentieth_mem _,twentieth_mem _⟩

def action : Fin 15 → Option Motion :=
  ![motion 0 0, motion 2 2, motion 5 5, motion 8 8, motion 12 12, motion 20 20,
    motion 0 5, motion 5 0, motion 0 10, motion 10 0, motion 0 20, motion 20 0,
    motion 4 12, motion 12 4, none]

structure Blend where
  left : Fin 15
  right : Fin 15
  weight : ℝ
  unit : weight ∈ Set.Icc (0 : ℝ) 1

def useOne (i : Fin 15) : Blend := ⟨i,i,1,by simp⟩

def mix (i j : Fin 15) (n : Fin 1000001) : Blend :=
  ⟨i,j,(n.val : ℝ)/1000000,by
    have hn : (n.val : ℝ) ≤ 1000000 := by exact_mod_cast (show n.val ≤ 1000000 by omega)
    exact ⟨by positivity,by linarith⟩⟩

def policy : Fin 14 → Fin 14 → Blend :=
  ![![useOne 5, useOne 5, useOne 5, useOne 4, useOne 4, useOne 4, useOne 4,
      mix 3 4 988892, useOne 3, useOne 3, useOne 14, useOne 14, useOne 14, useOne 14],
    ![useOne 5, useOne 5, useOne 5, useOne 5, useOne 4, useOne 4, useOne 4,
      useOne 4, useOne 4, useOne 3, useOne 3, useOne 3, useOne 14, useOne 14],
    ![useOne 8, mix 8 10 524006, mix 8 10 759368, mix 8 10 846313, useOne 8, useOne 8, useOne 10,
      useOne 10, useOne 10, useOne 8, useOne 8, useOne 8, useOne 8, mix 8 14 84008],
    ![useOne 8, useOne 8, useOne 8, useOne 8, useOne 8, useOne 8, useOne 8,
      useOne 12, mix 8 12 338182, useOne 12, mix 8 12 409489, useOne 8, useOne 8, useOne 8],
    ![useOne 8, useOne 8, useOne 8, useOne 8, useOne 8, useOne 8, useOne 8,
      mix 4 8 928246, useOne 4, useOne 4, useOne 4, useOne 4, useOne 4, useOne 4],
    ![useOne 6, useOne 6, useOne 6, useOne 6, useOne 6, useOne 6, useOne 6,
      useOne 6, useOne 6, mix 6 8 812325, mix 6 8 921282, useOne 8, useOne 8, mix 4 8 572082],
    fun _ => useOne 6,
    fun _ => useOne 0,
    fun _ => useOne 0,
    fun _ => useOne 0,
    fun _ => useOne 0,
    fun _ => useOne 0,
    fun _ => useOne 1,
    fun _ => useOne 10]

def bin (x : ℝ) : Fin 14 := ⟨min ⌊14*x⌋₊ 13,by omega⟩

def square (z : ℂ) : Fin 14 × Fin 14 := (bin (2*z.re),bin (timeAt z / widthAt z.re))

def charge (a : Option Motion) (z x : ℂ) : ℝ :=
  match a with
  | none => 1/14 - H x/11
  | some m => if H x = 0 ∧ ¬Served m (timeAt z) (swapXY x) then 1 else 0

def cost (b : Blend) (z x : ℂ) :=
  b.weight * charge (action b.left) z x + (1-b.weight) * charge (action b.right) z x

def payoff (z x : ℂ) := cost (policy (square z).1 (square z).2) z x

theorem bin_meas : Measurable bin := by
  let k : ℕ → Fin 14 := fun n => ⟨min n 13,by omega⟩
  exact (measurable_of_countable k).comp (Nat.floor_mono.measurable.comp
    (show Measurable (fun x : ℝ => 14*x) by fun_prop))

theorem square_meas : Measurable square := by
  refine (bin_meas.comp ?_).prodMk (bin_meas.comp ?_)
  · fun_prop
  · unfold timeAt widthAt edge chord; fun_prop

theorem charge_meas (a : Option Motion) : Measurable fun p : ℂ × ℂ => charge a p.1 p.2 := by
  cases a with
  | none => exact measurable_const.sub ((H_meas.comp measurable_snd).div_const _)
  | some m =>
    have hs : MeasurableSet {p : ℂ × ℂ | Served m (timeAt p.1) (swapXY p.2)} := by
      unfold Served
      rw [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro k
      apply measurableSet_lt _ measurable_const
      have hc := swap_iso.continuous
      unfold moved timeAt chord
      fun_prop
    exact Measurable.ite ((measurableSet_eq_fun (H_meas.comp measurable_snd)
      measurable_const).inter hs.compl) measurable_const measurable_const

theorem cost_meas (b : Blend) : Measurable fun p : ℂ × ℂ => cost b p.1 p.2 := by
  unfold cost
  exact (measurable_const.mul (charge_meas (action b.left))).add
    (measurable_const.mul (charge_meas (action b.right)))

theorem lookup_meas {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (k : X → ι) (hk : Measurable k) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun x => f (k x) x := by
  have h : Measurable fun p : X × ι => f p.2 p.1 := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hk)

theorem payoff_meas : Measurable fun p : ℂ × ℂ => payoff p.1 p.2 :=
  lookup_meas (fun p : ℂ × ℂ => square p.1) (square_meas.comp measurable_fst)
    (fun k p => cost (policy k.1 k.2) p.1 p.2) (fun k => cost_meas (policy k.1 k.2))

theorem charge_bound (a : Option Motion) (z x : ℂ) : ‖charge a z x‖ ≤ 1 := by
  cases a with
  | none =>
    rw [charge,Real.norm_eq_abs,abs_le]
    rcases H_binary x with h|h <;> rw [h] <;> norm_num
  | some m => rw [charge]; split <;> simp

theorem payoff_bound (z x : ℂ) : ‖payoff z x‖ ≤ 1 := by
  let b := policy (square z).1 (square z).2
  change ‖cost b z x‖ ≤ 1
  unfold cost
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg b.unit.1,Real.norm_of_nonneg (sub_nonneg.mpr b.unit.2)]
  linarith [mul_le_of_le_one_right b.unit.1 (charge_bound (action b.left) z x),
    mul_le_of_le_one_right (sub_nonneg.mpr b.unit.2) (charge_bound (action b.right) z x)]

/-! ## The repair union bound -/

theorem repair_failure {p : Sites} (hp : Bad p) (i : Site) (hz : p i ∈ sector)
    (a : Motion) : ∃ j ∈ univ.erase i, ¬Served a (timeAt (p i)) (swapXY (p j)) := by
  by_contra! h
  obtain ⟨_,_,_,hc⟩ := strict_repair a (fun j => swapXY (p j)) i
    ((sector_iff _).mp hz).1 (time_mem hz)
    (by simp [swapXY,timeAt]) (fun j hj => h _ (mem_erase.mpr ⟨hj,mem_univ _⟩))
  exact hp.swap hc.coverable

theorem charge_row {p : Sites} (hp : Bad p) (i : Site) (hz : p i ∈ sector)
    (hm : countMiss p ≤ 12) (a : Option Motion) :
    row p i ≤ ∑ j ∈ univ.erase i, charge a (p i) (p j) := by
  have hi : H (p i) = 1 := by rw [H_eq,ite_eq_left (show 1 ≤ d (p i) from hz.1.2)]
  have he : (∑ j ∈ univ.erase i, H (p j)) + 1 = countMiss p := by
    simpa only [hi,countMiss] using sum_erase_add univ (fun j => H (p j)) (mem_univ i)
  rw [row,hi,one_mul,single]
  cases a with
  | none =>
    have hn : (univ.erase i).card = 14 := by simp [card_erase_of_mem,Site]
    simp only [charge,sum_sub_distrib,← sum_div,sum_const,hn,nsmul_eq_mul,Nat.cast_ofNat]
    split <;> linarith
  | some m =>
    have hnn (j : Site) (_ : j ∈ univ.erase i) : 0 ≤ charge (some m) (p i) (p j) := by
      rw [charge]; split <;> norm_num
    split
    · rename_i hs
      obtain ⟨j,hj,hl⟩ := repair_failure hp i hz m
      have hb := single_le_sum (f := fun k => H (p k)) (fun k _ => H_nonneg _) hj
      have hzero : H (p j) = 0 := by linarith [H_nonneg (p j)]
      apply le_trans _ (single_le_sum hnn hj)
      rw [charge,ite_eq_left ⟨hzero,hl⟩]
    · exact sum_nonneg hnn

theorem policy_row {p : Sites} (hp : Bad p) (i : Site) (hz : p i ∈ sector)
    (hm : countMiss p ≤ 12) :
    row p i ≤ ∑ j ∈ univ.erase i, payoff (p i) (p j) := by
  let b := policy (square (p i)).1 (square (p i)).2
  change row p i ≤ ∑ j ∈ univ.erase i, cost b (p i) (p j)
  simp only [cost,sum_add_distrib,← mul_sum]
  have hl := mul_le_mul_of_nonneg_left (charge_row hp i hz hm (action b.left)) b.unit.1
  have hr := mul_le_mul_of_nonneg_left (charge_row hp i hz hm (action b.right))
    (sub_nonneg.mpr b.unit.2)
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

theorem recenter (p : Sites) (i : Site) (θ : ℝ) :
    (∫ x, row (place p 0 (θ,x)) i ∂torus) =
      ∫ x, row (pivot p i (θ,x)) i ∂inHoles := by
  rw [transport (-(u θ*p i)) (fun l x => row_congr i (by
    intro j; simp only [place,add_assoc,d_add]))]
  unfold inHoles holes
  rw [← setIntegral_indicator D_meas]
  apply integral_congr_ae
  filter_upwards with x
  have he : place p 0 (θ,-(u θ*p i)+x) = pivot p i (θ,x) := by
    funext j; simp only [place,pivot]; ring
  rw [he]
  by_cases h : x ∈ DiskCover.Loss.Geometry.D
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h,row,pivot_self]
    simp only [H,mark_val,h,ite_false,zero_mul]

theorem mean_row (p : Sites) (i : Site) :
    (∫ z, row (place p 0 z) i ∂law) =
      (∫ x, singletonMean p i x ∂inHoles) / area := by
  have h : Integrable (fun z => row (place p 0 z) i) law :=
    row_int (fun j => (place_cont p 0 j).measurable) _
  rw [integral_prod _ h]
  simp_rw [shiftLaw_integral,recenter]
  rw [integral_div]
  exact congrArg (· / area) ((integral_prod _ (pivot_int p i inHoles)).symm.trans
    (integral_prod_symm _ (pivot_int p i inHoles)))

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

/-! ## Radial cost of a failed repair

The direction is uniform in the original coordinates. Swapping the
axes in both arguments of the final hit test expresses the same trial
in the coordinates of the motion. -/

def directionCost (r : ℝ) (x : ℂ) := ∫ θ, payoff x (x + r • u θ) ∂rot
def sectorCost (r : ℝ) := ∫ x, directionCost r x ∂inSector
def D (r : ℝ) := (385/2) * (12/area) * sectorCost r

theorem payoff_int (v : ℂ) :
    Integrable (fun z : Pose => payoff z.2 (z.2 + u z.1 * v)) (rot.prod inSector) := by
  have hm : Measurable fun z : Pose => (z.2,z.2+u z.1*v) :=
    measurable_snd.prodMk (measurable_snd.add
      ((u_cont.measurable.comp measurable_fst).mul measurable_const))
  exact Integrable.of_bound (payoff_meas.comp hm).aestronglyMeasurable
    1 (Eventually.of_forall fun _ => payoff_bound _ _)

theorem sector_cost_mean (v : ℂ) :
    (∫ z : Pose, payoff z.2 (z.2 + u z.1 * v) ∂rot.prod inSector) = sectorCost ‖v‖ := by
  rw [integral_prod_symm _ (payoff_int v)]
  apply integral_congr_ae
  filter_upwards with x
  exact shift_mean (fun y => payoff x (x+y)) v

theorem sector_cost_formula (r : ℝ) :
    D r = (385/2)*(12/area) *
      ∫ y in Set.Icc (0 : ℝ) (1/2), widthAt y *
        ∫ s in Set.Icc (0 : ℝ) 1, directionCost r (point y s) := by
  have hm : Measurable fun z : Pose => (z.2,z.2 + r • u z.1) :=
    by have := u_cont; fun_prop
  have hi : Integrable (fun z : Pose => payoff z.2 (z.2 + r • u z.1)) (rot.prod inSector) :=
    Integrable.of_bound (payoff_meas.comp hm).aestronglyMeasurable
      1 (Eventually.of_forall fun _ => payoff_bound _ _)
  rw [D,sectorCost,sector_integral (f := directionCost r) hi.integral_prod_right]

theorem sector_mass : (12/area) * (∫ _ : ℂ, (1 : ℝ) ∂inSector) = q := by
  have hf := fold_integral (f := fun _ => (1 : ℝ)) (integrable_const _) (fun _ => rfl)
  have ha : (∫ _ : ℂ, (1 : ℝ) ∂inHoles) = area - π := by
    unfold inHoles holes
    rw [← setIntegral_indicator D_meas]
    have h := hole_area 0
    rw [transport 0 (fun g x => by simp only [hole,sub_zero,mark_val,
      DiskCover.Loss.Geometry.D,Set.mem_ofPred_eq,d_add])] at h
    simpa only [zero_add,hole,sub_zero,mark,area] using h
  rw [q]
  have := area_pos
  field_simp
  linarith only [hf,ha]

theorem sector_row {p : Sites} (hp : Bad p) (i : Site) :
    (∫ x, singletonMean p i x ∂inSector) ≤ ∑ j ∈ univ.erase i, sectorCost (radius p i j) := by
  unfold singletonMean
  rw [← integral_prod_symm _ (pivot_int p i inSector)]
  unfold radius
  simp_rw [← sector_cost_mean]
  rw [← integral_finsetSum _ fun j _ => payoff_int (p j-p i)]
  refine integral_mono_ae (pivot_int p i inSector)
    (integrable_finsetSum _ fun j _ => payoff_int (p j-p i)) ?_
  have upper : ∀ᵐ z ∂rot.prod inSector, countMiss (pivot p i z) ≤ 12 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (count_meas fun j => (pivot_cont p i j).measurable) measurable_const)).mpr ?_
    filter_upwards with θ
    have hb : Bad (fun j => u θ*(p j-p i)) := by
      simp only [sub_eq_neg_add]; exact (hp.add (-p i)).rotate θ
    exact ae_restrict_of_ae hb.upper
  have hz : ∀ᵐ z ∂rot.prod inSector, z.2 ∈ sector :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd sector_meas)).mpr
      (Eventually.of_forall fun _ => ae_restrict_mem sector_meas)
  filter_upwards [upper,hz] with z hu hx
  have hb := policy_row (hp.pivot_bad i z) i (by rw [pivot_self]; exact hx) hu
  rw [pivot_self] at hb
  exact hb

theorem row_bound {p : Sites} (hp : Bad p) (i : Site) :
    11/12 * (∫ z, row (place p 0 z) i ∂law) ≤
      (∑ j ∈ univ.erase i, D (radius p i j)) / 210 := by
  have h₁ := sector_row hp i
  have h₂ := sector_row hp.mirror_bad i
  have he (j : Site) : radius (mirror p) i j = radius p i j := by
    simp only [radius,mirror,← map_sub,Complex.norm_conj]
  simp_rw [he] at h₂
  rw [mean_row,fold_integral (f := singletonMean p i) (pivot_int p i inHoles).integral_prod_right
    (singleton_turn p i)]
  simp only [singleton_conj,D,← mul_sum]
  have := area_pos
  field_simp
  linarith only [h₁,h₂]

theorem singleton_bound {p : Sites} (hp : Bad p) :
    11/12*S p ≤ pairTotal p D / 210 := by
  have hr (i : Site) (_ : i ∈ univ) : Integrable (fun z => row (place p 0 z) i) law :=
    row_int (fun j => (place_cont p 0 j).measurable) _
  unfold S pairTotal pairs
  simp_rw [← row_sum]
  rw [integral_finsetSum _ hr,mul_sum,sum_div]
  exact sum_le_sum fun i _ => row_bound hp i

/-! ## Identification with the directional fractions of Section 2 -/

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

def hitFraction (x : ℂ) (r : ℝ) :=
  ∫ θ, 1 - H (swapXY (trial x r θ)) ∂rot

def lossFraction (a : Motion) (x : ℂ) (r : ℝ) :=
  ∫ θ, (if Served a 0 (trial x r θ) ∧ ¬ Served a (timeAt x) (trial x r θ)
    then (1 : ℝ) else 0) ∂rot

def fraction (a : Option Motion) (x : ℂ) (r : ℝ) :=
  match a with
  | none => 1/14 - (1-hitFraction x r)/11
  | some m => lossFraction m x r

theorem fraction_eq (a : Option Motion) (x : ℂ) (r : ℝ) :
    (∫ θ, charge a x (x+r • u θ) ∂rot) = fraction a x r := by
  rw [swap_mean (charge a x)]
  cases a with
  | some m =>
    rw [fraction,lossFraction]
    apply integral_congr_ae
    filter_upwards with θ
    simp only [charge,initial_hit m]
    rfl
  | none =>
    have hm : Measurable fun θ => swapXY (trial x r θ) :=
      swap_iso.continuous.measurable.comp (by unfold trial; have := u_cont; fun_prop)
    have hi : Integrable (fun θ => H (swapXY (trial x r θ))) rot :=
      Integrable.of_bound (H_meas.comp hm).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => H_le _)
    simp only [charge,fraction,hitFraction,integral_sub (integrable_const _) hi,
      integral_sub (integrable_const _) (hi.div_const _),integral_div,integral_const,
      probReal_univ,one_smul]
    ring

def blendFraction (b : Blend) (x : ℂ) (r : ℝ) :=
  b.weight * fraction (action b.left) x r + (1-b.weight) * fraction (action b.right) x r

theorem direction_eq (r : ℝ) (x : ℂ) :
    directionCost r x = blendFraction (policy (square x).1 (square x).2) x r := by
  have hm : Measurable (fun θ => (x,x + r • u θ)) := by have := u_cont; fun_prop
  have hi (a : Option Motion) : Integrable (fun θ => charge a x (x + r • u θ)) rot :=
    Integrable.of_bound ((charge_meas a).comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => charge_bound _ _ _)
  let b := policy (square x).1 (square x).2
  change (∫ θ, cost b x (x + r • u θ) ∂rot) = blendFraction b x r
  unfold cost blendFraction
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul,fraction_eq,fraction_eq]

/-- The integration variables are v = 2 y and s, both in the unit interval.
The factor w vanishes on the collapsed edge, so no division by w is needed there. -/
theorem D_formula (r : ℝ) : D r = 385/2 *
    ∫ v in Set.Icc (0 : ℝ) 1, √3 * widthAt (v/2) *
      ∫ s in Set.Icc (0 : ℝ) 1,
        blendFraction (policy (bin v) (bin s)) (point (v/2) s) r := by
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
    _ = 385/2 * ∫ v in Set.Icc (0 : ℝ) 1, √3 * f (v/2) := by
      rw [integral_const_mul,scale]
      have h : 12/area = √3 * 2 := by
        rw [area,div_eq_iff (by positivity)]; nlinarith [root_sq]
      rw [h]
      unfold f
      ring
    _ = _ := by
      apply congrArg (fun t : ℝ => 385/2 * t)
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


/-! ## The two nonnegative corrections

These are the first five and the next seven rows of weights.txt. -/

def shifts : Fin 5 → ℕ × ℕ × ℕ :=
  ![(25,0,95549), (28,9,36778), (28,10,272256), (29,10,170967), (30,10,20276)]

def waves : Fin 7 → ℕ × ℕ :=
  ![(52,276914), (53,44388), (83,200795), (113,692068), (147,55817), (148,236696), (173,1298)]

def offset (k : Fin 5) : ℂ := ⟨(shifts k).1/30,(shifts k).2.1/(30*√3)⟩
def frequency (k : Fin 7) : ℝ := (waves k).1/10
def alpha (k : Fin 5) : ℝ := (shifts k).2.2/1000000
def beta (k : Fin 7) : ℝ := (waves k).2/1000000

def translationTerm (t : ℂ) (r : ℝ) := 15*g t 0 + 210*g t r - 2*mu + 1
def waveTerm (f r : ℝ) := 1/14 + wave (f*r)

def R (r : ℝ) :=
  (mu - 210*g 0 r)/12 +
    (∑ k, alpha k * translationTerm (offset k) r) +
    ∑ k, beta k * waveTerm (frequency k) r

def avg (p : Sites) (f : ℝ → ℝ) := pairTotal p f / 210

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
    exact congrArg (· / (210 : ℝ)) (sum_congr rfl fun i _ => sum_comm)
  rw [h]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

theorem translation_avg {p : Sites} (hp : Bad p) (t : ℂ) :
    0 ≤ avg p (translationTerm t) := by
  rw [show translationTerm t = fun r => (15*g t 0 - 2*mu + 1) + 210*g t r by
    funext r; unfold translationTerm; ring,avg_affine,avg]
  linarith only [excess_pair hp t]

theorem wave_avg (p : Sites) (f : ℝ) : 0 ≤ avg p (waveTerm f) := by
  rw [show waveTerm f = fun r => 1/14 + 1*wave (f*r) by funext r; simp [waveTerm],
    avg_affine p _ _ (fun r => wave (f*r)),one_mul]
  exact wave_positive p f

theorem radial_bound {p : Sites} (hp : Bad p) : 2 - mu ≤ 11/12*S p + avg p R := by
  have ht := avg_weighted p alpha (fun k => translationTerm (offset k))
    (fun k => by unfold alpha; positivity) (fun _ => translation_avg hp _)
  have hw := avg_weighted p beta (fun k => waveTerm (frequency k))
    (fun k => by unfold beta; positivity) (fun _ => wave_avg p _)
  have h : avg p (fun r => (mu - 210*g 0 r)/12) = (mu-G p)/12 := by
    rw [show (fun r => (mu - 210*g 0 r)/12) = fun r => mu/12 + (-210/12)*g 0 r by
      funext r; ring,avg_affine,avg,G]
    ring
  unfold R
  rw [avg_add,avg_add,h]
  linarith only [moment hp,ht,hw]

/-- Inequality (4). Every bad indexed family forces a lower bound
on the ordered-pair average, with repetitions allowed. -/
theorem obstruction {p : Sites} (hp : Bad p) :
    2 - 15*q ≤ avg p (fun r => D r + R r) := by
  rw [avg_add]
  exact (radial_bound hp).trans (add_le_add (singleton_bound hp) le_rfl)

theorem avg_le {p : Sites} (hd : ∀ i j, dist (p i) (p j) ≤ 56)
    {f : ℝ → ℝ} {c : ℝ} (hf : ∀ r ∈ Set.Icc (0 : ℝ) 56, f r < c) :
    avg p f ≤ c := by
  rw [avg,div_le_iff₀ (by norm_num : (0 : ℝ) < 210),mul_comm,← pairs_const]
  unfold pairTotal pairs
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hf (radius p i j)
    ⟨norm_nonneg _,by rw [radius,← dist_eq_norm]; exact hd j i⟩).le

end Fifteen

/-- All geometric and probabilistic reductions are internal. The only
external input is the pair of numerical estimates from Section 3. -/
theorem fifteen_coverable
    (H_cert : (∀ r ∈ Set.Icc (0 : ℝ) 56, Fifteen.D r + Fifteen.R r < 59/100) ∧
      603495/1000000 < 2 - 15*Fifteen.q) : DiskCover.Universal 15 := by
  intro s hs
  by_contra bad
  obtain ⟨t,ht,hm⟩ := exists_minimalBad_subset bad
  obtain ⟨p,hp,hd⟩ := Fifteen.pad hm ((card_le_card ht).trans hs)
  have h := (Fifteen.obstruction hp).trans (Fifteen.avg_le hd H_cert.1)
  linarith only [h,H_cert.2]

#print axioms fifteen_coverable
