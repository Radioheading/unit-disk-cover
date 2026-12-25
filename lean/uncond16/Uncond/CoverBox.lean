import Uncond.CoverDom
import Uncond.CoverArc

/-!
# Soundness of the bound for one node on one box

`costOf_sound`: whatever the floating point hints are, the pair returned by `costOf` bounds
the loss of the node on the box for all radii of the interval.
-/

open scoped Real
open Sixteen DiskCover DiskCover.Area DiskCover.Loss.Geometry
namespace Cert

/-! ## The two notions of node loss agree -/

open scoped Classical in
theorem loss_arc (m : Motion) (i : Node) (v s d : ℝ) :
    nodeLoss m i v s d = Arc.nodeLoss m (point (v/2) s) d i := by
  unfold nodeLoss Arc.nodeLoss Arc.share Sixteen.lost
  congr 1; funext θ
  have e := Arc.trial_dist m 0 (point (v/2) s) d θ i
  by_cases h : dist (trial (point (v/2) s) d θ) (moved m 0 i) < 1 ∧
      ¬ Served m (tau m (point (v/2) s)) (trial (point (v/2) s) d θ)
  · rw [ite_eq_left h, ite_eq_left (by beta_reduce; rwa [← e])]
  · rw [ite_eq_right h, ite_eq_right (by beta_reduce; rwa [← e])]

/-! ## Centres are at distance at least 1 from the site -/

theorem far_start {x : ℂ} (hx : x ∈ sector) (m : Motion) (i : Node) : 1 ≤ ‖Arc.relative m 0 x i‖ := by
  have hm : swapXY (moved m 0 i) ∈ lattice := (lattice_swap m _).mpr ⟨i,rfl⟩
  have h1 : 1 ≤ d x := hx.1.2
  refine (h1.trans (d_le x ⟨_,hm⟩)).trans_eq ?_
  rw [← dist_eq_norm, ← swap_iso.dist_eq, Arc.relative, ← dist_eq_norm, dist_comm]
  rfl

theorem far_contact {x : ℂ} (hx : x ∈ sector) (m : Motion) (i : Node) :
    1 ≤ ‖Arc.relative m (tau m x) x i‖ := by
  obtain ⟨h0, h1, h2, -⟩ := contact hx m
  have hn : ‖swapXY x - tau m x • originV m‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, h2, one_pow]
  by_cases hi : i = zeroNode
  · rw [hi, Arc.relative, origin, norm_sub_rev, hn]
  · have hc := clearance m ⟨h0, h1.le⟩ (Ne.symm hi)
    have hc' : 2 ≤ ‖moved m (tau m x) i - moved m (tau m x) zeroNode‖ := by
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; linarith
    have ht := norm_add_le (moved m (tau m x) i - swapXY x) (swapXY x - moved m (tau m x) zeroNode)
    rw [sub_add_sub_cancel, origin m (tau m x), hn, ← origin m (tau m x)] at ht
    unfold Arc.relative
    linarith

theorem cos_nn {ρ r X Y : ℝ} {z : ℂ} (hz : z = ⟨X,Y⟩) (h : 1 ≤ ‖z‖) (hρ : 0 < ρ) (he : ρ^2 = X^2 + Y^2)
    (hr : 0 < r) : 1 ≤ ρ ∧ ‖z‖ = ρ ∧ 0 ≤ Arc.cosAt ρ r := by
  have hn : ‖z‖ = ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, Complex.sq_norm, Complex.normSq_apply, he, hz]; ring
  rw [hn] at h
  refine ⟨h, hn, ?_⟩
  unfold Arc.cosAt
  apply div_nonneg _ (by positivity)
  nlinarith [sq_nonneg r]

/-! ## Coordinates of the centres -/

theorem before_sound {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hD : DomOk m D Y t d y s z) (i : Node) :
    ∃ X Z, Arc.relative m 0 (point Y t) i = ⟨X,Z⟩ ∧
      (before D i.val.1 i.val.2).zx.Has y s z X ∧ (before D i.val.1 i.val.2).zy.Has y s z Z := by
  refine ⟨_, _, Arc.relative_coords m 0 (point Y t) i, ?_, ?_⟩
  · have := hD.hx.neg.addB (dom_rt3.scale i.val.1)
    convert this using 1
    · rfl
    · simp only [point]; ring
  · have := hD.hy.neg.addOne i.val.2
    convert this using 1
    · rfl
    · simp only [point]; ring

theorem after_sound (h : ℕ) {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hb : InBox y s z)
    (hD : DomOk m D Y t d y s z) (i : Node) :
    ∃ X Z, Arc.relative m (tau m (point Y t)) (point Y t) i = ⟨X,Z⟩ ∧
      (after D i.val.1 i.val.2 (vel ((velT h).getD m.val #[]) i.val.1 i.val.2)).zx.Has y s z X ∧
      (after D i.val.1 i.val.2 (vel ((velT h).getD m.val #[]) i.val.1 i.val.2)).zy.Has y s z Z := by
  rw [vel_eq]
  refine ⟨_, _, Arc.relative_coords m _ (point Y t) i, ?_, ?_⟩
  all_goals rw [Arc.velocity_coords]
  all_goals generalize proj (fields m).1 (label ((i.val.1+i.val.2)/2) ((i.val.1-i.val.2)/2)) = p
  all_goals generalize proj (fields m).2 (label ((i.val.1+i.val.2)/2) ((i.val.1-i.val.2)/2)) = q
  · have := (hD.hx.neg.addB (dom_rt3.scale i.val.1)).add
      (hD.ht.mulB hb (Ball.has_rat (p + q) (q := 1440) (by norm_num)))
    unfold after
    convert this using 1
    simp only [point]; push_cast; ring
  · have := (hD.hy.neg.addOne i.val.2).add
      (hD.ht.mulB hb ((dom_rt3.scale (p - q)).divN (n := 1440) (by norm_num)))
    unfold after
    convert this using 1
    simp only [point]; push_cast; ring

/-! ## The covered arc of one moved disk -/

theorem target_sound (h : ℕ) {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hb : InBox y s z) (hd : 0 < d)
    (hx : point Y t ∈ sector) (hD : DomOk m D Y t d y s z) {H : HArc} {p q : AF} {w : Float}
    (ht : target (buildAngles h) D H ((velT h).getD m.val #[]) = some (p, q, w)) :
    ∃ P : Arc.ArcData, P.Ok m (point Y t) d ∧ p.Has y s z P.pair.1 ∧ q.Has y s z P.pair.2 := by
  unfold target at ht
  split at ht
  · cases ht
  rename_i hp
  dsimp only at ht
  split at ht
  swap; · cases ht
  rename_i f u c hf hc
  split at ht
  swap; · cases ht
  rename_i R hR
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, -⟩ := ht
  have hi : Even (H.i + H.j) := by rw [Int.even_iff]; omega
  obtain ⟨X, Z, he, hX, hZ⟩ := after_sound h hb hD ⟨(H.i, H.j), hi⟩
  obtain ⟨hfr, hF⟩ := phase_sound h hb hX hZ hf
  obtain ⟨ρ, hρ, hq, -, hC⟩ := cosine_sound hb hX hZ hd hD.hd hD.hi hc
  obtain ⟨-, -, hnn⟩ := cos_nn he (far_contact hx m _) hρ hq hd
  obtain ⟨αl, αh, v, h1, h2, h3, h4, h5, h6, h7⟩ := secant_sound h hb hC hnn hR
  exact ⟨⟨⟨(H.i, H.j), hi⟩, X, Z, ρ, _, αl, αh, v⟩,
    ⟨he, hρ, hq, hfr, h1, h2, h3, h4, h5, h6⟩, hF.sub h7, hF.add h7⟩

theorem mapM_forall {α β : Type} {f : α → Option β} {l : List α} {t : List β}
    (h : l.mapM f = some t) : ∀ x ∈ t, ∃ a, f a = some x := by
  induction l generalizing t with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, u, hu, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, hb⟩
    · exact ih hu x hx

/-! ## Gaps as positive parts of affine forms -/

/-- The upper end of an affine form, divided by a constant. -/
noncomputable def upF (K : ℝ) (a : AF) (x y z : ℝ) : ℝ :=
  max 0 ((a.c + a.e)/K + a.y/K * x + a.s/K * y + a.d/K * z)

noncomputable def gapF (K : ℝ) (E : List AF) (x y z : ℝ) : ℝ := (E.map fun a => upF K a x y z).sum

theorem gapF_corner (K : ℝ) (E : List AF) : CornerBound (gapF K E) :=
  CornerBound.list E fun _ => CornerBound.pos _ _ _ _

theorem upF_ge {K : ℝ} (hK : 0 < K) {a : AF} {x y z u : ℝ} (h : a.Has x y z u) : max 0 u ≤ upF (K * S) a x y z * K := by
  have h1 := (abs_le.mp h).2
  unfold AF.lin at h1
  have hS := S_pos
  have e : ((a.c + a.e)/(K * S) + a.y/(K * S) * x + a.s/(K * S) * y + a.d/(K * S) * z) * K =
      (a.c + a.e + a.y * x + a.s * y + a.d * z)/S := by field_simp
  unfold upF
  rw [max_mul_of_nonneg _ _ hK.le, zero_mul, e]
  apply max_le_max le_rfl
  rw [le_div_iff₀ hS]; linarith

theorem gaps_sound {K : ℝ} (hK : 0 < K) {x y z : ℝ} {L : List (ℝ × ℝ)} {T : List (AF × AF)}
    (h : List.Forall₂ (fun (p : ℝ × ℝ) (t : AF × AF) => t.1.Has x y z p.1 ∧ t.2.Has x y z p.2) L T)
    {u w : AF} {l r : ℝ} (hu : u.Has x y z l) (hw : w.Has x y z r) :
    Arc.chain l L r ≤ gapF (K * S) (gaps u T w) x y z * K := by
  induction h generalizing u l with
  | nil =>
    simp only [Arc.chain, gaps, gapF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact upF_ge hK (hw.sub hu)
  | cons h _ ih =>
    simp only [Arc.chain, gaps, gapF, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (upF_ge hK (h.1.sub hu)) (ih h.2)

/-- Sign of a corner. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem cpos_eq {K : ℝ} (hK : 0 < K) (a : AF) (x y z : Bool) :
    upF K a (sgn x) (sgn y) (sgn z) = cpos a x y z / K := by
  unfold upF cpos AF.corner sgn
  rw [pos_cast, ← max_div_div_right hK.le, zero_div]
  congr 1
  cases x <;> cases y <;> cases z <;> (simp only [reduceIte, Bool.false_eq_true]; push_cast; ring)

theorem fold_eq {K : ℝ} (hK : 0 < K) (E : List AF) (x y z : Bool) :
    gapF K E (sgn x) (sgn y) (sgn z) = ((E.foldl (fun t a => t + cpos a x y z) 0 : ℤ) : ℝ) / K := by
  have : ∀ n : ℤ, (n:ℝ)/K + gapF K E (sgn x) (sgn y) (sgn z) =
      ((E.foldl (fun t a => t + cpos a x y z) n : ℤ) : ℝ) / K := by
    induction E with
    | nil => intro n; simp [gapF]
    | cons a E ih =>
      intro n
      rw [List.foldl_cons, ← ih, gapF, List.map_cons, List.sum_cons, cpos_eq hK, ← gapF]
      push_cast; ring
  simpa using this 0

theorem gapF_nn {K : ℝ} (E : List AF) (x y z : ℝ) : 0 ≤ gapF K E x y z := (gapF_corner K E).nn x y z

theorem face_sum {K L R : ℝ} (hK : 0 < K) {D : Dom} (hl : (2 * (L * S) + R * S)/12 ≤ D.wl)
    (hh : (L * S + 2 * (R * S))/12 ≤ D.wh) (E : List AF) (b : Bool) :
    face (gapF (K * S) E) L R (sgn b) ≤ cornerSum D E b / S^2 / K := by
  have hS := S_pos
  have hKS : 0 < K * S := mul_pos hK hS
  have e1 : gapF (K * S) E (-1) (-1) (sgn b) + gapF (K * S) E (-1) 1 (sgn b) = _ :=
    congrArg₂ (· + ·) (fold_eq hKS E false false b) (fold_eq hKS E false true b)
  have e2 : gapF (K * S) E 1 (-1) (sgn b) + gapF (K * S) E 1 1 (sgn b) = _ :=
    congrArg₂ (· + ·) (fold_eq hKS E true false b) (fold_eq hKS E true true b)
  have n1 : 0 ≤ gapF (K * S) E (-1) (-1) (sgn b) + gapF (K * S) E (-1) 1 (sgn b) :=
    add_nonneg (gapF_nn _ _ _ _) (gapF_nn _ _ _ _)
  have n2 : 0 ≤ gapF (K * S) E 1 (-1) (sgn b) + gapF (K * S) E 1 1 (sgn b) :=
    add_nonneg (gapF_nn _ _ _ _) (gapF_nn _ _ _ _)
  unfold face cornerSum
  have w1 : (2*L+R)/12 ≤ D.wl / S := by rw [le_div_iff₀ hS]; linarith
  have w2 : (L+2*R)/12 ≤ D.wh / S := by rw [le_div_iff₀ hS]; linarith
  refine (add_le_add (mul_le_mul_of_nonneg_right w1 n1) (mul_le_mul_of_nonneg_right w2 n2)).trans_eq ?_
  rw [e1, e2]
  push_cast
  field_simp

/-! ## From corner values to the pair of bounds -/

theorem boxAt_eq (a : ℤ) (k : ℕ) (x : ℝ) :
    ((a:ℝ)/(16*2^k) + (a+1)/(16*2^k))/2 + ((a+1)/(16*2^k) - a/(16*2^k))/2*x = boxAt a k x := by
  unfold boxAt; field_simp; ring

theorem pair_of_corner {m : Motion} {i : Node} {l r a b : ℤ} {k : ℕ} (hlr : l < r)
    (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) {G : ℝ → ℝ → ℝ → ℝ} (hG : CornerBound G) {L R : ℝ}
    (hL : widthAt (a/(16*2^k)/2) ≤ L) (hR : widthAt ((a+1)/(16*2^k)/2) ≤ R) {c : ℤ × ℤ}
    (h0 : face G L R (-1) ≤ c.1/S^2/(2*π)) (h1 : face G L R 1 ≤ c.2/S^2/(2*π))
    (hle : ∀ x y z d, InBox x y z → IsRad l r z d → nodeLoss m i (boxAt a k x) (boxAt b k y) d ≤ G x y z) :
    PairBound m i l r a b k c := by
  intro d hd0 hd1
  obtain ⟨z, hz, hd, e0, e1⟩ := exists_rad hlr hd0 hd1
  have hn : (0:ℝ) < 16 * 2^k := by positivity
  have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have a1 : (a:ℝ) + 1 ≤ 16 * 2^k := by exact_mod_cast ha'
  have hb := boxInt_corner (nodeLoss_good m i d) hG (v0 := a/(16*2^k)) (v1 := (a+1)/(16*2^k))
    (s0 := b/(16*2^k)) (s1 := (b+1)/(16*2^k)) (z := z) (div_nonneg a0 hn.le)
    (div_le_div_of_nonneg_right (by linarith) hn.le) ((div_le_one hn).mpr a1)
    (div_le_div_of_nonneg_right (by linarith) hn.le) hL hR hz (by
      intro x hx y hy
      rw [boxAt_eq, boxAt_eq]
      exact hle x y z d ⟨abs_le.mpr hx, abs_le.mpr hy, abs_le.mpr hz⟩ hd)
  refine hb.trans ?_
  have hz0 : 0 ≤ (1-z)/2 := by linarith [hz.2]
  have hz1 : 0 ≤ (1+z)/2 := by linarith [hz.1]
  have hm := add_le_add (mul_le_mul_of_nonneg_left h0 hz0) (mul_le_mul_of_nonneg_left h1 hz1)
  have area : (((a:ℝ)+1)/(16*2^k) - a/(16*2^k))*(((b:ℝ)+1)/(16*2^k) - b/(16*2^k)) = (1/(16*2^k))^2 := by
    field_simp; ring
  have e : (((r:ℝ) - d*S) * c.1 + (d*S - l) * c.2) / (r - l) = (1-z)/2 * c.1 + (1+z)/2 * c.2 := by
    rw [← e0, ← e1]; ring
  rw [area, e]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  field_simp

/-! ## The cases of `boxCost` -/

theorem boxCost_cases (T : Array CS) (V : Array (Int × Int)) (D : Dom) (i j : ℤ) :
    boxCost T V D i j = full D ∨
    (∃ u c, cosine D (before D i j) = some (u, c) ∧ (one ≤ u.lo ∨ u.hi ≤ -one) ∧
      (boxCost T V D i j).l = 0 ∧ (boxCost T V D i j).r = 0) ∨
    (∃ u c k k0 f A arcs ts, cosine D (before D i j) = some (u, c) ∧
      phase T (before D i j) k = some f ∧ tangent T c k0 = some A ∧
      List.mapM (fun h => target T D h V) arcs = some ts ∧
      (boxCost T V D i j).l = cornerSum D (gaps (f.sub A) (ts.map fun t => (t.1, t.2.1)) (f.add A)) false ∧
      (boxCost T V D i j).r = cornerSum D (gaps (f.sub A) (ts.map fun t => (t.1, t.2.1)) (f.add A)) true) := by
  unfold boxCost
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i u c hc
    split
    · rename_i hu
      exact Or.inr (Or.inl ⟨u, c, hc, hu, rfl, rfl⟩)
    · split
      · rename_i f A hf hA
        split
        · exact Or.inl rfl
        · rename_i ts hts
          exact Or.inr (Or.inr ⟨u, c, _, _, f, A, _, ts, hc, hf, hA, hts, rfl, rfl⟩)
      · exact Or.inl rfl

theorem const_face (L R z : ℝ) : face (fun _ _ _ => 1) L R z = (L + R)/2 := by unfold face; ring

theorem boxCost_sound (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node) {a b : ℤ} {k : ℕ}
    (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) (hb : 0 ≤ b) (hb' : b + 1 ≤ 16 * 2^k) {D : Dom}
    (hD : (let o := vel ((velT h).getD m.val #[]) 0 0
      mkDom (mkRad l r) (o.1 - o.2) a b k) = some D) :
    let c := boxCost (buildAngles h) ((velT h).getD m.val #[]) D i.val.1 i.val.2
    PairBound m i l r a b k (c.l, c.r) := by
  obtain ⟨hD, hwl, hwh⟩ := mkDom_sound h hl hlr m (b := b) hk ha ha' hD
  have hS := S_pos
  have hsec : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → point (boxAt a k x / 2) (boxAt b k y) ∈ sector := fun x y hx hy => by
    have h1 := box_range ha ha' hx
    exact (coordinates _ _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ (box_range hb hb' hy)).1
  dsimp only
  rcases boxCost_cases (buildAngles h) ((velT h).getD m.val #[]) D i.val.1 i.val.2 with
    hc | ⟨u, c, hc, hu, e0, e1⟩ | ⟨u, c, k1, k0, f, A, arcs, ts, hc, hf, hA, hts, e0, e1⟩
  · -- the whole circle
    rw [hc]
    refine pair_of_corner hlr ha ha' (CornerBound.const zero_le_one) le_rfl le_rfl ?_ ?_
      (fun x y z d _ _ => nodeLoss_le _ _ _ _ _)
    all_goals
      rw [const_face, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      have ht := Ball.Has.le_hi has_twoPi
      unfold Ball.hi at ht
      unfold full
      push_cast at ht ⊢
      have w0 := width_nonneg (v := a/(16*2^k)) ⟨div_nonneg (by exact_mod_cast ha) (by positivity),
        (div_le_one (by positivity)).mpr (by have : (a:ℝ) + 1 ≤ 16 * 2^k := by exact_mod_cast ha'
                                             linarith)⟩
      have w1 := width_nonneg (v := (a+1)/(16*2^k)) ⟨div_nonneg (by have : (0:ℝ) ≤ a := by exact_mod_cast ha
                                                                    linarith) (by positivity),
        (div_le_one (by positivity)).mpr (by exact_mod_cast ha')⟩
      have hw : (widthAt (a/(16*2^k)/2) + widthAt ((a+1)/(16*2^k)/2)) / 2 * S ≤ 2 * (D.wl + D.wh) := by
        linarith
      have := mul_le_mul hw ht (by positivity) (le_trans (by positivity) hw)
      refine le_trans (le_of_eq ?_) this
      ring
  · -- the circle misses the disk
    rw [e0, e1]
    refine pair_of_corner hlr ha ha' CornerBound.zero le_rfl le_rfl ?_ ?_ ?_
    · simp [face]
    · simp [face]
    · intro x y z d hin hrad
      have hd := rad_pos hl hlr hin.2.2 hrad
      have ok := hD x y z d hin hrad
      obtain ⟨X, Z, he, hX, hZ⟩ := before_sound ok i
      obtain ⟨ρ, hρ, hq, hU, -⟩ := cosine_sound hin hX hZ hd ok.hd ok.hi hc
      obtain ⟨-, hn, -⟩ := cos_nn he (far_start (hsec x y hin.1 hin.2.1) m i) hρ hq hd
      rw [loss_arc]
      have := Arc.node_far m (point (boxAt a k x / 2) (boxAt b k y)) hd.le i (by
        rw [hn, le_abs]
        rcases hu with hu | hu
        · left
          have h1 := hU.lo_le hin
          have h2 : S ≤ (u.lo:ℝ) := by rw [← one_cast]; exact_mod_cast hu
          exact le_of_mul_le_mul_right (by linarith) hS
        · right
          have h1 := hU.le_hi hin
          have h2 : (u.hi:ℝ) ≤ -S := by rw [← one_cast]; exact_mod_cast hu
          exact le_of_mul_le_mul_right (by linarith) hS)
      rwa [zero_div] at this
  · -- the arc of the node minus the arcs of the moved disks
    rw [e0, e1]
    have hpi : 0 < 2 * π := by positivity
    refine pair_of_corner hlr ha ha' (gapF_corner (2*π*S) _) le_rfl le_rfl
      (face_sum hpi hwl hwh _ false) (face_sum hpi hwl hwh _ true) ?_
    intro x y z d hin hrad
    have hd := rad_pos hl hlr hin.2.2 hrad
    have ok := hD x y z d hin hrad
    have hx := hsec x y hin.1 hin.2.1
    obtain ⟨X, Z, he, hX, hZ⟩ := before_sound ok i
    obtain ⟨ρ, hρ, hq, -, hC⟩ := cosine_sound hin hX hZ hd ok.hd ok.hi hc
    obtain ⟨-, -, hnn⟩ := cos_nn he (far_start hx m i) hρ hq hd
    obtain ⟨hfr, hF⟩ := phase_sound h hin hX hZ hf
    obtain ⟨α, ha0, ha1, hAA⟩ := tangent_sound h hin hC hA
    have hP : ∃ Ps : List Arc.ArcData, (∀ p ∈ Ps, p.Ok m (point (boxAt a k x / 2) (boxAt b k y)) d) ∧
        List.Forall₂ (fun (p : ℝ × ℝ) (t : AF × AF) => t.1.Has x y z p.1 ∧ t.2.Has x y z p.2)
          (Ps.map Arc.ArcData.pair) (ts.map fun t => (t.1, t.2.1)) := by
      have hall := mapM_forall hts
      clear hts e0 e1
      induction ts with
      | nil => exact ⟨[], by simp, by simp⟩
      | cons t ts ih =>
        obtain ⟨Ps, h1, h2⟩ := ih fun q hq => hall q (List.mem_cons_of_mem _ hq)
        obtain ⟨H, hH⟩ := hall t List.mem_cons_self
        obtain ⟨p, q, w⟩ := t
        obtain ⟨P, hP1, hP2⟩ := target_sound h hin hd hx ok hH
        refine ⟨P :: Ps, ?_, List.Forall₂.cons hP2 h2⟩
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact hP1
        · exact h1 Q hQ
    obtain ⟨Ps, hP1, hP2⟩ := hP
    rw [loss_arc]
    refine (Arc.node_bound m _ hd i he hρ hq hfr ha0 ha1 hnn le_rfl Ps hP1).trans ?_
    rw [div_le_iff₀ hpi]
    exact gaps_sound hpi hP2 (hF.sub hAA) (hF.add hAA)

/-- Soundness of the bound for one node on one box, for arbitrary hints. -/
theorem costOf_sound (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node) {a b : ℤ} {k : ℕ}
    (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) (hb : 0 ≤ b) (hb' : b + 1 ≤ 16 * 2^k) :
    PairBound m i l r a b k ((nodeCost h m i l r a b k).l, (nodeCost h m i l r a b k).r) := by
  unfold nodeCost
  dsimp only
  cases hD : mkDom (mkRad l r) ((vel ((velT h).getD m.val #[]) 0 0).1 -
      (vel ((velT h).getD m.val #[]) 0 0).2) a b k with
  | some D => exact boxCost_sound h hl hlr m i hk ha ha' hb hb' hD
  | none =>
    have hw : ∀ {v : ℝ}, v ∈ Set.Icc (0:ℝ) 1 → widthAt (v/2) ≤ 1/2 := fun {v} hv => by
      have := chord_facts (y := v/2) ⟨by linarith [hv.1], by linarith [hv.2]⟩
      linarith [this.2.2.2.2.1, this.2.2.2.2.2]
    have hn : (0:ℝ) < 16 * 2^k := by positivity
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha
    have a1 : (a:ℝ) + 1 ≤ 16 * 2^k := by exact_mod_cast ha'
    refine pair_of_corner hlr ha ha' (CornerBound.const zero_le_one)
      (hw ⟨div_nonneg a0 hn.le, (div_le_one hn).mpr (by linarith)⟩)
      (hw ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).mpr a1⟩) ?_ ?_
      (fun x y z d _ _ => nodeLoss_le _ _ _ _ _)
    all_goals
      rw [const_face, le_div_iff₀ (by positivity), le_div_iff₀ (by have := S_pos; positivity)]
      unfold costOf
      push_cast [one_cast]
      nlinarith [Real.pi_lt_four, S_pos, mul_pos S_pos S_pos]

end Cert
