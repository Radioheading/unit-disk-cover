import UncondCore.Mark
import Uncond.CoverBox
import Uncond.MarkBoxes

/-!
# Soundness of the marked bound for one node on one box

The analogue of `Uncond.CoverDom` and `Uncond.CoverBox` for `UncondCore.Mark`:
`mr` tells whether the moved site is the marked one.
-/

open scoped Real
open Sixteen Sixteen.Mark DiskCover DiskCover.Area DiskCover.Loss.Geometry
namespace Cert.Mark

theorem partner2_has (mr : Bool) : (partner2 mr).Has ((cR (!mr))^2) := by
  cases mr
  · have := Ball.has_rat 638401 (q := 640000) (by norm_num)
    have e : (cR (!false))^2 = ((638401:ℤ):ℝ)/((640000:ℕ):ℝ) := by norm_num [cR]
    rw [e]; exact this
  · have := Ball.has_ofInt 1
    have e : (cR (!true))^2 = ((1:ℤ):ℝ) := by norm_num [cR]
    rw [e]; exact this

theorem gap2_has (mr : Bool) : (gap2 mr).Has (1 - (cR mr)^2) := by
  cases mr
  · have := Ball.has_exact 0
    have e : 1 - (cR false)^2 = ((0:ℤ):ℝ)/S := by norm_num [cR]
    rw [e]; exact this
  · have := Ball.has_rat 1599 (q := 640000) (by norm_num)
    have e : 1 - (cR true)^2 = ((1599:ℤ):ℝ)/((640000:ℕ):ℝ) := by norm_num [cR]
    rw [e]; exact this

/-! ## The box -/

/-- What the box data mean at the normalized coordinates (y,s,z). -/
structure DomOk (mr : Bool) (m : Motion) (D : Dom) (Y t d y s z : ℝ) : Prop where
  hy : D.y.Has y s z Y
  hx : D.x.Has y s z (chord Y + t * widthAt Y)
  ht : D.tau.Has y s z (tauC (cR mr) m (point Y t))
  hd : D.d.Has y s z d
  hi : D.invd.Has y s z d⁻¹

theorem tau_formula {c : ℝ} {m : Motion} {β Y t : ℝ} (hv : originV m = ⟨1, β⟩) (hY : Y^2 ≤ 1) :
    tauC c m (point Y t) = ((chord Y + t * widthAt Y) + Y * β -
      √(((chord Y + t * widthAt Y) + Y * β) * ((chord Y + t * widthAt Y) + Y * β) -
        (t * widthAt Y * (chord Y + chord Y + t * widthAt Y) + (1 - c^2)) * (1 + β * β))) *
          (1 + β * β)⁻¹ := by
  have hc : chord Y ^ 2 = 1 - Y^2 := Real.sq_sqrt (by linarith)
  have hn : ‖originV m‖^2 = 1 + β * β := by
    rw [hv, Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : ‖point Y t‖^2 = Y^2 + (chord Y + t * widthAt Y)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [point]; ring
  have hd : dot (swapXY (point Y t)) (originV m) = (chord Y + t * widthAt Y) + Y * β := by
    rw [hv]; simp only [dot, swapXY, point]; ring
  unfold tauC
  dsimp only
  have hC : Y^2 + (chord Y + t * widthAt Y)^2 - c^2 =
      t * widthAt Y * (chord Y + chord Y + t * widthAt Y) + (1 - c^2) := by linear_combination hc
  rw [hn, hx, hd, hC, div_eq_mul_inv, sq (_ + _ : ℝ), mul_comm (1 + β * β) (t * widthAt Y * _ + _)]

theorem mkDom_sound (mr : Bool) (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) {a b : ℤ} {k : ℕ}
    (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) {D : Dom}
    (hD : (let o := vel ((velT h).getD m.val #[]) 0 0
      mkDom mr (mkRad l r) (o.1 - o.2) a b k) = some D) :
    (∀ y s z d : ℝ, InBox y s z → IsRad l r z d →
      DomOk mr m D (boxAt a k y / 2) (boxAt b k s) d y s z) ∧
    (2 * (widthAt (a/(16*2^k)/2) * S) + widthAt ((a+1)/(16*2^k)/2) * S)/12 ≤ D.wl ∧
    (widthAt (a/(16*2^k)/2) * S + 2 * (widthAt ((a+1)/(16*2^k)/2) * S))/12 ≤ D.wh := by
  obtain ⟨hv, hn⟩ := origin_vel h m
  dsimp only at hD hv hn
  generalize vel ((velT h).getD m.val #[]) 0 0 = o at hD hv hn
  generalize o.1 - o.2 = n at hD hv hn
  have hA := slope_pos n (Finset.mem_Icc.mpr (abs_le.mp hn))
  unfold mkDom at hD
  dsimp only at hD
  split at hD
  swap; · cases hD
  rename_i h1
  split at hD
  swap; · cases hD
  rename_i h2
  cases Option.some.inj hD
  refine ⟨?_, ?_, ?_⟩
  · intro y s z d hb hd
    have hY := box_y (a := a) hk y s z
    have hT := box_s (b := b) hk y s z
    have hr := box_range ha ha' hb.1
    set Y := boxAt a k y / 2 with hYd
    have hY1 : Y^2 ≤ 1 := by
      have h0 : 0 ≤ Y := by linarith [hr.1]
      have h1 : Y ≤ 1/2 := by linarith [hr.2]
      nlinarith
    have hl2 := (hY.mul hY hb).neg.addOne 1
    simp only [one_mul, Int.cast_one] at hl2
    have hch := hl2.sqrt hb h1.1 h1.2
    have e1 : √(-(Y * Y) + 1) = chord Y := by unfold chord; congr 1; ring
    rw [e1] at hch
    have hw := ((hY.neg.addOne 2).mulB hb dom_irt3).sub hch
    have e2 : (-Y + ((2:ℤ):ℝ)) * (1/√3) - chord Y = widthAt Y := by
      unfold widthAt edge; push_cast; ring
    rw [e2] at hw
    have hsw := hT.mul hw hb
    have hx := hch.add hsw
    have hβ : ((rt3.scale n).divN 1440).Has (√3 * (n:ℝ) / 1440) := by
      have := (dom_rt3.scale n).divN (n := 1440) (by norm_num)
      convert this using 1; push_cast; ring
    have hA' := (Ball.has_ofInt 1).add (hβ.mul hβ)
    have hB := hx.add (hY.mulB hb hβ)
    have hC := (hsw.mul ((hch.add hch).add hsw) hb).addB (gap2_has mr)
    have hdisc := (hB.mul hB hb).sub (hC.mulB hb hA')
    have ht := (hB.sub (hdisc.sqrt hb h2.1 h2.2)).mulB hb (hA'.inv hA)
    refine ⟨hY, hx, ?_, rad_d hb hd, rad_invd hl hlr hb hd⟩
    rw [tau_formula hv hY1]
    simpa using ht
  all_goals
    have hL := widthUp_corner hk ha (by omega : a ≤ 16 * 2^k)
    have hH := widthUp_corner hk (by omega : 0 ≤ a + 1) ha'
    push_cast at hL hH
  · have f := (div_floor (2 * widthUp (a * (2 * (one >>> (6 + k)))) +
      widthUp ((a + 1) * (2 * (one >>> (6 + k))))) (b := 12) (by norm_num)).2
    dsimp only
    push_cast at f ⊢
    linarith
  · have f := (div_floor (widthUp (a * (2 * (one >>> (6 + k)))) +
      2 * widthUp ((a + 1) * (2 * (one >>> (6 + k))))) (b := 12) (by norm_num)).2
    dsimp only
    push_cast at f ⊢
    linarith

/-! ## Directions and half widths -/

theorem cosine_sound {mr : Bool} {D : Dom} {z : Disk} {u c : AF} {y s d r X Y : ℝ} (hb : InBox y s d)
    (hX : z.zx.Has y s d X) (hY : z.zy.Has y s d Y) (hr : 0 < r) (hd : D.d.Has y s d r)
    (hi : D.invd.Has y s d r⁻¹) (h : cosine mr D z = some (u, c)) :
    ∃ ρ, 0 < ρ ∧ ρ^2 = X^2 + Y^2 ∧ u.Has y s d (ρ - r) ∧ c.Has y s d (cosAtC (cR (!mr)) ρ r) := by
  unfold cosine at h
  have h2 := (hX.mul hX hb).add (hY.mul hY hb)
  dsimp only at h
  split at h
  · rename_i h0
    have hρ := h2.sqrt hb h0.1 h0.2
    split at h
    · rename_i hp
      have pos := hρ.pos hb hp
      have hu := hρ.sub hd
      have h1 := (hu.mul hu hb).neg.addB (partner2_has mr)
      have h3 := ((hρ.inv hb hp).mul hi hb).mulB hb has_half
      have h4 := (h1.mul h3 hb).neg.addOne 1
      simp only [one_mul, Int.cast_one] at h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨√(X*X+Y*Y), pos, ?_, h.1 ▸ hu, ?_⟩
      · rw [Real.sq_sqrt (Real.sqrt_pos.mp pos).le]; ring
      · rw [← h.2]
        convert h4 using 1
        unfold cosAtC
        generalize √(X*X+Y*Y) = ρ at pos ⊢
        have := pos.ne'
        field_simp
        ring
    · cases h
  · cases h

theorem flat_sound (h : ℕ) {c R : AF} {k : ℤ} {y s d γ : ℝ} (hb : InBox y s d) (hc : c.Has y s d γ)
    (hf : flat (buildAngles h) c k = some R) :
    ∃ α, α ≤ π/2 ∧ (α = 0 ∨ γ ≤ Real.cos α) ∧ R.Has y s d α := by
  unfold flat at hf
  split at hf
  · cases hf
  · rename_i t ht
    obtain ⟨tc, -⟩ := angle_has h ht
    split at hf
    · rename_i hk
      obtain ⟨k0, k1, k2⟩ := hk
      rw [Option.some.injEq] at hf
      refine ⟨(k:ℝ)/1024, (right_angle k1).le, ?_, ?_⟩
      · rcases k2 with e | e
        · left; rw [e]; simp
        · right
          have e' : (c.hi:ℝ) ≤ t.cos.lo := by exact_mod_cast e
          exact le_of_mul_le_mul_right ((hc.le_hi hb).trans (e'.trans tc.lo_le)) S_pos
      · rw [← hf, ← step_div]
        unfold AF.Has AF.lin
        rw [div_mul_cancel₀ _ S_pos.ne']
        simp
    · cases hf

/-! ## Distances of the centres from the site -/

theorem far_contact (mr : Bool) {x : ℂ} (hx : x ∈ sector) (m : Motion) (i : Node) :
    let z := Arc.relative m (tauC (cR mr) m x) x i
    (i = zeroNode → ‖z‖ = cR mr) ∧ (i ≠ zeroNode → 1 ≤ ‖z‖) := by
  dsimp only
  obtain ⟨h0, h1, h2⟩ := contactC mr hx m
  have hn : ‖swapXY x - tauC (cR mr) m x • originV m‖ = cR mr := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (cR_pos mr).le, h2]
  constructor
  · rintro rfl
    rw [Arc.relative, origin, norm_sub_rev, hn]
  · intro hi
    have hc := clearance m ⟨h0, h1.le⟩ (Ne.symm hi)
    have hc' : 2 ≤ ‖moved m (tauC (cR mr) m x) i - moved m (tauC (cR mr) m x) zeroNode‖ := by
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _)]; linarith
    have ht := norm_add_le (moved m (tauC (cR mr) m x) i - swapXY x)
      (swapXY x - moved m (tauC (cR mr) m x) zeroNode)
    rw [sub_add_sub_cancel, origin m (tauC (cR mr) m x), hn, ← origin m (tauC (cR mr) m x)] at ht
    unfold Arc.relative
    linarith [cR_hi mr]

theorem norm_eq {ρ X Y : ℝ} {z : ℂ} (hz : z = ⟨X,Y⟩) (hρ : 0 < ρ) (he : ρ^2 = X^2 + Y^2) : ‖z‖ = ρ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, Complex.sq_norm, Complex.normSq_apply, he, hz]; ring

theorem cos_nn (e : Bool) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h : 1 ≤ ρ^2 + r^2 ∨ e = true ∧ 799/800 ≤ ρ) :
    0 ≤ cosAtC (cR e) ρ r := by
  unfold cosAtC
  apply div_nonneg _ (by positivity)
  have h1 := cR_hi e
  have h0 := cR_pos e
  rcases h with h | ⟨rfl, h⟩
  · nlinarith
  · have : cR true = 799/800 := rfl
    rw [this]; nlinarith [sq_nonneg r]

theorem after_sound {mr : Bool} (h : ℕ) {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hb : InBox y s z)
    (hD : DomOk mr m D Y t d y s z) (i : Node) :
    ∃ X Z, Arc.relative m (tauC (cR mr) m (point Y t)) (point Y t) i = ⟨X,Z⟩ ∧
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

theorem before_sound {mr : Bool} {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hD : DomOk mr m D Y t d y s z)
    (i : Node) :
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

/-- When `signed` answers yes, the cosine at contact is nonnegative. -/
theorem signed_sound {mr : Bool} {D : Dom} {m : Motion} {x : ℂ} (hx : x ∈ sector) (i : Node)
    {y s z d ρ X Y : ℝ} (hb : InBox y s z) (hd : 0 < d) (hD : D.d.Has y s z d) (hρ : 0 < ρ)
    (he : Arc.relative m (tauC (cR mr) m x) x i = ⟨X,Y⟩) (hq : ρ^2 = X^2 + Y^2)
    (hs : signed mr D i.val.1 i.val.2 = true) : 0 ≤ cosAtC (cR (!mr)) ρ d := by
  obtain ⟨f0, f1⟩ := far_contact mr hx m i
  rw [norm_eq he hρ hq] at f0 f1
  by_cases hi : i = zeroNode
  · have hρ' := f0 hi
    cases mr
    · refine cos_nn _ hρ hd (Or.inl ?_)
      have : ρ = 1 := hρ'
      rw [this]; nlinarith
    · have h0 : i.val = (0,0) := by rw [hi]; rfl
      have hs' : one ≤ 20 * D.d.lo := by
        simpa [signed, h0] using hs
      have h1 : (S:ℝ) ≤ 20 * D.d.lo := by rw [← one_cast]; exact_mod_cast hs'
      have h2 := hD.lo_le hb
      have h3 : 1/20 ≤ d := le_of_mul_le_mul_right (by linarith) S_pos
      refine cos_nn _ hρ hd (Or.inl ?_)
      have : ρ = 799/800 := hρ'
      rw [this]; nlinarith
  · refine cos_nn _ hρ hd (Or.inl ?_)
    nlinarith [f1 hi]

/-! ## The covered arc of one moved disk -/

theorem target_sound {mr : Bool} (h : ℕ) {m : Motion} {D : Dom} {Y t d y s z : ℝ} (hb : InBox y s z)
    (hd : 0 < d) (hx : point Y t ∈ sector) (hD : DomOk mr m D Y t d y s z) {H : HArc} {p q : AF}
    (ht : target mr (buildAngles h) D H ((velT h).getD m.val #[]) = some (p, q)) :
    ∃ P : Arc.Served.Arc,
      LowerArcC (cR (!mr)) (Arc.relative m (tauC (cR mr) m (point Y t)) (point Y t) P.node) d P.angle P.half ∧
      p.Has y s z P.pair.1 ∧ q.Has y s z P.pair.2 := by
  unfold target at ht
  split at ht
  · cases ht
  rename_i hp
  dsimp only at ht
  split at ht
  swap; · cases ht
  rename_i f u c hf hc
  have hi : Even (H.i + H.j) := by rw [Int.even_iff]; omega
  obtain ⟨X, Z, he, hX, hZ⟩ := after_sound h hb hD ⟨(H.i, H.j), hi⟩
  obtain ⟨hfr, hF⟩ := phase_sound h hb hX hZ hf
  obtain ⟨ρ, hρ, hq, -, hC⟩ := cosine_sound hb hX hZ hd hD.hd hD.hi hc
  split at ht
  swap; · cases ht
  rename_i R hR
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have key : ∃ v, LowerArcC (cR (!mr)) ⟨X,Z⟩ d (Arc.angleOf X Z (rnd H.phi/1024)) v ∧ R.Has y s z v := by
    split at hR
    · rename_i hs
      have hnn := signed_sound hx ⟨(H.i, H.j), hi⟩ hb hd hD.hd hρ he hq hs
      obtain ⟨αl, αh, v, h1, h2, h3, h4, h5, h6, h7⟩ := secant_sound h hb hC hnn hR
      exact ⟨v, lowerArcC_of (cR_pos _) hd hρ hq hfr h1 h2 h3 h4 h5 h6, h7⟩
    · obtain ⟨α, h1, h2, h3⟩ := flat_sound h hb hC hR
      exact ⟨α, lowerArcC_flat (cR_pos _) hd hρ hq hfr h1 h2, h3⟩
  obtain ⟨v, hv, hR'⟩ := key
  exact ⟨⟨⟨(H.i, H.j), hi⟩, _, v⟩, by dsimp only; rw [he]; exact hv, hF.sub hR', hF.add hR'⟩

/-! ## The bound for one node on one box -/

/-- Loss of one node with the radii of the two sites. -/
noncomputable def nodeM (mr : Bool) (m : Motion) (i : Node) (v s d : ℝ) : ℝ :=
  nodeC (cR mr) (cR (!mr)) m i v s d

theorem nodeM_good (mr : Bool) (m : Motion) (i : Node) (d : ℝ) : Good2 (fun v s => nodeM mr m i v s d) :=
  nodeC_good _ _ m i d
theorem nodeM_nonneg (mr : Bool) (m : Motion) (i : Node) (v s d : ℝ) : 0 ≤ nodeM mr m i v s d :=
  nodeC_nonneg _ _ _ _ _ _ _
theorem nodeM_le (mr : Bool) (m : Motion) (i : Node) (v s d : ℝ) : nodeM mr m i v s d ≤ 1 :=
  nodeC_le _ _ _ _ _ _ _

def PairBound (mr : Bool) (m : Motion) (i : Node) (l r : ℤ) (a b : ℤ) (k : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ d : ℝ, (l:ℝ) ≤ d * S → d * S ≤ r →
    boxInt (fun v s => nodeM mr m i v s d) (a/(16*2^k)) ((a+1)/(16*2^k)) (b/(16*2^k)) ((b+1)/(16*2^k)) ≤
      (1/(16*2^k))^2 / (2*π) * (((r - d*S) * p.1 + (d*S - l) * p.2) / (r - l) / S^2)

theorem pair_of_corner {mr : Bool} {m : Motion} {i : Node} {l r a b : ℤ} {k : ℕ} (hlr : l < r)
    (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) {G : ℝ → ℝ → ℝ → ℝ} (hG : CornerBound G) {L R : ℝ}
    (hL : widthAt (a/(16*2^k)/2) ≤ L) (hR : widthAt ((a+1)/(16*2^k)/2) ≤ R) {c : ℤ × ℤ}
    (h0 : face G L R (-1) ≤ c.1/S^2/(2*π)) (h1 : face G L R 1 ≤ c.2/S^2/(2*π))
    (hle : ∀ x y z d, InBox x y z → IsRad l r z d → nodeM mr m i (boxAt a k x) (boxAt b k y) d ≤ G x y z) :
    PairBound mr m i l r a b k c := by
  intro d hd0 hd1
  obtain ⟨z, hz, hd, e0, e1⟩ := exists_rad hlr hd0 hd1
  have hn : (0:ℝ) < 16 * 2^k := by positivity
  have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have a1 : (a:ℝ) + 1 ≤ 16 * 2^k := by exact_mod_cast ha'
  have hb := boxInt_corner (nodeM_good mr m i d) hG (v0 := a/(16*2^k)) (v1 := (a+1)/(16*2^k))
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

theorem boxCost_cases (mr : Bool) (T : Array CS) (V : Array (Int × Int)) (D : Dom) (i j : ℤ) :
    boxCost mr T V D i j = full D ∨
    (∃ u c, cosine mr D (before D i j) = some (u, c) ∧ (one ≤ u.lo ∨ u.hi ≤ -one) ∧
      (boxCost mr T V D i j).l = 0 ∧ (boxCost mr T V D i j).r = 0) ∨
    (∃ u c k k0 f A arcs ts, cosine mr D (before D i j) = some (u, c) ∧
      phase T (before D i j) k = some f ∧ tangent T c k0 = some A ∧
      List.mapM (fun h => target mr T D h V) arcs = some ts ∧
      (boxCost mr T V D i j).l = cornerSum D (gaps (f.sub A) ts (f.add A)) false ∧
      (boxCost mr T V D i j).r = cornerSum D (gaps (f.sub A) ts (f.add A)) true) := by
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

theorem boxCost_sound (mr : Bool) (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node)
    {a b : ℤ} {k : ℕ} (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) (hb : 0 ≤ b)
    (hb' : b + 1 ≤ 16 * 2^k) {D : Dom}
    (hD : (let o := vel ((velT h).getD m.val #[]) 0 0
      mkDom mr (mkRad l r) (o.1 - o.2) a b k) = some D) :
    let c := boxCost mr (buildAngles h) ((velT h).getD m.val #[]) D i.val.1 i.val.2
    PairBound mr m i l r a b k (c.l, c.r) := by
  obtain ⟨hD, hwl, hwh⟩ := mkDom_sound mr h hl hlr m (b := b) hk ha ha' hD
  have hS := S_pos
  have hsec : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → point (boxAt a k x / 2) (boxAt b k y) ∈ sector := fun x y hx hy => by
    have h1 := box_range ha ha' hx
    exact (coordinates _ _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ (box_range hb hb' hy)).1
  dsimp only
  rcases boxCost_cases mr (buildAngles h) ((velT h).getD m.val #[]) D i.val.1 i.val.2 with
    hc | ⟨u, c, hc, hu, e0, e1⟩ | ⟨u, c, k1, k0, f, A, arcs, ts, hc, hf, hA, hts, e0, e1⟩
  · rw [hc]
    refine pair_of_corner hlr ha ha' (CornerBound.const zero_le_one) le_rfl le_rfl ?_ ?_
      (fun x y z d _ _ => nodeM_le _ _ _ _ _ _)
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
  · rw [e0, e1]
    refine pair_of_corner hlr ha ha' CornerBound.zero le_rfl le_rfl ?_ ?_ ?_
    · simp [face]
    · simp [face]
    · intro x y z d hin hrad
      have hd := rad_pos hl hlr hin.2.2 hrad
      have ok := hD x y z d hin hrad
      obtain ⟨X, Z, he, hX, hZ⟩ := before_sound ok i
      obtain ⟨ρ, hρ, hq, hU, -⟩ := cosine_sound hin hX hZ hd ok.hd ok.hi hc
      have hn := norm_eq he hρ hq
      exact shareC_far (cR mr) (cR_hi (!mr)) m (point (boxAt a k x / 2) (boxAt b k y)) hd.le i (by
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
  · rw [e0, e1]
    have hpi : 0 < 2 * π := by positivity
    refine pair_of_corner hlr ha ha' (gapF_corner (2*π*S) _) le_rfl le_rfl
      (face_sum hpi hwl hwh _ false) (face_sum hpi hwl hwh _ true) ?_
    intro x y z d hin hrad
    have hd := rad_pos hl hlr hin.2.2 hrad
    have ok := hD x y z d hin hrad
    have hx := hsec x y hin.1 hin.2.1
    obtain ⟨X, Z, he, hX, hZ⟩ := before_sound ok i
    obtain ⟨ρ, hρ, hq, -, hC⟩ := cosine_sound hin hX hZ hd ok.hd ok.hi hc
    have hn : 1 ≤ ρ := by rw [← norm_eq he hρ hq]; exact far_start hx m i
    have hnn : 0 ≤ cosAtC (cR (!mr)) ρ d := cos_nn _ hρ hd (Or.inl (by nlinarith))
    obtain ⟨hfr, hF⟩ := phase_sound h hin hX hZ hf
    obtain ⟨α, ha0, ha1, hAA⟩ := tangent_sound h hin hC hA
    have hP : ∃ Ps : List Arc.Served.Arc, (∀ p ∈ Ps, LowerArcC (cR (!mr))
          (Arc.relative m (tauC (cR mr) m (point (boxAt a k x / 2) (boxAt b k y)))
            (point (boxAt a k x / 2) (boxAt b k y)) p.node) d p.angle p.half) ∧
        List.Forall₂ (fun (p : ℝ × ℝ) (t : AF × AF) => t.1.Has x y z p.1 ∧ t.2.Has x y z p.2)
          (Ps.map Arc.Served.Arc.pair) ts := by
      have hall := mapM_forall hts
      clear hts e0 e1
      induction ts with
      | nil => exact ⟨[], by simp, by simp⟩
      | cons t ts ih =>
        obtain ⟨Ps, h1, h2⟩ := ih fun q hq => hall q (List.mem_cons_of_mem _ hq)
        obtain ⟨H, hH⟩ := hall t List.mem_cons_self
        obtain ⟨p, q⟩ := t
        obtain ⟨P, hP1, hP2⟩ := target_sound h hin hd hx ok hH
        refine ⟨P :: Ps, ?_, List.Forall₂.cons hP2 h2⟩
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact hP1
        · exact h1 Q hQ
    obtain ⟨Ps, hP1, hP2⟩ := hP
    have hup := upperArcC_of (cR_pos (!mr)) hd hρ hq hfr ha0 ha1 hnn le_rfl
    rw [← he] at hup
    refine (shareC_chain (cR mr) (cR (!mr)) m _ d i hup Ps hP1).trans ?_
    rw [div_le_iff₀ hpi]
    exact gaps_sound hpi hP2 (hF.sub hAA) (hF.add hAA)

/-- The geometric bound of the checker for one node and one box. -/
def nodeCost (mr : Bool) (h : ℕ) (m : Motion) (i : Node) (l r a b : ℤ) (k : ℕ) : Cost :=
  let V := (velT h).getD m.val #[]
  let o := vel V 0 0
  costOf mr (buildAngles h) V i.val.1 i.val.2 (mkDom mr (mkRad l r) (o.1 - o.2) a b k)

theorem costOf_sound (mr : Bool) (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node)
    {a b : ℤ} {k : ℕ} (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) (hb : 0 ≤ b)
    (hb' : b + 1 ≤ 16 * 2^k) :
    PairBound mr m i l r a b k ((nodeCost mr h m i l r a b k).l, (nodeCost mr h m i l r a b k).r) := by
  unfold nodeCost
  dsimp only
  cases hD : mkDom mr (mkRad l r) ((vel ((velT h).getD m.val #[]) 0 0).1 -
      (vel ((velT h).getD m.val #[]) 0 0).2) a b k with
  | some D => exact boxCost_sound mr h hl hlr m i hk ha ha' hb hb' hD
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
      (fun x y z d _ _ => nodeM_le _ _ _ _ _ _)
    all_goals
      rw [const_face, le_div_iff₀ (by positivity), le_div_iff₀ (by have := S_pos; positivity)]
      unfold costOf
      push_cast [one_cast]
      nlinarith [Real.pi_lt_four, S_pos, mul_pos S_pos S_pos]

end Cert.Mark
