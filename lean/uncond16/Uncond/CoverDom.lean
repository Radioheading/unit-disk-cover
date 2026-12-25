import Uncond.CoverDefs

/-!
# The geometric data of one box

`mkDom` encloses, on the box of a cell of the sector, the coordinates of the site, the
contact time and the radius as affine forms in the normalized box coordinates y, s and the
normalized radius z of [-1,1].
-/

open scoped Real
open Sixteen DiskCover DiskCover.Area DiskCover.Loss.Geometry
namespace Cert

/-! ## Constants -/

theorem dom_rt3 : rt3.Has √3 := by
  have h := (Ball.has_ofInt 3).sqrt (by norm_num)
  simpa [rt3] using h

theorem dom_irt3 : irt3.Has (1/√3) := by
  have h := dom_rt3.divN (n := 3) (by norm_num)
  have e : √3 / ((3:ℕ):ℝ) = 1/√3 := by
    rw [div_eq_div_iff (by norm_num) (by positivity)]
    push_cast; nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rwa [e] at h

theorem two_pow_shift {j : ℕ} (hj : j ≤ 48) : ((one >>> j : ℤ) : ℝ) = S / 2^j := by
  have e : one >>> j = 2^(48-j) := by
    rw [Int.shiftRight_eq_div_pow]
    have : one = 2^(48-j) * ((2^j : ℕ) : ℤ) := by
      push_cast; rw [← pow_add, Nat.sub_add_cancel hj]; norm_num [one]
    rw [this, Int.mul_ediv_cancel _ (by positivity)]
  rw [e]; push_cast
  rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hj]

/-! ## The radius -/

/-- Position of the radius d in [l,r], normalized to [-1,1]. -/
def IsRad (l r : ℤ) (z d : ℝ) : Prop := d * S = (l + r)/2 + (r - l)/2 * z

theorem exists_rad {l r : ℤ} (hlr : l < r) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    ∃ z ∈ Set.Icc (-1:ℝ) 1, IsRad l r z d ∧
      ((r:ℝ) - d*S)/(r-l) = (1-z)/2 ∧ (d*S - l)/(r-l) = (1+z)/2 := by
  have h : (0:ℝ) < r - l := by have : (l:ℝ) < r := by exact_mod_cast hlr
                               linarith
  refine ⟨(2*(d*S) - (l+r))/(r-l), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h]; linarith
  · rw [div_le_iff₀ h]; linarith
  · unfold IsRad; field_simp; ring
  · field_simp; ring
  · field_simp; ring

theorem half_near (a : ℤ) : |(a:ℝ)/2 - ((a/2 : ℤ) : ℝ)| ≤ 1/2 := by
  have h0 : 2 * (a/2) ≤ a := by omega
  have h1 : a ≤ 2 * (a/2) + 1 := by omega
  have h0' : (2:ℝ) * ((a/2 : ℤ) : ℝ) ≤ a := by exact_mod_cast h0
  have h1' : (a:ℝ) ≤ 2 * ((a/2 : ℤ) : ℝ) + 1 := by exact_mod_cast h1
  rw [abs_le]; constructor <;> linarith

theorem rad_d {l r : ℤ} {y s z d : ℝ} (hb : InBox y s z) (hd : IsRad l r z d) :
    (mkRad l r).d.Has y s z d := by
  have h1 := half_near (l + r)
  have h2 := half_near (r - l)
  have h3 : |((r - l : ℤ):ℝ)/2 * z - (((r-l)/2 : ℤ):ℝ) * z| ≤ 1/2 := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul h2 hb.2.2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  unfold IsRad at hd
  unfold AF.Has AF.lin mkRad
  dsimp only
  rw [hd]
  push_cast at h1 h2 h3 ⊢
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem rad_lo {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) : 0 < (mkRad l r).d.lo := by
  unfold mkRad AF.lo AF.rad iabs rmin' at *
  dsimp only
  split_ifs <;> omega

theorem rad_pos {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) {z d : ℝ} (hz : |z| ≤ 1) (hd : IsRad l r z d) : 0 < d :=
  (rad_d (y := 0) (s := 0) ⟨by simp, by simp, hz⟩ hd).pos ⟨by simp, by simp, hz⟩ (rad_lo hl hlr)

theorem rad_invd {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) {y s z d : ℝ} (hb : InBox y s z) (hd : IsRad l r z d) :
    (mkRad l r).invd.Has y s z d⁻¹ := (rad_d hb hd).inv hb (rad_lo hl hlr)

/-! ## The width -/

theorem width_eq (y : ℝ) : widthAt y = (2 - y) * (1/√3) - √(1 - y^2) := by
  unfold widthAt edge chord; ring

theorem widthUp_ge {y : ℤ} (h0 : 0 ≤ y) (h1 : 2 * y ≤ one) : widthAt (y/S) * S ≤ widthUp y := by
  have hS := S_pos
  have h0' : (0:ℝ) ≤ y / S := div_nonneg (by exact_mod_cast h0) hS.le
  have h1' : (y:ℝ)/S ≤ 1/2 := by
    rw [div_le_iff₀ hS]
    have : (2:ℝ) * y ≤ S := by rw [← one_cast]; exact_mod_cast h1
    linarith
  have ha := ((Ball.has_exact (2 * one - y)).mul dom_irt3).le_hi
  have hq : (0:ℝ) ≤ 1 - (y/S) * (y/S) := by nlinarith
  have hc := (((Ball.has_ofInt 1).sub ((Ball.has_exact y).mul (Ball.has_exact y))).sqrt (by
    simpa using hq)).lo_le
  unfold widthUp
  dsimp only
  rw [pos_cast, width_eq]
  refine le_max_of_le_right ?_
  push_cast [one_cast] at ha hc ⊢
  have e : (2 * S - y)/S = 2 - y/S := by field_simp
  rw [e] at ha
  rw [sub_mul]
  have e2 : (y/S:ℝ)^2 = y/S * (y/S) := sq _
  rw [e2]
  linarith

/-! ## The contact time -/

theorem origin_vel (h : ℕ) (m : Motion) : let o := vel ((velT h).getD m.val #[]) 0 0
    originV m = ⟨1, √3 * ((o.1 - o.2 : ℤ) : ℝ) / 1440⟩ ∧ |o.1 - o.2| ≤ 360 := by
  dsimp only
  rw [vel_eq]
  have e : label ((0+0)/2) ((0-0)/2) = 18 := by decide
  rw [e]
  refine ⟨?_, (checked m).1.2⟩
  apply Complex.ext
  · exact (origin_bounds m).1
  · simp only [originV, uv, flow]; push_cast; ring

/-- 1 + β² is enclosed by a positive ball. -/
theorem slope_pos : ∀ n ∈ Finset.Icc (-360 : ℤ) 360,
    0 < ((Ball.ofInt 1).add (((rt3.scale n).divN 1440).mul ((rt3.scale n).divN 1440))).lo := by
  decide +kernel

/-- What the box data mean at the normalized coordinates (y,s,z). -/
structure DomOk (m : Motion) (D : Dom) (Y t d y s z : ℝ) : Prop where
  hy : D.y.Has y s z Y
  hx : D.x.Has y s z (chord Y + t * widthAt Y)
  ht : D.tau.Has y s z (tau m (point Y t))
  hd : D.d.Has y s z d
  hi : D.invd.Has y s z d⁻¹

theorem tau_formula {m : Motion} {β Y t : ℝ} (hv : originV m = ⟨1, β⟩) (hY : Y^2 ≤ 1) :
    tau m (point Y t) = ((chord Y + t * widthAt Y) + Y * β -
      √(((chord Y + t * widthAt Y) + Y * β) * ((chord Y + t * widthAt Y) + Y * β) -
        t * widthAt Y * (chord Y + chord Y + t * widthAt Y) * (1 + β * β))) * (1 + β * β)⁻¹ := by
  have hc : chord Y ^ 2 = 1 - Y^2 := Real.sq_sqrt (by linarith)
  have hn : ‖originV m‖^2 = 1 + β * β := by
    rw [hv, Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : ‖point Y t‖^2 = Y^2 + (chord Y + t * widthAt Y)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [point]; ring
  have hd : dot (swapXY (point Y t)) (originV m) = (chord Y + t * widthAt Y) + Y * β := by
    rw [hv]; simp only [dot, swapXY, point]; ring
  unfold tau
  dsimp only
  have hC : Y^2 + (chord Y + t * widthAt Y)^2 - 1 =
      t * widthAt Y * (chord Y + chord Y + t * widthAt Y) := by linear_combination hc
  rw [hn, hx, hd, hC, div_eq_mul_inv, sq, mul_comm (1 + β * β) (t * widthAt Y * _)]

/-- Real point of the box for normalized coordinates: twice the height and the time share. -/
noncomputable def boxAt (a : ℤ) (k : ℕ) (y : ℝ) : ℝ := (2 * a + 1 + y) / (32 * 2^k)

theorem box_y {a : ℤ} {k : ℕ} (hk : k ≤ 12) (y s z : ℝ) :
    (⟨(2 * a + 1) * (one >>> (6 + k)), one >>> (6 + k), 0, 0, 0⟩ : AF).Has y s z (boxAt a k y / 2) := by
  have e := two_pow_shift (j := 6 + k) (by omega)
  unfold AF.Has AF.lin boxAt
  push_cast
  rw [e]
  apply le_of_eq
  rw [abs_eq_zero, pow_add]
  field_simp; ring

theorem box_s {b : ℤ} {k : ℕ} (hk : k ≤ 12) (y s z : ℝ) :
    (⟨(2 * b + 1) * (one >>> (5 + k)), 0, one >>> (5 + k), 0, 0⟩ : AF).Has y s z (boxAt b k s) := by
  have e := two_pow_shift (j := 5 + k) (by omega)
  unfold AF.Has AF.lin boxAt
  push_cast
  rw [e]
  apply le_of_eq
  rw [abs_eq_zero, pow_add]
  field_simp; ring

theorem box_range {a : ℤ} {k : ℕ} (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) {y : ℝ} (hy : |y| ≤ 1) :
    boxAt a k y ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have h1 : (a:ℝ) + 1 ≤ 16 * 2^k := by exact_mod_cast ha'
  have hy' := abs_le.mp hy
  unfold boxAt
  constructor
  · exact div_nonneg (by linarith [hy'.1]) (by positivity)
  · rw [div_le_one (by positivity)]; linarith [hy'.2]

theorem widthUp_corner {a : ℤ} {k : ℕ} (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a ≤ 16 * 2^k) :
    widthAt (a/(16*2^k)/2) * S ≤ widthUp (a * (2 * (one >>> (6 + k)))) := by
  have e := two_pow_shift (j := 6 + k) (by omega)
  have hS := S_pos
  have h0 : 0 ≤ a * (2 * (one >>> (6 + k))) := by
    have : (0:ℝ) ≤ ((one >>> (6 + k) : ℤ) : ℝ) := by rw [e]; positivity
    have : 0 ≤ one >>> (6 + k) := by exact_mod_cast this
    positivity
  have h1 : 2 * (a * (2 * (one >>> (6 + k)))) ≤ one := by
    have h : ((2 * (a * (2 * (one >>> (6 + k)))) : ℤ) : ℝ) ≤ ((one : ℤ) : ℝ) := by
      push_cast
      rw [e, one_cast, pow_add]
      have h1 : (a:ℝ) ≤ 16 * 2^k := by exact_mod_cast ha'
      have e3 : 2 * ((a:ℝ) * (2 * (S / (2^6 * 2^k)))) = a * S / (16 * 2^k) := by field_simp; ring
      rw [e3, div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast h
  have h := widthUp_ge h0 h1
  have e2 : (((a * (2 * (one >>> (6 + k))) : ℤ) : ℝ))/S = a/(16*2^k)/2 := by
    push_cast; rw [e, pow_add]; field_simp; norm_num
  rwa [e2] at h

/-- Correctness of the box data. -/
theorem mkDom_sound (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) {a b : ℤ} {k : ℕ}
    (hk : k ≤ 12) (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) {D : Dom}
    (hD : (let o := vel ((velT h).getD m.val #[]) 0 0
      mkDom (mkRad l r) (o.1 - o.2) a b k) = some D) :
    (∀ y s z d : ℝ, InBox y s z → IsRad l r z d →
      DomOk m D (boxAt a k y / 2) (boxAt b k s) d y s z) ∧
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
    have hC := hsw.mul ((hch.add hch).add hsw) hb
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

end Cert
