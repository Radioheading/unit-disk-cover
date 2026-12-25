import Uncond.CoverDefs

/-!
# From boxes to the radial cost D

`refine`, the list of nodes and the sums over cells and motions. The bound for a single
box enters as the hypothesis `CostSound`.
-/

open scoped Real
open Sixteen DiskCover.Area
namespace Cert

/-- The statement proved by a sibling fork in Uncond/CoverBox.lean. -/
def CostSound : Prop := ∀ (h : ℕ) {l r : ℤ}, rmin' ≤ l → l < r → ∀ (m : Motion) (i : Node) {a b : ℤ} {k : ℕ},
  k ≤ 12 → 0 ≤ a → a + 1 ≤ 16 * 2^k → 0 ≤ b → b + 1 ≤ 16 * 2^k →
  PairBound m i l r a b k ((nodeCost h m i l r a b k).l, (nodeCost h m i l r a b k).r)

attribute [local irreducible] buildAngles velT costOf mkDom mkRad nodeLoss boxInt

/-! ## Interpolation of pairs -/

/-- Linear interpolation of a pair of bounds at t in [l,r]. -/
noncomputable def mix (l r : ℤ) (t : ℝ) (p : ℤ × ℤ) : ℝ := ((r - t) * p.1 + (t - l) * p.2) / (r - l)

section mix
variable {l r : ℤ} {t : ℝ}

theorem mix_le (hlr : l < r) (h0 : (l:ℝ) ≤ t) (h1 : t ≤ r) {p q : ℤ × ℤ} {c e : ℝ}
    (h : c * p.1 + e ≤ q.1) (h' : c * p.2 + e ≤ q.2) : c * mix l r t p + e ≤ mix l r t q := by
  have hd : (0:ℝ) < r - l := sub_pos.mpr (by exact_mod_cast hlr)
  unfold mix
  rw [← sub_nonneg]
  have e : ((r - t) * q.1 + (t - l) * q.2) / (r - l) - (c * (((r - t) * p.1 + (t - l) * p.2) / (r - l)) + e) =
      ((r - t) * (q.1 - (c * p.1 + e)) + (t - l) * (q.2 - (c * p.2 + e))) / (r - l) := by
    field_simp; ring
  rw [e]
  exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))) hd.le

theorem mix_add (p q : ℤ × ℤ) : mix l r t (addP p q) = mix l r t p + mix l r t q := by
  unfold mix addP; push_cast; ring

theorem mix_mul (p : ℤ × ℤ) (w : ℤ) : mix l r t (p.1 * w, p.2 * w) = w * mix l r t p := by
  unfold mix; push_cast; ring

theorem mix_zero : mix l r t (0, 0) = 0 := by simp [mix]

theorem mix_sum (L : List (ℤ × ℤ)) : mix l r t (sumP L) = (L.map (mix l r t)).sum := by
  have : ∀ p, mix l r t (L.foldl addP p) = mix l r t p + (L.map (mix l r t)).sum := by
    induction L with
    | nil => intro p; simp
    | cons q L ih => intro p; rw [List.foldl_cons, ih, mix_add, List.map_cons, List.sum_cons, add_assoc]
  unfold sumP
  rw [this, mix_zero, zero_add]
end mix

/-! ## Refinement -/

/-- Scaled integral of the loss of node i over the box (a,b,k). -/
noncomputable def boxVal (m : Motion) (i : Node) (d : ℝ) (a b : ℤ) (k : ℕ) : ℝ :=
  boxInt (fun v s => nodeLoss m i v s d) (a/(16*2^k)) ((a+1)/(16*2^k)) (b/(16*2^k)) ((b+1)/(16*2^k)) *
    ((16*2^k)^2 * (2*π) * S^2)

theorem boxVal_of_pair {m : Motion} {i : Node} {l r a b : ℤ} {k : ℕ} {p : ℤ × ℤ}
    (h : PairBound m i l r a b k p) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    boxVal m i d a b k ≤ mix l r (d * S) p := by
  have := h d h0 h1
  have hp : (0:ℝ) < (16*2^k)^2 * (2*π) * S^2 := by positivity
  refine (mul_le_mul_of_nonneg_right this hp.le).trans (le_of_eq ?_)
  unfold mix
  field_simp

theorem boxVal_split (m : Motion) (i : Node) (d : ℝ) (a b : ℤ) (k : ℕ) :
    boxVal m i d a b k = (boxVal m i d (2*a) (2*b) (k+1) + boxVal m i d (2*a) (2*b+1) (k+1) +
      boxVal m i d (2*a+1) (2*b) (k+1) + boxVal m i d (2*a+1) (2*b+1) (k+1)) / 4 := by
  have hn : (0:ℝ) < 16 * 2^k := by positivity
  have hsplit := boxInt_split (nodeLoss_good m i d) (v0 := a/(16*2^k)) (v1 := (a+1)/(16*2^k))
    (s0 := b/(16*2^k)) (s1 := (b+1)/(16*2^k)) ((a+1/2)/(16*2^k)) ((b+1/2)/(16*2^k))
    (by gcongr; linarith) (by gcongr; linarith) (by gcongr; linarith) (by gcongr; linarith)
  have e (x : ℝ) : (2*x)/(16*2^(k+1)) = x/(16*2^k) := by rw [pow_succ]; field_simp
  have e1 (x : ℝ) : (2*x+1)/(16*2^(k+1)) = (x+1/2)/(16*2^k) := by rw [pow_succ]; field_simp
  have e2 (x : ℝ) : (2*x+1+1)/(16*2^(k+1)) = (x+1)/(16*2^k) := by rw [pow_succ]; field_simp; ring
  have e3 : ((16:ℝ)*2^(k+1))^2 = 4 * (16*2^k)^2 := by rw [pow_succ]; ring
  unfold boxVal
  push_cast
  simp only [e, e1, e2, e3]
  rw [hsplit]
  ring

theorem boxVal_nonneg (m : Motion) (i : Node) (d : ℝ) {a b : ℤ} {k : ℕ} (ha : 0 ≤ a) (ha' : a + 1 ≤ 16 * 2^k) :
    0 ≤ boxVal m i d a b k := by
  have h1 : ((a:ℝ) + 1) ≤ 16 * 2^k := by exact_mod_cast ha'
  have h0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  exact mul_nonneg (boxInt_nonneg (by positivity) ((div_le_one (by positivity)).mpr h1)
    fun v s => nodeLoss_nonneg _ _ _ _ _) (by positivity)

theorem refine_bound (hC : CostSound) (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node)
    (thr : ℤ) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) (n : ℕ) :
    ∀ (a b : ℤ) (k : ℕ), n + k ≤ 12 → 0 ≤ a → a + 1 ≤ 16 * 2^k → 0 ≤ b → b + 1 ≤ 16 * 2^k →
    let V := (velT h).getD m.val #[]
    let o := vel V 0 0
    boxVal m i d a b k ≤ mix l r (d * S) (Cert.refine (buildAngles h) V (o.1 - o.2) (mkRad l r) i.val.1 i.val.2 thr
      n a b k (mkDom (mkRad l r) (o.1 - o.2) a b k)) := by
  induction n with
  | zero =>
    intro a b k hk ha ha' hb hb' V o
    exact boxVal_of_pair (hC h hl hlr m i (by omega) ha ha' hb hb') h0 h1
  | succ n ih =>
    intro a b k hk ha ha' hb hb' V o
    rw [Cert.refine]
    extract_lets c go p q u v
    split
    · exact boxVal_of_pair (hC h hl hlr m i (by omega) ha ha' hb hb') h0 h1
    · have e : (16:ℤ) * 2^(k+1) = 2 * (16 * 2^k) := by ring
      have i1 : boxVal m i d (2*a) (2*b) (k+1) ≤ mix l r (d*S) p :=
        ih (2*a) (2*b) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i2 : boxVal m i d (2*a) (2*b+1) (k+1) ≤ mix l r (d*S) q :=
        ih (2*a) (2*b+1) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i3 : boxVal m i d (2*a+1) (2*b) (k+1) ≤ mix l r (d*S) u :=
        ih (2*a+1) (2*b) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i4 : boxVal m i d (2*a+1) (2*b+1) (k+1) ≤ mix l r (d*S) v :=
        ih (2*a+1) (2*b+1) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [boxVal_split]
      clear_value p q u v
      have hs : mix l r (d*S) (addP (addP (addP p q) u) v) =
          mix l r (d*S) p + mix l r (d*S) q + mix l r (d*S) u + mix l r (d*S) v := by
        rw [mix_add, mix_add, mix_add]
      have hq (z : ℤ) : (1/4:ℝ) * z + 0 ≤ ((z / 4 + 1 : ℤ) : ℝ) := by
        have := (div_floor z (b := 4) (by norm_num)).2
        push_cast at this ⊢; linarith
      have key := mix_le (c := 1/4) (e := 0) hlr h0 h1 (p := addP (addP (addP p q) u) v)
        (q := ((p.1 + q.1 + u.1 + v.1) / 4 + 1, (p.2 + q.2 + u.2 + v.2) / 4 + 1)) (hq _) (hq _)
      rw [hs, add_zero] at key
      refine le_trans ?_ key
      have := add_le_add (add_le_add (add_le_add i1 i2) i3) i4
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_left this (by norm_num)

/-! ## The list of nodes -/

theorem rt3_near : |√3 * S - rt3.c| ≤ 2 := by
  have h := (Ball.has_ofInt 3).sqrt (by norm_num)
  have e : rt3.e ≤ 2 := by decide +kernel
  have e' : (rt3.e : ℝ) ≤ 2 := by exact_mod_cast e
  have h' : (Ball.ofInt 3).sqrt.Has √3 := by simpa using h
  exact (show |√3 * S - rt3.c| ≤ rt3.e from h').trans e'

/-- The sector lies within 3/10 of (1,1/4). -/
theorem sector_near {v s : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖swapXY (point (v/2) s) - ⟨1, 1/4⟩‖ ≤ 3/10 := by
  have hy : v/2 ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hc, hl, -, hw, hw', -⟩ := chord_facts hy
  have h3 := root_sq
  have hr : 173/100 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hr' : √3 < 174/100 := by nlinarith [Real.sqrt_nonneg 3]
  have hw2 : widthAt (v/2) = (2 - v/2)/√3 - chord (v/2) := by unfold widthAt edge; ring
  have h2 : 2/√3 ≤ 1157/1000 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hx1 : chord (v/2) + s * widthAt (v/2) ≤ 1157/1000 := by
    have a : s * widthAt (v/2) ≤ widthAt (v/2) := mul_le_of_le_one_left hw hs.2
    have b : (2 - v/2)/√3 ≤ 2/√3 := div_le_div_of_nonneg_right (by linarith [hv.1]) (by positivity)
    linarith
  have hx0 : 865/1000 ≤ chord (v/2) + s * widthAt (v/2) := by
    have := mul_nonneg hs.1 hw
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp only [swapXY, point, Complex.sub_re, Complex.sub_im]
  nlinarith [hv.1, hv.2, mul_nonneg hv.1 (sub_nonneg.mpr hv.2), mul_nonneg (sub_nonneg.mpr hx0) (sub_nonneg.mpr hx1)]

theorem planar {x X Y P : ℝ} (hP : 0 ≤ P) (hXY : X^2 + Y^2 = P^2) (h : |x - X| ≤ 2) :
    x^2 + Y^2 ≤ (P + 2)^2 ∧ P - 2 ≤ √(x^2 + Y^2) := by
  have hX : |X| ≤ P := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) hP
  have h0 := abs_nonneg (x - X)
  have a : x^2 = X^2 + 2 * (X * (x - X)) + |x - X|^2 := by rw [sq_abs]; ring
  have b : |X * (x - X)| ≤ P * |x - X| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hX h0
  obtain ⟨b1, b2⟩ := abs_le.mp b
  constructor
  · nlinarith
  · refine le_trans (by linarith : P - 2 ≤ P - |x - X|) ?_
    apply Real.le_sqrt_of_sq_le
    nlinarith

theorem round_x {i : ℤ} (hi : |(i:ℝ)| ≤ 65540) :
    |((i * rt3.c / 68719476736 - 4096 : ℤ) : ℝ) - 4096 * (√3 * i - 1)| ≤ 2 := by
  have hSC : S = 4096 * 68719476736 := by norm_num
  have a := div_floor (i * rt3.c) (b := 68719476736) (by norm_num)
  have c : |(i:ℝ) * (√3 * S - rt3.c)| ≤ 65540 * 2 := by
    rw [abs_mul]; exact mul_le_mul hi rt3_near (abs_nonneg _) (by norm_num)
  push_cast at a
  have e : (i:ℝ) * rt3.c / 68719476736 = 4096 * (√3 * i) - (i:ℝ) * (√3 * S - rt3.c) / 68719476736 := by
    rw [hSC]; field_simp; ring
  rw [e] at a
  have c2 : |(i:ℝ) * (√3 * S - rt3.c) / 68719476736| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 68719476736), div_le_one (by norm_num)]
    exact c.trans (by norm_num)
  have c3 := abs_le.mp c2
  rw [abs_le]
  push_cast
  constructor <;> linarith [a.1, a.2]

theorem one_part : one * 21 / 16 = 369435906932736 := by norm_num [one]
theorem S_split : S = 4096 * 68719476736 := by norm_num

theorem hi_end (r : ℤ) :
    4096 * (r / S + 21/16) < (((r + one * 21 / 16 + 68719476736) / 68719476736 : ℤ) : ℝ) := by
  have a := (div_floor (r + one * 21 / 16 + 68719476736) (b := 68719476736) (by norm_num)).2
  rw [one_part] at a ⊢
  push_cast at a ⊢
  have e : ((r:ℝ) + 369435906932736 + 68719476736) / 68719476736 = 4096 * (r / S + 21/16) + 1 := by
    rw [S_split]; field_simp; ring
  rw [e] at a
  linarith

theorem lo_end (l : ℤ) (h : 2 < pos ((l - one * 21 / 16) / 68719476736)) :
    ((pos ((l - one * 21 / 16) / 68719476736) : ℤ) : ℝ) ≤ 4096 * (l / S - 21/16) := by
  have a := (div_floor (l - one * 21 / 16) (b := 68719476736) (by norm_num)).1
  have hp : pos ((l - one * 21 / 16) / 68719476736) = (l - one * 21 / 16) / 68719476736 := by
    unfold pos at h ⊢
    split at h
    · norm_num at h
    · rename_i hn; rw [ite_eq_right hn]
  rw [hp]
  rw [one_part] at a ⊢
  push_cast at a
  have e : ((l:ℝ) - 369435906932736) / 68719476736 = 4096 * (l / S - 21/16) := by
    rw [S_split]; field_simp; ring
  rwa [e] at a

theorem node_dist {d : ℝ} {i : Node} {v s : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : |‖nodePt i - swapXY (point (v/2) s)‖ - d| < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ |ρ - d| < 13/10 ∧ ρ^2 = (√3 * i.val.1 - 1)^2 + (i.val.2 - 1/4)^2 := by
  have tri := abs_norm_sub_norm_le (nodePt i - ⟨1, 1/4⟩) (nodePt i - swapXY (point (v/2) s))
  rw [sub_sub_sub_cancel_left] at tri
  refine ⟨‖nodePt i - ⟨1, 1/4⟩‖, norm_nonneg _, ?_, ?_⟩
  · have a := abs_lt.mp h
    have b := abs_le.mp (tri.trans (sector_near hv hs))
    rw [abs_lt]; constructor <;> linarith
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [nodePt, basePt, Complex.sub_re, Complex.sub_im]; ring

theorem index_range {i j q : ℤ} (hq0 : 0 ≤ q) {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ < q + 1 + 13/10)
    (hsq : ρ^2 = (√3 * i - 1)^2 + (j - 1/4)^2) :
    i ≤ q + 3 ∧ -(q + 3) ≤ i ∧ j ≤ 2 * (q + 3) ∧ -(2 * (q + 3)) ≤ j := by
  have hx := abs_le.mp (abs_le_of_sq_le_sq (a := √3 * i - 1) (b := ρ) (by nlinarith [sq_nonneg ((j:ℝ) - 1/4)]) h0)
  have hy := abs_le.mp (abs_le_of_sq_le_sq (a := (j:ℝ) - 1/4) (b := ρ) (by nlinarith [sq_nonneg (√3 * i - 1)]) h0)
  have h3 : 173/100 < √3 := by nlinarith [Real.sqrt_nonneg 3, root_sq]
  have hq0' : (0:ℝ) ≤ q := by exact_mod_cast hq0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · have hc' : (q:ℝ) + 4 ≤ i := by exact_mod_cast (by omega : q + 4 ≤ i)
    nlinarith [hx.2]
  · have hc' : (i:ℝ) ≤ -q - 4 := by exact_mod_cast (by omega : i ≤ -q - 4)
    nlinarith [hx.1]
  · have hc' : 2 * ((q:ℝ) + 3) + 1 ≤ j := by exact_mod_cast (by omega : 2 * (q + 3) + 1 ≤ j)
    linarith [hy.2]
  · have hc' : (j:ℝ) ≤ -(2 * ((q:ℝ) + 3)) - 1 := by exact_mod_cast (by omega : j ≤ -(2 * (q + 3)) - 1)
    linarith [hy.1]

theorem node_mem {l r : ℤ} (hl : 0 ≤ l) (hr : r ≤ 2^64) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r)
    {i : Node} {v s : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : |‖nodePt i - swapXY (point (v/2) s)‖ - d| < 1) : i.val ∈ nodes l r := by
  obtain ⟨ρ, hρ0, hρd, hsq⟩ := node_dist hv hs h
  obtain ⟨⟨i, j⟩, hij⟩ := i
  simp only at hij hsq ⊢
  have hS := S_pos
  obtain ⟨d0, d1⟩ := abs_lt.mp hρd
  have hdr : d ≤ r / S := by rwa [le_div_iff₀ hS]
  have hdl : l / S ≤ d := by rwa [div_le_iff₀ hS]
  have hr0 : 0 ≤ r := by
    have : (0:ℝ) ≤ l := by exact_mod_cast hl
    exact_mod_cast this.trans (h0.trans h1)
  have hJ := div_floor r one_pos'
  rw [one_cast] at hJ
  have hJ0 : 0 ≤ r / one := Int.ediv_nonneg hr0 one_pos'.le
  have hrS : (r:ℝ)/S ≤ 65536 := by
    rw [div_le_iff₀ hS]
    have : (r:ℝ) ≤ 2^64 := by exact_mod_cast hr
    exact this.trans (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, r / one = q := ⟨_, rfl⟩
  rw [hq] at hJ hJ0
  obtain ⟨hi1, hi2, hj1, hj2⟩ := index_range hJ0 hρ0 (by linarith [hJ.2]) hsq
  have hxe := round_x (i := i) (by
    have : (q:ℝ) ≤ 65536 := hJ.1.trans hrS
    have h1' : (i:ℝ) ≤ q + 3 := by exact_mod_cast hi1
    have h2' : -((q:ℝ) + 3) ≤ i := by exact_mod_cast hi2
    rw [abs_le]; constructor <;> linarith)
  have hC : one / 4096 = 68719476736 := by norm_num [one]
  have hxs : (rt3.scale i).c / 68719476736 - 4096 = i * rt3.c / 68719476736 - 4096 := rfl
  generalize i * rt3.c / 68719476736 - 4096 = x at hxe hxs
  have hs0 : ((x * x + (j * 4096 - 1024) * (j * 4096 - 1024) : ℤ) : ℝ) = (x:ℝ)^2 + (4096 * ((j:ℝ) - 1/4))^2 := by
    push_cast; ring
  obtain ⟨hup, hlow⟩ := planar (Y := 4096 * ((j:ℝ) - 1/4)) (P := 4096 * ρ) (by positivity)
    (by rw [mul_pow _ ρ, hsq]; ring) hxe
  rw [← hs0] at hup hlow
  have hhi := hi_end r
  have hlo := lo_end l
  simp only [nodes, List.mem_flatMap, List.mem_filterMap, List.mem_range, hC, hq]
  generalize (r + one * 21 / 16 + 68719476736) / 68719476736 = H at hhi ⊢
  generalize pos ((l - one * 21 / 16) / 68719476736) = L at hlo ⊢
  generalize x * x + (j * 4096 - 1024) * (j * 4096 - 1024) = z at hs0 hup hlow
  have hJ' : (((q + 3).toNat : ℕ) : ℤ) = q + 3 := Int.toNat_of_nonneg (by omega)
  generalize (q + 3).toNat = J at hJ' ⊢
  refine ⟨(i + J).toNat, by omega, (j + 2 * J).toNat, by omega, ?_⟩
  have ei : (((i + J).toNat : ℕ) : ℤ) - J = i := by omega
  have ej : (((j + 2 * J).toNat : ℕ) : ℤ) - 2 * J = j := by omega
  have hpar : ¬ (i + j) % 2 ≠ 0 := by
    have := Int.even_iff.mp hij; omega
  rw [ei, ej, ite_eq_right hpar, hxs]
  have hz : (0:ℝ) ≤ (z:ℝ) := by rw [hs0]; positivity
  have hzx : x * x + (j * 4096 - 1024) * (j * 4096 - 1024) = z := by
    have : ((x * x + (j * 4096 - 1024) * (j * 4096 - 1024) : ℤ) : ℝ) = z := by rw [hs0]; push_cast; ring
    exact_mod_cast this
  rw [hzx, ite_eq_left]
  constructor
  · have a : (z:ℝ) ≤ ((H + 1 : ℤ) : ℝ)^2 := by
      refine hup.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      push_cast; linarith
    have b : z ≤ (H + 1)^2 := by exact_mod_cast a
    linarith
  · rcases le_or_gt L 2 with hc | hc
    · exact Or.inl hc
    right
    have hc' : (2:ℝ) < L := by exact_mod_cast hc
    have a : ((L - 2 : ℤ) : ℝ) ≤ √(z:ℝ) := by
      refine le_trans ?_ hlow
      push_cast; linarith [hlo hc]
    have b := pow_le_pow_left₀ (by push_cast; linarith) a 2
    rw [Real.sq_sqrt hz] at b
    have c : (L - 2)^2 ≤ z := by exact_mod_cast b
    linarith

theorem nodes_even {l r : ℤ} {q : ℤ × ℤ} (h : q ∈ nodes l r) : Even (q.1 + q.2) := by
  simp only [nodes, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨a, -, b, -, h⟩ := h
  split at h
  · exact absurd h (by simp)
  · rename_i hp
    split at h
    · rw [← Option.some.inj h, Int.even_iff]; simpa using hp
    · exact absurd h (by simp)

/-! ## Sums over the nodes -/

/-- The nodes of the list. -/
noncomputable def nodeSet (l r : ℤ) : Finset Node :=
  ((nodes l r).pmap Subtype.mk fun _ h => nodes_even h).toFinset

theorem mem_nodeSet {l r : ℤ} {i : Node} (h : i.val ∈ nodes l r) : i ∈ nodeSet l r :=
  List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨i.val, h, rfl⟩)

theorem finset_le_list {ι : Type} [DecidableEq ι] (L : List ι) {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i) :
    ∑ i ∈ L.toFinset, B i ≤ (L.map B).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : i ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem h]; linarith [hB i]
    · rw [Finset.sum_insert h]; linarith

theorem nodeSet_sum {l r : ℤ} {B : Node → ℝ} {g : ℤ × ℤ → ℝ} (hB : ∀ i, 0 ≤ B i) (hg : ∀ i, B i ≤ g i.val) :
    ∑ i ∈ nodeSet l r, B i ≤ ((nodes l r).map g).sum := by
  have : ∀ (L : List (ℤ × ℤ)) (hL : ∀ q ∈ L, Even (q.1 + q.2)),
      ((L.pmap Subtype.mk hL : List Node).map B).sum ≤ (L.map g).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons q L ih =>
      intro hL
      rw [List.pmap_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact add_le_add (hg ⟨q, _⟩) (ih _)
  exact (finset_le_list _ hB).trans (this _ _)

theorem boxVal_still {h : ℕ} {m : Motion} {i : Node}
    (hv : vel ((velT h).getD m.val #[]) i.val.1 i.val.2 = (0, 0)) (d : ℝ) (a b : ℤ) (k : ℕ) :
    boxVal m i d a b k = 0 := by
  rw [vel_eq] at hv
  have hz : nodeVel m i = 0 := Arc.velocity_zero (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have : (fun v s => nodeLoss m i v s d) = fun _ _ => 0 := funext fun v => funext fun s => nodeLoss_still hz v s d
  unfold boxVal
  rw [this, boxInt_zero, zero_mul]

attribute [local irreducible] Cert.refine omegaT

/-- One cell and one motion. -/
theorem job_bound (hC : CostSound) (h : ℕ) {l r : ℤ} (thr : ℤ) (hl : rmin' ≤ l) (hlr : l < r) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) (a b : Fin 16) (m : Motion) (lam : ℕ) :
    wc (a,b) * 10^18 * lam * ∑ i ∈ nodeSet l r, boxVal m i d a.val b.val 0 ≤
      mix l r (d * S) (jobSum (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr (16*a.val+b.val) m.val lam) := by
  unfold jobSum
  split
  · rename_i hz
    rw [hz, mix_zero]; simp
  extract_lets V o W D t p
  rw [mix_mul]
  have hW : (W:ℝ) = wc (a,b) * 10^18 * lam := by
    unfold W; push_cast; rw [omegaT_eq]
  have hW0 : (0:ℝ) ≤ W := by
    rw [hW]; exact mul_nonneg (mul_nonneg (wc_range _).1 (by norm_num)) (Nat.cast_nonneg _)
  rw [← hW]
  apply mul_le_mul_of_nonneg_left _ hW0
  unfold p
  rw [mix_sum, List.map_map]
  have ha := a.isLt
  have hb := b.isLt
  have ea : (16*a.val+b.val)/16 = a.val := by omega
  have eb : (16*a.val+b.val)%16 = b.val := by omega
  apply nodeSet_sum
  · exact fun i => boxVal_nonneg m i d (by omega) (by omega)
  · intro i
    dsimp only [Function.comp]
    split
    · rename_i hv
      rw [mix_zero, boxVal_still hv]
    · unfold D
      rw [ea, eb]
      exact refine_bound hC h hl hlr m i t h0 h1 12 a.val b.val 0 le_rfl (by omega) (by omega) (by omega) (by omega)

/-! ## Sum over cells and motions -/

theorem sum_cells (f : ℕ → ℝ) :
    ((List.range 256).map f).sum = ∑ a : Fin 16, ∑ b : Fin 16, f (16*a.val+b.val) := by
  have h1 (n : ℕ) : ((List.range n).map f).sum = ∑ c ∈ Finset.range n, f c := rfl
  have h2 : ∀ (n : ℕ), ∑ c ∈ Finset.range (16*n), f c =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range 16, f (16*a+b) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_add]
  rw [h1, show 256 = 16*16 from rfl, h2, Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_range _

/-- The unscaled pair of `total`. -/
def rawTotal (h : ℕ) (l r thr : ℤ) : ℤ × ℤ :=
  sumP ((List.range 256).map fun c =>
    let e := polT.getD c (0, 0, 0)
    addP (jobSum (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr c e.1 e.2.2)
      (jobSum (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr c e.2.1 (1000000000 - e.2.2)))

/-- 240√3/(2π·256). -/
noncomputable def factorR : ℝ := 240 * √3 * π⁻¹ / 512

theorem factorR_le : factorR * S ≤ factorD := by
  have h3 : rt3.Has √3 := by
    have h := (Ball.has_ofInt 3).sqrt (by norm_num)
    have h' : (Ball.ofInt 3).sqrt.Has √3 := by simpa using h
    exact h'
  have hp : piB.inv.Has π⁻¹ := has_pi.inv (by decide +kernel)
  have := (((h3.scale 240).mul hp).divN (n := 512) (by norm_num)).le_hi
  simpa [factorR, factorD] using this

attribute [local irreducible] jobSum polT nodes

theorem D_le_raw (hC : CostSound) (h : ℕ) {l r : ℤ} (thr : ℤ) (hl : rmin' ≤ l) (hlr : l < r) (hr : r ≤ 2^64)
    {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    D d * (S^2 * 10^27) ≤ factorR * mix l r (d * S) (rawTotal h l r thr) := by
  have hl0 : 0 ≤ l := le_trans (by norm_num [rmin']) hl
  have hd : 0 ≤ d := by
    have : (0:ℝ) ≤ l := by exact_mod_cast hl0
    exact nonneg_of_mul_nonneg_left (this.trans h0) S_pos
  have key := D_le_boxes hd (fun _ _ _ => nodeSet l r) (fun a b m _ i _ v hv s hs hh => by
    have ha : ((a.val:ℝ)+1) ≤ 16 := by exact_mod_cast a.isLt
    have hb : ((b.val:ℝ)+1) ≤ 16 := by exact_mod_cast b.isLt
    have a0 : (0:ℝ) ≤ a.val := Nat.cast_nonneg _
    have b0 : (0:ℝ) ≤ b.val := Nat.cast_nonneg _
    exact mem_nodeSet (node_mem hl0 hr h0 h1 (v := v) (s := s)
      ⟨(by positivity : (0:ℝ) ≤ a.val/16).trans hv.1, hv.2.trans (by linarith)⟩
      ⟨(by positivity : (0:ℝ) ≤ b.val/16).trans hs.1, hs.2.trans (by linarith)⟩ hh))
  have hbox (m : Motion) (i : Node) (a b : Fin 16) :
      boxInt (fun v s => nodeLoss m i v s d) (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16) =
        boxVal m i d a.val b.val 0 * (1 / (512*π*S^2)) := by
    unfold boxVal
    simp only [pow_zero, mul_one, Int.cast_natCast]
    have : (0:ℝ) < S := S_pos
    have := Real.pi_pos
    field_simp
    ring
  simp only [hbox, ← Finset.sum_mul] at key
  have hS : (0:ℝ) < S^2 * 10^27 := by positivity
  refine (mul_le_mul_of_nonneg_right key hS.le).trans ?_
  unfold rawTotal
  rw [mix_sum, List.map_map, sum_cells, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  obtain ⟨e1, e2, e3, e4⟩ := polT_eq a b
  dsimp only [Function.comp]
  rw [mix_add, e1, e2]
  have j1 := job_bound hC h thr hl hlr h0 h1 a b (policy a b).left (polT.getD (16*a.val+b.val) (0,0,0)).2.2
  have j2 := job_bound hC h thr hl hlr h0 h1 a b (policy a b).right
    (1000000000 - (polT.getD (16*a.val+b.val) (0,0,0)).2.2)
  rw [Nat.cast_sub e3] at j2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add j1 j2) (by unfold factorR; positivity))
  rw [← e4]
  unfold factorR
  have := S_pos
  have := Real.pi_pos
  push_cast
  field_simp
  ring

theorem D_nonneg (d : ℝ) : 0 ≤ D d := by
  rw [D_box]
  exact mul_nonneg (by positivity) (boxInt_nonneg le_rfl le_rfl fun v s => (fraction_range _ _ _).1)

theorem boundD_eq (h : ℕ) (l r thr : ℤ) : boundD (buildAngles h) (velT h) l r thr =
    (((rawTotal h l r thr).1 / (one * 1000000000000000000000000000) + 1) * factorD / one + 1,
      ((rawTotal h l r thr).2 / (one * 1000000000000000000000000000) + 1) * factorD / one + 1) := rfl

theorem boundD_of (hC : CostSound) (h : ℕ) {l r thr : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (hr : r ≤ 2^64) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    let p := boundD (buildAngles h) (velT h) l r thr
    D d * S ≤ ((r - d*S) * p.1 + (d*S - l) * p.2) / (r - l) := by
  intro p
  have raw := D_le_raw hC h thr hl hlr hr h0 h1
  change D d * S ≤ mix l r (d * S) p
  have hp : p = _ := boundD_eq h l r thr
  generalize rawTotal h l r thr = P at raw hp
  have hS := S_pos
  have hF : 0 < factorR := by unfold factorR; have := Real.pi_pos; positivity
  have hm : (0:ℤ) < one * 1000000000000000000000000000 := by norm_num [one]
  have hone : (((one * 1000000000000000000000000000 : ℤ)) : ℝ) = S * 10^27 := by push_cast; rw [one_cast]; norm_num
  have q1 (z : ℤ) : (1/(S * 10^27)) * (z:ℝ) + 0 ≤ ((z / (one * 1000000000000000000000000000) + 1 : ℤ) : ℝ) := by
    have := (div_floor z hm).2
    rw [hone] at this
    push_cast at this ⊢
    rw [add_zero, one_div, inv_mul_eq_div]; exact this.le
  set t : ℤ × ℤ := (P.1 / (one * 1000000000000000000000000000) + 1, P.2 / (one * 1000000000000000000000000000) + 1)
    with ht
  have s1 : 1/(S * 10^27) * mix l r (d*S) P + 0 ≤ mix l r (d*S) t := mix_le hlr h0 h1 (q1 _) (q1 _)
  have q2 (z : ℤ) : ((factorD:ℝ)/S) * (z:ℝ) + 0 ≤ ((z * factorD / one + 1 : ℤ) : ℝ) := by
    have := (div_floor (z * factorD) one_pos').2
    rw [one_cast] at this
    push_cast at this ⊢
    rw [add_zero, div_mul_eq_mul_div, mul_comm]; exact this.le
  have s2 : (factorD:ℝ)/S * mix l r (d*S) t + 0 ≤ mix l r (d*S) p := by
    rw [hp]; exact mix_le hlr h0 h1 (q2 _) (q2 _)
  have hP0 : 0 ≤ mix l r (d*S) P := by
    have : 0 ≤ factorR * mix l r (d*S) P := (mul_nonneg (D_nonneg d) (by positivity)).trans raw
    exact nonneg_of_mul_nonneg_right this hF
  have ht0 : 0 ≤ mix l r (d*S) t := le_trans (by positivity) s1
  have s3 : D d * S ≤ factorR * mix l r (d*S) t := by
    have a : D d * S = 1/(S * 10^27) * (D d * (S^2 * 10^27)) := by field_simp
    rw [a]
    refine (mul_le_mul_of_nonneg_left raw (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm (1/(S * 10^27)) factorR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hF.le
  have s4 : factorR ≤ factorD / S := by rw [le_div_iff₀ hS]; exact factorR_le
  rw [add_zero] at s2
  exact s3.trans ((mul_le_mul_of_nonneg_right s4 ht0).trans s2)

end Cert
