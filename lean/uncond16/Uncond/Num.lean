import UncondCore.Num
import Mathlib

/-!
# Soundness of the fixed point arithmetic

`Ball.Has a x` and `AF.Has a y s d x` say that x is enclosed by a (scale 2^48).
Each operation of `UncondCore.Num` preserves enclosures of the corresponding real function.
-/

open scoped Real
namespace Cert

noncomputable abbrev S : ℝ := 2^48
theorem S_pos : (0:ℝ) < S := by norm_num
theorem one_cast : ((one : ℤ) : ℝ) = S := by norm_num [one]
theorem one_pos' : (0:ℤ) < one := by norm_num [one]

theorem div_floor (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < ((a / b : ℤ) : ℝ) + 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']; exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [div_lt_iff₀ hb']; exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem sh_floor (a : ℤ) : ((sh a : ℤ) : ℝ) ≤ a / S ∧ (a : ℝ) / S < (sh a : ℝ) + 1 := by
  have e : sh a = a / one := by
    unfold sh one; rw [Int.shiftRight_eq_div_pow]; norm_num
  rw [e]
  simpa only [one_cast] using div_floor a one_pos'

theorem iabs_cast (a : ℤ) : ((iabs a : ℤ) : ℝ) = |(a : ℝ)| := by
  unfold iabs
  split
  · rw [abs_of_neg (by exact_mod_cast ‹a < 0›)]; push_cast; rfl
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.mp ‹_›)]

theorem pos_cast (a : ℤ) : ((pos a : ℤ) : ℝ) = max 0 (a : ℝ) := by
  unfold pos
  split
  · rw [max_eq_left (by exact_mod_cast (‹a < 0›).le)]; simp
  · rw [max_eq_right (by exact_mod_cast not_lt.mp ‹_›)]

/-! ## Balls -/

def Ball.Has (a : Ball) (x : ℝ) : Prop := |x * S - a.c| ≤ a.e

namespace Ball
variable {a b : Ball} {x y : ℝ}

theorem Has.nonneg (h : a.Has x) : (0:ℝ) ≤ a.e := (abs_nonneg _).trans h
theorem Has.lo_le (h : a.Has x) : (a.lo : ℝ) ≤ x * S := by
  have := abs_le.mp h; unfold lo; push_cast; linarith
theorem Has.le_hi (h : a.Has x) : x * S ≤ (a.hi : ℝ) := by
  have := abs_le.mp h; unfold hi; push_cast; linarith
theorem Has.mag (h : a.Has x) : |x * S| ≤ |(a.c : ℝ)| + a.e := by
  have := abs_add_le (x * S - a.c) a.c
  rw [sub_add_cancel] at this
  have h' : |x * S - a.c| ≤ a.e := h
  linarith

theorem has_ofInt (n : ℤ) : (ofInt n).Has n := by simp [Has, ofInt, one_cast]
theorem has_exact (n : ℤ) : (⟨n, 0⟩ : Ball).Has (n / S) := by
  simp [Has, div_mul_cancel₀ _ S_pos.ne']

theorem has_rat (p : ℤ) {q : ℕ} (hq : 0 < q) : (rat p q).Has ((p : ℝ) / q) := by
  have h := div_floor (p * one) (b := (q : ℤ)) (by exact_mod_cast hq)
  push_cast [one_cast] at h
  unfold Has rat
  rw [abs_le]
  have e : (p : ℝ) / q * S = p * S / q := by ring
  rw [e]
  push_cast
  constructor <;> linarith [h.1, h.2]

theorem Has.add (hx : a.Has x) (hy : b.Has y) : (a.add b).Has (x + y) := by
  have h₁ := abs_le.mp hx; have h₂ := abs_le.mp hy
  unfold Has Ball.add; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.sub (hx : a.Has x) (hy : b.Has y) : (a.sub b).Has (x - y) := by
  have h₁ := abs_le.mp hx; have h₂ := abs_le.mp hy
  unfold Has Ball.sub; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.neg (hx : a.Has x) : a.neg.Has (-x) := by
  have h₁ := abs_le.mp hx
  unfold Has Ball.neg; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2]

theorem Has.widen (hx : a.Has x) {r : ℤ} (h : |y - x| * S ≤ r) : (a.widen r).Has y := by
  unfold Has Ball.widen at *
  have e : y * S - a.c = (y - x) * S + (x * S - a.c) := by ring
  rw [e]; push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos S_pos]; linarith

theorem Has.mul (hx : a.Has x) (hy : b.Has y) : (a.mul b).Has (x * y) := by
  have m := hx.mag
  have key : |(x * S) * (y * S) - a.c * b.c| ≤ (|(a.c:ℝ)| + a.e) * b.e + |(b.c:ℝ)| * a.e := by
    have e : (x * S) * (y * S) - a.c * b.c =
        (x * S) * (y * S - b.c) + b.c * (x * S - a.c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (x * S), abs_mul (b.c:ℝ)]
    exact add_le_add (mul_le_mul m hy (abs_nonneg _) (by linarith [abs_nonneg (a.c:ℝ), hx.nonneg]))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have h₁ := sh_floor (a.c * b.c)
  have h₂ := sh_floor ((iabs a.c + a.e) * b.e + iabs b.c * a.e)
  push_cast [iabs_cast] at h₁ h₂
  have key' := div_le_div_of_nonneg_right key S_pos.le
  rw [← abs_of_pos S_pos, ← abs_div, abs_of_pos S_pos, sub_div] at key'
  have e : (x * S) * (y * S) / S = x * y * S := by field_simp
  rw [e] at key'
  unfold Has Ball.mul
  push_cast
  rw [abs_le] at key' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, key'.1, key'.2]

theorem Has.scale (hx : a.Has x) (n : ℤ) : (a.scale n).Has (n * x) := by
  unfold Has Ball.scale at *
  push_cast [iabs_cast]
  have e : (n:ℝ) * x * S - n * a.c = n * (x * S - a.c) := by ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem Has.divN (hx : a.Has x) {n : ℕ} (hn : 0 < n) : (a.divN n).Has (x / n) := by
  have hz : (0:ℤ) < n := by exact_mod_cast hn
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ := div_floor a.c hz
  have h₂ := div_floor a.e hz
  have k := div_le_div_of_nonneg_right hx hr.le
  rw [← abs_of_pos hr, ← abs_div, abs_of_pos hr, sub_div] at k
  have e : x * S / n = x / n * S := by ring
  rw [e] at k
  unfold Has Ball.divN
  push_cast at h₁ h₂ ⊢
  rw [abs_le] at k ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, k.1, k.2]

theorem toNat_le_max (z : ℤ) : ((z.toNat : ℕ) : ℝ) = max (z : ℝ) 0 := by
  have : ((z.toNat : ℕ) : ℤ) = max z 0 := Int.toNat_eq_max z
  exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) this

theorem sqrt_low {v : ℤ} (hx : 0 ≤ x) (h : (v:ℝ) ≤ x * S) :
    ((Nat.sqrt ((v * one).toNat) : ℕ) : ℝ) ≤ √x * S := by
  have h₁ : ((Nat.sqrt ((v * one).toNat) : ℕ) : ℝ)^2 ≤ (((v * one).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' _
  rw [toNat_le_max] at h₁
  push_cast [one_cast] at h₁
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt hx]
  refine h₁.trans (max_le ?_ (by positivity))
  have := mul_le_mul_of_nonneg_right h S_pos.le
  linarith

theorem sqrt_high {v : ℤ} (hx : 0 ≤ x) (h : x * S ≤ (v:ℝ)) :
    √x * S < ((Nat.sqrt ((v * one).toNat) : ℕ) : ℝ) + 1 := by
  have h₁ : (((v * one).toNat : ℕ) : ℝ) < (((Nat.sqrt ((v * one).toNat) : ℕ) : ℝ) + 1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' _
  rw [toNat_le_max] at h₁
  push_cast [one_cast] at h₁
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hx]
  refine lt_of_le_of_lt ?_ ((le_max_left _ _).trans_lt h₁)
  have := mul_le_mul_of_nonneg_right h S_pos.le
  linarith

theorem Has.sqrt (hx : a.Has x) (h0 : 0 ≤ x) : a.sqrt.Has (√x) := by
  have l := sqrt_low h0 hx.lo_le
  have u := sqrt_high h0 hx.le_hi
  unfold Has Ball.sqrt
  dsimp only
  set L : ℤ := ((Nat.sqrt ((a.lo * one).toNat) : ℕ) : ℤ) with hL
  set U : ℤ := ((Nat.sqrt ((a.hi * one).toNat) : ℕ) : ℤ) + 1 with hU
  have l' : (L : ℝ) ≤ √x * S := by rw [hL]; exact_mod_cast l
  have u' : √x * S < (U : ℝ) := by rw [hU]; push_cast; exact_mod_cast u
  have lu : L < U := by exact_mod_cast l'.trans_lt u'
  have c₁ : L ≤ (L + U) / 2 := by omega
  have c₂ : (L + U) / 2 ≤ U := by omega
  have c₁' : (L : ℝ) ≤ (((L + U) / 2 : ℤ) : ℝ) := by exact_mod_cast c₁
  have c₂' : (((L + U) / 2 : ℤ) : ℝ) ≤ U := by exact_mod_cast c₂
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem Has.pos (hx : a.Has x) (h : 0 < a.lo) : 0 < x := by
  have h' : (0:ℝ) < a.lo := by exact_mod_cast h
  exact pos_of_mul_pos_left (h'.trans_le hx.lo_le) S_pos.le

theorem Has.inv (hx : a.Has x) (h : 0 < a.lo) : a.inv.Has x⁻¹ := by
  have hp := hx.pos h
  have h' : (0:ℝ) < a.lo := by exact_mod_cast h
  have he := hx.nonneg
  have hc : (0:ℝ) < a.c := by unfold Ball.lo at h'; push_cast at h'; linarith
  have hc' : 0 < a.c := by exact_mod_cast hc
  have h₁ := div_floor (one * one) hc'
  have h₂ := div_floor (one * one * a.e) (mul_pos hc' h)
  push_cast [one_cast] at h₁ h₂
  have hX : 0 < x * S := mul_pos hp S_pos
  have k : |x⁻¹ * S - S * S / a.c| ≤ S * S * a.e / (a.c * a.lo) := by
    have e : x⁻¹ * S - S * S / a.c = -(S * S * (x * S - a.c)) / (a.c * (x * S)) := by
      field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos S_pos S_pos), abs_of_pos (mul_pos hc hX)]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_left hx.lo_le hc.le
  unfold Has Ball.inv
  push_cast [one_cast]
  rw [abs_le] at k ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, k.1, k.2]

end Ball

/-! ## Affine forms -/

/-- Points of the box. -/
def InBox (y s d : ℝ) : Prop := |y| ≤ 1 ∧ |s| ≤ 1 ∧ |d| ≤ 1

def AF.lin (a : AF) (y s d : ℝ) : ℝ := a.c + a.y * y + a.s * s + a.d * d
def AF.Has (a : AF) (y s d x : ℝ) : Prop := |x * S - a.lin y s d| ≤ a.e

namespace AF
variable {a b : AF} {k : Ball} {y s d u v : ℝ}

theorem unit_mul {p q : ℝ} (h : |q| ≤ 1) : |p * q| ≤ |p| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h

theorem lin_rad (a : AF) (hb : InBox y s d) : |a.lin y s d - a.c| ≤ a.rad := by
  unfold lin rad
  push_cast [iabs_cast]
  have e : (a.c:ℝ) + a.y * y + a.s * s + a.d * d - a.c = a.y * y + a.s * s + a.d * d := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith [unit_mul (p := (a.y:ℝ)) hb.1, unit_mul (p := (a.s:ℝ)) hb.2.1, unit_mul (p := (a.d:ℝ)) hb.2.2]

theorem rad_nonneg (a : AF) : (0:ℝ) ≤ a.rad := by unfold rad; push_cast [iabs_cast]; positivity
theorem Has.nonneg (h : a.Has y s d u) : (0:ℝ) ≤ a.e := (abs_nonneg _).trans h

theorem Has.near (h : a.Has y s d u) (hb : InBox y s d) : |u * S - a.c| ≤ a.rad + a.e := by
  have e : u * S - a.c = (a.lin y s d - a.c) + (u * S - a.lin y s d) := by ring
  rw [e]; exact (abs_add_le _ _).trans (add_le_add (lin_rad a hb) h)

theorem Has.lo_le (h : a.Has y s d u) (hb : InBox y s d) : (a.lo : ℝ) ≤ u * S := by
  have := abs_le.mp (h.near hb); unfold lo; push_cast; linarith
theorem Has.le_hi (h : a.Has y s d u) (hb : InBox y s d) : u * S ≤ (a.hi : ℝ) := by
  have := abs_le.mp (h.near hb); unfold hi; push_cast; linarith
theorem Has.mag_le (h : a.Has y s d u) (hb : InBox y s d) : |u * S| ≤ (a.mag : ℝ) := by
  have := abs_add_le (u * S - a.c) a.c
  rw [sub_add_cancel] at this
  unfold mag; push_cast [iabs_cast]; linarith [h.near hb]
theorem Has.pos (h : a.Has y s d u) (hb : InBox y s d) (hl : 0 < a.lo) : 0 < u := by
  have h' : (0:ℝ) < a.lo := by exact_mod_cast hl
  exact pos_of_mul_pos_left (h'.trans_le (h.lo_le hb)) S_pos.le
theorem Has.nn (h : a.Has y s d u) (hb : InBox y s d) (hl : 0 ≤ a.lo) : 0 ≤ u := by
  have h' : (0:ℝ) ≤ a.lo := by exact_mod_cast hl
  exact nonneg_of_mul_nonneg_left (h'.trans (h.lo_le hb)) S_pos

theorem Has.ofBall (h : k.Has u) : (ofBall k).Has y s d u := by
  simpa [Has, AF.ofBall, lin, Ball.Has] using h

theorem Has.add (hu : a.Has y s d u) (hv : b.Has y s d v) : (a.add b).Has y s d (u + v) := by
  have h₁ := abs_le.mp hu; have h₂ := abs_le.mp hv
  unfold Has lin at *; unfold AF.add; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.sub (hu : a.Has y s d u) (hv : b.Has y s d v) : (a.sub b).Has y s d (u - v) := by
  have h₁ := abs_le.mp hu; have h₂ := abs_le.mp hv
  unfold Has lin at *; unfold AF.sub; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.addB (hu : a.Has y s d u) (hv : k.Has v) : (a.addB k).Has y s d (u + v) := by
  have h₁ := abs_le.mp hu; have h₂ := abs_le.mp hv
  unfold Has lin at *; unfold AF.addB; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.addI (hu : a.Has y s d u) (n : ℤ) : (a.addI n).Has y s d (u + n / S) := by
  have h₁ := abs_le.mp hu
  have e : (n:ℝ) / S * S = n := div_mul_cancel₀ _ S_pos.ne'
  unfold Has lin at *; unfold AF.addI; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2]

theorem Has.addOne (hu : a.Has y s d u) (n : ℤ) : (a.addI (n * one)).Has y s d (u + n) := by
  have := hu.addI (n * one)
  push_cast [one_cast] at this
  rwa [mul_div_cancel_right₀ _ S_pos.ne'] at this

theorem Has.neg (hu : a.Has y s d u) : a.neg.Has y s d (-u) := by
  have h₁ := abs_le.mp hu
  unfold Has lin at *; unfold AF.neg; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2]

theorem Has.addUp (hu : a.Has y s d u) {r : ℤ} (h0 : 0 ≤ v - u) (h1 : (v - u) * S ≤ r) :
    (a.addUp r).Has y s d v := by
  have h₁ := abs_le.mp hu
  have h₂ := div_floor r (b := 2) (by norm_num)
  have h₃ := mul_nonneg h0 S_pos.le
  have h₄ : (r:ℝ) ≤ 2 * ((r / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (show r ≤ 2 * (r / 2) + 1 by omega)
  unfold Has lin at *; unfold AF.addUp; push_cast at h₂ ⊢; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem Has.widen (hu : a.Has y s d u) {r : ℤ} (h : |v - u| * S ≤ r) : (a.widen r).Has y s d v := by
  have h₁ := abs_le.mp hu
  have h₂ : |(v - u) * S| ≤ r := by rwa [abs_mul, abs_of_pos S_pos]
  have h₃ := abs_le.mp h₂
  unfold Has lin at *; unfold AF.widen; push_cast; rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]

/-- Rounding the four coefficients down costs less than 4 units on the box. -/
theorem round_lin (p q r t : ℤ) (hb : InBox y s d) :
    |((p:ℝ) + q * y + r * s + t * d) / S - (sh p + sh q * y + sh r * s + sh t * d)| ≤ 4 := by
  have h (z : ℤ) : |(z:ℝ) / S - sh z| ≤ 1 := by
    have := sh_floor z; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have g (z : ℤ) {w : ℝ} (hw : |w| ≤ 1) : |((z:ℝ) / S - sh z) * w| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (h z) hw (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have e : ((p:ℝ) + q * y + r * s + t * d) / S - (sh p + sh q * y + sh r * s + sh t * d) =
      ((p:ℝ) / S - sh p) + ((q:ℝ) / S - sh q) * y + ((r:ℝ) / S - sh r) * s + ((t:ℝ) / S - sh t) * d := by
    ring
  rw [e, abs_le]
  have h₁ := abs_le.mp (h p); have h₂ := abs_le.mp (g q hb.1)
  have h₃ := abs_le.mp (g r hb.2.1); have h₄ := abs_le.mp (g t hb.2.2)
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

theorem Has.mulB (hu : a.Has y s d u) (hb : InBox y s d) (hk : k.Has v) :
    (a.mulB k).Has y s d (u * v) := by
  have m := hu.mag_le hb
  have key : |(u * S) * (v * S) - a.lin y s d * k.c| ≤ |(k.c:ℝ)| * a.e + k.e * a.mag := by
    have e : (u * S) * (v * S) - a.lin y s d * k.c =
        k.c * (u * S - a.lin y s d) + (v * S - k.c) * (u * S) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul hk m (abs_nonneg _) hk.nonneg)
  have h₂ := sh_floor (iabs k.c * a.e + k.e * a.mag)
  push_cast [iabs_cast] at h₂
  have key' := div_le_div_of_nonneg_right key S_pos.le
  rw [← abs_of_pos S_pos, ← abs_div, abs_of_pos S_pos, sub_div] at key'
  have e : (u * S) * (v * S) / S = u * v * S := by field_simp
  have r := round_lin (a.c * k.c) (a.y * k.c) (a.s * k.c) (a.d * k.c) hb
  have f : a.lin y s d * k.c = ((a.c * k.c : ℤ):ℝ) + ((a.y * k.c : ℤ):ℝ) * y +
      ((a.s * k.c : ℤ):ℝ) * s + ((a.d * k.c : ℤ):ℝ) * d := by unfold lin; push_cast; ring
  rw [e, f] at key'
  unfold Has
  show |u * v * S - ((sh (a.c * k.c) : ℤ) + (sh (a.y * k.c) : ℤ) * y + (sh (a.s * k.c) : ℤ) * s +
    (sh (a.d * k.c) : ℤ) * d)| ≤ ((sh (iabs k.c * a.e + k.e * a.mag) + 5 : ℤ) : ℝ)
  push_cast
  rw [abs_le] at key' r ⊢
  constructor <;> linarith [h₂.1, h₂.2, key'.1, key'.2, r.1, r.2]

theorem Has.mul (hu : a.Has y s d u) (hv : b.Has y s d v) (hb : InBox y s d) :
    (a.mul b).Has y s d (u * v) := by
  set A := a.lin y s d with hA
  set B := b.lin y s d with hB
  have ra := lin_rad a hb
  have rb := lin_rad b hb
  have na : |A| ≤ |(a.c:ℝ)| + a.rad := by
    have := abs_add_le (A - a.c) a.c; rw [sub_add_cancel] at this; linarith
  have nb : |B| ≤ |(b.c:ℝ)| + b.rad := by
    have := abs_add_le (B - b.c) b.c; rw [sub_add_cancel] at this; linarith
  have hu' : |u * S - A| ≤ a.e := hu
  have hv' : |v * S - B| ≤ b.e := hv
  let L := (a.c:ℝ) * b.c + a.c * (B - b.c) + b.c * (A - a.c)
  have key : |(u * S) * (v * S) - L| ≤ a.rad * b.rad + (|(a.c:ℝ)| + a.rad) * b.e +
      (|(b.c:ℝ)| + b.rad + b.e) * a.e := by
    have e : (u * S) * (v * S) - L = (A - a.c) * (B - b.c) + A * (v * S - B) +
        (B + (v * S - B)) * (u * S - A) := by unfold L; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul ra rb (abs_nonneg _) (rad_nonneg a)
    · exact mul_le_mul na hv' (abs_nonneg _) (by linarith [abs_nonneg (a.c:ℝ), rad_nonneg a])
    · exact mul_le_mul ((abs_add_le _ _).trans (add_le_add nb hv')) hu' (abs_nonneg _)
        (by linarith [abs_nonneg (b.c:ℝ), rad_nonneg b, hv.nonneg])
  have h₂ := sh_floor (a.rad * b.rad + (iabs a.c + a.rad) * b.e + (iabs b.c + b.rad + b.e) * a.e)
  push_cast [iabs_cast] at h₂
  have key' := div_le_div_of_nonneg_right key S_pos.le
  rw [← abs_of_pos S_pos, ← abs_div, abs_of_pos S_pos, sub_div] at key'
  have e : (u * S) * (v * S) / S = u * v * S := by field_simp
  have r := round_lin (a.c * b.c) (a.c * b.y + b.c * a.y) (a.c * b.s + b.c * a.s)
    (a.c * b.d + b.c * a.d) hb
  have f : L = ((a.c * b.c : ℤ):ℝ) + ((a.c * b.y + b.c * a.y : ℤ):ℝ) * y +
      ((a.c * b.s + b.c * a.s : ℤ):ℝ) * s + ((a.c * b.d + b.c * a.d : ℤ):ℝ) * d := by
    unfold L; rw [hA, hB]; unfold lin; push_cast; ring
  rw [e, f] at key'
  unfold Has
  show |u * v * S - ((sh (a.c * b.c) : ℤ) + (sh (a.c * b.y + b.c * a.y) : ℤ) * y +
    (sh (a.c * b.s + b.c * a.s) : ℤ) * s + (sh (a.c * b.d + b.c * a.d) : ℤ) * d)| ≤
    ((sh (a.rad * b.rad + (iabs a.c + a.rad) * b.e + (iabs b.c + b.rad + b.e) * a.e) + 5 : ℤ) : ℝ)
  push_cast
  rw [abs_le] at key' r ⊢
  constructor <;> linarith [h₂.1, h₂.2, key'.1, key'.2, r.1, r.2]

theorem Has.inv (hu : a.Has y s d u) (hb : InBox y s d) (hl : 0 < a.lo) : a.inv.Has y s d u⁻¹ := by
  have hp := hu.pos hb hl
  have hl' : (0:ℝ) < a.lo := by exact_mod_cast hl
  set q : ℤ := one * one / a.c with hq
  set t := (a.mulB ⟨q, 0⟩).neg.addI one with ht
  have h₁ : t.Has y s d (1 - q / S * u) := by
    have := ((hu.mulB hb (Ball.has_exact q)).neg.addOne 1)
    simp only [one_mul, Int.cast_one] at this
    convert this using 1; ring
  have m := h₁.mag_le hb
  have h₂ : ((t.addI one).mulB ⟨q, 0⟩).Has y s d (q / S * (1 + (1 - q / S * u))) := by
    have := (h₁.addOne 1).mulB hb (Ball.has_exact q)
    simp only [one_mul, Int.cast_one] at this
    convert this using 1; ring
  have e : u⁻¹ - q / S * (1 + (1 - q / S * u)) = (1 - q / S * u)^2 / u := by field_simp; ring
  have f := div_floor (t.mag * t.mag) hl
  push_cast at f
  refine h₂.addUp (by rw [e]; positivity) ?_
  rw [e]
  push_cast
  refine le_trans ?_ f.2.le
  have g : (1 - q / S * u)^2 / u * S = ((1 - q / S * u) * S)^2 / (u * S) := by field_simp
  rw [g, ← sq_abs, sq]
  exact div_le_div₀ (mul_self_nonneg _) (mul_self_le_mul_self (abs_nonneg _) m) hl' (hu.lo_le hb)

theorem Has.sqrt (hu : a.Has y s d u) (hb : InBox y s d) (hl : 0 ≤ a.lo) {q : ℤ} (hq : 0 < q) :
    (a.sqrt q).Has y s d (√u) := by
  have hp := hu.nn hb hl
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set t := a.addB ⟨-sh (q * q), 1⟩ with ht
  set Q : ℝ := q / S with hQ
  have Qp : 0 < Q := div_pos hq' S_pos
  have h₁ : t.Has y s d (u - Q^2) := by
    have : (⟨-sh (q * q), 1⟩ : Ball).Has (-Q^2) := by
      have f := sh_floor (q * q)
      push_cast at f
      have e : -Q^2 * S = -((q:ℝ) * q / S) := by rw [hQ]; field_simp
      unfold Ball.Has; rw [e]; push_cast; rw [abs_le]
      constructor <;> linarith [f.1, f.2]
    simpa [sub_eq_add_neg] using hu.addB this
  have m := h₁.mag_le hb
  have hk : (⟨one * one / (2 * q), 1⟩ : Ball).Has (1 / (2 * Q)) := by
    have f := div_floor (one * one) (b := 2 * q) (by omega)
    push_cast [one_cast] at f
    have e : 1 / (2 * Q) * S = S * S / (2 * q) := by rw [hQ]; field_simp
    unfold Ball.Has; rw [e]; push_cast; rw [abs_le]
    constructor <;> linarith [f.1, f.2]
  have h₂ := (h₁.mulB hb hk).addI q
  have e : (u - Q^2) * (1 / (2 * Q)) + Q - √u = (√u - Q)^2 / (2 * Q) := by
    have := Real.sq_sqrt hp
    field_simp; linear_combination -this
  have f := div_floor (t.mag * t.mag * one * one) (b := 2 * q * q * q) (by positivity)
  push_cast [one_cast] at f
  have goal : ((((t.mulB ⟨one * one / (2 * q), 1⟩).addI q).neg.addUp
      (t.mag * t.mag * one * one / (2 * q * q * q) + 1)).neg).Has y s d (-(-√u)) := by
    refine (h₂.neg.addUp ?_ ?_).neg
    · rw [show -√u - -((u - Q^2) * (1 / (2 * Q)) + q / S) =
        (u - Q^2) * (1 / (2 * Q)) + Q - √u by rw [hQ]; ring, e]
      positivity
    · rw [show -√u - -((u - Q^2) * (1 / (2 * Q)) + q / S) =
        (u - Q^2) * (1 / (2 * Q)) + Q - √u by rw [hQ]; ring, e]
      push_cast
      refine le_trans ?_ f.2.le
      have near : |√u - Q| ≤ |u - Q^2| / Q := by
        rw [le_div_iff₀ Qp, show u - Q^2 = (√u - Q) * (√u + Q) by
          linear_combination -(Real.sq_sqrt hp), abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity)]; linarith [Real.sqrt_nonneg u]
      have sq' : (√u - Q)^2 ≤ (|u - Q^2| / Q)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) near 2
      have mm : (|(u - Q^2) * S|)^2 ≤ (t.mag:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) m 2
      calc (√u - Q)^2 / (2 * Q) * S ≤ (|u - Q^2| / Q)^2 / (2 * Q) * S := by gcongr
        _ = (|(u - Q^2) * S|)^2 * S * S / (2 * q * q * q) := by
          rw [abs_mul, abs_of_pos S_pos, hQ]; field_simp
        _ ≤ t.mag * t.mag * S * S / (2 * q * q * q) := by
          rw [← sq (t.mag:ℝ)]; gcongr
  rw [neg_neg] at goal
  exact goal

end AF

/-! ## Sine and cosine -/

theorem has_pi : piB.Has π := by
  have h₁ := Real.pi_gt_d20; have h₂ := Real.pi_lt_d20
  unfold Ball.Has piB S; rw [abs_le]; push_cast
  constructor <;> norm_num at * <;> linarith

theorem has_twoPi : (⟨twoPi, 1⟩ : Ball).Has (2 * π) := by
  have h₁ := Real.pi_gt_d20; have h₂ := Real.pi_lt_d20
  unfold Ball.Has twoPi S; rw [abs_le]; push_cast
  constructor <;> norm_num at * <;> linarith

def CS.Has (a : CS) (x : ℝ) : Prop := a.cos.Has (Real.cos x) ∧ a.sin.Has (Real.sin x)

theorem taylor_bounds {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.cos x - (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/132)/90)/56)/30)/12)/2)|
      * S ≤ 1 ∧
    |Real.sin x - x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/156)/110)/72)/42)/20)/6)|
      * S ≤ 1 := by
  have hn : ‖(x * Complex.I : ℂ)‖ = |x| := by simp
  have h := Complex.exp_bound (x := x * Complex.I) (by rw [hn]; linarith) (n := 14) (by norm_num)
  rw [hn] at h
  have hp : |x|^14 ≤ (1/2)^14 := pow_le_pow_left₀ (abs_nonneg _) hx 14
  have small : |x|^14 * ((Nat.succ 14 : ℕ) * (((Nat.factorial 14 : ℕ) : ℝ) * (14:ℕ))⁻¹) ≤ 1 / S := by
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have hb := h.trans small
  set z := Complex.exp (x * Complex.I) - ∑ m ∈ Finset.range 14, (x * Complex.I)^m / (m.factorial : ℂ) with hz
  have I2 : Complex.I^2 = -1 := Complex.I_sq
  have ex : z = ((Real.cos x - (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/132)/90)/56)/30)/12)/2) : ℝ) : ℂ)
      + ((Real.sin x - x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/156)/110)/72)/42)/20)/6) : ℝ) : ℂ)
        * Complex.I := by
    rw [hz, Complex.exp_mul_I]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow]
    have p3 : Complex.I^3 = -Complex.I := by rw [pow_succ, I2]; ring
    have p4 : Complex.I^4 = 1 := Complex.I_pow_four
    have p5 : Complex.I^5 = Complex.I := by rw [pow_succ, p4]; ring
    have p6 : Complex.I^6 = -1 := by rw [show 6 = 4+2 by rfl, pow_add, p4, I2]; ring
    have p7 : Complex.I^7 = -Complex.I := by rw [show 7 = 4+3 by rfl, pow_add, p4, p3]; ring
    have p8 : Complex.I^8 = 1 := by rw [show 8 = 4+4 by rfl, pow_add, p4]; ring
    have p9 : Complex.I^9 = Complex.I := by rw [show 9 = 8+1 by rfl, pow_add, p8]; ring
    have p10 : Complex.I^10 = -1 := by rw [show 10 = 8+2 by rfl, pow_add, p8, I2]; ring
    have p11 : Complex.I^11 = -Complex.I := by rw [show 11 = 8+3 by rfl, pow_add, p8, p3]; ring
    have p12 : Complex.I^12 = 1 := by rw [show 12 = 8+4 by rfl, pow_add, p8, p4]; ring
    have p13 : Complex.I^13 = Complex.I := by rw [show 13 = 12+1 by rfl, pow_add, p12]; ring
    simp only [p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, I2]
    push_cast
    ring
  have re := (Complex.abs_re_le_norm z).trans hb
  have im := (Complex.abs_im_le_norm z).trans hb
  rw [ex] at re im
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at re im
  exact ⟨(le_div_iff₀ S_pos).mp re, (le_div_iff₀ S_pos).mp im⟩

theorem has_taylor {b : Ball} {x : ℝ} (h : b.Has x) (hx : |x| ≤ 1/2) : (taylor b).Has x := by
  obtain ⟨hc, hs⟩ := taylor_bounds hx
  have one' : (Ball.ofInt 1).Has 1 := by simpa using Ball.has_ofInt 1
  have u := h.mul h
  have st {a : Ball} {v : ℝ} (ha : a.Has v) {n : ℕ} (hn : 0 < n) :
      ((Ball.ofInt 1).sub (((b.mul b).mul a).divN n)).Has (1 - x*x*v/n) := one'.sub ((u.mul ha).divN hn)
  have base {n : ℕ} (hn : 0 < n) : ((Ball.ofInt 1).sub ((b.mul b).divN n)).Has (1 - x*x/n) :=
    one'.sub (u.divN hn)
  constructor
  · refine Ball.Has.widen (x := 1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/132)/90)/56)/30)/12)/2) ?_ (by simpa using hc)
    exact_mod_cast st (st (st (st (st (base (n := 132) (by norm_num)) (n := 90) (by norm_num)) (n := 56)
      (by norm_num)) (n := 30) (by norm_num)) (n := 12) (by norm_num)) (n := 2) (by norm_num)
  · refine Ball.Has.widen (x := x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x * (1 - x*x/156)/110)/72)/42)/20)/6)) ?_ (by simpa using hs)
    exact_mod_cast h.mul (st (st (st (st (st (base (n := 156) (by norm_num)) (n := 110) (by norm_num)) (n := 72)
      (by norm_num)) (n := 42) (by norm_num)) (n := 20) (by norm_num)) (n := 6) (by norm_num))

theorem CS.Has.double {a : CS} {x : ℝ} (h : a.Has x) : a.double.Has (2 * x) := by
  constructor
  · have := ((h.1.mul h.1).scale 2).sub (Ball.has_ofInt 1)
    rw [Real.cos_two_mul]
    show Ball.Has (((a.cos.mul a.cos).scale 2).sub (Ball.ofInt 1)) _
    convert this using 1; push_cast; ring
  · have := (h.2.mul h.1).scale 2
    rw [Real.sin_two_mul]
    show Ball.Has ((a.sin.mul a.cos).scale 2) _
    convert this using 1; push_cast; ring

theorem has_cosSin {b : Ball} {x : ℝ} (h : b.Has x) : (cosSin b).Has x := by
  unfold cosSin
  set k : ℤ := (b.c + twoPi / 2) / twoPi with hk
  dsimp only
  have hr : (⟨b.c - k * twoPi, b.e + iabs k⟩ : Ball).Has (x - k * (2 * π)) := by
    have := h.sub (has_twoPi.scale k)
    unfold Ball.Has Ball.sub Ball.scale at *
    simpa using this
  split
  · rename_i hs
    have hs' : |((b.c - k * twoPi : ℤ) : ℝ)| + ((b.e + iabs k : ℤ) : ℝ) ≤ 4 * S := by
      rw [← iabs_cast, ← one_cast]; exact_mod_cast hs
    have hm := hr.mag.trans hs'
    rw [abs_mul, abs_of_pos S_pos] at hm
    have hm' : |x - k * (2 * π)| ≤ 4 := le_of_mul_le_mul_right hm S_pos
    have h8 := hr.divN (n := 8) (by norm_num)
    have hx8 : |(x - k * (2 * π)) / (8:ℕ)| ≤ 1/2 := by
      rw [abs_div]; norm_num; linarith
    have := ((has_taylor h8 hx8).double.double.double)
    rw [show 2 * (2 * (2 * ((x - k * (2 * π)) / (8:ℕ)))) = x - k * (2 * π) by push_cast; ring] at this
    unfold CS.Has at this ⊢
    rwa [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi] at this
  · constructor
    · unfold Ball.Has; simp only [Int.cast_zero, sub_zero, one_cast]
      rw [abs_mul, abs_of_pos S_pos]; exact mul_le_of_le_one_left S_pos.le (Real.abs_cos_le_one x)
    · unfold Ball.Has; simp only [Int.cast_zero, sub_zero, one_cast]
      rw [abs_mul, abs_of_pos S_pos]; exact mul_le_of_le_one_left S_pos.le (Real.abs_sin_le_one x)

end Cert
