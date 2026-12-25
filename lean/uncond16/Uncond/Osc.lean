import UncondCore.Final
import Uncond.Bessel
import Uncond.Defs

/-!
# Upper bounds for the oscillating part of R

A list `T : List Term` encloses a list `Q` of pairs (frequency, amplitude). The chord
through interval values at the ends of a short interval, plus K (b-a)²/8 with a bound K for
the second derivative, bounds the oscillating part on the interval.
-/

open scoped Real
open Sixteen
namespace Cert

/-! ## Interpolation by a chord -/

/-- The affine function through (a,u) and (b,v). -/
noncomputable def chord (a b u v x : ℝ) : ℝ := ((b - x) * u + (x - a) * v) / (b - a)

theorem chord_mono {a b u v u' v' x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) (hu : u ≤ u') (hv : v ≤ v') :
    chord a b u v x ≤ chord a b u' v' x := by
  unfold chord
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx.1)]

theorem chord_bound {g g' g'' : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x)
    (hK : ∀ x ∈ Set.Icc a b, |g'' x| ≤ K) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    g x ≤ chord a b (g a) (g b) x + K * (b - a)^2 / 8 := by
  have hG : ∀ x, HasDerivAt (fun x => g x + K/2 * x^2) (g' x + K * x) x := fun x =>
    ((h1 x).add ((hasDerivAt_pow 2 x).const_mul (K/2))).congr_deriv (by push_cast; ring)
  have hG' : ∀ x, HasDerivAt (fun x => g' x + K * x) (g'' x + K) x := fun x =>
    ((h2 x).add ((hasDerivAt_id' x).const_mul K)).congr_deriv (by ring)
  have hder : deriv (fun x => g x + K/2 * x^2) = fun x => g' x + K * x := funext fun x => (hG x).deriv
  have hc : ConvexOn ℝ (Set.Icc a b) (fun x => g x + K/2 * x^2) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b)
    · exact fun x _ => (hG x).continuousAt.continuousWithinAt
    · exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
    · rw [hder]
      exact fun x _ => (hG' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [Function.iterate_succ, Function.iterate_one, Function.comp, hder, (hG' x).deriv]
      linarith [(abs_le.mp (hK x (interior_subset hx))).1]
  have hd : 0 < b - a := by linarith
  have hc' := hc.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    (div_nonneg (by linarith [hx.2]) hd.le : 0 ≤ (b - x)/(b - a))
    (div_nonneg (by linarith [hx.1]) hd.le : 0 ≤ (x - a)/(b - a)) (by field_simp; ring)
  have e : (b - x)/(b - a) * a + (x - a)/(b - a) * b = x := by field_simp; ring
  simp only [smul_eq_mul, e] at hc'
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x hx)
  have e2 : chord a b (g a) (g b) x + K/2 * ((x - a) * (b - x)) + K/2 * x^2 =
      (b - x)/(b - a) * (g a + K/2 * a^2) + (x - a)/(b - a) * (g b + K/2 * b^2) := by
    unfold chord; field_simp; ring
  have h3 : (x - a) * (b - x) ≤ (b - a)^2/4 := by nlinarith [sq_nonneg ((x - a) - (b - x))]
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ K/2)
  linarith

/-! ## Sums of waves -/

/-- The term encloses the pair (frequency, amplitude), and its wave can be evaluated. -/
def TermHas (t : Term) (q : ℝ × ℝ) : Prop := t.f.Has q.1 ∧ t.a.Has q.2 ∧ 0 ≤ q.1 ∧
  ∀ d : ℤ, 0 ≤ d → (waveB (t.f.mul ⟨d, 0⟩)).Has (wave (q.1 * (d / S)))

noncomputable def osc (Q : List (ℝ × ℝ)) (d : ℝ) : ℝ := (Q.map fun q => q.2 * wave (q.1 * d)).sum
noncomputable def osc1 (Q : List (ℝ × ℝ)) (d : ℝ) : ℝ := (Q.map fun q => q.2 * (-J1 (q.1 * d) * q.1)).sum
noncomputable def osc2 (Q : List (ℝ × ℝ)) (d : ℝ) : ℝ :=
  (Q.map fun q => q.2 * (wave2 (q.1 * d) * q.1 * q.1)).sum

theorem sum_deriv {f f' : ℝ × ℝ → ℝ → ℝ} (h : ∀ q x, HasDerivAt (f q) (f' q x) x) (Q : List (ℝ × ℝ)) (d : ℝ) :
    HasDerivAt (fun x => (Q.map fun q => f q x).sum) (Q.map fun q => f' q d).sum d := by
  induction Q with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const d (0:ℝ)
  | cons q Q ih => simp only [List.map_cons, List.sum_cons]; exact (h q d).add ih

theorem osc_deriv (Q : List (ℝ × ℝ)) (d : ℝ) : HasDerivAt (osc Q) (osc1 Q d) d :=
  sum_deriv (f := fun q x => q.2 * wave (q.1 * x)) (f' := fun q x => q.2 * (-J1 (q.1 * x) * q.1))
    (fun q x => ((wave_deriv (q.1 * x)).comp x (((hasDerivAt_id' x).const_mul q.1).congr_deriv
      (mul_one _))).const_mul q.2) Q d

theorem osc1_deriv (Q : List (ℝ × ℝ)) (d : ℝ) : HasDerivAt (osc1 Q) (osc2 Q d) d :=
  sum_deriv (f := fun q x => q.2 * (-J1 (q.1 * x) * q.1)) (f' := fun q x => q.2 * (wave2 (q.1 * x) * q.1 * q.1))
    (fun q x => (((wave2_deriv (q.1 * x)).comp x (((hasDerivAt_id' x).const_mul q.1).congr_deriv
      (mul_one _))).mul_const q.1).const_mul q.2) Q d

theorem oscB_has {T : List Term} {Q : List (ℝ × ℝ)} (h : List.Forall₂ TermHas T Q) {d : ℤ} (hd : 0 ≤ d) :
    (oscB T d).Has (osc Q (d / S)) := by
  have : ∀ {s : Ball} {y : ℝ}, s.Has y →
      (T.foldl (fun s t => s.add (t.a.mul (waveB (t.f.mul ⟨d, 0⟩)))) s).Has (y + osc Q (d / S)) := by
    induction h with
    | nil => intro s y hy; simpa [osc] using hy
    | cons h _ ih =>
      intro s y hy
      have := ih (hy.add (h.2.1.mul (h.2.2.2 d hd)))
      simpa [osc, add_assoc] using this
  simpa [oscB] using this (s := ⟨0, 0⟩) (y := 0) (by simp [Ball.Has])

/-! ## Decreasing bounds for the wave and its second derivative -/

theorem natSqrt_facts {x : ℤ} (h : 12 * one ≤ x) {y : ℝ} (hy : (x:ℝ) ≤ y * S) :
    12 ≤ y ∧ 3 * one ≤ (Nat.sqrt ((x * one).toNat) : ℤ) ∧ ((Nat.sqrt ((x * one).toNat) : ℕ) : ℝ) ≤ S * √y := by
  have hx : (12:ℝ) * S ≤ x := by have : ((12 * one : ℤ) : ℝ) ≤ x := by exact_mod_cast h
                                 simpa [one_cast] using this
  have h12 : 12 ≤ y := le_of_mul_le_mul_right (hx.trans hy) S_pos
  have h0 : 0 ≤ x := le_trans (by norm_num [one]) h
  refine ⟨h12, ?_, ?_⟩
  · have : (3 * one).toNat ≤ Nat.sqrt ((x * one).toNat) := by
      rw [Nat.le_sqrt]
      zify
      rw [Int.toNat_of_nonneg (by norm_num [one]), Int.toNat_of_nonneg (mul_nonneg h0 one_pos'.le)]
      nlinarith [one_pos']
    have h3 := Int.toNat_of_nonneg (a := 3 * one) (by norm_num [one])
    rw [← h3]; exact_mod_cast this
  · have h1 : (((Nat.sqrt ((x * one).toNat))^2 : ℕ) : ℝ) ≤ (((x * one).toNat : ℕ) : ℝ) := by
      exact_mod_cast Nat.sqrt_le' _
    have h2 : (((x * one).toNat : ℕ) : ℝ) = x * S := by
      rw [← one_cast]; exact_mod_cast Int.toNat_of_nonneg (mul_nonneg h0 one_pos'.le)
    rw [h2] at h1
    push_cast at h1
    apply le_of_sq_le_sq _ (by positivity) |> id
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [S_pos]

theorem quot_bound {p m : ℤ} {q : ℤ} (hp : 0 ≤ p) (hm : 0 < m) (hq : 0 < q) {y : ℝ} (hy : 0 < y)
    (h : (q:ℝ) ≤ S * √y) : (p:ℝ)/m/√y * S ≤ ((p * one * one / (m * q) + 1 : ℤ) : ℝ) := by
  have h1 := (div_floor (p * one * one) (mul_pos hm hq)).2
  push_cast [one_cast] at h1 ⊢
  refine le_trans ?_ h1.le
  have hs := Real.sqrt_pos.mpr hy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
  rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0:ℝ) ≤ p * S * m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h this]

theorem w2Up_bound {x : ℤ} {y : ℝ} (hy : (x:ℝ) ≤ y * S) : |wave2 y| * S ≤ w2Up x := by
  unfold w2Up
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := natSqrt_facts h hy
    refine (mul_le_mul_of_nonneg_right (wave2_amp h1) S_pos.le).trans ?_
    have := quot_bound (p := 9) (m := 10) (q := (Nat.sqrt ((x * one).toNat) : ℤ)) (by norm_num) (by norm_num)
      (by linarith [one_pos']) (y := y) (by linarith) (by exact_mod_cast h3)
    simpa using this
  · have := (div_floor one (b := 2) (by norm_num)).2
    push_cast [one_cast] at this ⊢
    nlinarith [wave2_half y, S_pos]

theorem w2Up_range (x : ℤ) : 0 ≤ w2Up x ∧ w2Up x ≤ one := by
  unfold w2Up
  split
  · rename_i h
    obtain ⟨-, h2, -⟩ := natSqrt_facts h (y := x / S) (by rw [div_mul_cancel₀ _ S_pos.ne'])
    have hq : 0 < 10 * (Nat.sqrt ((x * one).toNat) : ℤ) := by linarith [one_pos']
    constructor
    · have := Int.ediv_nonneg (a := 9 * one * one) (by norm_num [one]) hq.le
      linarith
    · have : 9 * one * one / (10 * (Nat.sqrt ((x * one).toNat) : ℤ)) < one := by
        rw [Int.ediv_lt_iff_lt_mul hq]; nlinarith [one_pos']
      linarith
  · norm_num [one]

theorem ampUp_bound {x : ℤ} {y : ℝ} (hy : (x:ℝ) ≤ y * S) : |wave y| * S ≤ ampUp x := by
  unfold ampUp
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := natSqrt_facts h hy
    refine (mul_le_mul_of_nonneg_right (wave_amp h1) S_pos.le).trans ?_
    have := quot_bound (p := 41) (m := 50) (q := (Nat.sqrt ((x * one).toNat) : ℤ)) (by norm_num) (by norm_num)
      (by linarith [one_pos']) (y := y) (by linarith) (by exact_mod_cast h3)
    simpa using this
  · rw [one_cast]
    have := wave_bound y
    rw [Real.norm_eq_abs] at this
    nlinarith [S_pos]

/-! ## The curvature bound -/

theorem curv_step {t : Term} {q : ℝ × ℝ} (h : TermHas t q) {d : ℤ} {y : ℝ} (hy : (d:ℝ) ≤ y * S) :
    |q.2 * (wave2 (q.1 * y) * q.1 * q.1)| * S ≤
      (((iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1) / one * w2Up (t.f.mul ⟨d, 0⟩).lo / one + 2 : ℤ) : ℝ) := by
  obtain ⟨hf, ha, h0, -⟩ := h
  set w := w2Up (t.f.mul ⟨d, 0⟩).lo with hw
  have hdS : (d:ℝ) / S ≤ y := by rwa [div_le_iff₀ S_pos]
  have harg : ((t.f.mul ⟨d, 0⟩).lo : ℝ) ≤ q.1 * y * S :=
    (hf.mul (Ball.has_exact d)).lo_le.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdS h0) S_pos.le)
  have hw1 := w2Up_bound harg
  obtain ⟨hw0, hw2⟩ := w2Up_range (t.f.mul ⟨d, 0⟩).lo
  rw [← hw] at hw0 hw2 hw1
  have hA := ha.mag
  have hF := hf.le_hi
  have hF0 : 0 ≤ q.1 * S := mul_nonneg h0 S_pos.le
  have e1 := (div_floor (t.f.hi * t.f.hi) one_pos').2
  have e2 := (div_floor ((iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1)) one_pos').2
  have e3 := (div_floor ((iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1) / one * w) one_pos').2
  set u := t.f.hi * t.f.hi / one with hu
  set v := (iabs t.a.c + t.a.e) * (u + 1) / one with hv
  set z := v * w / one with hz
  push_cast [one_cast, iabs_cast] at e1 e2 e3 ⊢
  have hw0' : (0:ℝ) ≤ w := by exact_mod_cast hw0
  have hw2' : (w:ℝ) ≤ S := by rw [← one_cast]; exact_mod_cast hw2
  -- squares of the frequency
  have hu1 : q.1 * q.1 * S ≤ u + 1 := by
    refine le_trans ?_ e1.le
    rw [le_div_iff₀ S_pos]
    nlinarith [mul_le_mul hF hF hF0 (hF0.trans hF)]
  have hv1 : |q.2| * (q.1 * q.1) * S ≤ v + 1 := by
    refine le_trans ?_ e2.le
    rw [le_div_iff₀ S_pos]
    have h1 : |q.2| * S ≤ |(t.a.c:ℝ)| + t.a.e := by rwa [abs_mul, abs_of_pos S_pos] at hA
    have h2 : 0 ≤ q.1 * q.1 * S := mul_nonneg (mul_nonneg h0 h0) S_pos.le
    have := mul_le_mul h1 hu1 h2 ((mul_nonneg (abs_nonneg _) S_pos.le).trans h1)
    nlinarith
  have hz1 : |q.2| * (q.1 * q.1) * (|wave2 (q.1 * y)| * S) ≤ z + 2 := by
    have h1 : |q.2| * (q.1 * q.1) * (|wave2 (q.1 * y)| * S) ≤ |q.2| * (q.1 * q.1) * w :=
      mul_le_mul_of_nonneg_left hw1 (mul_nonneg (abs_nonneg _) (mul_nonneg h0 h0))
    have h2 : |q.2| * (q.1 * q.1) * w * S ≤ (v + 1) * w := by nlinarith [mul_le_mul_of_nonneg_right hv1 hw0']
    have h3 : (v:ℝ) * w < (z + 1) * S := by rwa [div_lt_iff₀ S_pos] at e3
    have h4 : |q.2| * (q.1 * q.1) * w * S ≤ (z + 2) * S := by nlinarith
    exact h1.trans (le_of_mul_le_mul_right h4 S_pos)
  calc |q.2 * (wave2 (q.1 * y) * q.1 * q.1)| * S = |q.2| * (q.1 * q.1) * (|wave2 (q.1 * y)| * S) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]; ring
    _ ≤ _ := hz1

theorem curv_bound {T : List Term} {Q : List (ℝ × ℝ)} (h : List.Forall₂ TermHas T Q) {d : ℤ}
    {y : ℝ} (hy : (d:ℝ) ≤ y * S) : |osc2 Q y| * S ≤ curv T d := by
  have : ∀ (s : ℤ) (r : ℝ), |r| * S ≤ s → |r + osc2 Q y| * S ≤
      ((T.foldl (fun s t => s + (iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1) / one *
        w2Up (t.f.mul ⟨d, 0⟩).lo / one + 2) s : ℤ) : ℝ) := by
    induction h with
    | nil => intro s r hr; simpa [osc2] using hr
    | @cons t q T Q h _ ih =>
      intro s r hr
      have h1 := curv_step h hy
      have := ih (s + (iabs t.a.c + t.a.e) * (t.f.hi * t.f.hi / one + 1) / one *
        w2Up (t.f.mul ⟨d, 0⟩).lo / one + 2) (r + q.2 * (wave2 (q.1 * y) * q.1 * q.1)) (by
          rw [add_assoc, Int.cast_add]
          nlinarith [abs_add_le r (q.2 * (wave2 (q.1 * y) * q.1 * q.1)), S_pos])
      simpa [osc2, add_assoc] using this
  simpa [curv] using this 0 0 (by simp)

/-- Upper bound for the oscillating part between two consecutive points. -/
theorem osc_chord {T : List Term} {Q : List (ℝ × ℝ)} (h : List.Forall₂ TermHas T Q) {a b : ℤ} (ha : 0 ≤ a) (hab : a < b)
    {d : ℝ} (h0 : (a:ℝ) ≤ d * S) (h1 : d * S ≤ b) :
    osc Q d * S ≤ chord a b (oscB T a).hi (oscB T b).hi (d * S) +
      ((curv T a * (b - a) * (b - a) / (8 * one * one) + 1 : ℤ) : ℝ) := by
  have hS := S_pos
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hd : d ∈ Set.Icc ((a:ℝ)/S) (b/S) := ⟨by rwa [div_le_iff₀ hS], by rwa [le_div_iff₀ hS]⟩
  have hc := chord_bound (g := osc Q) (a := a/S) (b := b/S) (K := curv T a / S)
    ((div_lt_div_iff_of_pos_right hS).mpr hab') (osc_deriv Q) (osc1_deriv Q) (fun x hx => by
      rw [le_div_iff₀ hS]
      exact curv_bound h (by simpa [div_le_iff₀ hS] using hx.1)) hd
  have e : chord (a/S) (b/S) (osc Q (a/S)) (osc Q (b/S)) d * S =
      chord a b (osc Q (a/S) * S) (osc Q (b/S) * S) (d * S) := by
    unfold chord; field_simp
  have hu := (oscB_has h ha).le_hi
  have hv := (oscB_has h (ha.trans hab.le)).le_hi
  have hm := chord_mono hab' ⟨h0, h1⟩ hu hv
  have hq := (div_floor (curv T a * (b - a) * (b - a)) (b := 8 * one * one) (by norm_num [one])).2
  push_cast [one_cast] at hq ⊢
  have e3 : (curv T a / S * (b/S - a/S)^2/8 : ℝ) * S = curv T a * (b - a) * (b - a) / (8 * S * S) := by
    field_simp
  have := mul_le_mul_of_nonneg_right hc hS.le
  rw [add_mul, e, e3] at this
  linarith

end Cert
