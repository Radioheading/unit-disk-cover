import Uncond.MarkSpec
import Uncond.MarkSum
import Uncond.Final

/-!
# Soundness of the combined check for a pair with the marked site
-/

open scoped Real
open Sixteen Sixteen.Mark
namespace Cert.Mark

attribute [local irreducible] oscM boundD buildAngles velT

/-- The mean of the two directed costs. -/
noncomputable def meanD (d : ℝ) : ℝ := (DM true d + DM false d)/2

/-! ## The list of terms -/

theorem coef_terms (c : Array Ball) (hc : ∀ n, 1 ≤ n → n ≤ 23232 → (c.getD n ⟨0,0⟩).Has (mixN n)) (L : List ℕ)
    (hL : ∀ n ∈ L, n ≤ 23232) : ∃ Q, List.Forall₂ TermHas (L.filterMap fun n =>
      let v := c.getD n ⟨0, 0⟩
      if n = 0 ∨ (v.c = 0 ∧ v.e = 0) then none else some ⟨freqB n, v.scale 240⟩) Q ∧
      ∀ d, osc Q d = (L.map fun n => if n = 0 then 0 else 240 * mixN n * wave (freqN n * d)).sum := by
  induction L with
  | nil => exact ⟨[], by simp, fun d => by simp [osc]⟩
  | cons n L ih =>
    obtain ⟨Q, hQ, hs⟩ := ih fun m hm => hL m (List.mem_cons_of_mem _ hm)
    have hn := hL n List.mem_cons_self
    by_cases h0 : n = 0
    · exact ⟨Q, by simpa [h0] using hQ, fun d => by simp [h0, hs]⟩
    have hv := hc n (Nat.pos_of_ne_zero h0) hn
    by_cases h1 : (c.getD n ⟨0, 0⟩).c = 0 ∧ (c.getD n ⟨0, 0⟩).e = 0
    · refine ⟨Q, ?_, fun d => ?_⟩
      · rw [List.filterMap_cons_none]
        · exact hQ
        · simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not]; exact Or.inr h1
      · have : mixN n = 0 := by
          unfold Ball.Has at hv
          rw [h1.1, h1.2] at hv
          simp only [Int.cast_zero, sub_zero] at hv
          have := abs_nonpos_iff.mp hv
          exact (mul_eq_zero.mp this).resolve_right S_pos.ne'
        simp [h0, this, hs]
    · refine ⟨(freqN n, 240 * mixN n) :: Q, ?_, fun d => ?_⟩
      · rw [List.filterMap_cons_some (b := ⟨freqB n, (c.getD n ⟨0, 0⟩).scale 240⟩)]
        · refine List.Forall₂.cons ⟨has_freqB n, by exact_mod_cast hv.scale 240, ?_,
            fun d hd => has_waveB_freq (Nat.pos_of_ne_zero h0) hd⟩ hQ
          unfold freqN; positivity
        · simp only [ite_eq_right_iff, reduceCtorEq, imp_false]; tauto
      · simp only [osc, List.map_cons, List.sum_cons, h0, ite_false]
        rw [← hs]; rfl

theorem terms_rel (C : Array Ball) (hc : ∀ n, 1 ≤ n → n ≤ 23232 → (C.getD n ⟨0,0⟩).Has (mixN n)) :
    ∃ Q, List.Forall₂ TermHas (terms C) Q ∧ ∀ d, osc Q d = oscM d := by
  obtain ⟨Q, hQ, hs⟩ := coef_terms C hc (List.range (cutoff + 1)) (fun n hn => by
    have := List.mem_range.mp hn; unfold cutoff at this; omega)
  refine ⟨Q ++ wavesL.map (fun p => ((p.1:ℝ)/20, (p.2:ℝ)/1000000000)), ?_, fun d => ?_⟩
  · unfold terms
    refine List.rel_append hQ ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun p hp => ⟨by simpa using Ball.has_rat (p.1:ℤ) (q := 20) (by norm_num),
      by simpa using Ball.has_rat (p.2:ℤ) (q := 1000000000) (by norm_num), by positivity,
      fun d hd => has_waveB_wave (by revert p; decide) hd⟩
  · rw [osc_append, hs, sum_range_list]
    unfold oscM
    refine congrArg₂ (· + ·) (range_terms (fun n => 240 * mixN n * wave (freqN n * d)) cutoff) ?_
    simp only [osc, wavesL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_four,
      planeWeight, waves]
    simp
    ring

/-! ## One interval -/

/-- The bound for the radial function in the form used by the checker. -/
def RBound (s : Spec) (F : ℝ → ℝ) (Q : List (ℝ × ℝ)) : Prop :=
  ∀ {d A : ℝ}, 0 ≤ d → (∀ x, 176*π*d ≤ x → |wave x| ≤ A) → F d ≤ s.ch/S + 240*(s.th/S)*A + osc Q d

theorem extra_bound {s : Spec} {F : ℝ → ℝ} {Q : List (ℝ × ℝ)} (h : List.Forall₂ TermHas s.trm Q)
    (hR : RBound s F Q) {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) {d : ℝ} (h0 : (a:ℝ) ≤ d * S) (h1 : d * S ≤ b) :
    F d * S ≤ chord a b (oscB s.trm a).hi (oscB s.trm b).hi (d * S) + extra s a b := by
  have hS := S_pos
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ a by exact_mod_cast ha).trans h0) hS
  set w := ampUp ((piB.scale 176).mul ⟨a, 0⟩).lo with hw
  have hx : (((piB.scale 176).mul ⟨a, 0⟩).lo : ℝ) ≤ 176 * π * (a / S) * S := by
    have := ((has_pi.scale 176).mul (Ball.has_exact a)).lo_le
    exact_mod_cast this
  have h2 := hR (A := w / S) hd (fun x hx' => by
    rw [le_div_iff₀ hS]
    refine ampUp_bound (hx.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hx') hS.le))
    exact mul_le_mul_of_nonneg_left (by rwa [div_le_iff₀ hS]) (by positivity))
  have h3 := osc_chord h ha hab h0 h1
  have h4 := (div_floor (240 * s.th * w) one_pos').2
  have h5 := mul_le_mul_of_nonneg_right h2 hS.le
  have e : (s.ch/S + 240*(s.th/S)*(w/S) + osc Q d) * S = s.ch + 240 * s.th * w / S + osc Q d * S := by
    field_simp
  rw [e] at h5
  unfold extra
  rw [← hw]
  push_cast [one_cast] at h3 h4 ⊢
  linarith

theorem radialOK_sound {s : Spec} {F : ℝ → ℝ} {Q : List (ℝ × ℝ)} (h : List.Forall₂ TermHas s.trm Q)
    (hR : RBound s F Q) {l r : ℤ} {p : ℤ × ℤ} {N : ℕ} (hl : 0 ≤ l) (hok : radialOK s l r p N = true) {d D : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) (hD : D * S ≤ mix l r (d * S) p) : D + F d < 21/64 := by
  simp only [radialOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hlr, hN⟩, hall⟩ := hok
  have hlr' : (l:ℝ) < r := by exact_mod_cast hlr
  let x : ℕ → ℤ := fun t => l + (r - l) * t / N
  have hx0 : x 0 = l := by simp [x]
  have hxN : x N = r := by
    simp only [x]
    rw [Int.mul_ediv_cancel _ (by exact_mod_cast hN.ne')]; ring
  obtain ⟨t, ht, hy0, hy1⟩ := find_part (fun t => (x t : ℝ)) hN (y := d * S)
    (by rw [hx0]; exact h0) (by rw [hxN]; exact h1)
  obtain ⟨⟨hx, ha⟩, hb⟩ := hall t ht
  have hv : ∀ n ≤ N, ((Array.range (N + 1)).map fun t => (oscB s.trm (l + (r - l) * (t:ℕ) / N)).hi).getD n 0 =
      (oscB s.trm (x n)).hi := fun n hn => by
    simp [Array.getD, Nat.lt_succ_of_le hn, x]
  rw [hv t ht.le] at ha
  rw [hv (t+1) ht] at hb
  change x t < x (t+1) at hx
  change (r - x t) * p.1 + (x t - l) * p.2 + ((oscB s.trm (x t)).hi + extra s (x t) (x (t+1)) - targetI) * (r - l) < 0 at ha
  change (r - x (t+1)) * p.1 + (x (t+1) - l) * p.2 +
    ((oscB s.trm (x (t+1))).hi + extra s (x t) (x (t+1)) - targetI) * (r - l) < 0 at hb
  have hxt : 0 ≤ x t := by
    have : 0 ≤ (r - l) * (t:ℤ) / N := Int.ediv_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    simp only [x]; linarith
  have h2 := extra_bound h hR hxt hx hy0 hy1
  generalize extra s (x t) (x (t+1)) = e at *
  generalize (oscB s.trm (x t)).hi = va at *
  generalize (oscB s.trm (x (t+1))).hi = vb at *
  generalize x t = a at *
  generalize x (t+1) = b at *
  set y := d * S with hy
  have ha' : ((r:ℝ) - a) * p.1 + (a - l) * p.2 + (va + e - targetI) * (r - l) < 0 := by exact_mod_cast ha
  have hb' : ((r:ℝ) - b) * p.1 + (b - l) * p.2 + (vb + e - targetI) * (r - l) < 0 := by exact_mod_cast hb
  have hab : (a:ℝ) < b := by exact_mod_cast hx
  have hrl : (0:ℝ) < r - l := by linarith
  have hba : (0:ℝ) < b - a := by linarith
  have key : ((r:ℝ) - y) * p.1 + (y - l) * p.2 + (chord a b va vb y + e - targetI) * (r - l) < 0 := by
    have e1 : (((r:ℝ) - y) * p.1 + (y - l) * p.2 + (chord a b va vb y + e - targetI) * (r - l)) * (b - a) =
        (b - y) * ((r - a) * p.1 + (a - l) * p.2 + (va + e - targetI) * (r - l)) +
        (y - a) * ((r - b) * p.1 + (b - l) * p.2 + (vb + e - targetI) * (r - l)) := by
      unfold chord; field_simp; ring
    have e2 : (b - y) * ((r - a) * p.1 + (a - l) * p.2 + (va + e - targetI) * (r - l)) +
        (y - a) * ((r - b) * p.1 + (b - l) * p.2 + (vb + e - targetI) * (r - l)) < 0 := by
      rcases lt_or_ge y b with hyb | hyb
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hyb) ha', mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy0) hb'.le]
      · nlinarith [mul_neg_of_pos_of_neg (show 0 < y - a by linarith) hb', mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) ha'.le]
    rw [← e1] at e2
    exact neg_of_mul_neg_left e2 hba.le
  unfold mix at hD
  have h3 := mul_le_mul_of_nonneg_right hD hrl.le
  rw [div_mul_cancel₀ _ hrl.ne'] at h3
  have h4 : (D + F d) * S * (r - l) < targetI * (r - l) := by nlinarith
  have h5 := lt_of_mul_lt_mul_right h4 hrl.le
  have ht' : ((targetI : ℤ) : ℝ) = 21/64 * S := by norm_num [targetI]
  rw [ht'] at h5
  exact lt_of_mul_lt_mul_right h5 S_pos.le

/-! ## The whole range -/

theorem radialOK_lt {s : Spec} {l r : ℤ} {p : ℤ × ℤ} {N : ℕ} (h : radialOK s l r p N = true) : l < r := by
  simp only [radialOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem both_sound (h : ℕ) (s : Spec) {l r thr : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (hr : r ≤ 2^64) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    meanD d * S ≤ mix l r (d * S) (both ⟨buildAngles h, velT h, s⟩ l r thr) := by
  have p1 := boundD_sound true h (thr := thr) hl hlr hr h0 h1
  have p2 := boundD_sound false h (thr := thr) hl hlr hr h0 h1
  unfold both
  dsimp only
  generalize boundD true (buildAngles h) (velT h) l r thr = p at *
  generalize boundD false (buildAngles h) (velT h) l r thr = q at *
  have hq (z : ℤ) : (1/2:ℝ) * z + 0 ≤ ((z / 2 + 1 : ℤ) : ℝ) := by
    have := (div_floor z (b := 2) (by norm_num)).2
    push_cast at this ⊢; linarith
  have key := mix_le (c := 1/2) (e := 0) hlr h0 h1 (p := addP p q)
    (q := ((p.1 + q.1) / 2 + 1, (p.2 + q.2) / 2 + 1)) (hq _) (hq _)
  rw [mix_add, add_zero] at key
  refine le_trans ?_ key
  have e : meanD d * S = 1/2 * (DM true d * S + DM false d * S) := by unfold meanD; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add p1 p2) (by norm_num)

theorem piece_sound {h : ℕ} {s : Spec} {F : ℝ → ℝ} {Q : List (ℝ × ℝ)} (hT : List.Forall₂ TermHas s.trm Q)
    (hR : RBound s F Q) {q : Piece} (hok : pieceOK ⟨buildAngles h, velT h, s⟩ q = true) {d : ℝ}
    (h0 : (q.l:ℝ) ≤ d * S) (h1 : d * S ≤ q.r) : meanD d + F d < 21/64 := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hl, hr⟩, hk⟩ := hok
  exact radialOK_sound hT hR (le_trans (by norm_num [rmin]) hl) hk h0 h1
    (both_sound h s hl (radialOK_lt hk) hr h0 h1)

theorem find_piece (L : List (ℕ × ℕ × ℕ)) {l : ℤ} {y : ℝ} (h0 : (l:ℝ) < y) (h1 : y ≤ lastEnd l L) :
    ∃ q ∈ pieces l L, (q.l:ℝ) ≤ y ∧ y ≤ q.r := by
  induction L generalizing l with
  | nil => simp only [lastEnd] at h1; linarith
  | cons p L ih =>
    obtain ⟨r, t, N⟩ := p
    by_cases h : y ≤ ((r * 4294967296 : ℤ) : ℝ)
    · exact ⟨_, List.mem_cons_self, h0.le, h⟩
    · obtain ⟨q, hq, h2⟩ := ih (not_le.mp h) h1
      exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩

theorem zero_sound {s : Spec} {F : ℝ → ℝ} {Q : List (ℝ × ℝ)} (hT : List.Forall₂ TermHas s.trm Q)
    (hR : RBound s F Q) {N : ℕ} (hok : radialOK s 0 rmin (4 * one, 4 * one) N = true) {d : ℝ}
    (h0 : 0 ≤ d) (h1 : d * S ≤ rmin) : meanD d + F d < 21/64 := by
  refine radialOK_sound hT hR le_rfl hok (by simpa using mul_nonneg h0 S_pos.le) h1 ?_
  have hd : d ≤ 1/1024 := by
    rw [show ((rmin : ℤ) : ℝ) = 1/1024 * S by norm_num [rmin]] at h1
    exact le_of_mul_le_mul_right h1 S_pos
  have h2 (mr : Bool) : DM mr d ≤ 4000*d := DC_small (cR_hi _) ⟨h0, by linarith⟩
  have hr : (0:ℝ) < ((rmin : ℤ) : ℝ) - ((0 : ℤ) : ℝ) := by norm_num [rmin]
  have h3 : meanD d ≤ 4 := by unfold meanD; linarith [h2 true, h2 false]
  unfold mix
  rw [le_div_iff₀ hr]
  generalize rmin = q at *
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 S_pos.le) hr.le
  refine h4.trans (le_of_eq ?_)
  push_cast [one_cast]
  ring

theorem split_check {β : Type} {a : Bool} {p : Prop} [Decidable p] {f : β → Bool} {L : List β}
    (h : (a && decide p && (parMap f L).all id) = true) : a = true ∧ p ∧ ∀ q ∈ L, f q = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, parMap_eq, List.all_map, List.all_eq_true,
    Function.comp, id] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The parts of a successful check. -/
theorem certWith_parts {h : ℕ} {plan : List (ℕ × ℕ × ℕ)} {s : Spec} (hok : certWith h plan s = true) :
    radialOK s 0 rmin (4 * one, 4 * one) 1 = true ∧ 60 * one ≤ lastEnd rmin plan ∧
      ∀ q ∈ pieces rmin plan, pieceOK ⟨buildAngles h, velT h, s⟩ q = true :=
  split_check hok

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ s, o = some s ∧ f s = true := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some s => exact ⟨s, rfl, h⟩

theorem certOK_parts {h nn : ℕ} {plan : List (ℕ × ℕ × ℕ)} (hok : certOK h nn plan = true) :
    ∃ s, spec nn = some s ∧ certWith h plan s = true := by
  unfold certOK at hok
  exact any_some hok

/-- Soundness of the checker for the pairs that contain the marked site. -/
theorem certOK_sound {h : ℕ} {plan : List (ℕ × ℕ × ℕ)} (hok : certOK h 1280 plan = true)
    {dia mix : Mode → ℝ} (hS : Symbols dia mix) :
    ∀ d ∈ Set.Icc (0:ℝ) 60, meanD d + radialM dia mix d < 21/64 := by
  obtain ⟨s, hs, hw⟩ := certOK_parts hok
  obtain ⟨hz, he, hp⟩ := certWith_parts hw
  obtain ⟨C, hC, hc, hb⟩ := spec_sound hs
  obtain ⟨Q, hQ, hq⟩ := terms_rel C hc
  rw [← hC] at hQ
  have hR : RBound s (radialM dia mix) Q := fun hd hA => by rw [hq]; exact hb hS hd hA
  intro d hd
  by_cases h : d * S ≤ rmin
  · exact zero_sound hQ hR hz hd.1 h
  · have h60 : d * S ≤ ((60 * one : ℤ) : ℝ) := by
      push_cast [one_cast]; exact mul_le_mul_of_nonneg_right hd.2 S_pos.le
    obtain ⟨q, hq, h0, h1⟩ := find_piece plan (not_le.mp h) (h60.trans (by exact_mod_cast he))
    exact piece_sound hQ hR (hp q hq) h0 h1

end Cert.Mark

#print axioms Cert.Mark.certOK_sound
