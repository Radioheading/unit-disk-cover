import Uncond.CoverDefs

/-!
# Directions and half widths of arcs

Soundness of `angle?`, `phase`, `cosine`, `tangent` and `secant`. The angle table is only used
through its defining property, it is never evaluated.
-/

open scoped Real
open Sixteen.Arc (angleOf cosAt)
namespace Cert

theorem step_div (k : ℤ) : ((k * 274877906944 : ℤ) : ℝ) / S = k / 1024 := by
  push_cast; norm_num [S]; ring

theorem angle_has (h : ℕ) {k : ℤ} {t : CS} (ht : angle? (buildAngles h) k = some t) :
    t.Has ((k:ℝ)/1024) := by
  unfold angle? at ht
  split at ht
  · rename_i h0
    unfold buildAngles at ht
    rw [Array.getElem?_ofFn] at ht
    split at ht
    · rw [Option.some.injEq] at ht
      rw [← ht]
      have e : (((k + angN).toNat : ℕ) : ℤ) - angN = k := by rw [Int.toNat_of_nonneg h0]; ring
      dsimp only
      rw [e]
      have := has_cosSin (Ball.has_exact (k * 274877906944))
      rwa [step_div] at this
    · cases ht
  · cases ht

theorem right_angle {k : ℤ} (h : k ≤ 1608) : (k:ℝ)/1024 < π/2 := by
  have : (k:ℝ) ≤ 1608 := by exact_mod_cast h
  linarith [Real.pi_gt_d4]

theorem phase_sound (h : ℕ) {z : Disk} {k : ℤ} {f : AF} {y s d X Y : ℝ} (hb : InBox y s d)
    (hX : z.zx.Has y s d X) (hY : z.zy.Has y s d Y) (hf : phase (buildAngles h) z k = some f) :
    0 < X * Real.cos (k/1024) + Y * Real.sin (k/1024) ∧ f.Has y s d (angleOf X Y (k/1024)) := by
  unfold phase at hf
  split at hf
  · cases hf
  · rename_i t ht
    obtain ⟨tc, ts⟩ := angle_has h ht
    have hu := (hX.mulB hb tc).add (hY.mulB hb ts)
    have hv := (hY.mulB hb tc).sub (hX.mulB hb ts)
    dsimp only at hf
    split at hf
    · rename_i hp
      have pos := hu.pos hb hp
      refine ⟨pos, ?_⟩
      rw [Option.some.injEq] at hf
      rw [← hf]
      have hq := hv.mul (hu.inv hb hp) hb
      rw [← div_eq_mul_inv] at hq
      set q := (((z.zy.mulB t.cos).sub (z.zx.mulB t.sin)).mul
        ((z.zx.mulB t.cos).add (z.zy.mulB t.sin)).inv) with hqd
      set x := (Y * Real.cos (k/1024) - X * Real.sin (k/1024)) /
        (X * Real.cos (k/1024) + Y * Real.sin (k/1024)) with hx
      have m := hq.mag_le hb
      have fl := (div_floor (q.mag * q.mag * q.mag) (b := 3 * one * one) (by norm_num [one])).2
      push_cast [one_cast] at fl
      have w := (hq.widen (v := Real.arctan x) (r := q.mag * q.mag * q.mag / (3 * one * one) + 1) (by
        refine (mul_le_mul_of_nonneg_right (Sixteen.Arc.arctan_cubic x) S_pos.le).trans ?_
        push_cast
        refine le_trans ?_ fl.le
        rw [abs_mul, abs_of_pos S_pos] at m
        have h3 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg x) S_pos.le) m 3
        rw [le_div_iff₀ (by norm_num)]
        calc |x|^3/3 * S * (3 * S * S) = (|x| * S)^3 := by ring
          _ ≤ (q.mag:ℝ)^3 := h3
          _ = _ := by ring)).addI (k * 274877906944)
      rw [step_div, add_comm (Real.arctan x)] at w
      exact w
    · cases hf

theorem has_half : (⟨one / 2, 0⟩ : Ball).Has (1/2) := by
  unfold Ball.Has; norm_num [one, S]

theorem cosine_sound {D : Dom} {z : Disk} {u c : AF} {y s d r X Y : ℝ} (hb : InBox y s d)
    (hX : z.zx.Has y s d X) (hY : z.zy.Has y s d Y) (hr : 0 < r) (hd : D.d.Has y s d r)
    (hi : D.invd.Has y s d r⁻¹) (h : cosine D z = some (u, c)) :
    ∃ ρ, 0 < ρ ∧ ρ^2 = X^2 + Y^2 ∧ u.Has y s d (ρ - r) ∧ c.Has y s d (cosAt ρ r) := by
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
      have h1 := (hu.mul hu hb).neg.addOne 1
      have h3 := ((hρ.inv hb hp).mul hi hb).mulB hb has_half
      have h4 := (h1.mul h3 hb).neg.addOne 1
      simp only [one_mul, Int.cast_one] at h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨√(X*X+Y*Y), pos, ?_, h.1 ▸ hu, ?_⟩
      · rw [Real.sq_sqrt (Real.sqrt_pos.mp pos).le]; ring
      · rw [← h.2]
        convert h4 using 1
        unfold cosAt
        generalize √(X*X+Y*Y) = ρ at pos ⊢
        have := pos.ne'
        field_simp
        ring
    · cases h
  · cases h

theorem tangent_sound (h : ℕ) {c A : AF} {k : ℤ} {y s d γ : ℝ} (hb : InBox y s d) (hc : c.Has y s d γ)
    (ht : tangent (buildAngles h) c k = some A) :
    ∃ α, 0 < α ∧ α ≤ π/2 ∧ A.Has y s d (α + (Real.cos α - γ)/Real.sin α) := by
  unfold tangent at ht
  split at ht
  · cases ht
  · rename_i t hh
    obtain ⟨tc, ts⟩ := angle_has h hh
    split at ht
    · rename_i hk
      rw [Option.some.injEq] at ht
      refine ⟨(k:ℝ)/1024, div_pos (by exact_mod_cast hk.1) (by norm_num), (right_angle hk.2.1).le, ?_⟩
      rw [← ht]
      have := ((hc.neg.addB tc).mulB hb (ts.inv hk.2.2)).addI (k * 274877906944)
      rw [step_div] at this
      convert this using 1
      rw [div_eq_mul_inv]; ring
    · cases ht

theorem secant_sound (h : ℕ) {c R : AF} {kl kh : ℤ} {y s d γ : ℝ} (hb : InBox y s d) (hc : c.Has y s d γ)
    (h0 : 0 ≤ γ) (hs : secant (buildAngles h) c kl kh = some R) :
    ∃ αl αh v, 0 ≤ αl ∧ αl < αh ∧ αh ≤ π/2 ∧ Real.cos αh ≤ γ ∧ (αl = 0 ∨ γ ≤ Real.cos αl) ∧
      v ≤ αl + (Real.cos αl - γ)*(αh - αl)/(Real.cos αl - Real.cos αh) ∧ R.Has y s d v := by
  unfold secant at hs
  split at hs
  · rename_i a b ha' hb'
    obtain ⟨ac, -⟩ := angle_has h ha'
    obtain ⟨bc, -⟩ := angle_has h hb'
    have hg := ac.sub bc
    dsimp only at hs
    split at hs
    · rename_i hk
      obtain ⟨k0, k1, k2, k3, k4⟩ := hk
      have gp := hg.pos k4
      have hK := (Ball.has_exact ((kh - kl) * 274877906944)).mul (hg.inv k4)
      rw [step_div] at hK
      have hR := ((hc.neg.addB ac).mulB hb hK).addI (kl * 274877906944)
      rw [step_div] at hR
      set αl : ℝ := (kl:ℝ)/1024 with hαl
      set αh : ℝ := (kh:ℝ)/1024 with hαh
      have p0 : 0 ≤ αl := div_nonneg (by exact_mod_cast k0) (by norm_num)
      have p1 : αl < αh := by
        have : (kl:ℝ) < kh := by exact_mod_cast k1
        rw [hαl, hαh]; linarith
      have p2 : αh < π/2 := right_angle k2
      have eK : ((kh - kl : ℤ):ℝ)/1024 = αh - αl := by rw [hαl, hαh]; push_cast; ring
      rw [eK] at hK hR
      set K := (αh - αl) * (Real.cos αl - Real.cos αh)⁻¹ with hKd
      have ev : (-γ + Real.cos αl) * K + αl =
          αl + (Real.cos αl - γ)*(αh - αl)/(Real.cos αl - Real.cos αh) := by
        rw [hKd, div_eq_mul_inv]; ring
      have p3 : αl = 0 ∨ γ ≤ Real.cos αl := by
        rcases k3 with e | e
        · left; rw [hαl, e]; simp
        · right
          have e' : (c.hi:ℝ) ≤ a.cos.lo := by exact_mod_cast e
          exact le_of_mul_le_mul_right ((hc.le_hi hb).trans (e'.trans ac.lo_le)) S_pos
      split at hs
      · rename_i hh
        rw [Option.some.injEq] at hs
        have e' : (b.cos.hi:ℝ) ≤ c.lo := by exact_mod_cast hh
        have p4 : Real.cos αh ≤ γ :=
          le_of_mul_le_mul_right (bc.le_hi.trans (e'.trans (hc.lo_le hb))) S_pos
        exact ⟨αl, αh, _, p0, p1, p2.le, p4, p3, ev.le, hs ▸ hR⟩
      · split at hs
        · rename_i hh
          rw [Option.some.injEq] at hs
          have hR' := hR.addI (-274877906944)
          rw [show (((-274877906944 : ℤ)):ℝ)/S = -(1/1024) by norm_num [S]] at hR'
          rw [hs] at hR'
          rcases le_or_gt (Real.cos αh) γ with p4 | p4
          · exact ⟨αl, αh, _, p0, p1, p2.le, p4, p3, by rw [← ev]; linarith, hR'⟩
          · refine ⟨αh, π/2, _, p0.trans p1.le, p2, le_rfl, by rwa [Real.cos_pi_div_two], Or.inr p4.le,
              ?_, hR'⟩
            have cp : 0 < Real.cos αh := h0.trans_lt p4
            have Kp : 0 < K := mul_pos (by linarith) (inv_pos.mpr gp)
            have t1 : 0 ≤ (Real.cos αh - γ)*(π/2 - αh)/(Real.cos αh - Real.cos (π/2)) := by
              rw [Real.cos_pi_div_two, sub_zero]
              exact div_nonneg (mul_nonneg (by linarith) (by linarith)) cp.le
            have t2 : K * (Real.cos αl - Real.cos αh) = αh - αl := by
              rw [hKd, inv_mul_cancel_right₀ gp.ne']
            have t3 : K * Real.cos αh ≤ 1/1024 := by
              have i1 := hK.le_hi
              have i2 := bc.le_hi
              have i3 := mul_le_mul i1 i2 (mul_nonneg cp.le S_pos.le)
                ((mul_nonneg Kp.le S_pos.le).trans i1)
              have i4 : ((((Ball.mk ((kh - kl) * 274877906944) 0).mul (a.cos.sub b.cos).inv).hi *
                b.cos.hi : ℤ):ℝ) ≤ ((274877906944 * one : ℤ):ℝ) := by exact_mod_cast hh.1
              push_cast [one_cast] at i4
              have i5 := i3.trans i4
              have i6 : K * Real.cos αh * (S*S) ≤ 1/1024 * (S*S) := by
                calc K * Real.cos αh * (S*S) = K * S * (Real.cos αh * S) := by ring
                  _ ≤ _ := i5
                  _ = _ := by norm_num [S]
              exact le_of_mul_le_mul_right i6 (mul_pos S_pos S_pos)
            nlinarith [mul_nonneg Kp.le h0]
        · cases hs
    · cases hs
  · cases hs

end Cert
