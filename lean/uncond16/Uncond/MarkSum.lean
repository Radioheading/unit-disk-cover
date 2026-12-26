import Uncond.MarkCover
import Uncond.CoverSum

/-!
# From boxes to the directed cost of a marked pair

The analogue of `Uncond.CoverSum`.
-/

open scoped Real
open Sixteen Sixteen.Mark DiskCover.Area
namespace Cert.Mark

attribute [local irreducible] buildAngles velT costOf mkDom mkRad nodeM boxInt

/-- The directed cost: `mr` tells whether the moved site is the marked one. -/
noncomputable def DM (mr : Bool) (d : ℝ) : ℝ := DC (cR mr) (cR (!mr)) d

noncomputable def boxVal (mr : Bool) (m : Motion) (i : Node) (d : ℝ) (a b : ℤ) (k : ℕ) : ℝ :=
  boxInt (fun v s => nodeM mr m i v s d) (a/(16*2^k)) ((a+1)/(16*2^k)) (b/(16*2^k)) ((b+1)/(16*2^k)) *
    ((16*2^k)^2 * (2*π) * S^2)

theorem boxVal_of_pair {mr : Bool} {m : Motion} {i : Node} {l r a b : ℤ} {k : ℕ} {p : ℤ × ℤ}
    (h : PairBound mr m i l r a b k p) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    boxVal mr m i d a b k ≤ mix l r (d * S) p := by
  have := h d h0 h1
  have hp : (0:ℝ) < (16*2^k)^2 * (2*π) * S^2 := by positivity
  refine (mul_le_mul_of_nonneg_right this hp.le).trans (le_of_eq ?_)
  unfold mix
  field_simp

theorem boxVal_split (mr : Bool) (m : Motion) (i : Node) (d : ℝ) (a b : ℤ) (k : ℕ) :
    boxVal mr m i d a b k = (boxVal mr m i d (2*a) (2*b) (k+1) + boxVal mr m i d (2*a) (2*b+1) (k+1) +
      boxVal mr m i d (2*a+1) (2*b) (k+1) + boxVal mr m i d (2*a+1) (2*b+1) (k+1)) / 4 := by
  have hn : (0:ℝ) < 16 * 2^k := by positivity
  have hsplit := boxInt_split (nodeM_good mr m i d) (v0 := a/(16*2^k)) (v1 := (a+1)/(16*2^k))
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

theorem boxVal_nonneg (mr : Bool) (m : Motion) (i : Node) (d : ℝ) {a b : ℤ} {k : ℕ} (ha : 0 ≤ a)
    (ha' : a + 1 ≤ 16 * 2^k) : 0 ≤ boxVal mr m i d a b k := by
  have h1 : ((a:ℝ) + 1) ≤ 16 * 2^k := by exact_mod_cast ha'
  have h0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  exact mul_nonneg (boxInt_nonneg (by positivity) ((div_le_one (by positivity)).mpr h1)
    fun v s => nodeM_nonneg _ _ _ _ _ _) (by positivity)

theorem refine_bound (mr : Bool) (h : ℕ) {l r : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (m : Motion) (i : Node)
    (thr : ℤ) {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) (n : ℕ) :
    ∀ (a b : ℤ) (k : ℕ), n + k ≤ 12 → 0 ≤ a → a + 1 ≤ 16 * 2^k → 0 ≤ b → b + 1 ≤ 16 * 2^k →
    let V := (velT h).getD m.val #[]
    let o := vel V 0 0
    boxVal mr m i d a b k ≤ mix l r (d * S) (Mark.refine mr (buildAngles h) V (o.1 - o.2) (mkRad l r)
      i.val.1 i.val.2 thr n a b k (mkDom mr (mkRad l r) (o.1 - o.2) a b k)) := by
  induction n with
  | zero =>
    intro a b k hk ha ha' hb hb' V o
    exact boxVal_of_pair (costOf_sound mr h hl hlr m i (by omega) ha ha' hb hb') h0 h1
  | succ n ih =>
    intro a b k hk ha ha' hb hb' V o
    rw [Mark.refine]
    extract_lets c go p q u v
    split
    · exact boxVal_of_pair (costOf_sound mr h hl hlr m i (by omega) ha ha' hb hb') h0 h1
    · have e : (16:ℤ) * 2^(k+1) = 2 * (16 * 2^k) := by ring
      have i1 : boxVal mr m i d (2*a) (2*b) (k+1) ≤ mix l r (d*S) p :=
        ih (2*a) (2*b) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i2 : boxVal mr m i d (2*a) (2*b+1) (k+1) ≤ mix l r (d*S) q :=
        ih (2*a) (2*b+1) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i3 : boxVal mr m i d (2*a+1) (2*b) (k+1) ≤ mix l r (d*S) u :=
        ih (2*a+1) (2*b) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have i4 : boxVal mr m i d (2*a+1) (2*b+1) (k+1) ≤ mix l r (d*S) v :=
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

theorem boxVal_still {mr : Bool} {h : ℕ} {m : Motion} {i : Node}
    (hv : vel ((velT h).getD m.val #[]) i.val.1 i.val.2 = (0, 0)) (d : ℝ) (a b : ℤ) (k : ℕ) :
    boxVal mr m i d a b k = 0 := by
  rw [vel_eq] at hv
  have hz : nodeVel m i = 0 := Arc.velocity_zero (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have : (fun v s => nodeM mr m i v s d) = fun _ _ => 0 :=
    funext fun v => funext fun s => by unfold nodeM; exact nodeC_still hz v s d
  unfold boxVal
  rw [this, boxInt_zero, zero_mul]

attribute [local irreducible] Mark.refine omegaT

theorem job_bound (mr : Bool) (h : ℕ) {l r : ℤ} (thr : ℤ) (hl : rmin' ≤ l) (hlr : l < r) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) (a b : Fin 16) (m : Motion) (lam : ℕ) :
    wc (a,b) * 10^18 * lam * ∑ i ∈ nodeSet l r, boxVal mr m i d a.val b.val 0 ≤
      mix l r (d * S) (Mark.jobSum mr (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr
        (16*a.val+b.val) m.val lam) := by
  unfold Mark.jobSum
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
  · exact fun i => boxVal_nonneg mr m i d (by omega) (by omega)
  · intro i
    dsimp only [Function.comp]
    split
    · rename_i hv
      rw [mix_zero, boxVal_still hv]
    · unfold D
      rw [ea, eb]
      exact refine_bound mr h hl hlr m i t h0 h1 12 a.val b.val 0 le_rfl (by omega) (by omega) (by omega) (by omega)

/-- The unscaled pair of `total`. -/
def rawTotal (mr : Bool) (h : ℕ) (l r thr : ℤ) : ℤ × ℤ :=
  sumP ((List.range 256).map fun c =>
    let e := polT.getD c (0, 0, 0)
    addP (Mark.jobSum mr (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr c e.1 e.2.2)
      (Mark.jobSum mr (buildAngles h) (velT h) (mkRad l r) (nodes l r) thr c e.2.1 (1000000000 - e.2.2)))

attribute [local irreducible] Mark.jobSum polT nodes

theorem DM_le_raw (mr : Bool) (h : ℕ) {l r : ℤ} (thr : ℤ) (hl : rmin' ≤ l) (hlr : l < r) (hr : r ≤ 2^64)
    {d : ℝ} (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    DM mr d * (S^2 * 10^27) ≤ factorR * mix l r (d * S) (rawTotal mr h l r thr) := by
  have hl0 : 0 ≤ l := le_trans (by norm_num [rmin']) hl
  have hd : 0 ≤ d := by
    have : (0:ℝ) ≤ l := by exact_mod_cast hl0
    exact nonneg_of_mul_nonneg_left (this.trans h0) S_pos
  have key : DM mr d ≤ _ := DC_le_boxes (c := cR mr) (cR_hi (!mr)) hd (nodeSet l r)
    (fun i v hv s hs hh => mem_nodeSet (node_mem hl0 hr h0 h1 hv hs hh))
  have hbox (m : Motion) (i : Node) (a b : Fin 16) :
      boxInt (fun v s => nodeC (cR mr) (cR (!mr)) m i v s d) (a.val/16) ((a.val+1)/16) (b.val/16) ((b.val+1)/16) =
        boxVal mr m i d a.val b.val 0 * (1 / (512*π*S^2)) := by
    unfold boxVal nodeM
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
  have j1 := job_bound mr h thr hl hlr h0 h1 a b (policy a b).left (polT.getD (16*a.val+b.val) (0,0,0)).2.2
  have j2 := job_bound mr h thr hl hlr h0 h1 a b (policy a b).right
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

theorem boundD_eq (mr : Bool) (h : ℕ) (l r thr : ℤ) : Mark.boundD mr (buildAngles h) (velT h) l r thr =
    (((rawTotal mr h l r thr).1 / (one * 1000000000000000000000000000) + 1) * factorD / one + 1,
      ((rawTotal mr h l r thr).2 / (one * 1000000000000000000000000000) + 1) * factorD / one + 1) := rfl

theorem boundD_sound (mr : Bool) (h : ℕ) {l r thr : ℤ} (hl : rmin' ≤ l) (hlr : l < r) (hr : r ≤ 2^64) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    DM mr d * S ≤ mix l r (d * S) (Mark.boundD mr (buildAngles h) (velT h) l r thr) := by
  have raw := DM_le_raw mr h thr hl hlr hr h0 h1
  have hp := boundD_eq mr h l r thr
  generalize Mark.boundD mr (buildAngles h) (velT h) l r thr = p at hp ⊢
  generalize rawTotal mr h l r thr = P at raw hp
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
  have hD0 : 0 ≤ DM mr d := DC_nonneg _ _ _
  have hP0 : 0 ≤ mix l r (d*S) P := by
    have : 0 ≤ factorR * mix l r (d*S) P := (mul_nonneg hD0 (by positivity)).trans raw
    exact nonneg_of_mul_nonneg_right this hF
  have ht0 : 0 ≤ mix l r (d*S) t := le_trans (by positivity) s1
  have s3 : DM mr d * S ≤ factorR * mix l r (d*S) t := by
    have a : DM mr d * S = 1/(S * 10^27) * (DM mr d * (S^2 * 10^27)) := by field_simp
    rw [a]
    refine (mul_le_mul_of_nonneg_left raw (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm (1/(S * 10^27)) factorR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hF.le
  have s4 : factorR ≤ factorD / S := by rw [le_div_iff₀ hS]; exact factorR_le
  rw [add_zero] at s2
  exact s3.trans ((mul_le_mul_of_nonneg_right s4 ht0).trans s2)

end Cert.Mark
