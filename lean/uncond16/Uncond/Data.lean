import Sixteen
import UncondCore.Data
import UncondCore.Cover
import Uncond.Num

/-! # The tables of the checker are the tables of `Sixteen.lean` -/

open scoped Real
namespace Sixteen

/-! ## Labels and velocities -/

private theorem iabs_eq (a : ℤ) : Cert.iabs a = |a| := by
  unfold Cert.iabs
  split
  · rw [abs_of_neg ‹_›]
  · rw [abs_of_nonneg (not_lt.mp ‹_›)]

theorem label_eq (a b : ℤ) : Cert.labelL a b = (label a b).val := by
  unfold Cert.labelL label
  dsimp only
  simp only [iabs_eq]
  split
  · rfl
  · unfold Cert.outerL outer
    split_ifs <;> rfl

private theorem fields_eq : ∀ m : Fin 80, Cert.fieldsT.toList[m.val]? = some (fields m) := by
  decide +kernel

theorem vel_eq (h : ℕ) (m : Motion) (i j : ℤ) :
    Cert.vel ((Cert.velT h).getD m.val #[]) i j =
      (proj (fields m).1 (label ((i+j)/2) ((i-j)/2)),
        proj (fields m).2 (label ((i+j)/2) ((i-j)/2))) := by
  have e : Cert.fieldsT[m.val]? = some (fields m) := by
    rw [← Array.getElem?_toList]; exact fields_eq m
  unfold Cert.vel Cert.velT
  rw [label_eq]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, e, Option.map_some, Option.getD_some,
    Array.getElem?_ofFn, Fin.is_lt, dite_true]
  rfl

/-! ## Cells -/

private theorem rT_int : ∀ a b : Fin 16, Cert.rT.getD (16*a.val+b.val) 0 = rTable a b := by
  decide +kernel
private theorem zT_nat : ∀ a b : Fin 16, Cert.zT.getD (16*a.val+b.val) 0 = zTable a b := by
  decide +kernel

theorem rT_eq (a b : Fin 16) :
    ((Cert.rT.getD (16*a.val+b.val) 0 : ℤ) : ℝ)/1000000000 = rc (a,b) := by rw [rT_int]; rfl
theorem zT_eq (a b : Fin 16) :
    ((Cert.zT.getD (16*a.val+b.val) 0 : ℕ) : ℝ)/1000000000 = zc (a,b) := by rw [zT_nat]; rfl

theorem omegaT_eq (a b : Fin 16) :
    ((Cert.omegaT (16*a.val+b.val) : ℤ) : ℝ) = wc (a,b) * 10^18 := by
  unfold Cert.omegaT
  dsimp only
  rw [rT_int, zT_nat]
  simp only [wc, zc, rc, Sixteen.b]
  push_cast
  ring

/-! ## The policy -/

private theorem pol_left : ∀ a b : Fin 16,
    (Cert.polT.getD (16*a.val+b.val) (0,0,0)).1 = (policy a b).left.val := by decide +kernel
private theorem pol_right : ∀ a b : Fin 16,
    (Cert.polT.getD (16*a.val+b.val) (0,0,0)).2.1 = (policy a b).right.val := by decide +kernel
private theorem pol_le : ∀ a b : Fin 16,
    (Cert.polT.getD (16*a.val+b.val) (0,0,0)).2.2 ≤ 1000000000 := by decide +kernel

private def Matches (n : ℕ) (m : Blend) : Prop := (n:ℝ)/1000000000 = m.weight
private theorem matches_one {k : ℕ} {m : Blend} {i : Motion} (h : m = useOne i)
    (e : k = 1000000000) : Matches k m := by
  subst h e
  simp [Matches, useOne]
private theorem matches_mix {k : ℕ} {m : Blend} {i j : Motion} {n : Fin 1000000001}
    (h : m = mix i j n) (e : k = n.val) : Matches k m := by
  subst h e
  rfl

set_option maxRecDepth 8192 in
private theorem pol_weight (a b : Fin 16) :
    Matches (Cert.polT.getD (16*a.val+b.val) (0,0,0)).2.2 (policy a b) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact matches_one rfl (by decide +kernel)
    | exact matches_mix rfl (by decide +kernel)

theorem polT_eq (a b : Fin 16) : let e := Cert.polT.getD (16*a.val+b.val) (0,0,0)
    e.1 = (policy a b).left.val ∧ e.2.1 = (policy a b).right.val ∧ e.2.2 ≤ 1000000000 ∧
      (e.2.2 : ℝ)/1000000000 = (policy a b).weight :=
  ⟨pol_left a b, pol_right a b, pol_le a b, pol_weight a b⟩

/-! ## The shifts -/

/-- The six numbers of a shift in the order used by the checker. -/
def shiftTuple (i : Fin 325) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((shifts i).i,(shifts i).j,(shifts i).alpha,(shifts i).beta,(shifts i).excess,(shifts i).core)

private theorem shiftT_list : Cert.shiftT.toList = List.ofFn shiftTuple := by decide +kernel

theorem shiftT_size : Cert.shiftT.size = 325 := by
  rw [← Array.length_toList, shiftT_list, List.length_ofFn]

theorem shiftT_eq (i : Fin 325) : Cert.shiftT.getD i.val (0,0,0,0,0,0) =
    ((shifts i).i,(shifts i).j,(shifts i).alpha,(shifts i).beta,(shifts i).excess,(shifts i).core) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, shiftT_list, List.getElem?_ofFn]
  simp only [Fin.is_lt, dite_true, Option.getD_some]
  rfl

theorem foldl_shift {β : Type} (f : β → ℕ×ℕ×ℕ×ℕ×ℕ×ℕ → β) (b : β) :
    Cert.shiftT.foldl f b = (List.ofFn shiftTuple).foldl f b := by
  rw [← Array.foldl_toList, shiftT_list]

/-- Transfer of an additive invariant from the fold to a sum over the shifts. -/
theorem foldl_shift_sum {β : Type} (f : β → ℕ×ℕ×ℕ×ℕ×ℕ×ℕ → β) (b : β) (Has : β → ℝ → Prop)
    (g : Fin 325 → ℝ) (h0 : Has b 0)
    (step : ∀ (c : β) (x : ℝ) (i : Fin 325), Has c x → Has (f c (shiftTuple i)) (x + g i)) :
    Has (Cert.shiftT.foldl f b) (∑ i, g i) := by
  have key : ∀ (l : List (Fin 325)) (c : β) (x : ℝ), Has c x →
      Has ((l.map shiftTuple).foldl f c) (x + (l.map g).sum) := by
    intro l
    induction l with
    | nil => intro c x h; simpa using h
    | cons i l ih =>
      intro c x h
      have := ih _ _ (step c x i h)
      simpa [add_assoc] using this
  rw [foldl_shift, List.ofFn_eq_map, ← List.sum_ofFn, List.ofFn_eq_map]
  simpa using key (List.finRange 325) b 0 h0

end Sixteen
