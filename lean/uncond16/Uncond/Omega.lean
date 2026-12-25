import Sixteen
namespace Sixteen
/-- Integer form of the cell weight, scaled by 10^18. -/
def omegaInt (i j : Fin 16) : ℤ :=
  (1000000000 - zTable i j) * (1000000000 - zTable i j + 2*(1190401447 - rTable i j))
theorem omegaInt_pos : ∀ i j, 0 < omegaInt i j := by decide +kernel
theorem wc_eq (c : Cell) : wc c = omegaInt c.1 c.2 / 10^18 := by
  simp only [wc, zc, rc, b, omegaInt]; push_cast; ring
theorem omega_pos (c : Cell) : 0 < wc c := by
  rw [wc_eq]; exact div_pos (by exact_mod_cast omegaInt_pos c.1 c.2) (by norm_num)
end Sixteen
