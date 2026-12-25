import Sixteen
import Uncond.Num

/-! Real functions shared by the soundness proofs of the radial checker. -/

noncomputable section
open scoped Real
namespace Sixteen

/-- The squared length of the dual vector is 4π²/3 times this integer. -/
def modeNorm (k : Mode) : ℤ := k 0 ^ 2 - k 0 * k 1 + k 1 ^ 2

/-- All modes with both indices at most 176 in absolute value. -/
def modeBox : Finset Mode := Fintype.piFinset fun _ => Finset.Icc (-176) 176

/-- Sum of the coefficients of the modes with the given norm. -/
def coefN (n : ℕ) : ℝ := ∑ k ∈ modeBox.filter (fun k => modeNorm k = n), nonconstant k

def freqN (n : ℕ) : ℝ := 2 * π * √((n : ℝ) / 3)

/-- The part of R that depends on the radius, without the tail. -/
def oscR (d : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 23232, 240 * coefN n * wave (freqN n * d) +
  ∑ i, planeWeight i * wave (((waves i).1 / 20 : ℝ) * d)

end Sixteen
