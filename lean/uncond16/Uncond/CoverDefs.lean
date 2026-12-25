import UncondCore.Cover
import Uncond.Num
import Uncond.Arcs
import Uncond.Boxes
import Uncond.Data

/-! What a pair of bounds for one node on one box means. -/

open scoped Real
open Sixteen
namespace Cert

/-- Smallest radius treated by the geometric bound, 1/1024 (`rmin` in the checker). -/
def rmin' : ℤ := 274877906944

/-- `p` bounds the loss of node i on the box a/(16n) ≤ v ≤ (a+1)/(16n), b/(16n) ≤ s ≤ (b+1)/(16n),
n = 2^k, for all radii in [l,r]: the box average of width times lost angle is at most the
linear interpolation of the two entries, at scale 2^96. -/
def PairBound (m : Motion) (i : Node) (l r : ℤ) (a b : ℤ) (k : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ d : ℝ, (l:ℝ) ≤ d * S → d * S ≤ r →
    boxInt (fun v s => nodeLoss m i v s d) (a/(16*2^k)) ((a+1)/(16*2^k)) (b/(16*2^k)) ((b+1)/(16*2^k)) ≤
      (1/(16*2^k))^2 / (2*π) * (((r - d*S) * p.1 + (d*S - l) * p.2) / (r - l) / S^2)

/-- The geometric bound of the checker for one node and one box. -/
def nodeCost (h : ℕ) (m : Motion) (i : Node) (l r a b : ℤ) (k : ℕ) : Cost :=
  let V := (velT h).getD m.val #[]
  let o := vel V 0 0
  costOf (buildAngles h) V i.val.1 i.val.2 (mkDom (mkRad l r) (o.1 - o.2) a b k)

end Cert
