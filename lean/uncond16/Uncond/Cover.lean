import Uncond.CoverSum
import Uncond.CoverBox
import UncondCore.Final

/-! Soundness of the geometric bound: `boundD` bounds D on an interval of radii. -/

namespace Cert

theorem cost_sound : CostSound := fun h _ _ hl hlr m i _ _ _ hk ha ha' hb hb' =>
  costOf_sound h hl hlr m i hk ha ha' hb hb'

/-- D lies below the linear interpolation of the two bounds. -/
theorem boundD_sound (h : ℕ) {l r thr : ℤ} (hl : rmin ≤ l) (hlr : l < r) (hr : r ≤ 2^64) {d : ℝ}
    (h0 : (l:ℝ) ≤ d * S) (h1 : d * S ≤ r) :
    let p := boundD (buildAngles h) (velT h) l r thr
    Sixteen.D d * S ≤ ((r - d*S) * p.1 + (d*S - l) * p.2) / (r - l) :=
  boundD_of cost_sound h hl hlr hr h0 h1

end Cert
