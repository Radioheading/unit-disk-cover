import UncondCore.MarkFinal
import UncondCore.MarkPlan

/-!
# Evaluation of the certificate for the pairs that contain the marked site

The only use of `native_decide` in this part. The boolean function `certOK` is proved sound
in `Uncond/MarkFinal.lean`. All intervals are checked in parallel by compiled code.
-/

namespace Cert.Mark

theorem cert_ok : certOK 0 nodesN plan = true := by native_decide

end Cert.Mark
