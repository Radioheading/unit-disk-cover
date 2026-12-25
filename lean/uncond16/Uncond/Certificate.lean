import UncondCore.Cert

/-!
# Evaluation of the certificate

This is the only use of `native_decide`. The boolean function `certOK` is proved sound in
`Uncond/Final.lean`. The module `UncondCore` is precompiled, so the check runs as native
code, in parallel on all cores.
-/

namespace Cert

theorem cert_ok : certOK coefHex nodesN = true := by native_decide

end Cert
