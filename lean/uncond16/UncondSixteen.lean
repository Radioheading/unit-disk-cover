import Uncond.Omega
import Uncond.Ell
import Uncond.Final
import Uncond.Certificate

/-!
# Every 16 points in the plane can be covered by disjoint open unit disks

The three numerical hypotheses of `sixteen_coverable` are proved in Lean:

* `H_omega` : `Sixteen.omega_pos`, evaluated in the kernel;
* `H_ell`   : `Sixteen.ell_pos`, evaluated in the kernel;
* `H_cert`  : `Cert.certOK_sound` (the boolean checker `certOK` is sound for the functions
  `Sixteen.D` and `Sixteen.R`) and `Cert.cert_ok` (the checker returns `true`), the only use
  of `native_decide`.
-/

theorem sixteen_coverable_unconditional : DiskCover.Universal 16 :=
  sixteen_coverable Sixteen.ell_pos Sixteen.omega_pos (Cert.certOK_sound Cert.cert_ok)

#print axioms Sixteen.omega_pos
#print axioms Sixteen.ell_pos
#print axioms Cert.certOK_sound
#print axioms sixteen_coverable_unconditional
