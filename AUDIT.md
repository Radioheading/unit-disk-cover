# Independent Verification & Audit Ledger ($\sigma \ge 17$ and $\sigma \ge 16$)

This document records the independent verification completed prior to public release of the $\sigma \ge 17$ proof (`seventeen/`) and the $\sigma \ge 16$ proof (`verifier/`, `lean/Sixteen.lean`), together with an explicit statement of the trust boundary between Lean 4 formalization and C++17 outward-interval arithmetic.

---

## 1. Five-Way Independent Audit of $\sigma \ge 17$ (`seventeen/`)

The directory `seventeen/` is byte-for-byte identical to the audited archive `SeventeenClean.zip` (`SHA-256 ec1af2f537c7cdb7de5464c07fc0454b8bd8b67d6f7ad57a19f6dc729223c600`): 5 C++17 translation units, 7 headers (3,416 lines total), 6 rational data files, `verify.sh`, and `Proof17.md`. To check a checkout file by file, run `sha256sum -c scripts/seventeen.sha256` from the repository root.

| Audit Layer | Environment / Auditor | Verdict | Verified Output & Notes |
|---|---|---|---|
| **1a. AArch64 Normal** | Linux aarch64, GCC 13.3.0, 14 OpenMP threads (`bash verify.sh`) | **PASS** | `25m 45s`; `160,437,660` box checks; `150,507,622` terminal leaves; residual volume `0 / 25412182897593750000000`; **`100.000% verified. 0 failed, 0 remaining.`** |
| **1b. AArch64 Paranoid Audit** | Linux aarch64, GCC 13.3.0 (`bash verify.sh audit`: `-DSTANDARD_NEXT -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS`) | **PASS** | `61m 05s`; **identical** `160,437,660` checks / `150,507,622` leaves / `0 failed, 0 remaining`; radial tables and 708,685,824-byte coarse angular table match normal build byte-for-byte; zero sanitizer or assertion diagnostics. |
| **2a. Cross-Arch x86_64 Normal** | Independent Linux x86_64 host, GCC 13.3.0 (`bash verify.sh normal`) | **PASS** | `21m 53s` (`1313 s`); **identical** `160,437,660` box checks / `150,507,622` leaves / `0 failed, 0 remaining` (`exit 0`). |
| **2b. Cross-Arch x86_64 Paranoid Audit** | Independent Linux x86_64 host, GCC 13.3.0 (`bash verify.sh audit`, UBSan + `std::nextafter` + `_GLIBCXX_ASSERTIONS`) | **PASS** | `48m 49s` (`2929 s`); **identical** `160,437,660` box checks / `150,507,622` leaves / `0 failed, 0 remaining` (`exit 0`, zero UB). |
| **3. Blind Adversarial Audit #1** | Claude Opus 5.6 `xhigh` (all 12 C++17 files + `Proof17.md` + `verify.sh`) | **SOUND** | Zero mathematical, algebraic, geometric, or interval-arithmetic errors across all 10 soundness gates and all 4 reduction files (`cap.cpp`, `sixteen.hpp`, `spectrum16.cpp`, `repair16.cpp`). |
| **4. Blind Adversarial Audit #2** | Claude Fable 5.2 `xhigh` (Part A: `Proof17.md` + radial/bounds/outer; Part B: 3D `Sweep`/`gaps_lower`/`profile`/`scan`) | **SOUND** | Zero breaking errors in either part; explicitly verified `Sweep::edge/finish`, `gaps_lower`, `Rings::gaps`, `angle`, `Harmonic`, `Lenses`, `volume`, `refine`, and projection cap `k = 9` (`0.94598 < 0.946`). |
| **5. Independent Python/SciPy Cross-Check** | Standalone Python/NumPy script parsing `cert.txt`, `recipe.txt`, `moves.txt` | **PASS (6/6)** | Star square identity (`1/3` diag, `5` cross) matches direct sum of squares to `1.42e-16`; all 48 anchors strict clearance `>= 0.001555 > 0`; all `9,984` integer count inequalities pass (`min surplus = 262,701 ticks`, `0` deficit); all `110` active motions monotone on `[-9,9]×[-18,18]`; 50,000-pose Monte Carlo truth-serum on real 17-point sets matches triangle decomposition to `1.11e-16`. |

### Transparent Record of Minor Non-Fatal Code-Hygiene Notes from Audits 3 & 4

To preserve byte-for-byte identity with the four-way verified archive (`SHA-256 ec1af2f5...`), `seventeen/` is published unmodified. For full transparency, the blind referees noted the following non-fatal hardening observations (none of which fails on the shipped data or build script):

1. `cert.txt` specifies `0 0` for `raw[4], raw[5]` (independently confirmed in Audit 5), matching the hardcoded zero for `d < 0.2` in `Side` (`profile.hpp`); adding `assert(raw[4] == 0 && raw[5] == 0)` would make this self-enforcing for arbitrary inputs.
2. Appendix A of `Proof17.md` quotes the 16-site bound `|V_y| ≤ √3/4`, whereas `Mode17::validate` allows `|u − v| ≤ 480` (`|V_y| ≤ √3/3`); this is harmless because `p · V ≥ √3/2 − √3/6 > 0` still holds strictly.
3. All assertions must remain enabled (never compile with `-DNDEBUG`); `verify.sh` enforces this and runs each build in a fresh temporary directory with `set -euo pipefail`.

---

## 2. Explicit Scope of Lean 4 Formalization vs. Outward-Interval Arithmetic

We state the exact verification boundary transparently:

* **`lean/uncond16/UncondSixteen.lean` (Zero-C++ Unconditional Lean 4 proof of $\sigma \ge 16$, 0 hypotheses, 0 `sorry`)**:
  * Proves `theorem sixteen_coverable_unconditional : DiskCover.Universal 16` with **ZERO external C++17 code**.
  * `Sixteen.omega_pos` (`H_omega`), `Sixteen.ell_pos` (`H_ell`), and `Cert.certOK_sound` (full soundness of the `2^-48` fixed-point interval checker against `Sixteen.D` and `Sixteen.R` in Mathlib `Real`, including `sqrt`, `cos`, `sin`, `π`, Bessel `J0`/`J1` series & asymptotics, Gauss-Legendre quadrature, and arc/box bounds) are proved inside Lean 4's **pure kernel** (`[propext, Classical.choice, Quot.sound]` only).
  * A single `native_decide` (`Uncond/Certificate.lean`) evaluates `certOK` across all 3,200 intervals (~3m 20s wall time on a 256-thread host).
* **`lean/Sixteen.lean` (3,540 lines, Lean 4.37.1 + Mathlib, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)** is the standalone pure-kernel **conditional formalization** of $\sigma \ge 16$ (discharged externally by `verifier/` or internally by `lean/uncond16/`).
* **`lean/Seventeen.lean` (7,795 lines, Lean 4.37.1 + Mathlib, ~54 s, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)** is a **conditional formalization** of $\sigma \ge 17$:
  * **Proved unconditionally inside Lean 4's pure kernel**: internal derivation of `Universal 16`, full reduction chain (`d_min > 1/400`, `diam < 147/5`), global clearance of all **110 active monotone velocity fields** (`10,780` entries from `seventeen/moves.txt`), all **256 cell weights** and **9,984 finite count inequalities `(I)`**, all **48 smooth anchor placements**, two-operator Fourier square completion, `17 / 272 / 4080` triangle normalization `(II)`, star-square combinatorial identity (`1/3` diagonal & `5` cross, orders `0..12`), and 4-way anchor nonnegativity.
  * **Passed as seven explicit theorem hypotheses** (`H_marked_tile`, `H_marked_ell`, `H_marked_radial`, `H_projection`, `H_tile`, `H_ell`, `H_phi_neg`) and discharged externally by the zero-dependency C++17 outward-interval verifier `seventeen/` (reproduced identically across AArch64 and x86_64 under normal and UBSan+`std::nextafter` builds).
* **`lean/uncond16/SeventeenM3.lean` (Lean 4.37.1 + Mathlib, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)** contains `lean/Seventeen.lean` verbatim (its first 7,795 lines) and then proves **five of the seven hypotheses** inside Lean 4's pure kernel: `H_projection`, `H_tile`, `H_marked_tile`, `H_ell`, `H_marked_ell`.
* **`lean/uncond16/UncondSeventeenM4.lean` (one-premise Lean 4 proof of $\sigma \ge 17$, 0 `sorry`)** proves `theorem seventeen_coverable_one_premise (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) : DiskCover.Universal 17`:
  * the sixth hypothesis `H_marked_radial` is discharged by `Cert.Mark.certOK_sound` (pure kernel, standard axioms only) plus one `native_decide` (`Uncond/MarkCertificate.lean`, 2,821 intervals); the ordinary-pair part reuses `Cert.cert_ok` from the $\sigma \ge 16$ proof, so the theorem depends on the standard axioms plus these two `native_decide` evaluations;
  * the single remaining premise, the 3D triangle inequality `H_phi_neg`, is discharged externally by `seventeen/` (`scan.cpp`).
* **Lean dependency:** every Lean file imports `Universal` (`DiskCover.Universal` and supporting geometry), Erik Malkemus's MIT-licensed library from [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover) (`fourteen/`), required in `lean/lakefile.toml` at commit `7aeb9256f04dcf0f6dbc2a3f4ca3101efb589bf4`. Build instructions: [lean/README.md](lean/README.md#build-from-a-fresh-clone).
