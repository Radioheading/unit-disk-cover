# Covering Any Seventeen Planar Points by Disjoint Open Unit Disks

**Technical Report & Verification Dossier (v2.0 — December 25, 2026)**

> **Authorship & Verification Disclosure:**
> Both the $\sigma \ge 16$ pure-1D proof (`verifier/`, `lean/Sixteen.lean`) and the $\sigma \ge 17$ Zero-Wrapping 3D proof (`seventeen/`) were developed via a human-steered multi-agent research workflow (Xingyang Li & Kunpeng Wang orchestrating GPT-6.3 Astra `xhigh`, Gemini 4 Neon `xhigh`, Claude Opus 5.6 `xhigh`, and Claude Fable 5.2 `xhigh`). Every result was subjected to a 5-way independent audit prior to release (cross-architecture Linux AArch64 and Linux x86_64 normal + UBSan/`std::nextafter` replays, dual blind adversarial model audits, and standalone Python/SciPy truth-serum checks). See [AUDIT.md](AUDIT.md) for the full audit ledger and the exact trust boundary between Lean 4 formalization and C++17 outward-interval arithmetic.

---

## 1. Main Theorems

**Theorem 1 ($\sigma \ge 16$, Pure 1D).** *Every set of at most $16$ planar points can be covered by pairwise disjoint open unit disks. The theoretical reduction and all $80$ monotone lattice velocity fields are formalized with zero `sorry` in `lean/Sixteen.lean`, conditional on three numerical interval bounds certified by `verifier/`. All three bounds are also proved in Lean: `lean/uncond16/UncondSixteen.lean` (`theorem sixteen_coverable_unconditional : DiskCover.Universal 16`) has zero hypotheses and zero `sorry`, with one `native_decide` evaluating the interval checker `certOK`, whose soundness is kernel-checked.*

**Theorem 2 ($\sigma \ge 17$, Main Result).** *Every set of at most $17$ planar points can be covered by pairwise disjoint open unit disks. Combined with Erik Malkemus's 38-point obstruction, this narrows the planar open-disk covering constant to **$17 \le \sigma \le 37$**. In Lean 4, `lean/Seventeen.lean` proves the reduction conditional on seven numerical hypotheses; `lean/uncond16/UncondSeventeenM4.lean` (`theorem seventeen_coverable_one_premise`) discharges six of them inside Lean (five in the pure kernel via `lean/uncond16/SeventeenM3.lean`, one via `native_decide`), leaving only the 3D triangle inequality `H_phi_neg`, which `seventeen/` verifies.*

### Literature Context (December 25, 2026)

| Result | Authors / Source | Disk Convention | Bound |
|---|---|---|---|
| 10 points | N. Inaba (2008) | Disjoint unit disks | $\sigma \ge 10$ |
| 12 points | Aloupis, Hearn, Iwasawa, Uehara (2012) | Open / general | $\sigma \ge 12$ |
| $12 \le \sigma \le 42$ | S. Bundo & T. Nakai ([arXiv:2612.13642](https://arxiv.org/abs/2612.13642), Dec 2026) | Open disks | $12 \le \sigma \le 42$ |
| 12 points (rigid) | P. Perrault ([arXiv:2612.16399](https://arxiv.org/abs/2612.16399), Dec 2026) | Closed disks | $\ge 12$ (closed) |
| 13 points | J. Chen ([hexagonmath.org/2612.03260v1](https://hexagonmath.org/2612.03260v1), Dec 2026) | Open disks | $\sigma \ge 13$ |
| 14 points & 38-pt set | E. Malkemus ([unit-disk-cover v1.1.0](https://github.com/erikmalk/unit-disk-cover), Dec 2026) | Open disks | $14 \le \sigma \le 37$ |
| **16 & 17 points (this work)** | **Xingyang Li, Kunpeng Wang & AI Team (Dec 25, 2026)** | **Open disks** | **$\sigma \ge 17$ ($17 \le \sigma \le 37$)** |

---

## 2. How the Proof Scales from 16 to 17 Points

### 2.1 Pure-1D Foundation ($\sigma \ge 16$ & Reductions)
On a random rotation and translation of the side-2 hexagonal lattice (miss rate $q = 1 - \pi/(2\sqrt{3}) \approx 0.0931003$), four half-period translations enforce $M \le 13$ a.s. Pairing symmetric nonnegative translation averages $P, Q$ in $\mathcal{L} = I - P + 2Q > 0$ yields the exact two-operator Fourier square completion:
$$\int (S_\omega - U^2 - 2UC) + \langle B, \mathcal{L}^{-1} B \rangle \ge 0,$$
where $2\langle T, Q(V - T)\rangle \ge 0$ lets $\|P\| = 2.793 > 1$ while keeping every Fourier denominator $\ell_k > 0.015118$. Combined with 80 monotone lattice velocity fields, `verifier/` proves $D(d) + R(d) < -3/64$ on $[0, 60]$ (normalized $< 0.496420 < 0.510395 = 2 - 16q$).

The same machinery with one marked midpoint ($R = 0.99875$, `seventeen/` `-DMARKED`) rules out any pair at distance $\le 0.0025$ in a minimal 17-point counterexample; an explicit strip-projection induction (`k = 2..9`, worst cap `0.945981 < 0.946`) rules out diameter $\ge 29.4$, reducing $\sigma \ge 17$ to triangles in the closed cube $[0.0025, 29.4]^3$.

### 2.2 Zero-Wrapping 3D Triangle Certificate ($\sigma \ge 17$)
At $N = 17$, the single-miss baseline drops to $2 - 17q \approx 0.417295$, beyond pure 1D radial bounds. Naive 3D triangle bounds suffer catastrophic interval wrapping when positive and negative 3D motion terms cancel. Our **Zero-Wrapping** formulation eliminates this at the root:

1. **Nonpositive 3D Motion Structure**: For two square-completion operators plus four auxiliary motion lists (410 active cell–motion pairs from 110 monotone velocity fields), only the 1D marginal coefficient $A_e \ge 0$ is positive; all 3D joint motion coefficients satisfy $B_e, C_e \le 0$. All `9,984` integer count checks across `256` cells $\times$ `13` miss counts $\times$ `3` pair-distance bins pass with minimum surplus `262,683` ticks (`0` deficit).
2. **Higher-Order Star Squares & Smooth Anchors**: Adding `633` nonnegative star squares of orders $o \in \{0, \dots, 12\}$ on `51` knots (exact triangle representative $\frac{\rho}{3}\sum f(d)^2 + 5\rho \sum f(a)f(b)\cos(o\phi_{ab})$) and `48` disk-smoothed 2-point placements (global Lipschitz constant $2/(\pi r)$) yields a continuous triangle functional $\Phi(a,b,c)$ with $[\Phi]_3 \ge 0$ on any counterexample.
3. **100.000% Closed-Domain Certification**: `seventeen/scan.cpp` partitions $[0.0025, 29.4]^3$ with exact integer triangle-inequality tests and affine angular sweeps (`Sweep`), terminating with **`160,437,660` box checks, `150,507,622` leaves, `0 failed, 0 remaining`**, and exact residual volume `0 / 25412182897593750000000`.

---

## 3. Summary of Independent Verification

Full details are documented in [AUDIT.md](AUDIT.md):

* **$\sigma \ge 17$ (`seventeen/`)**: Bit-for-bit identical `160,437,660` box checks / `150,507,622` leaves / `0 failed, 0 remaining` across **all 4 builds** (Linux AArch64 normal & UBSan+`nextafter`, Linux x86_64 normal 21m 53s & UBSan+`nextafter` 48m 49s); **SOUND** under independent blind audits by Claude Opus 5.6 `xhigh` (all 12 files) and Claude Fable 5.2 `xhigh` (Part A & Part B); **6/6 PASS** on standalone Python/SciPy combinatorial & Monte Carlo truth-serum checks.
* **$\sigma \ge 16$ (`verifier/`, `lean/Sixteen.lean`)**: Bit-for-bit identical `180,717,100` boxes (`-0.0468750681262 < -3/64`) across AArch64 and x86_64 normal + UBSan builds; **PASS** on `check_independent.py` (84,228 vectors); **SOUND** under Opus 5.6 & Fable 5.2; conditional Lean 4.37.1 formalization (`lean/Sixteen.lean`, 3,540 lines, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only, 24.3 s); unconditional Lean 4 proof `lean/uncond16/UncondSixteen.lean` (0 hypotheses, 0 `sorry`, standard axioms plus one `native_decide` over 3,200 intervals).
