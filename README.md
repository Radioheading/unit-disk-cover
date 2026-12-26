# Covering Any 17 Planar Points by Disjoint Open Unit Disks

Self-contained computer-assisted proofs that **any 17 points in ℝ² can be covered by pairwise disjoint open unit disks** (σ ≥ 17), narrowing the open-disk planar covering constant (Inaba's problem) to **17 ≤ σ ≤ 37** when combined with Erik Malkemus's 38-point obstruction.

> **Preprint:** Submitted to Hexagon (`hexagon:2612.07989`, Dec 25, 2026) — Xingyang Li & Kunpeng Wang (MIT).

![Deforming the hexagonal packing and progress on Inaba's unit-disk covering problem](docs/fig_hero_17.png)

This repository ships **two clean, self-contained proof packages**:

1. **`seventeen/` + `lean/Seventeen.lean` (σ ≥ 17, World Record)**: A zero-dependency **3,416-line C++17 outward-interval proof** (`Proof17.md` + 12 source/header files + 6 rational data files) certifying a **Zero-Wrapping 3D triangle inequality** over the entire closed domain `[0.0025, 29.4]³` with **zero unresolved boxes** (`160,437,660` box checks, `150,507,622` terminal leaves, `0 failed, 0 remaining`), independently reproduced across Linux AArch64 and Linux x86_64 under both normal and UBSan + `std::nextafter` builds (~22 min normal on 14 threads), paired with a **7,795-line zero-`sorry` Lean 4.37.1 conditional formalization** (`lean/Seventeen.lean`, ~54 s, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `native_decide`) verifying the entire reduction chain, all **110 active velocity fields**, all **48 anchor placements**, all **9,984 finite count inequalities**, and the star-square and anchor identities inside Lean 4's pure kernel.
2. **`lean/uncond16/` + `verifier/` (σ ≥ 16, Zero-C++ Unconditional Lean 4 + Pure-1D)**: An ultra-clean **pure-1D** proof via two-operator Fourier square completion (`L = I - P + 2Q > 0`) and 80 monotone lattice velocity fields, now **discharged unconditionally inside Lean 4 with ZERO external C++ (`lean/uncond16/UncondSixteen.lean`: `theorem sixteen_coverable_unconditional : DiskCover.Universal 16`, zero hypotheses, zero `sorry`)**! Specifically, `H_omega`, `H_ell`, and the full soundness theorem `Cert.certOK_sound` (covering `2^-48` fixed-point arithmetic, `sqrt`, `cos`, `sin`, `π`, Bessel `J0/J1`, Gauss-Legendre quadrature, and arc/box bounds) are proved in Lean 4's pure kernel (`[propext, Classical.choice, Quot.sound]` only), with a single `native_decide` evaluating `certOK` across all 3,200 intervals in ~3m 20s (also accompanied by the standalone 816-line C++17 `verifier/` and conditional `lean/Sixteen.lean`).

---

## Main Theorem

> **Theorem (σ ≥ 17).** For every finite set $`X \subset \mathbb{R}^2`$ with $`|X| \le 17`$, there exists a finite set of disk centers $`C \subset \mathbb{R}^2`$ such that $`|c - c'| \ge 2`$ for all distinct $`c, c' \in C`$ and $`\min_{c \in C} |x - c| < 1`$ for every $`x \in X`$.

### Proof Architecture

#### Stage 1: Pure 1D Two-Operator Proof of σ ≥ 16 and Reduction to `[0.0025, 29.4]³`

1. **σ ≥ 16 (`verifier/`, `Proof16.md`, `lean/Sixteen.lean`)**: Four half-period translates force $`M \le 13`$ a.s.; pairing symmetric nonnegative translation averages $`P, Q`$ via $`\mathcal{L} = I - P + 2Q > 0`$ with 80 monotone lattice velocity fields reduces any 16-point counterexample to a single 1D radial inequality on $`[0, 60]`$:

```math
D(d) + R(d) < -\frac{3}{64} = -0.046875 \quad \forall\, d \in [0, 60] \qquad (\text{normalized } < 0.496420 < 0.510395 = 2 - 16q).
```

2. **Minimum distance `d_min > 0.0025`**: Replacing any pair at distance ≤ 0.0025 by a single marked midpoint of target radius `R = 0.99875` reduces to a 16-site marked covering problem certified in `seventeen/` (`-DMARKED`).
3. **Maximum diameter `diam < 29.4`**: An explicit strip-projection induction (`k = 2..9`, worst cap `0.945981 < 0.946`) rules out any minimal 17-point counterexample of diameter ≥ 29.4, confining all realized triangles to the closed cube `[0.0025, 29.4]³`.

#### Stage 2: Zero-Wrapping 3D Triangle Certificate for σ ≥ 17 (`seventeen/`)

1. **Zero-Wrapping Pose Inequality**: Uses 2 Fourier square-completion operators plus 4 auxiliary motion lists (410 cell–motion pairs from 110 integer-verified monotone velocity fields) with **zero positive 3D joint motion coefficients** ($`A_e \ge 0`$, $`B_e, C_e \le 0`$), eliminating signed-cancellation interval wrapping at the root. All 9,984 integer count inequalities pass with minimum surplus `262,683` ticks (`0` deficit).
2. **Star Squares (Orders 0..12) and Disk-Smoothed Anchors**: Adds 633 nonnegative star squares on 51 knots together with 48 disk-smoothed 2-point placements (global Lipschitz constant $`2/(\pi r)`$):

```math
\frac{\rho}{272}\sum_{i=1}^{17}\left\lvert\sum_{j\ne i} f(d_{ij})\,e^{\,\mathrm{i} o\theta_{ij}}\right\rvert^2 \ge 0
\quad\Longleftrightarrow\quad
\text{triangle representative } \frac{\rho}{3}\sum_{d\in\{a,b,c\}} f(d)^2 + 5\rho \sum_{\text{vertices}} f(a)f(b)\cos(o\phi_{ab}).
```

3. **100.000% Closed-Domain Certification**: `seventeen/scan.cpp` encloses the resulting 3D triangle functional $`\Phi(a,b,c) < 0`$ across every realizable triple in `[0.0025, 29.4]³` (including all boundaries and collinear degeneracies), terminating with **`0 failed, 0 remaining`** and exact residual volume `0 / 25412182897593750000000`.

---

## Repository Structure

```text
.
├── README.md                    # Overview, reproduction & provenance
├── report.md                    # Technical report for σ ≥ 17 & σ ≥ 16
├── AUDIT.md                     # 5-way independent verification & Lean scope ledger
├── Proof16.md                   # Complete self-contained mathematical proof of σ ≥ 16
├── docs/
│   └── fig_hero_17.png          # Visual overview of monotone packing flow & bounds
├── seventeen/                   # Self-contained σ ≥ 17 proof package (SHA-256 ec1af2f5...)
│   ├── Proof17.md               # Complete self-contained mathematical proof of σ ≥ 17
│   ├── verify.sh                # One-command normal & UBSan+nextafter verification
│   ├── cap.cpp, sixteen.hpp, spectrum16.cpp, repair16.cpp
│   ├── outer.hpp, cert17_io.hpp, bounds17.hpp, radial17.cpp
│   ├── angular.hpp, profile.hpp, passes.hpp, scan.cpp
│   └── cap.txt, weights.txt, motions.txt, cert.txt, moves.txt, recipe.txt
├── verifier/                    # Standalone 816-line C++17 verifier for σ ≥ 16 (~1 min)
│   ├── bounds.hpp, special.hpp, arcs.hpp, motions.hpp, radial.cpp, cover.cpp
│   ├── weights.txt, motions.txt, check_independent.py, verify.sh
├── scripts/
│   ├── check_independent17.py   # Standalone Python/SciPy cross-check for seventeen/ (~30 s)
│   └── seventeen.sha256         # SHA-256 of every file in seventeen/
└── lean/
    ├── uncond16/                # Zero-C++ unconditional Lean 4 proof of σ ≥ 16 (0 hypotheses, 0 sorry; H_omega, H_ell & certOK_sound pure kernel + 1 native_decide)
    ├── Seventeen.lean           # 7,795-line Lean 4.37.1 conditional proof of σ ≥ 17 (0 sorry, 110 fields & 48 anchors kernel-checked)
    ├── Sixteen.lean             # 3,540-line Lean 4.37.1 conditional proof of σ ≥ 16 (0 sorry, 80 fields kernel-checked)
    ├── Fifteen.lean             # 1,715-line Lean 4.37.1 companion proof of σ ≥ 15 (0 sorry)
    ├── lakefile.toml            # Lake workspace: Mathlib v4.37.1 + Malkemus's `Universal` (pinned), all libraries
    ├── lean-toolchain, lake-manifest.json
    └── README.md                # Exact Lean 4 scope, hypotheses & reproduction
```

---

## Quick Reproduction

### 1. Verify σ ≥ 17 (`seventeen/`, ~22 min normal / ~49 min UBSan audit on 14 threads)

```bash
cd seventeen
bash verify.sh        # IEEE-754 outward-rounding build (-ffp-contract=off -fno-fast-math)
bash verify.sh audit  # std::nextafter + UBSan + float-cast-overflow + _GLIBCXX_ASSERTIONS
python3 ../scripts/check_independent17.py  # optional independent Python/SciPy cross-check (~30 s)
```

Expected final lines on both builds (identical on AArch64 and x86_64):
```text
0 remaining (0 positive volume), units 0 / 25412182897593750000000 passed 100%
160437660 box checks, 150507622 leaves
100.000% verified. 0 failed, 0 remaining.
```

> **Portability notes for `seventeen/verify.sh`** (the script is frozen: `seventeen/` must stay byte-identical to the audited archive, so these are workarounds, not edits; see issue #2):
> - **Bash ≥ 4.4 is required.** macOS `/bin/bash` 3.2 aborts with `extra[@]: unbound variable` under `set -u`. Install a newer Bash (e.g. `brew install bash`) and run `"$(brew --prefix)/bin/bash" verify.sh`.
> - **GCC with OpenMP is required**, and the script calls `g++` by name. On macOS `g++` is Apple Clang (no `-fopenmp`); put Homebrew GCC first under that name, e.g. `mkdir -p /tmp/gcc-shim && ln -sf "$(command -v g++-15)" /tmp/gcc-shim/g++ && PATH=/tmp/gcc-shim:$PATH bash verify.sh` (use your installed `g++-NN`).
> - **Scratch directory:** if a directory `tmp/` exists next to the repository checkout (`seventeen/../../tmp`), the ~709 MB scratch directory is created there instead of inside `seventeen/`; it is deleted on exit either way.
> - **Threads:** `OMP_NUM_THREADS=14` is fixed inside the script; on other core counts it still runs correctly, only the wall time changes.
> - The `-Wmissing-field-initializers` warning for `Core::cross`/`Core::diag` in `spectrum16.cpp` (seen only if you add `-Wall -Wextra`) is harmless: aggregate initialization zeroes those fields.

### 2. Verify σ ≥ 16 Pure-1D Certificate (`verifier/`, ~1 min normal / ~2.5 min UBSan audit)

```bash
cd verifier
bash verify.sh
bash verify.sh audit
python3 check_independent.py   # optional independent Python/SciPy check (84,228 vectors)
```

### 3. Check Lean 4 Formalizations (Unconditional σ ≥ 16 + Conditional σ ≥ 17 / 16 / 15)

#### Build from a fresh clone

`lean/` is a self-contained Lake workspace (Lean `v4.37.1`, Mathlib `v4.37.1`, and Erik Malkemus's `Universal` library pinned to `erikmalk/unit-disk-cover@7aeb9256`, subdirectory `fourteen/`).

```bash
# once: install elan, the Lean toolchain manager
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"

git clone https://github.com/Radioheading/unit-disk-cover.git
cd unit-disk-cover/lean
lake exe cache get                   # prebuilt Mathlib .olean files
lake build Fifteen Sixteen Seventeen # conditional pure-kernel proofs (0 sorry, 0 native_decide)
lake build UncondSixteen             # σ ≥ 16, zero hypotheses (one native_decide)
lake build UncondSeventeenM4         # σ ≥ 17, single premise H_phi_neg (two native_decide)
```

Every file ends with `#print axioms`, so the build prints the axiom lists quoted below. The two `native_decide` targets are verified on Linux x86_64; on macOS arm64 the Lean runtime crashed during the certificate evaluation, so build those on Linux (see [lean/README.md](lean/README.md#build-from-a-fresh-clone)). Measured times are in [lean/README.md](lean/README.md#build-from-a-fresh-clone).

> **Transparency on Lean 4 scope:**
> - **σ ≥ 16 (`lean/uncond16/UncondSixteen.lean`)** is **unconditional with ZERO external C++**: `theorem sixteen_coverable_unconditional : DiskCover.Universal 16` has zero hypotheses and zero `sorry`. `H_omega`, `H_ell`, and the soundness theorem `Cert.certOK_sound` are proved using only `[propext, Classical.choice, Quot.sound]`; a single `native_decide` evaluates `certOK` over 3,200 intervals (~3m 20s on a 256-thread host).
> - **σ ≥ 17 (`lean/uncond16/UncondSeventeenM4.lean` & `lean/Seventeen.lean`)**:
>   - `lean/Seventeen.lean` (7,795 lines, pure kernel `[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero `sorry`) proves the full reduction and kernel-checks all 110 velocity fields, 256 cell weights, 9,984 count inequalities, and 48 anchor placements conditional on 7 numerical hypotheses.
>   - `lean/uncond16/SeventeenM3.lean` discharges **5 of the 7 hypotheses inside Lean 4's pure kernel** (zero `native_decide`), and **`lean/uncond16/UncondSeventeenM4.lean`** (`theorem seventeen_coverable_one_premise`, zero `sorry`) discharges the 6th (`H_marked_radial`, soundness `Cert.Mark.certOK_sound` proved in pure kernel + 1 `native_decide` over 2,821 intervals in 127 s; with `Cert.cert_ok` the target uses two `native_decide` in total), leaving **only the single 3D triangle scan `H_phi_neg`** verified by `seventeen/`. See [lean/README.md](lean/README.md) and [AUDIT.md](AUDIT.md) for full details.

---

## AI Provenance & Credits

* **Steering & Verification Architecture**: Xingyang Li & Kunpeng Wang (Massachusetts Institute of Technology) — problem decomposition, dead-end diagnosis, cross-model orchestration, independent multi-architecture & adversarial audit pipeline.
* **Lean foundation**: Erik Malkemus — the `Universal` library (`DiskCover.Universal` and its geometry) imported by every Lean file here, from the MIT-licensed [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover) (`fourteen/`, pinned as a Lake dependency).
* **Multi-Model Research Team**:
  * **Gemini 4 Neon `xhigh`**: Invented and validated the Zero-Wrapping 3D formulation (eliminating positive 3D motion terms, introducing order-12 star squares and disk-smoothed 2-point anchors).
  * **GPT-6.3 Astra `xhigh`**: Discovered the pure-1D two-operator Fourier square completion (σ ≥ 16), authored `lean/Seventeen.lean`, `lean/Sixteen.lean`, and `lean/Fifteen.lean`, and engineered the zero-dependency 3,416-line `seventeen/` verifier achieving `0 failed, 0 remaining`.
  * **Claude Opus 5.6 `xhigh` & Claude Fable 5.2 `xhigh`**: Independent blind adversarial audits of both σ ≥ 16 and σ ≥ 17 (all verdict **SOUND**; see [AUDIT.md](AUDIT.md)); **Claude Opus 5.6 `xhigh`** also authored the complete zero-C++ unconditional Lean 4 formalization of σ ≥ 16 (`lean/uncond16/`).

---

## Context & References

* Grant Sanderson (3Blue1Brown), MoMath & Peter Winkler — [*This solution defies expectations*](https://www.youtube.com/watch?v=j2OwxOGwadU) (Dec 2026)
* G. Aloupis, R. A. Hearn, H. Iwasawa, R. Uehara — *Covering Points with Disjoint Unit Disks*, CCCG 2012
* S. Bundo & T. Nakai — [*Improved Bounds for Two Unit Disk Covering Problems*](https://arxiv.org/abs/2612.13642) (Dec 2026, 12 ≤ σ ≤ 42)
* P. Perrault — [*Any 12 points can be covered by disjoint unit disks*](https://arxiv.org/abs/2612.16399) (Dec 2026, closed disks)
* J. Chen — [*Covering thirteen points by disjoint open unit discs*](https://hexagonmath.org/2612.03260v1) (Dec 2026, σ ≥ 13)
* E. Malkemus — [`unit-disk-cover` v1.1.0](https://github.com/erikmalk/unit-disk-cover) & [ContextGrip Research](https://localhoist.ai/research/unit-disk-cover) (Dec 2026, 14 ≤ σ ≤ 37)

**Lean dependency.** All Lean files here import `Universal`, Erik Malkemus's MIT-licensed Lean 4 library (definition of `DiskCover.Universal` and the supporting geometry) from [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover), subdirectory `fourteen/`. It is not copied into this repository; `lean/lakefile.toml` requires it at commit `7aeb9256f04dcf0f6dbc2a3f4ca3101efb589bf4` (v1.1.0).
