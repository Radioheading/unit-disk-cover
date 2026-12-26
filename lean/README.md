# Lean 4 Formalizations (`uncond16/`, `Seventeen.lean`, `Sixteen.lean` & `Fifteen.lean`)

All files compile under **Lean 4.37.1 + Mathlib** with **zero `sorry`** and **no custom axioms**: the pure-kernel files use only `[propext, Classical.choice, Quot.sound]`, and the two unconditional targets additionally trust the axiom that `native_decide` introduces (see below). Lake prints notices about Mathlib's module system; they are not Lean warnings.

> **Credit — `Universal` is Erik Malkemus's work.** Every file here starts with `import Universal`. That library (the definition `DiskCover.Universal`, `DiskCover.Area`, `DiskCover.Loss.Geometry` and the geometry they rest on) is **not** part of this repository: it is Erik Malkemus's MIT-licensed Lean development in [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover), subdirectory `fourteen/`, and `lakefile.toml` pulls it as a Lake dependency pinned to commit `7aeb9256f04dcf0f6dbc2a3f4ca3101efb589bf4` (release v1.1.0).

## Build from a fresh clone

The Lake workspace is this directory (`lean/`): `lakefile.toml`, `lean-toolchain` (`leanprover/lean4:v4.37.1`) and `lake-manifest.json` (Mathlib `v4.37.1`, `Universal` at `7aeb9256`). The libraries `Fifteen`, `Sixteen`, `Seventeen` are `lean/*.lean`; `UncondCore`, `Uncond`, `UncondSixteen`, `SeventeenM3`, `UncondSeventeenM4` are under `lean/uncond16/`.

```bash
# once: install elan, the Lean toolchain manager (it fetches Lean 4.37.1 from lean-toolchain)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"

git clone https://github.com/Radioheading/unit-disk-cover.git
cd unit-disk-cover/lean
lake exe cache get                  # prebuilt Mathlib .olean files (~9,200 files)
lake build Fifteen Sixteen Seventeen # conditional proofs of σ ≥ 15, 16, 17 (pure kernel)
lake build UncondSixteen            # σ ≥ 16 with no hypotheses (one native_decide)
lake build UncondSeventeenM4        # σ ≥ 17 with the single premise H_phi_neg (builds SeventeenM3 too)
lake build                          # or: all of the above (the default targets)
```

Each file ends with `#print axioms`, so `lake build` prints the axiom lists quoted below. Lake also prints a notice for each non-`module` file that imports Mathlib (`... designed for use with the module system; consider adding module to the start of this file`); it is not a Lean warning about the proofs and does not affect them.

Measured from a fresh clone of this workspace (exact commands above):

| Step | Linux x86_64, 256 cores | macOS arm64 laptop (10 cores, 16 GB) |
|---|---|---|
| `lake exe cache get` | 49 s | 92 s |
| `lake build Fifteen Sixteen Seventeen` | 72 s | 26 s + 109 s + 171 s, run one by one (incl. 26 s for `Universal`) |
| `lake build UncondSixteen` | 236 s, passes | aborted twice in `Uncond/Certificate.lean` (SIGABRT after 75 min, then after 53 s) |
| `lake build UncondSeventeenM4` | 271 s, passes (`Build completed successfully (18573 jobs)`) | not run (needs the same certificate) |

The two `native_decide` certificates (`Uncond/Certificate.lean`, `Uncond/MarkCertificate.lean`) run the precompiled checker on all cores; they need hundreds of CPU-minutes, so use a many-core Linux machine for them. On the macOS arm64 laptop both attempts at `Uncond/Certificate.lean` crashed inside the Lean runtime. macOS malloc reported "pointer being freed was not allocated" in `lean::mpz::~mpz` (big-integer memory), called from the precompiled checker running in parallel tasks. The first crash came from `Cert.phase` via `lean_int_big_add`, the second from `Cert.dotGo` via `lean_dec_ref`. These are crashes, not a `false` result: `native_decide` never returned a value. The crash site changes from run to run, which suggests a runtime or memory problem on that platform; the cause has not been identified. The same Lean sources pass on Linux x86_64, so use Linux for `UncondSixteen` and `UncondSeventeenM4`.

`lean/uncond16/SeventeenM3.lean` repeats `lean/Seventeen.lean` byte for byte (its first 7,795 lines) and then adds the discharge of five hypotheses. We keep the copy as is: the shared part relies on the file-level `noncomputable section` and `open` lines of `Seventeen.lean`, so replacing it by `import Seventeen` would need new header lines, not only an import change. The two libraries are never imported together.

## 0. Unconditional Zero-C++ Proof of $\sigma \ge 16$ (`lean/uncond16/UncondSixteen.lean`)

- **Statement**: `theorem sixteen_coverable_unconditional : DiskCover.Universal 16` (**zero hypotheses, zero external C++17!**)
- **How each hypothesis of `Sixteen.lean` is discharged**:
  - `H_omega` (`Sixteen.omega_pos`, `Uncond/Omega.lean`): proved in Lean's pure kernel (`[propext, Classical.choice, Quot.sound]` only).
  - `H_ell` (`Sixteen.ell_pos`, `Uncond/Ell.lean`): proved in Lean's pure kernel (`[propext, Classical.choice, Quot.sound]` only, zero `native_decide`).
  - `H_cert`: `Cert.certOK_sound` (`certOK = true → ∀ d ∈ [0, 60], Sixteen.D d + Sixteen.R d < -3/64`, covering `2^-48` fixed-point arithmetic, `sqrt`, `cos`, `sin`, `π`, Bessel `J0`/`J1` series & asymptotics, Gauss-Legendre quadrature, and arc/box bounds) is proved in Lean's **pure kernel** (`[propext, Classical.choice, Quot.sound]` only); a single `native_decide` (`Uncond/Certificate.lean`) evaluates `certOK` over 3,200 intervals (~3m 20s wall time on a 256-thread host).
- **Exact `#print axioms` output**:
```text
'Sixteen.omega_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sixteen.ell_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.certOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'sixteen_coverable_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound, Cert.cert_ok._native.native_decide.ax_1_1]
```
- See [uncond16/REPORT.md](uncond16/REPORT.md) for module breakdown and build instructions.

## 0b. One-Premise Lean 4 Proof of $\sigma \ge 17$ (`lean/uncond16/UncondSeventeenM4.lean`, 6 of 7 Hypotheses Eliminated!)

- **Statement**: `theorem seventeen_coverable_one_premise (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) : DiskCover.Universal 17` (**zero `sorry`, 6 of 7 original hypotheses discharged inside Lean 4!**)
- **Breakdown**:
  - `lean/uncond16/SeventeenM3.lean` discharges **5 of 7 hypotheses** (`H_projection`, `H_tile`, `H_marked_tile`, `H_ell`, `H_marked_ell`) in Lean 4's **pure kernel** (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`).
  - `lean/uncond16/UncondSeventeenM4.lean` discharges the **6th hypothesis (`H_marked_radial`)**: `Cert.Mark.certOK_sound` is proved in Lean 4's pure kernel (`[propext, Classical.choice, Quot.sound]`), and `Uncond/MarkCertificate.lean` evaluates `Cert.Mark.cert_ok` over 2,821 intervals via `native_decide` (127 s on 256 threads).
  - Only the single 3D triangle inequality `H_phi_neg` remains external (verified by `../seventeen/verify.sh`).
- Build command inside `lean/`: `lake build UncondSeventeenM4` (see [uncond16/REPORT17.md](uncond16/REPORT17.md)).

## Scope & Transparency for Conditional Pure-Kernel Files

`Seventeen.lean` and `Sixteen.lean` are **pure-kernel conditional formalizations** (zero `native_decide`, `[propext, Classical.choice, Quot.sound]` only): they prove the entire mathematical reduction and check all discrete certificate tables (velocity fields, cell weights, anchor placements, and finite count inequalities) inside Lean 4's pure kernel, while taking the continuous numerical interval inequalities as explicit theorem hypotheses discharged by the standalone zero-dependency C++17 outward-interval verifiers (`../seventeen/` and `../verifier/`).

## 1. `Seventeen.lean` ($\sigma \ge 17$)

- **Size**: 7,795 lines (`lean/Seventeen.lean`), compiles in **~54 seconds** on Lean 4.37.1 + Mathlib.
- **Proved unconditionally inside Lean 4's pure kernel**:
  - Full reduction chain (`Universal 16` derived internally from marked coverage, strict pair separation $d_{\min} > 1/400$, strict projection diameter bound $\operatorname{diam} < 147/5$, closure onto $[1/400, 147/5]^3$);
  - All **110 active monotone velocity fields** (`10,780` integer entries from `../seventeen/moves.txt`) verified globally on the infinite triangular lattice;
  - All **256 cell weights**, all **9,984 finite count inequalities `(I)`**, and all **48 actual smooth anchor placements** (`placements`, `weights_valid`, `Marked.cell_bound`);
  - Exact two-operator Fourier square completion, `17 / 272 / 4080` triangle normalization `(II)`, unconditional star-square identity (`1/3` diagonal & `5` cross across orders $0..12$), and unconditional 4-way disk-smoothed anchor nonnegativity.
- **Verified theorem signature** (explicitly conditional on the 7 numerical bounds verified by `../seventeen/verify.sh`):

```lean
theorem seventeen_coverable
    (H_marked_tile : Marked.TileBound)
    (H_marked_ell : Marked.EllBound)
    (H_marked_radial : Marked.RadialBounds)
    (H_projection : Projection.CapBounds)
    (H_tile : TileBound)
    (H_ell : Denominators)
    (H_phi_neg : ∀ a b c, Domain a b c → Phi a b c < 0) :
    DiskCover.Universal 17
```

- **Axiom check**:
```text
'seventeen_coverable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. `Sixteen.lean` ($\sigma \ge 16$)

- **Size**: 3,540 lines (`lean/Sixteen.lean`), compiles in **24.3 seconds**.
- **Proved inside Lean 4**: minimal counterexample reduction (`diam ≤ 60`), four half-period translations (`M ≤ 13`), two-operator Fourier square completion ($\mathcal{L} = I - P + 2Q$), Bessel/Fourier identities, high-frequency tail formula above $176\pi$, and **kernel reduction checking all 1,821 integers of `../verifier/weights.txt` and all 8,647 integers of `../verifier/motions.txt`** (global contact and non-contact clearance for all **80 lattice velocity fields**).
- **Verified theorem signature**:

```lean
theorem sixteen_coverable
    (H_ell : ∀ k, 0 < Sixteen.ell Sixteen.P Sixteen.Q k)
    (H_omega : ∀ c, 0 < Sixteen.wc c)
    (H_cert : ∀ d ∈ Set.Icc (0 : ℝ) 60, Sixteen.D d + Sixteen.R d < -3/64) :
    DiskCover.Universal 16
```

- **Axiom check**:
```text
'sixteen_coverable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. `Fifteen.lean` ($\sigma \ge 15$)

- **Size**: 1,715 lines, 142 theorems (`lean/Fifteen.lean`), compiles in **5.6 seconds**.
- **Axiom check**:
```text
'fifteen_coverable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduction

See [Build from a fresh clone](#build-from-a-fresh-clone) above. Inside `lean/`, a single file can also be checked against the built workspace with `lake env lean <file>`, e.g. `lake env lean Seventeen.lean`.
