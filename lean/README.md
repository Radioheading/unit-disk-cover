# Lean 4 Formalizations (`uncond16/`, `Seventeen.lean`, `Sixteen.lean` & `Fifteen.lean`)

All files compile cleanly under **Lean 4.37.1 + Mathlib** with **zero `sorry`**, **zero warnings**, and **zero custom axioms**.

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
- Build command inside `lean/uncond16/`: `lake build UncondSeventeenM4` (see [uncond16/REPORT17.md](uncond16/REPORT17.md)).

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

Run against any Lean 4.37.1 + Mathlib workspace defining `DiskCover.Universal`:

```bash
lake env lean --stdin < lean/Seventeen.lean
lake env lean --stdin < lean/Sixteen.lean
lake env lean --stdin < lean/Fifteen.lean
```
