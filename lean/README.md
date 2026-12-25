# Lean 4 Formalizations (`Sixteen.lean` & `Fifteen.lean`)

Both files compile cleanly under **Lean 4.37.1 + Mathlib** with **zero `sorry`**, **zero warnings**, and **zero custom axioms** (depending exclusively on `[propext, Classical.choice, Quot.sound]`).

## Scope & Transparency

`Sixteen.lean` is a **conditional formalization**: it proves the entire mathematical reduction and checks all embedded discrete certificate data inside Lean 4's kernel, while taking the three continuous numerical interval inequalities (`H_ell`, `H_omega`, `H_cert`) as explicit theorem hypotheses discharged by the standalone C++17 outward-interval verifier `../verifier/` (reproduced identically across AArch64 and x86_64 under normal and UBSan + `std::nextafter` builds).

A companion Lean 4 conditional formalization for $\sigma \ge 17$ (`lean/Seventeen.lean`) is currently in progress.

## 1. `Sixteen.lean` ($\sigma \ge 16$)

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

## 2. `Fifteen.lean` ($\sigma \ge 15$)

- **Size**: 1,715 lines, 142 theorems (`lean/Fifteen.lean`), compiles in **5.6 seconds**.
- **Axiom check**:
```text
'fifteen_coverable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduction

Run against any Lean 4.37.1 + Mathlib workspace defining `DiskCover.Universal`:

```bash
lake env lean --stdin < lean/Sixteen.lean
lake env lean --stdin < lean/Fifteen.lean
```
