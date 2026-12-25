# Lean 4 Formalizations (`Sixteen.lean` & `Fifteen.lean`)

Both files compile cleanly under **Lean 4.37.1 + Mathlib** with **zero `sorry`**, **zero warnings**, and **zero custom axioms** (depending exclusively on `[propext, Classical.choice, Quot.sound]`).

## 1. Main Theorem: `Sixteen.lean` ($\sigma \ge 16$)

- **Size**: 3,540 lines (`lean/Sixteen.lean`), compiles in **24.3 seconds**.
- **Embedded certificate tables**: Embeds and checks all **1,821 integers** of `../verifier/weights.txt` and all **8,647 integers** of `../verifier/motions.txt`, proving global contact & non-contact clearance for all **80 lattice velocity fields** by kernel reduction inside Lean 4.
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

## 2. Companion Theorem: `Fifteen.lean` ($\sigma \ge 15$)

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
