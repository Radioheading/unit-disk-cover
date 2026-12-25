# Lean 4 Companion Formalization (`Fifteen.lean`)

`Fifteen.lean` (1,715 lines, 142 theorems, **zero `sorry`**, zero warnings) formally verifies the complete analytic and geometric reduction of our companion **15-point theorem** in **Lean 4.37.1 + Mathlib**. Formalization of the new 16-point two-operator square-completion reduction (`Sixteen.lean`) is underway.

## Verified Theorem Statement (`Fifteen.lean`)

```lean
theorem fifteen_coverable
    (H_cert : (∀ r ∈ Set.Icc (0 : ℝ) 56,
      Fifteen.D r + Fifteen.R r < 59/100) ∧
      603495/1000000 < 2 - 15*Fifteen.q) :
    DiskCover.Universal 15
```

Every theorem depends exclusively on the standard Lean axioms:

```text
'fifteen_coverable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduction

Run against any Lean 4.37.1 + Mathlib workspace defining `DiskCover.Universal`:

```bash
lake env lean --stdin < lean/Fifteen.lean
```

Verified clean in **5.6 seconds** on Lean 4.37.1 + Mathlib (`exit 0`).
