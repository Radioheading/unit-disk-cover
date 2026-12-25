# Covering Any 16 Planar Points by Disjoint Open Unit Disks

A self-contained computer-assisted proof that **any 16 points in $\mathbb{R}^2$ can be covered by pairwise disjoint open unit disks** ($\sigma \ge 16$), combining a **3,540-line zero-`sorry` Lean 4.37.1 formalization** (`lean/Sixteen.lean`, standard axioms only, checking all 80 velocity fields and all embedded table integers inside Lean's kernel) with an **816-line zero-dependency C++17 outward-interval verifier** over all real distances $d \in [0, 60]$ (requiring no LP solver, no sampling assumption, and no prior lower bound).

Combined with Erik Malkemus's 38-point obstruction, this narrows the planar open-disk covering constant to **$16 \le \sigma \le 37$**.

---

## Main Theorem

> **Theorem.** For every finite set $X \subset \mathbb{R}^2$ with $|X| \le 16$, there exists a finite set of disk centers $C \subset \mathbb{R}^2$ such that $|c - c'| \ge 2$ for all distinct $c, c' \in C$ and $\min_{c \in C} |x - c| < 1$ for every $x \in X$.

### Proof Architecture in 3 Lines

1. **Four half-period translations force $M \le 13$ a.s.** on any minimal counterexample (diameter $\le 60$), giving two nonnegative observables $T = U + S_h \ge 0$ and $V - T = 1 - S_h - (M-1)/12 \ge 0$ satisfying $T^2 - 2T(C + U) = S_\omega - U^2 - 2UC$.
2. **Two-operator Fourier square completion**: pairing symmetric nonnegative translation averages $P, Q$ via $\mathcal{L} = I - P + 2Q > 0$ exploits $2\langle T, Q(V-T)\rangle \ge 0$ to allow $\|P\| = 2.793 > 1$ while keeping every Fourier denominator $\ell_k > 0.015118$.
3. **80 monotone lattice velocity fields $\implies$ pure 1D contradiction**: repairing a single missed site without conditioning on partner hits reduces any counterexample to $0 \le [D + R]$, whereas `verifier/` certifies pointwise:
   $$D(d) + R(d) < -\frac{3}{64} = -0.046875 \quad \forall\, d \in [0, 60] \quad (\text{normalized } < 0.496420 < 0.510395 = 2 - 16q).$$

---

## Repository Structure

```text
.
├── README.md                    # Overview, reproduction, AI provenance & audit summary
├── Proof16.md                   # Complete self-contained mathematical proof of σ ≥ 16
├── report.md                    # Concise technical report & 5-way verification dossier
├── verifier/                    # 816 lines of zero-dependency C++17 + rational data
│   ├── bounds.hpp               # IEEE-754 outward-rounding interval arithmetic
│   ├── special.hpp              # Interval cos/sin, Bessel J0/J1, 10-pt Gauss-Legendre
│   ├── arcs.hpp                 # One-sided affine arc-length & overlap bounds
│   ├── motions.hpp              # 49-label lattice velocity-field integer clearance
│   ├── radial.cpp               # 7,139-orbit Fourier & tail enclosure over [0, 60]
│   ├── cover.cpp                # Adaptive 1D interval certification of D(d)+R(d) < -3/64
│   ├── weights.txt              # Exact rational operator & cell weights
│   ├── motions.txt              # 80 integer velocity fields & 256-cell repair policy
│   ├── check_independent.py     # Optional independent NumPy/SciPy numerical cross-check
│   └── verify.sh                # One-command normal & UBSan+nextafter verification
└── lean/
    ├── Sixteen.lean             # 3,540-line Lean 4.37.1 proof for σ ≥ 16 (0 sorry, 80 fields checked)
    ├── Fifteen.lean             # 1,715-line Lean 4.37.1 companion proof for σ ≥ 15 (0 sorry)
    └── README.md                # Lean 4 reproduction & axiom audit
```

---

## Quick Reproduction

### 1. C++17 Interval Certificate for $\sigma \ge 16$ (~1 min normal, ~2.5 min UBSan audit)

```bash
cd verifier
bash verify.sh        # IEEE-754 outward-rounding build (-ffp-contract=off -fno-fast-math)
bash verify.sh audit  # std::nextafter + UBSan + float-cast-overflow + _GLIBCXX_ASSERTIONS
```

Expected output on both builds:
```text
conditional weight [3.04923779728,3.04923780825], normalized upper 0.496419737448
operator masses 2.793341819 and 0.906670913, minimum denominator lower 0.0151184334297
spectrum 7139 orbits, 5062 terms, tail 0.05088695018 constant [-1.62232200809,-1.62232190268]
24900 radial intervals enclosed
blocks 0..599  intervals 11461  boxes 180717100  largest upper -0.0468750681262 at 303000..303500 ppm
CERTIFIED D+R < -0.046875 over [0,60]
```

Optional independent Python/SciPy cross-check (enumerates all 84,228 reciprocal vectors and checks all 80 velocity fields):
```bash
python3 check_independent.py
```

### 2. Lean 4 Formalization ($\sigma \ge 16$ in 24.3 s; $\sigma \ge 15$ in 5.6 s on Lean 4.37.1 + Mathlib)

```bash
lake env lean --stdin < lean/Sixteen.lean
lake env lean --stdin < lean/Fifteen.lean
```

---

## AI Provenance & Independent Verification

Following emerging 2026 transparency norms for AI-assisted mathematics (e.g. Kaiyi Zhang, Yu Jiang):

* **Origin**: The two-operator square-completion inequality, 80 velocity fields, 816-line C++17 verifier, and companion Lean 4 proof were produced via a human-orchestrated multi-agent research workflow (GPT-6.3 Astra `xhigh`, Gemini 4 Neon `xhigh`, Claude Opus 5.6 `xhigh`, Claude Fable 5.2 `xhigh`, and GPU adversarial oracles).
* **Independent Verification Completed Before Release**:
  1. **Cross-architecture / UBSan reproduction**: Bit-for-bit identical `180,717,100` boxes and `-0.0468750681262` upper bound with zero UB across Linux aarch64 GCC and Linux x86_64 GCC (both normal and `audit` builds with `std::nextafter` and `_GLIBCXX_ASSERTIONS`).
  2. **Independent Python/SciPy cross-check**: Verified all `84,228` nonzero reciprocal vectors, `74,700` radial panel points (strictly bounded above by `radial.dat`), and all `80` velocity fields (`max D+R = -0.05455 < -0.046875`).
  3. **Dual independent blind mathematical audits + line-by-line C++ inspection**: Full [Proof16.md](Proof16.md) audited independently by Opus 5.6 `xhigh` and Fable 5.2 `xhigh` (both verdict **SOUND**, zero fatal flaws), and all 12 combined C++ checklist items verified line-by-line across the 816 lines of C++17.
  4. **Lean 4 formalization**: `lean/Sixteen.lean` (3,540 lines, embedding all 1,821 integers of `weights.txt` and 8,647 integers of `motions.txt`, checking all 80 velocity fields by kernel reduction) and `lean/Fifteen.lean` (1,715 lines) both compile cleanly with **zero `sorry`** and exclusively standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Context & References

* Grant Sanderson (3Blue1Brown), MoMath & Peter Winkler — [*This solution defies expectations*](https://www.youtube.com/watch?v=j2OwxOGwadU) (Dec 2026)
* P. Perrault — [*Any 12 points can be covered by disjoint unit disks*](https://arxiv.org/abs/2612.16399) (Dec 2026, closed disks)
* S. Bundo & T. Nakai — [*Improved Bounds for Two Unit Disk Covering Problems*](https://arxiv.org/abs/2612.13642) (Dec 2026, $12 \le \sigma \le 42$)
* J. Chen — [*Covering thirteen points by disjoint open unit discs*](https://hexagonmath.org/2612.03260v1) (Dec 2026, $\sigma \ge 13$)
* E. Malkemus — [`unit-disk-cover` v1.1.0](https://github.com/erikmalk/unit-disk-cover) & [ContextGrip Research](https://localhoist.ai/research/unit-disk-cover) (Dec 2026, $14 \le \sigma \le 37$)
