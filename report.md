# Covering Any Sixteen Planar Points by Disjoint Open Unit Disks

**Technical Report & Verification Dossier (v1.0 — December 25, 2026)**

> **Authorship & Verification Disclosure:**
> The two-operator Fourier square-completion inequality, the 80 lattice velocity fields, the rational weights, and the 816-line C++17 interval verifier (`verifier/`) were developed via a human-orchestrated multi-agent research workflow (GPT-6.3 Astra `xhigh`, Gemini 4 Neon `xhigh`, Claude Opus 5.6 `xhigh`, Claude Fable 5.2 `xhigh`, and GPU adversarial oracles). Before public release, every analytic step in [Proof16.md](Proof16.md) was independently audited line-by-line by two separate referee models (Opus 5.6 and Fable 5.2), every line of the 816-line C++17 verifier was inspected manually, the full verification was reproduced bit-for-bit across two distinct CPU architectures (Linux aarch64 and Linux x86_64) under both normal and UBSan + `std::nextafter` builds, and all 84,228 reciprocal vectors and 80 velocity fields were cross-checked independently in Python/SciPy (`verifier/check_independent.py`).

---

## 1. Main Theorem

**Theorem (Computer-Assisted).** *Let $X \subset \mathbb{R}^2$ be any finite set of at most $16$ points. Then there exists a finite set of disk centers $C \subset \mathbb{R}^2$ such that $|c - c'| \ge 2$ for all distinct $c, c' \in C$ and $\min_{c \in C} |x - c| < 1$ for every $x \in X$.*

In standard notation $\sigma$ for the maximum integer such that every $\sigma$ planar points can be covered by pairwise disjoint open unit disks, this improves the lower bound to **$\sigma \ge 16$** (combined with Erik Malkemus's 38-point obstruction, **$16 \le \sigma \le 37$**).

### Literature Context (as of December 25, 2026)

| Result | Authors / Source | Disk Convention | Bound |
|---|---|---|---|
| 10 points | N. Inaba (2008) | Disjoint unit disks | $\sigma \ge 10$ |
| 12 points | Aloupis, Hearn, Iwasawa, Uehara (2012) | Open / general | $\sigma \ge 12$ |
| 12 points (rigid) | P. Perrault ([arXiv:2612.16399](https://arxiv.org/abs/2612.16399), Dec 2026) | Closed disks | $\ge 12$ (closed) |
| $12 \le \sigma \le 42$ | S. Bundo & T. Nakai ([arXiv:2612.13642](https://arxiv.org/abs/2612.13642), Dec 2026) | Open disks | $12 \le \sigma \le 42$ |
| 13 points | J. Chen ([hexagonmath.org/2612.03260v1](https://hexagonmath.org/2612.03260v1), Dec 2026) | Open disks | $\sigma \ge 13$ |
| 14 points & 38-pt set | E. Malkemus ([unit-disk-cover v1.1.0](https://github.com/erikmalk/unit-disk-cover), Dec 2026) | Open disks | $14 \le \sigma \le 37$ |
| **16 points (this work)** | **Xingyang Li (Dec 25, 2026)** | **Open disks** | **$\sigma \ge 16$** |

---

## 2. Proof Architecture (Zero Triangle Discretization — Pure 1D Reduction)

On a minimal counterexample of size at most 16 (distance-$\le 4$ connected, hence diameter $\le 60$; no prior lower bound is assumed), take a uniformly rotated and translated side-2 triangular lattice $\Lambda = \{(a, \sqrt{3}b) : a+b \text{ even}\}$ with cell area $A = 2\sqrt{3}$ and miss probability $q = 1 - \pi/A \approx 0.0931003$. Let $M = \sum_{i=1}^{16} H(p_i) \ge 1$ a.s., $N = M - 1$, $S = \mathbf{1}_{\{M=1\}}$.

1. **Four half-period translations force $M \le 13$ a.s.** Each site is missed in at most one of the four translates in $(\Lambda/2)/\Lambda$; three counts are $\ge 1$, so $M \le 13$ a.e.
2. **Two nonnegative observables & two-operator Fourier square completion.** Given bounded $r, z$ supported on the miss region ($0 \le z \le H$), set $h = H - z$, $U = M - 2 + Z_z$, $T = U + S_h \ge 0$, and $V = U + 1 - N/12$, so $V - T = 1 - S_h - N/12 \ge 0$ a.e. With $C = Z_r - b$ and $\omega = h(h + 2(b - r)) > 0$, we have the exact pointwise identity:
   $$T^2 - 2T(C + U) = S_\omega - U^2 - 2UC.$$
   For symmetric nonnegative smoothed translation averages $P, Q$ with strictly positive Fourier operator $\mathcal{L} = I - P + 2Q > 0$ (checked at all 7,139 nonzero orbits up to $176\pi$ and at $k=0$, with $\ell_k = 1$ beyond $152\pi$) and nonnegative $F$, setting $B = C + U + F + QV$ gives:
   $$\int (S_\omega - U^2 - 2UC) + \langle B, \mathcal{L}^{-1}B \rangle = \langle T - \mathcal{L}^{-1}B, \mathcal{L}(T - \mathcal{L}^{-1}B) \rangle + 2\langle T, F \rangle + \langle T, PT \rangle + 2\langle T, Q(V - T) \rangle \ge 0.$$
   Crucially, the cross term $2\langle T, Q(V - T) \rangle \ge 0$ allows the total mass of $P$ to exceed $1$ ($2.793$) while keeping $\mathcal{L} = I - P + 2Q > 0$ everywhere ($\min_k \ell_k > 0.015118$).
3. **80 monotone lattice velocity fields & 1D reduction.** Moving lattice centers linearly along 80 integer-checked monotone velocity fields (verified globally across 49 interior/exterior labels with $|V| \le 19/12$, preserving all contact and non-contact separations $\ge 2$) bounds $\mathbb{E}[S_\omega] \le [D]$ without conditioning on partner hits. Adding 4 nonnegative plane-wave terms $[W] \ge 0$ yields $0 \le [D + R]$, where $D(d) + R(d)$ is a function of a **single real pair distance $d \in [0, 60]$**.
4. **Certified contradiction.** The 816-line C++17 outward-interval verifier proves pointwise:
   $$D(d) + R(d) < -\frac{3}{64} = -0.046875 \quad \forall\, d \in [0, 60],$$
   corresponding to a normalized bound of **`< 0.496420 < 0.510395 = 2 - 16q`**.

---

## 3. Independent Verification Ledger

| Audit Layer | Environment / Auditor | Result | Key Observed Output |
|---|---|---|---|
| **1. Linux aarch64 GCC primary + UBSan audit** | 144-core aarch64 (`bash verify.sh` & `bash verify.sh audit`) | **PASS** | `24,900` radial intervals, `11,461` distance intervals, `180,717,100` boxes, largest upper `-0.0468750681262` at `303000..303500 ppm`, `CERTIFIED D+R < -0.046875 over [0,60]` |
| **2. Linux x86_64 GCC normal + UBSan + `std::nextafter` audit** | Independent x86_64 host (normal 58.8 s, UBSan audit 2 m 30 s) | **PASS** | **Bit-for-bit identical**: `180,717,100` boxes, `-0.0468750681262`, zero UB, zero assertion failures |
| **3. Independent Python/SciPy check** | `verifier/check_independent.py` on x86_64 | **PASS** | All `84,228` nonzero reciprocal vectors, `74,700` radial checks (`min margin +4.23e-6`), all `80` velocity fields, numerical max `-0.05455 < -0.046875` |
| **4. Blind mathematical audit #1** | Claude Opus 5.6 `xhigh` | **PASS** | *"no fatal flaw: no sign flip, invalid conditioning step or normalization error"*; all 5 C++ checklist items verified manually |
| **5. Blind mathematical audit #2** | Claude Fable 5.2 `xhigh` | **PASS** | *"Verdict: (a) SOUND, conditional on the code"*; all 7 C++ checklist items verified manually |
| **6. Lean 4 formalization ($\sigma \ge 16$)** | `lean/Sixteen.lean` (Lean 4.37.1 + Mathlib, 24.3 s) | **PASS ($\sigma \ge 16$)** | **3,540 lines, zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]` only**; embeds all 1,821 `weights.txt` & 8,647 `motions.txt` integers, proves clearance of all 80 velocity fields by kernel reduction (plus companion `lean/Fifteen.lean`, 1,715 lines) |
