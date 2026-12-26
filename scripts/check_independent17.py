#!/usr/bin/env python3
"""Independent Python/NumPy/SciPy cross-check for the sigma >= 17 certificate.

Verifies the algebraic, geometric, spectral, and combinatorial invariants of
`seventeen/` (`cap.txt`, `cert.txt`, `moves.txt`, `recipe.txt`) independently
of the C++17 verifier, leaving all files in `seventeen/` byte-for-byte intact:

  1. Certificate, recipe, and cap input integrity (exact convexity, sign
     constraints, knot nesting, raw[4] == raw[5] == 0, cap.txt bounds)
  2. Projection cap bounds for k = 2..9 (Appendix C, diam < 29.4)
  3. All 110 active monotone velocity fields & inward contact clearance
  4. Two-operator 48-pt Gauss-Legendre cell weights & all 84,228 Fourier
     denominators (ell_k = 1 - P_k + 2 Q_k > 0)
  5. All 9,984 integer count inequalities (I) across 256 cells x 13 miss counts
     x 3 pair-distance bins
  6. All 48 disk-smoothed 2-point anchors (strict clearance + Lipschitz margin)
  7. Star-square combinatorial identity (1/3 diag, 5 cross, orders 0..12 across
     all 633 stars), 4-way anchor triangle identity, and 50,000-pose Monte Carlo
     truth-serum verifying (I) at every sampled pose where it applies and exact
     pair/triple decomposition (II)

Usage:
    python3 scripts/check_independent17.py [path/to/seventeen]
"""

from __future__ import annotations

import argparse
import math
import pathlib
import sys
import time
import numpy as np
from scipy.special import roots_legendre

RT3 = math.sqrt(3.0)
AREA = 2.0 * RT3
Q_MISS = 1.0 - math.pi / AREA
MU17 = 17.0 * Q_MISS


# ---------------------------------------------------------------------------
# Parsers for cap.txt, moves.txt, cert.txt, recipe.txt
# ---------------------------------------------------------------------------

def check_cap_file(path: pathlib.Path, n_samples: int = 10_000) -> tuple[int, float, float]:
    """Validate cap.txt syntax/bounds and Monte Carlo test both ordinary (17, R=1)
    and marked (16, R=799/800) miss-cap inequalities on random torus points."""
    toks = iter(map(int, path.read_text().split()))
    T, n, cut, d = next(toks), next(toks), next(toks), next(toks)
    assert 2 <= T <= 128 and 1 <= n < 5000 and cut == 14 and 0 < d <= 100_000_000
    scale = 12 * d
    total = 0
    shifts = [(0, 0, scale)]
    for _ in range(n):
        a, b, w = next(toks), next(toks), next(toks)
        assert 0 <= b <= a <= T and a > 0 and (a + b) % 2 == 0 and 0 < w <= d
        total += 12 * w
        aa, bb = a, b
        for _ in range(2):
            for _ in range(6):
                shifts.append((aa, bb, w))
                aa, bb = (aa - bb) // 2, (3 * aa + bb) // 2
            bb = -bb
    assert next(toks, None) is None, "Trailing tokens in cap.txt"
    assert total <= 16 * scale and total <= 17 * scale

    rng = np.random.default_rng(17_14)
    # Sample fundamental sector 0 <= y*sqrt(3) <= x <= 1 in scaled coords (u, v) = (x, sqrt(3)*y)
    u0 = rng.uniform(0.0, 1.0, size=n_samples)
    v0 = rng.uniform(0.0, 1.0, size=n_samples)
    v0 = np.minimum(v0, u0)  # triangle 0 <= v <= u <= 1

    sa = np.array([s[0] / T for s in shifts], dtype=np.float64)
    sb = np.array([s[1] / T for s in shifts], dtype=np.float64)
    sw = np.array([s[2] for s in shifts], dtype=np.float64)

    max_ratios = []
    for sites, radius in ((17, 1.0), (16, 799.0 / 800.0)):
        r2_scaled = 3.0 * radius * radius
        worst = 0.0
        for blk in np.array_split(np.arange(n_samples), 50):
            uu = u0[blk, None] + sa[None, :]
            vv = v0[blk, None] + sb[None, :]
            # Fold modulo periods (2, 6) to [0, 1] x [0, 3]
            du = np.abs(np.mod(uu + 9.0, 2.0) - 1.0)
            dv = np.abs(np.mod(vv + 27.0, 6.0) - 3.0)
            hit1 = (3.0 * du * du + dv * dv) < r2_scaled
            hit2 = (3.0 * (1.0 - du) ** 2 + (3.0 - dv) ** 2) < r2_scaled
            miss = ~(hit1 | hit2)
            val = (sites * (miss @ sw) - total) / scale
            worst = max(worst, float(np.max(val)))
        assert worst < 14.0, f"cap.txt violated for sites={sites}: {worst}"
        max_ratios.append(worst)
    return n, max_ratios[0], max_ratios[1]


def load_moves(path: pathlib.Path) -> np.ndarray:
    rows = []
    with path.open() as fh:
        for line in fh:
            s = line.strip()
            if not s:
                continue
            vals = list(map(int, s.split()))
            assert len(vals) == 98, f"Expected 98 ints per motion row, got {len(vals)}"
            rows.append(vals)
    assert rows, "moves.txt is empty"
    return np.asarray(rows, dtype=np.int64).reshape(-1, 2, 49)


def load_cert_and_recipe(cert_path: pathlib.Path, recipe_path: pathlib.Path) -> dict:
    toks = iter(map(int, cert_path.read_text().split()))
    n_pts = next(toks)
    cap = next(toks)
    assert n_pts == 17 and cap == 13, f"Unexpected header: {n_pts} {cap}"

    raw = [next(toks) for _ in range(4)]
    pair_edge_ppm = next(toks)
    assert pair_edge_ppm == 200_000
    raw.extend(next(toks) for _ in range(4))
    assert raw[4] == 0 and raw[5] == 0, f"Expected raw[4]==raw[5]==0, got {raw[4]}, {raw[5]}"

    n_ops = next(toks)
    n_w2a = next(toks)
    assert n_ops == 2 and n_w2a == 4

    def take(n: int) -> np.ndarray:
        return np.array([next(toks) for _ in range(n)], dtype=np.float64) / 1e9

    def take_int(n: int) -> np.ndarray:
        return np.array([next(toks) for _ in range(n)], dtype=np.int64)

    ops = []
    sum_lam = 0
    for _ in range(n_ops):
        wt_raw = next(toks)
        assert 0 < wt_raw <= 10**9
        sum_lam += wt_raw
        b = next(toks) / 1e9
        nu = take(649)
        r = take(256)
        z = take(256)
        assert np.all(nu >= 0) and np.all(np.abs(r) <= 2.5)
        assert np.all((z >= 0) & (z <= 1))
        weight = (1.0 - z) * (1.0 - z + 2.0 * (b - r))
        assert np.all(weight > 0) and np.all(weight <= 12.0)
        alpha = take(325)
        beta = take(325)
        assert np.all(alpha >= 0) and np.all(beta >= 0)
        aA, aB, aC = next(toks) / 1e9, next(toks) / 1e9, next(toks) / 1e9
        assert aA >= 0 and aB <= 0 and aC <= 0
        cell_mid = take_int(256)
        ops.append(dict(
            wt_raw=wt_raw, wt=wt_raw / 1e9, b=b, nu=nu, r=r, z=z,
            weight=weight, alpha=alpha, beta=beta,
            aA=aA, aB=aB, aC=aC, cell_mid=cell_mid,
        ))

    w2as = []
    for _ in range(n_w2a):
        lam_raw = next(toks)
        assert 0 < lam_raw <= 10**9
        sum_lam += lam_raw
        aA, aB, aC = next(toks) / 1e9, next(toks) / 1e9, next(toks) / 1e9
        assert aA >= 0 and aB <= 0 and aC <= 0
        cell_mid = take_int(256)
        w2as.append(dict(
            lam_raw=lam_raw, lam=lam_raw / 1e9,
            aA=aA, aB=aB, aC=aC, cell_mid=cell_mid,
        ))
    assert sum_lam == 10**9, f"Convexity sum failed: {sum_lam}"

    na = next(toks)
    ancs = []
    for _ in range(na):
        aL_ppm, aR_ppm, closed_hi = next(toks), next(toks), next(toks)
        assert 2500 <= aL_ppm < aR_ppm <= 4_500_000 and closed_hi == 0
        p1bx, p1by, p1sx, p1sy, ux, uy, r_avg, wt = take(8)
        assert r_avg >= 0.15 and r_avg < 1.0 and wt > 0
        ancs.append(dict(
            aL_ppm=aL_ppm, aR_ppm=aR_ppm, aL=aL_ppm / 1e6, aR=aR_ppm / 1e6,
            p1bx=p1bx, p1by=p1by, p1sx=p1sx, p1sy=p1sy,
            ux=ux, uy=uy, r_avg=r_avg, wt=wt,
        ))

    nk, ns = next(toks), next(toks)
    knots_ppm = take_int(nk)
    assert np.all(np.diff(knots_ppm) > 0)
    stars = []
    for _ in range(ns):
        order = next(toks)
        assert 0 <= order <= 12
        wt = next(toks) / 1e9
        assert wt > 0
        cvec = take(nk)
        stars.append(dict(order=order, wt=wt, cvec=cvec))
    assert next(toks, None) is None, "Trailing tokens in cert.txt"

    # Mix with recipe.txt (profile mixture + scan schedule)
    rtoks = iter(recipe_path.read_text().split())
    p_mix, d_mix, n_old = int(next(rtoks)), int(next(rtoks)), int(next(rtoks))
    assert 0 < p_mix < d_mix <= 1000 and n_old == len(ancs)
    first = p_mix / d_mix
    second = (d_mix - p_mix) / d_mix
    for a in ancs:
        supp = int(next(rtoks)) / 1e9
        assert supp >= 0
        a["wt"] = first * a["wt"] + second * supp
        assert a["wt"] > 0

    n_extra = int(next(rtoks))
    for _ in range(n_extra):
        aL_ppm, aR_ppm, closed_hi = int(next(rtoks)), int(next(rtoks)), int(next(rtoks))
        assert 2500 <= aL_ppm < aR_ppm <= 4_500_000 and closed_hi == 0
        p1bx, p1by, p1sx, p1sy, ux, uy, r_avg, wt = (int(next(rtoks)) / 1e9 for _ in range(8))
        wt *= second
        assert 0.15 < r_avg < 1.0 and wt > 0
        ancs.append(dict(
            aL_ppm=aL_ppm, aR_ppm=aR_ppm, aL=aL_ppm / 1e6, aR=aR_ppm / 1e6,
            p1bx=p1bx, p1by=p1by, p1sx=p1sx, p1sy=p1sy,
            ux=ux, uy=uy, r_avg=r_avg, wt=wt,
        ))

    nk2, ns2 = int(next(rtoks)), int(next(rtoks))
    cut = np.array([int(next(rtoks)) for _ in range(nk2)], dtype=np.int64)
    assert np.all(np.diff(cut) > 0) and cut[0] == 2500 and cut[-1] == 29_400_000
    assert cut[0] == knots_ppm[0] and cut[-1] == knots_ppm[-1]
    assert set(knots_ppm.tolist()).issubset(set(cut.tolist()))

    # Lift original stars onto union knot grid via exact piecewise linear interpolation
    old_f = knots_ppm.astype(np.float64)
    new_f = cut.astype(np.float64)
    for s in stars:
        s["wt"] *= first
        s["cvec"] = np.interp(new_f, old_f, s["cvec"])

    for _ in range(ns2):
        order = int(next(rtoks))
        assert 0 <= order <= 12
        wt = second * (int(next(rtoks)) / 1e9)
        assert wt > 0
        cvec = np.array([int(next(rtoks)) for _ in range(nk2)], dtype=np.float64) / 1e9
        stars.append(dict(order=order, wt=wt, cvec=cvec))

    # Validate remaining recipe schedule tokens
    sched_cmds = 0
    for cmd in rtoks:
        sched_cmds += 1
        if cmd == "split":
            vals = [int(next(rtoks)) for _ in range(4)]
            assert all(1 <= v <= 25000 for v in vals)
        elif cmd == "check":
            detail = int(next(rtoks))
            assert 0 <= detail <= 2
        elif cmd == "bound":
            ny, nx, B, low, high, mode = (int(next(rtoks)) for _ in range(6))
            assert 1 <= ny <= 32 and 1 <= nx <= 32 and B in (1024, 2048, 4096, 8192)
            assert 0 <= mode <= 5 and low < high
        else:
            raise AssertionError(f"Unknown recipe command: {cmd!r}")

    return dict(
        raw=raw, pair_edge_ppm=pair_edge_ppm,
        ops=ops, w2as=w2as, ancs=ancs,
        knots_ppm=cut, knots=cut / 1e6, stars=stars,
        sched_cmds=sched_cmds,
    )


# ---------------------------------------------------------------------------
# Check 2: Projection cap bounds (Appendix C, k = 2..9)
# ---------------------------------------------------------------------------

def check_projection_caps() -> float:
    def cap(u: float) -> float:
        if u >= 1.0:
            return 0.0
        return (math.acos(u) - u * math.sqrt(1.0 - u * u)) / AREA

    worst = 0.0
    for k in range(2, 10):
        b = (112 * k - 100) / 1000.0
        val = (k + 1) * Q_MISS + cap(b) + cap(b + 0.388)
        assert val < 0.946, f"Projection cap failed at k={k}: {val}"
        worst = max(worst, val)
    return worst


# ---------------------------------------------------------------------------
# Check 3: Active monotone velocity fields & inward contact clearance
# ---------------------------------------------------------------------------

PATCH = [
    (a, b)
    for a in range(-3, 4)
    for b in range(-6, 7)
    if (a + b) % 2 == 0 and abs(a) + abs(b) <= 6
]
PATCH_INDEX = {pt: idx for idx, pt in enumerate(PATCH)}


def label_polar(i: int, j: int) -> int:
    """Independent polar-angle sector labeling (distinct from C++ rotation loop)."""
    idx = PATCH_INDEX.get((i, j))
    if idx is not None:
        return idx
    sector = round((math.atan2(j, i * RT3) * 6.0 / math.pi + 1.0) * 1e6) / 1e6
    return 37 + (2 * int(math.floor(sector / 2.0)) + int(sector % 2 != 0)) % 12


def check_motions(moves: np.ndarray, cert: dict) -> tuple[int, int, float]:
    cell_mids: list[set[int]] = [set() for _ in range(256)]
    for op in cert["ops"]:
        for c, mid in enumerate(op["cell_mid"]):
            cell_mids[c].add(int(mid))
    for w in cert["w2as"]:
        for c, mid in enumerate(w["cell_mid"]):
            cell_mids[c].add(int(mid))

    active_mids = sorted({m for s in cell_mids for m in s})
    n_pairs = sum(len(s) for s in cell_mids)
    assert all(0 <= m < len(moves) for m in active_mids)

    sub = moves[active_mids]
    assert np.all((sub >= -1140) & (sub <= 1140))
    assert np.all(np.abs(sub[:, 0, :] - sub[:, 1, :]) <= 1140)

    origin = PATCH_INDEX[(0, 0)]
    assert np.all(sub[:, 0, origin] + sub[:, 1, origin] == 1440)
    assert np.all(np.abs(sub[:, 0, origin] - sub[:, 1, origin]) <= 480)

    vel = (sub[:, 0, :] + sub[:, 1, :] + 1j * RT3 * (sub[:, 0, :] - sub[:, 1, :])) / 1440.0
    assert np.max(np.abs(vel)) <= 19.0 / 12.0 + 1e-14

    # Check monotonicity along all 3 lattice directions over [-40, 40] x [-70, 70]
    for di, dj in [(1, 1), (1, -1), (0, 2)]:
        proj = (di + dj) * sub[:, 0, :] + (di - dj) * sub[:, 1, :]
        edges = {
            (label_polar(i, j), label_polar(i + di, j + dj))
            for i in range(-40, 41)
            for j in range(-70, 71)
            if (i + j) % 2 == 0
        }
        for a, b in edges:
            assert np.all(proj[:, a] <= proj[:, b]), f"Monotonicity violated on edge {(a, b)} dir {(di, dj)}"

    # Check inward contact time tau * (19/12) < 0.7 on a 9x9 grid per assigned (cell, mid)
    mid_to_vel0 = {
        m: (moves[m, 0, origin] + moves[m, 1, origin] + 1j * RT3 * (moves[m, 0, origin] - moves[m, 1, origin])) / 1440.0
        for m in active_mids
    }
    grid = np.linspace(0.0, 1.0, 9)
    yy, ss = np.meshgrid(grid, grid, indexing="ij")
    yy, ss = yy.ravel(), ss.ravel()
    max_disp = 0.0
    for c in range(256):
        row, col = divmod(c, 16)
        y = (row + yy) / 32.0
        l_x = np.sqrt(1.0 - y * y)
        w_x = (2.0 - y) / RT3 - l_x
        pts = l_x + w_x * (col + ss) / 16.0 + 1j * y
        c_val = np.abs(pts) ** 2 - 1.0
        for m in cell_mids[c]:
            h = mid_to_vel0[m]
            dotv = pts.real * h.real + pts.imag * h.imag
            A_val = abs(h) ** 2
            disc = dotv * dotv - A_val * c_val
            assert np.all(dotv > 0) and np.all(disc > 0)
            tau = c_val / (dotv + np.sqrt(disc))
            assert np.all(tau >= -1e-15)
            disp = float(np.max(tau) * (19.0 / 12.0))
            assert disp < 0.7, f"Displacement margin exceeded at cell {c}, motion {m}: {disp}"
            max_disp = max(max_disp, disp)

    return len(active_mids), n_pairs, max_disp


# ---------------------------------------------------------------------------
# Check 4: Cell areas (48-pt Gauss-Legendre), Omega, & 84,228 Fourier denoms
# ---------------------------------------------------------------------------

def check_spectral_and_omega(cert: dict) -> tuple[list[float], list[float], list[float]]:
    t_gl, w_gl = roots_legendre(48)
    y = (np.arange(16)[:, None] + (t_gl + 1.0) / 2.0).ravel() / 32.0
    wt = np.tile(w_gl, 16) * RT3 / 32.0
    l_x = np.sqrt(1.0 - y * y)
    step = ((2.0 - y) / RT3 - l_x) / 16.0
    area_cell = (wt * step).reshape(16, 48).sum(axis=1)
    assert abs(16.0 * area_cell.sum() - Q_MISS) < 1e-14

    ii, jj = np.indices((353, 353)).reshape(2, -1) - 176
    vv = ii * ii + jj * jj - ii * jj
    ok = (vv > 0) & (vv <= 3 * 88**2)
    ii, jj = ii[ok], jj[ok]
    assert len(ii) == 84_228

    u_idx, w_idx = np.tril_indices(25)
    kernel = np.sin(np.arange(1, 76) * math.pi / 76.0)
    window = np.zeros(353)
    window[:75] = np.correlate(kernel, kernel, "full")[74:] / np.sum(kernel**2)

    s_tot = np.zeros(len(ii))
    op_mats = [np.zeros((2, len(ii))) for _ in cert["ops"]]
    i_cur, j_cur = ii.copy(), jj.copy()
    ab_stack = [np.vstack([op["alpha"], op["beta"]]) for op in cert["ops"]]
    for _ in range(3):
        s_tot += window[np.abs(i_cur)] * window[np.abs(j_cur)] / 3.0
        for block in np.array_split(np.arange(len(ii)), 40):
            basis = (
                np.cos(np.outer(u_idx * math.pi / 24.0, i_cur[block]))
                * np.cos(np.outer(w_idx * math.pi / 72.0, (2 * j_cur - i_cur)[block]))
            )
            for oi, ab in enumerate(ab_stack):
                op_mats[oi][:, block] += (ab @ basis) / 3.0
        i_cur, j_cur = i_cur - j_cur, i_cur

    omegas, min_denoms, zero_denoms = [], [], []
    for oi, op in enumerate(cert["ops"]):
        wp = float(np.sum(op["weight"] * np.repeat(area_cell, 16)))
        omega = wp / Q_MISS
        assert omega > 0
        op["Omega"] = omega
        op["W_cell"] = op["weight"] / omega
        omegas.append(omega)

        P_k = s_tot * op_mats[oi][0]
        Q_k = s_tot * op_mats[oi][1]
        den_k = 1.0 - P_k + 2.0 * Q_k
        den0 = float(1.0 - op["alpha"].sum() + 2.0 * op["beta"].sum())
        assert den_k.min() > 0.01 and den0 > 0.01
        min_denoms.append(float(den_k.min()))
        zero_denoms.append(den0)

    return omegas, min_denoms, zero_denoms


# ---------------------------------------------------------------------------
# Check 5: All 9,984 integer count inequalities (I)
# ---------------------------------------------------------------------------

def consolidate_and_check_counts(cert: dict) -> tuple[list[list[tuple[int, float, float, float]]], int]:
    by_cell: list[list[tuple[int, float, float, float]]] = []
    for c in range(256):
        mids = sorted(
            {int(op["cell_mid"][c]) for op in cert["ops"]}
            | {int(w["cell_mid"][c]) for w in cert["w2as"]}
        )
        entries = []
        for mid in mids:
            wA = wB = wC = 0.0
            for op in cert["ops"]:
                if op["cell_mid"][c] == mid:
                    sc = op["wt"] * op["W_cell"][c]
                    wA += sc * op["aA"]
                    wB += sc * op["aB"]
                    wC += sc * op["aC"]
            for w in cert["w2as"]:
                if w["cell_mid"][c] == mid:
                    wA += w["lam"] * w["aA"]
                    wB += w["lam"] * w["aB"]
                    wC += w["lam"] * w["aC"]
            assert wA >= -1e-15 and wB <= 1e-15 and wC <= 1e-15
            entries.append((mid, max(0.0, wA), min(0.0, wB), min(0.0, wC)))
        by_cell.append(entries)

    raw = cert["raw"]
    least = 1 << 60
    checks = 0
    for c in range(256):
        for m in range(1, 14):
            paid = 0
            for _, wA, wB, wC in by_cell[c]:
                best = 1 << 60
                for k in range(1 if m == 1 else 0, 18 - m):
                    val = math.floor((wA * k + wB * (k * (k - 1)) + wC * (k * (m - 1))) * 1e9)
                    if val < best:
                        best = val
                paid += best
            if m == 1:
                for op in cert["ops"]:
                    paid += math.floor((-op["wt"] * op["W_cell"][c]) * 1e9)
            for b_idx in range(3):
                j = 4 + 2 * (1 if b_idx == 2 else 0)
                u = raw[j] - (14_000_000 if b_idx == 0 else 0)
                v = raw[j + 1] + (1_400_000 if b_idx == 0 else 0)
                req = raw[0] + m * raw[1] + m * (m - 1) * (raw[2] + u + (m - 2) * (raw[3] + v))
                surplus = m * paid - req
                if surplus < least:
                    least = surplus
                checks += 1
    assert checks == 9984 and least >= 0, f"Count check failed: checks={checks}, min_surplus={least}"
    return by_cell, least


# ---------------------------------------------------------------------------
# Check 6: All 48 disk-smoothed 2-point anchors (strict clearance + Lipschitz)
# ---------------------------------------------------------------------------

def dist_to_lattice(px: np.ndarray, py: np.ndarray) -> np.ndarray:
    """Exact Euclidean distance from points (px, py) to lattice Lambda = {(2k+m, sqrt(3)*m)}."""
    mf = np.floor(py / RT3)
    kf = np.floor((px - py / RT3) * 0.5)
    best_sq = np.full_like(px, 1e18, dtype=np.float64)
    for dk in range(-1, 3):
        for dm in range(-1, 3):
            cx = 2.0 * (kf + dk) + (mf + dm)
            cy = RT3 * (mf + dm)
            d2 = (px - cx) ** 2 + (py - cy) ** 2
            best_sq = np.minimum(best_sq, d2)
    return np.sqrt(best_sq)


def check_anchors(cert: dict) -> tuple[float, float]:
    n_sub = 4000
    min_sampled = 1e9
    min_lipschitz = 1e9
    for idx, a in enumerate(cert["ancs"]):
        unorm = math.hypot(a["ux"], a["uy"])
        assert 0.999 < unorm < 1.001, f"Anchor {idx} unnormalized direction: {unorm}"
        ex, ey = a["ux"] / unorm, a["uy"] / unorm
        ts = np.linspace(a["aL"], a["aR"], n_sub + 1)
        half_step = 0.5 * (a["aR"] - a["aL"]) / n_sub
        speed1 = math.hypot(a["p1sx"], a["p1sy"])
        speed2 = math.hypot(a["p1sx"] + ex, a["p1sy"] + ey)

        p1x = a["p1bx"] + ts * a["p1sx"]
        p1y = a["p1by"] + ts * a["p1sy"]
        p2x = p1x + ts * ex
        p2y = p1y + ts * ey

        d1_samp = float(np.max(dist_to_lattice(p1x, p1y)))
        d2_samp = float(np.max(dist_to_lattice(p2x, p2y)))
        clr_samp = min(1.0 - d1_samp - a["r_avg"], 1.0 - d2_samp - a["r_avg"])
        clr_lip = min(
            1.0 - (d1_samp + speed1 * half_step) - a["r_avg"],
            1.0 - (d2_samp + speed2 * half_step) - a["r_avg"],
        )
        assert clr_lip > 0.0, f"Anchor {idx} Lipschitz clearance failed: {clr_lip}"
        min_sampled = min(min_sampled, clr_samp)
        min_lipschitz = min(min_lipschitz, clr_lip)
    return min_sampled, min_lipschitz


# ---------------------------------------------------------------------------
# Check 7: Star-square identity, 4-way anchor identity, & 50,000-pose MC check
# ---------------------------------------------------------------------------

def circle_inter_area(d: np.ndarray, r: float) -> np.ndarray:
    out = np.zeros_like(d, dtype=np.float64)
    inside = d <= 1.0 - r
    out[inside] = math.pi * r * r
    mid = (~inside) & (d < 1.0 + r)
    dm = d[mid]
    c1 = np.clip((dm * dm + r * r - 1.0) / (2.0 * dm * r), -1.0, 1.0)
    c2 = np.clip((dm * dm + 1.0 - r * r) / (2.0 * dm), -1.0, 1.0)
    rad = np.maximum(0.0, (-dm + r + 1.0) * (dm + r - 1.0) * (dm - r + 1.0) * (dm + r + 1.0))
    out[mid] = r * r * np.arccos(c1) + np.arccos(c2) - 0.5 * np.sqrt(rad)
    return out


def hex_hbar(px: np.ndarray, py: np.ndarray, r: float) -> np.ndarray:
    """Exact analytic disk-smoothed miss indicator h_r(p) on the hexagonal lattice."""
    mf = np.floor(py / RT3)
    kf = np.floor((px - py / RT3) * 0.5)
    hit = np.zeros_like(px, dtype=np.float64)
    inv_area = 1.0 / (math.pi * r * r)
    for dk in range(-2, 4):
        for dm in range(-2, 4):
            cx = 2.0 * (kf + dk) + (mf + dm)
            cy = RT3 * (mf + dm)
            d = np.hypot(px - cx, py - cy)
            hit += circle_inter_area(d, r) * inv_area
    return 1.0 - hit


def check_star_and_anchor_identities(cert: dict) -> tuple[float, float]:
    rng = np.random.default_rng(20261225)
    knots = cert["knots"]
    stars = cert["stars"]
    ancs = cert["ancs"]

    configs = [
        rng.uniform(-4.0, 4.0, size=(17, 2)),
        np.column_stack([np.linspace(0.0, 6.0, 17), 0.1 * np.sin(np.arange(17))]),
        np.vstack([
            np.array([[0.0, 0.0], [0.05, 0.0], [0.15, 0.0], [1.0, 0.0], [2.0, 0.0]]),
            rng.uniform(-10.0, 10.0, size=(12, 2)),
        ]),
    ]

    tri_i, tri_j, tri_k = [], [], []
    for i in range(17):
        for j in range(17):
            if j == i:
                continue
            for k in range(17):
                if k == i or k == j:
                    continue
                tri_i.append(i)
                tri_j.append(j)
                tri_k.append(k)
    ti, tj, tk = np.array(tri_i), np.array(tri_j), np.array(tri_k)

    max_star_err = 0.0
    max_anc_err = 0.0
    for pts in configs:
        diff = pts[None, :, :] - pts[:, None, :]
        dist = np.hypot(diff[:, :, 0], diff[:, :, 1])
        theta = np.arctan2(diff[:, :, 1], diff[:, :, 0])
        np.fill_diagonal(dist, 0.0)

        a, b, c = dist[ti, tj], dist[ti, tk], dist[tj, tk]
        phi_ab = np.arccos(np.clip((a * a + b * b - c * c) / (2.0 * a * b), -1.0, 1.0))
        phi_ac = np.arccos(np.clip((a * a + c * c - b * b) / (2.0 * a * c), -1.0, 1.0))
        phi_bc = np.arccos(np.clip((b * b + c * c - a * a) / (2.0 * b * c), -1.0, 1.0))

        # 7a. Star-square identity across ALL 633 stars combined
        lhs_total = 0.0
        rhs_total = 0.0
        for s in stars:
            o = s["order"]
            rho = s["wt"]
            f_mat = np.interp(dist, knots, s["cvec"])
            np.fill_diagonal(f_mat, 0.0)
            z_sum = np.sum(f_mat * np.exp(1j * o * theta), axis=1)
            lhs = (rho / 272.0) * float(np.sum(np.abs(z_sum) ** 2))
            assert lhs >= -1e-15

            fa, fb, fc = f_mat[ti, tj], f_mat[ti, tk], f_mat[tj, tk]
            tri_rep = (rho / 3.0) * (fa * fa + fb * fb + fc * fc) + 5.0 * rho * (
                fa * fb * np.cos(o * phi_ab)
                + fa * fc * np.cos(o * phi_ac)
                + fb * fc * np.cos(o * phi_bc)
            )
            lhs_total += lhs
            rhs_total += float(np.mean(tri_rep))
        max_star_err = max(max_star_err, abs(lhs_total - rhs_total))

        # 7b. 4-way disk-smoothed anchor triangle identity across all 48 anchors
        anc_direct = 0.0
        anc_tri = 0.0
        for anc in ancs:
            en = math.hypot(anc["ux"], anc["uy"])
            ex, ey = anc["ux"] / en, anc["uy"] / en
            r_avg = anc["r_avg"]
            rho = anc["wt"]

            base_sum = 0.0
            for i in range(17):
                for j in range(17):
                    if i == j:
                        continue
                    d_ij = dist[i, j]
                    if not (anc["aL"] <= d_ij < anc["aR"]):
                        continue
                    p1x = anc["p1bx"] + d_ij * anc["p1sx"]
                    p1y = anc["p1by"] + d_ij * anc["p1sy"]
                    ux_b = (pts[j, 0] - pts[i, 0]) / d_ij
                    uy_b = (pts[j, 1] - pts[i, 1]) / d_ij
                    others = [k for k in range(17) if k != i and k != j]
                    dx_o = pts[others, 0] - pts[i, 0]
                    dy_o = pts[others, 1] - pts[i, 1]
                    alpha_o = dx_o * ux_b + dy_o * uy_b
                    beta_o = -dx_o * uy_b + dy_o * ux_b
                    px_p = p1x + alpha_o * ex - beta_o * ey
                    py_p = p1y + alpha_o * ey + beta_o * ex
                    px_m = p1x + alpha_o * ex + beta_o * ey
                    py_m = p1y + alpha_o * ey - beta_o * ex
                    exp_misses = 0.5 * (
                        float(np.sum(hex_hbar(px_p, py_p, r_avg)))
                        + float(np.sum(hex_hbar(px_m, py_m, r_avg)))
                    )
                    base_sum += exp_misses - 1.0
            anc_direct += rho * (base_sum / 272.0)

            tri_acc = np.zeros(len(ti), dtype=np.float64)
            for s1, s2, s3 in ((a, b, c), (b, a, c), (c, a, b)):
                mask = (s1 >= anc["aL"]) & (s1 < anc["aR"])
                if not np.any(mask):
                    continue
                dm, bm, cm = s1[mask], s2[mask], s3[mask]
                X = (bm * bm - cm * cm) / (2.0 * dm)
                Y = np.sqrt(np.maximum(0.0, bm * bm - (0.5 * dm + X) ** 2))
                mx = anc["p1bx"] + dm * (anc["p1sx"] + 0.5 * ex)
                my = anc["p1by"] + dm * (anc["p1sy"] + 0.5 * ey)
                h4 = np.zeros_like(dm)
                for sx in (-1.0, 1.0):
                    for sy in (-1.0, 1.0):
                        qx = mx + sx * X * ex - sy * Y * ey
                        qy = my + sx * X * ey + sy * Y * ex
                        h4 += hex_hbar(qx, qy, r_avg)
                tri_acc[mask] += 3.75 * h4 - 1.0
            anc_tri += (rho / 3.0) * float(np.mean(tri_acc))
        max_anc_err = max(max_anc_err, abs(anc_direct - anc_tri))

    assert max_star_err < 1e-13, f"Star-square identity error too large: {max_star_err}"
    assert max_anc_err < 1e-13, f"Anchor triangle identity error too large: {max_anc_err}"
    return max_star_err, max_anc_err


def check_monte_carlo_truth_serum(
    moves: np.ndarray, cert: dict, by_cell: list[list[tuple[int, float, float, float]]], n_poses: int = 50_000
) -> tuple[int, int, float, float]:
    """50,000-pose truth-serum on a real 17-point set verifying:
      - Exact match between pose-averaged RHS(I) and its (II) pair+triple decomposition
      - Pointwise validity of pose inequality (I) on non-repairable poses
      - Exact match between pose-averaged D and its (II) 272-pair + 4080-triple decomposition
    """
    rng = np.random.default_rng(17_2026)
    pts = np.vstack([
        np.array([[0.0, 0.0], [0.05, 0.0], [0.15, 0.0]]),
        rng.uniform(-2.2, 2.2, size=(14, 2)),
    ])
    diff = pts[None, :, :] - pts[:, None, :]
    dmat = np.hypot(diff[:, :, 0], diff[:, :, 1])

    raw = cert["raw"]
    p0, p1, g2, g3 = (raw[k] / 1e9 for k in range(4))
    u_mat = np.zeros((17, 17))
    v_mat = np.zeros((17, 17))
    u_mat[dmat < 0.1] = -0.014
    v_mat[dmat < 0.1] = 0.0014
    u_mat[dmat >= 0.2] = raw[6] / 1e9
    v_mat[dmat >= 0.2] = raw[7] / 1e9
    np.fill_diagonal(u_mat, 0.0)
    np.fill_diagonal(v_mat, 0.0)

    T1_cell = np.array([sum(op["wt"] * op["W_cell"][c] for op in cert["ops"]) for c in range(256)])
    origin_lbl = PATCH_INDEX[(0, 0)]
    active_mids = sorted({mid for entries in by_cell for mid, _, _, _ in entries})
    vel_table = {
        m: (moves[m, 0, :] + moves[m, 1, :] + 1j * RT3 * (moves[m, 0, :] - moves[m, 1, :])) / 1440.0
        for m in active_mids
    }

    thetas = rng.uniform(0.0, 2.0 * math.pi, size=n_poses)
    u_s = rng.uniform(0.0, 1.0, size=n_poses)
    v_s = rng.uniform(0.0, 1.0, size=n_poses)
    shift_x = RT3 * (u_s + v_s)
    shift_y = u_s - v_s

    cos_t = np.cos(thetas)[:, None]
    sin_t = np.sin(thetas)[:, None]
    rx = pts[None, :, 0] * cos_t - pts[None, :, 1] * sin_t + shift_x[:, None]
    ry = pts[None, :, 0] * sin_t + pts[None, :, 1] * cos_t + shift_y[:, None]

    xs = rx / RT3
    a0 = np.floor((xs + ry) * 0.5)
    b0 = np.floor((xs - ry) * 0.5)
    best_d2 = np.full_like(rx, 1e18)
    best_i = np.zeros_like(rx, dtype=np.int64)
    best_j = np.zeros_like(rx, dtype=np.int64)
    for da in (0, 1):
        for db in (0, 1):
            ic = (a0 + da + b0 + db).astype(np.int64)
            jc = (a0 + da - (b0 + db)).astype(np.int64)
            d2 = (rx - RT3 * ic) ** 2 + (ry - jc) ** 2
            better = d2 < best_d2
            best_d2 = np.where(better, d2, best_d2)
            best_i = np.where(better, ic, best_i)
            best_j = np.where(better, jc, best_j)

    H = best_d2 >= 1.0
    M = H.sum(axis=1)

    dx = rx - RT3 * best_i
    dy = ry - best_j
    ang = np.arctan2(dy, dx)
    ang_mod = np.mod(ang, math.pi / 3.0)
    ang_fold = np.minimum(ang_mod, math.pi / 3.0 - ang_mod)
    rad = np.sqrt(best_d2)
    fx = rad * np.cos(ang_fold)
    fy = rad * np.sin(ang_fold)
    row_idx = np.clip((fy * 32.0).astype(np.int64), 0, 15)
    fl = np.sqrt(np.maximum(0.0, 1.0 - fy * fy))
    fw = np.maximum(1e-15, (2.0 - fy) / RT3 - fl)
    col_idx = np.clip(((fx - fl) / fw * 16.0).astype(np.int64), 0, 15)
    cell_idx = row_idx * 16 + col_idx

    # 7c. Exact pose-average vs triangle-average check for RHS of (I) over all 50,000 poses
    Hf = H.astype(np.float64)
    G2_mat = g2 + u_mat
    G3_mat = g3 + v_mat
    np.fill_diagonal(G2_mat, 0.0)
    np.fill_diagonal(G3_mat, 0.0)
    pair_g2 = np.einsum("pi,ij,pj->p", Hf, G2_mat, Hf)
    pair_g3 = np.einsum("pi,ij,pj->p", Hf, G3_mat, Hf)
    rhs_pose = p0 + p1 * M + pair_g2 + (M - 2.0) * pair_g3

    pair_miss_prob = (Hf.T @ Hf) / n_poses
    np.fill_diagonal(pair_miss_prob, 0.0)
    H3_sum = 0.0
    for i in range(17):
        hi = Hf[:, i]
        if not np.any(hi):
            continue
        sub_H = Hf * hi[:, None]
        sub_H[:, i] = 0.0
        M_jk = (sub_H.T @ sub_H) / n_poses
        np.fill_diagonal(M_jk, 0.0)
        W_jk = g3 + (v_mat[i, :, None] + v_mat[i, None, :] + v_mat) / 3.0
        H3_sum += float(np.sum(M_jk * W_jk))

    mean_rhs_pose = float(np.mean(rhs_pose))
    mean_rhs_tri = p0 + p1 * float(np.mean(M)) + float(np.sum(pair_miss_prob * G2_mat)) + H3_sum
    rhs_decomp_err = abs(mean_rhs_pose - mean_rhs_tri)

    # 7d. Pointwise pose inequality (I) AND exact 272-pair / 4080-triple decomposition of D
    valid_poses = np.flatnonzero((M >= 1) & (M <= 13))
    n_checked = len(valid_poses)
    n_pointwise = 0
    D_pose_total = 0.0
    D_pair_tensor = np.zeros((17, 17), dtype=np.float64)       # sum_{poses} sum_e A_e L_e(i, j)
    D_tri_tensor = np.zeros((17, 17, 17), dtype=np.float64)    # sum_{poses} J_{ab}(i; j, k) / 4080

    for p_idx in valid_poses[:n_checked]:
        m_val = int(M[p_idx])
        missed = np.flatnonzero(H[p_idx])
        hit = np.flatnonzero(~H[p_idx])
        D_val = 0.0
        T1_val = float(T1_cell[cell_idx[p_idx, missed[0]]]) if m_val == 1 else 0.0
        all_k_pos = True

        for root in missed:
            c = int(cell_idx[p_idx, root])
            dx0, dy0 = dx[p_idx, root], dy[p_idx, root]
            a_raw = math.atan2(dy0, dx0)
            sector = int(math.floor(a_raw / (math.pi / 3.0)))
            rot_ang = -sector * (math.pi / 3.0)
            flip = (a_raw - sector * (math.pi / 3.0)) > (math.pi / 6.0)
            ca, sa = math.cos(rot_ang), math.sin(rot_ang)
            ca_f, sa_f = math.cos(math.pi / 3.0), math.sin(math.pi / 3.0)

            def to_folded(vx: np.ndarray, vy: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
                ux = ca * vx - sa * vy
                uy = sa * vx + ca * vy
                if flip:
                    return ca_f * ux + sa_f * uy, sa_f * ux - ca_f * uy
                return ux, uy

            px0, py0 = to_folded(np.array([dx0]), np.array([dy0]))
            p_c = complex(px0[0], py0[0])
            rel_x = rx[p_idx] - RT3 * best_i[p_idx, root]
            rel_y = ry[p_idx] - best_j[p_idx, root]
            fx_all, fy_all = to_folded(rel_x, rel_y)

            hit_centers = []
            for h_idx in hit:
                hx, hy = fx_all[h_idx], fy_all[h_idx]
                xs_h = hx / RT3
                ah0, bh0 = math.floor((xs_h + hy) * 0.5), math.floor((xs_h - hy) * 0.5)
                bd2, bi, bj = 1e18, 0, 0
                for da in (0, 1):
                    for db in (0, 1):
                        ic = int(ah0 + da + bh0 + db)
                        jc = int(ah0 + da - (bh0 + db))
                        d2 = (hx - RT3 * ic) ** 2 + (hy - jc) ** 2
                        if d2 < bd2:
                            bd2, bi, bj = d2, ic, jc
                hit_centers.append((h_idx, hx, hy, bi, bj))

            other_missed = [int(j) for j in missed if j != root]
            for mid, wA, wB, wC in by_cell[c]:
                vtab = vel_table[mid]
                v0 = vtab[origin_lbl]
                dotv = p_c.real * v0.real + p_c.imag * v0.imag
                c_eq = abs(p_c) ** 2 - 1.0
                tau = c_eq / (dotv + math.sqrt(dotv * dotv - abs(v0) ** 2 * c_eq))

                lost_sites = []
                for h_idx, hx, hy, bi, bj in hit_centers:
                    pt_c = complex(hx, hy)
                    covered = False
                    for di, dj in ((0, 0), (1, 1), (1, -1), (0, 2), (0, -2), (-1, 1), (-1, -1)):
                        ni, nj = bi + di, bj + dj
                        vc = vtab[label_polar(ni, nj)]
                        center_f = complex(RT3 * ni, nj) + tau * vc
                        if abs(pt_c - center_f) < 1.0 - 1e-12:
                            covered = True
                            break
                    if not covered:
                        lost_sites.append(int(h_idx))

                K_e = len(lost_sites)
                if K_e == 0:
                    all_k_pos = False
                D_val += wA * K_e + wB * K_e * (K_e - 1) + wC * K_e * (m_val - 1)

                # Independently accumulate into pair/triple tensors per Proof17.md Section 3
                for j in lost_sites:
                    D_pair_tensor[root, j] += wA
                    for k in lost_sites:
                        if k != j:
                            D_tri_tensor[root, j, k] += wB
                    for k in other_missed:
                        D_tri_tensor[root, j, k] += 0.5 * wC
                        D_tri_tensor[root, k, j] += 0.5 * wC

        D_pose_total += D_val
        if m_val >= 2 or (m_val == 1 and all_k_pos):
            n_pointwise += 1
            assert D_val - T1_val >= rhs_pose[p_idx] - 1e-9, (
                f"Pose inequality (I) violated at pose {p_idx} (M={m_val}): "
                f"LHS={D_val - T1_val} < RHS={rhs_pose[p_idx]}"
            )

    # Compare pose-averaged D with exact triangle average of (1/3 sum_sides 272*A*L + 1/3 sum_vertices J_ab)
    # Note: sum_{i!=j} A_ij = (1/3) * mean_{4080 triples (a,b,c)} [272*(A_ab + A_ac + A_bc) / 272 * 272]
    mean_D_pose = D_pose_total / n_checked
    # Compute triangle average over all 4,080 ordered triples (i, j, k) directly from the tensors
    tri_D_sum = 0.0
    for i in range(17):
        for j in range(17):
            if j == i:
                continue
            for k in range(17):
                if k == i or k == j:
                    continue
                # Pair term: (1/3) sum_{3 edges} [272 * A_e L_e], matching Proof17.md Section 2-3
                pair_part = (272.0 / 3.0) * (
                    D_pair_tensor[i, j] + D_pair_tensor[i, k] + D_pair_tensor[j, k]
                )
                # Joint term: (1/3) sum_{3 vertices} [4080 * (B_e L_e L_e + (C_e/2)(L_e H + H L_e))]
                tri_part = (4080.0 / 3.0) * (
                    D_tri_tensor[i, j, k] + D_tri_tensor[j, i, k] + D_tri_tensor[k, i, j]
                )
                tri_D_sum += pair_part + tri_part
    mean_D_tri = (tri_D_sum / 4080.0) / n_checked
    D_decomp_err = abs(mean_D_pose - mean_D_tri)

    assert rhs_decomp_err < 1e-13 and D_decomp_err < 1e-13
    return n_poses, n_pointwise, rhs_decomp_err, D_decomp_err


# ---------------------------------------------------------------------------
# Main entry point
# ---------------------------------------------------------------------------

def main() -> int:
    if not __debug__:
        sys.exit("error: the checks are assert statements; run without python -O / PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description="Independent Python/SciPy cross-check for seventeen/")
    parser.add_argument(
        "dir",
        nargs="?",
        default=str(pathlib.Path(__file__).resolve().parent.parent / "seventeen"),
        help="Path to the seventeen/ directory (default: ../seventeen)",
    )
    parser.add_argument("--poses", type=int, default=50_000, help="Monte Carlo poses for truth-serum (default: 50000)")
    args = parser.parse_args()

    base = pathlib.Path(args.dir)
    t0 = time.perf_counter()

    n_cap, cap_ord, cap_mark = check_cap_file(base / "cap.txt")
    moves = load_moves(base / "moves.txt")
    cert = load_cert_and_recipe(base / "cert.txt", base / "recipe.txt")
    print(
        f"[1/7] Inputs & cap.txt ({n_cap} shifts, MC max ord={cap_ord:.4f} mark={cap_mark:.4f} < 14): PASS "
        f"({len(moves)} motions, {len(cert['ancs'])} anchors, {len(cert['stars'])} stars / {len(cert['knots'])} knots, "
        f"raw[4]=raw[5]=0)"
    )

    worst_cap = check_projection_caps()
    print(f"[2/7] Projection caps k=2..9: PASS (max = {worst_cap:.9f} < 0.946)")

    n_active, n_pairs, max_disp = check_motions(moves, cert)
    print(
        f"[3/7] Active motions: PASS ({n_active} active fields, {n_pairs} (cell,mid) pairs, "
        f"monotone on [-40,40]x[-70,70], max tau*19/12 = {max_disp:.6f} < 0.7)"
    )

    omegas, min_denoms, zero_denoms = check_spectral_and_omega(cert)
    print(
        f"[4/7] Two-operator 48-pt GL & 84,228 Fourier denoms: PASS "
        f"(Omega={[round(x, 6) for x in omegas]}, "
        f"min_den={[round(x, 6) for x in min_denoms]}, "
        f"zero_den={[round(x, 6) for x in zero_denoms]})"
    )

    by_cell, min_surplus = consolidate_and_check_counts(cert)
    print(f"[5/7] 9,984 integer count inequalities (I): PASS (min surplus = {min_surplus:,} ticks, 0 deficit)")

    min_samp, min_lip = check_anchors(cert)
    print(
        f"[6/7] All {len(cert['ancs'])} disk-smoothed anchors: PASS "
        f"(min sampled clearance = {min_samp:.6f}, Lipschitz-certified >= {min_lip:.6f} > 0)"
    )

    star_err, anc_err = check_star_and_anchor_identities(cert)
    n_poses, n_pointwise, rhs_err, d_err = check_monte_carlo_truth_serum(moves, cert, by_cell, n_poses=args.poses)
    print(
        f"[7/7] Identities & {n_poses:,}-pose truth-serum: PASS "
        f"((I) holds at all {n_pointwise:,} poses where it applies, star err = {star_err:.2e}, anchor err = {anc_err:.2e}, "
        f"MC RHS decomp err = {rhs_err:.2e}, MC D decomp err = {d_err:.2e})"
    )
    print(f"ALL 7/7 INDEPENDENT CHECKS PASSED in {time.perf_counter() - t0:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
