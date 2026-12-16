#!/usr/bin/env python3
"""CAR-O03 Frontier Proof Driver: D_{12}(k) not in Z for all k >= 11.

Pure Python stdlib only (no third-party packages; strict non-materialization of
A(11, 9), A(11, 10), A(11, 11), and G_{12}(11)).

28-Item Homonym Firewall Compliance:
- Explicitly tracks D_{12}(k) = fiber_{12}(k) / |L(12, k)| with k >= 11.
- Aligns (n, k) <-> O_{k,n}, keeping |L(12, k)|, fiber_{12}(k), |O_{k,12}|,
  M(12, k) = A(k, 11) + 24, and M'(12, k) = M(12, k) / gcd(M(12, k), 24)
  strictly distinct. At k = 11: E = A(11, 11) / 3 and M'(12, 11) = E + 8.
- Two-sided quotient identity: (8 - E) * S = (64 - E^2) * q, evaluated under
  two coprime-prime-power moduli T_* and T_*' dividing E^2.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import random
import subprocess
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent
DATA_DIR = SRC_DIR.parent / "data"
RUST_SRC = SRC_DIR / "n12_k11_ntt.rs"
RESULTS_PATH = DATA_DIR / "results_n12_k11.json"

D_LOG = 100_000

T_STAR_EXPS: tuple[tuple[int, int], ...] = (
    (3, 47_000_000),
    (5, 2_229_000),
    (7, 13_504_000),
    (11, 13_450_000),
    (13, 3_409_000),
)

T_PRIME_EXPS: tuple[tuple[int, int], ...] = (
    (3, 46_998_000),
    (5, 2_228_500),
    (7, 13_503_000),
    (11, 13_449_000),
    (13, 3_408_500),
)

FLOOR_LOG2_A = {
    9: 1_878_461,
    10: 16_831_813,
    11: 161_128_225,
}

EMBEDDED_N8_LAST12 = (
    "253895255265",
    "048942829322",
    "876808102715",
    "285619575938",
    "872372660902",
    "069907546584",
    "356284777427",
)


# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Prime-Factorization Primitives (m <= 8 only materialized)
# ---------------------------------------------------------------------------


def stirling2(m: int, b: int) -> int:
    """Exact Stirling number of the second kind S(m, b)."""
    if m == 0 and b == 0:
        return 1
    if m <= 0 or b <= 0 or b > m:
        return 0
    dp = [0] * (b + 1)
    dp[0] = 1
    for i in range(1, m + 1):
        for j in range(min(i, b), 0, -1):
            dp[j] = j * dp[j] + dp[j - 1]
        dp[0] = 0
    return dp[b]


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    """Exact prime factorization {p: exponent} of A(k, m)."""
    if m <= 1:
        return {3: 1} if m == 1 else {}
    pe: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        val = 2 * b + 1
        d = 3
        while d * d <= val:
            if val % d == 0:
                cnt = 0
                while val % d == 0:
                    val //= d
                    cnt += 1
                pe[d] = pe.get(d, 0) + cnt * exp
            d += 2
        if val > 1:
            pe[val] = pe.get(val, 0) + exp
    return pe


def a_block_small(k: int, m: int) -> int:
    """Materialize A(k, m) strictly ONLY for m <= 8 (unconditional Non-Materialization Guard)."""
    assert 0 <= m <= 8, f"Non-materialization firewall: m={m} not in [0, 8]"
    if m <= 1:
        return 3 if m == 1 else 1
    pe = a_block_prime_powers(k, m)
    ans = 1
    for p, exp in pe.items():
        ans *= pow(p, exp)
    return ans


def k_j_bound(m: int, j: int) -> int:
    """Kruskal-Katona upper bound on # of j-cliques in a graph with m edges."""
    rem = m
    a2 = 0
    while math.comb(a2 + 1, 2) <= rem:
        a2 += 1
    rem -= math.comb(a2, 2)
    return math.comb(a2, j) + (math.comb(rem, j - 1) if rem >= j - 1 else 0)


def build_p_dlog(primes: list[int]) -> dict[int, tuple[int, int]]:
    """Certified integer interval [lo, hi] for D_LOG * log2(p)."""
    out: dict[int, tuple[int, int]] = {}
    for p in primes:
        pw = pow(p, D_LOG)
        lo = pw.bit_length() - 1
        assert (1 << lo) <= pw < (1 << (lo + 1))
        out[p] = (lo, lo + 1)
    return out


def dlog_interval_from_pe(
    pe: dict[int, int], p_dlog: dict[int, tuple[int, int]]
) -> tuple[int, int]:
    """Return [lo, hi] bracketing D_LOG * log2(prod p^{e_p})."""
    lo = 0
    hi = 0
    for p, exp in pe.items():
        plo, phi = p_dlog[p]
        lo += exp * plo
        hi += exp * phi
    return lo, hi


# ---------------------------------------------------------------------------
# 2. Gate 1a: Independent Burnside, K_7 Bound, Candidate Tuples & Tail Bounds
# ---------------------------------------------------------------------------


def gen_int_partitions(n: int, max_part: int | None = None) -> list[list[int]]:
    """All integer partitions of n in descending order."""
    if max_part is None:
        max_part = n
    if n == 0:
        return [[]]
    out: list[list[int]] = []
    for first in range(min(n, max_part), 0, -1):
        for rest in gen_int_partitions(n - first, first):
            out.append([first] + rest)
    return out


def count_edge_orbits_range(nv: int, m_min: int, m_max: int) -> tuple[int, dict[int, int]]:
    """Exact Burnside Polya count of unlabeled nv-vertex graphs with m in [m_min, m_max]."""
    fact_nv = math.factorial(nv)
    coeffs: list[int] = [0] * (m_max + 1)
    for part in gen_int_partitions(nv):
        counts: dict[int, int] = {}
        for c in part:
            counts[c] = counts.get(c, 0) + 1
        stab = 1
        for c, k in counts.items():
            stab *= (c ** k) * math.factorial(k)
        orb_mult = fact_nv // stab

        # Edge-cycle lengths generated by permutation of cycle type `part`:
        edge_cycles: list[int] = []
        for idx, c in enumerate(part):
            # Pairs within a single c-cycle
            if c % 2 == 1:
                for _ in range((c - 1) // 2):
                    edge_cycles.append(c)
            else:
                edge_cycles.append(c // 2)
                for _ in range((c - 2) // 2):
                    edge_cycles.append(c)
            # Pairs between distinct cycles part[idx] and part[jdx]
            for jdx in range(idx + 1, len(part)):
                c2 = part[jdx]
                g = math.gcd(c, c2)
                lcm = (c * c2) // g
                for _ in range(g):
                    edge_cycles.append(lcm)

        # Subset-sum polynomial truncated to m_max
        poly = [0] * (m_max + 1)
        poly[0] = 1
        for w in edge_cycles:
            if w <= m_max:
                for s in range(m_max, w - 1, -1):
                    poly[s] += poly[s - w]
        for s in range(m_min, m_max + 1):
            coeffs[s] += orb_mult * poly[s]

    by_m: dict[int, int] = {}
    total = 0
    for m in range(m_min, m_max + 1):
        assert coeffs[m] % fact_nv == 0
        cnt = coeffs[m] // fact_nv
        by_m[m] = cnt
        total += cnt
    return total, by_m


def verify_gate1a_combinatorics_and_bounds() -> dict[str, object]:
    """Verify S_8 Burnside orbits (32,627), K_7, 71,881/58,270 tuples, and D_LOG margins."""
    r1_cnt, r1_by_m = count_edge_orbits_range(10, 4, 6)
    r2_cnt, r2_by_m = count_edge_orbits_range(9, 12, 14)
    r3_cnt, r3_by_g = count_edge_orbits_range(8, 6, 9)
    assert r1_cnt == 103, f"Expected 103, got {r1_cnt}"
    assert r2_cnt == 31_730, f"Expected 31730, got {r2_cnt}"
    assert r3_cnt == 794, f"Expected 794, got {r3_cnt}"
    total_orbits = r1_cnt + r2_cnt + r3_cnt
    assert total_orbits == 32_627

    # Exact K_7 subcase count: 1 (Y_7 = {K_7}) + sum_{s=0}^7 g_{7-s} = 1,254
    # and exact labelled mass 2,350,602 + 1 = sum_{s=0}^7 C(7, s) * 2^{C(7-s, 2)} + 1.
    k7_orbits_by_s = [
        count_edge_orbits_range(7 - s, 0, (7 - s) * (6 - s) // 2)[0] if (7 - s) >= 2 else 1
        for s in range(8)
    ]
    assert k7_orbits_by_s == [1_044, 156, 34, 11, 4, 2, 1, 1], f"Unexpected K_7 orbits: {k7_orbits_by_s}"
    k7_subcases = 1 + sum(k7_orbits_by_s)
    assert k7_subcases == 1_254, f"Expected exact 1254 K_7 subcases, got {k7_subcases}"
    k7_labelled_mass_case2 = sum(
        math.comb(7, s) * (1 << math.comb(7 - s, 2)) for s in range(8)
    )
    assert k7_labelled_mass_case2 == 2_350_602, f"Unexpected K_7 mass: {k7_labelled_mass_case2}"

    vp_tbl = {m: a_block_prime_powers(11, m) for m in range(2, 12)}
    vp_tbl[0] = {}
    vp_tbl[1] = {}
    pe_e = dict(vp_tbl[11])
    pe_e[3] -= 1  # E = A(11, 11) / 3

    # Verify T_* and T_*' divide E^2 and compute reduced exponents T_*/gcd(T_*, E)
    t_star_map = dict(T_STAR_EXPS)
    t_prime_map = dict(T_PRIME_EXPS)
    t_red_exps: dict[int, int] = {}
    for p, ep in T_STAR_EXPS:
        assert ep <= 2 * pe_e[p], f"T_*[{p}]={ep} > 2*v_p(E)={2 * pe_e[p]}"
        assert t_prime_map[p] <= ep
        rem = ep - pe_e[p]
        if rem > 0:
            t_red_exps[p] = rem
    assert t_red_exps == {3: 8_663_075, 5: 681_432, 7: 6_207_634}

    # Verify 10 big_classes and 71,881 / 58,270 candidate tuples
    big_classes = (
        [(1, m) for m in range(4, 7)]
        + [(2, m) for m in range(12, 15)]
        + [(3, m) for m in range(19, 23)]
    )
    red_classes = (
        [(7, m) for m in range(0, 6)]
        + [(8, m) for m in range(0, 4)]
        + [(9, m) for m in range(0, 2)]
        + [(10, 0), (11, 0)]
    )
    big_set = set(big_classes)
    red_set = set(red_classes)
    assert len(big_classes) == 10 and len(red_classes) == 14

    tot_cand = 0
    surv_cand = 0
    for r, m in big_classes:
        t = 11 - r
        mr = t * (t - 1) // 2
        k3 = k_j_bound(m, 3)
        k4 = k_j_bound(m, 4)
        k5 = k_j_bound(m, 5)
        for e8 in range(k3 + 1):
            for e7 in range(k4 + 1):
                for z in range(k5 + 1):
                    tot_cand += 1
                    survives = False
                    for p, ep in T_STAR_EXPS:
                        v_sum = (
                            t * vp_tbl[10].get(p, 0)
                            + m * vp_tbl[9].get(p, 0)
                            + e8 * vp_tbl[8].get(p, 0)
                            + e7 * vp_tbl[7].get(p, 0)
                            + (462 - z) * vp_tbl[6].get(p, 0)
                            + (55 - mr) * vp_tbl[3].get(p, 0)
                            + (165 - k3) * vp_tbl[4].get(p, 0)
                            + (330 - k4) * vp_tbl[5].get(p, 0)
                        )
                        if v_sum < ep:
                            survives = True
                            break
                    if survives:
                        surv_cand += 1
    assert tot_cand == 71_881, f"Expected 71881, got {tot_cand}"
    assert surv_cand == 58_270, f"Expected 58270, got {surv_cand}"

    # Verify E * class == 0 mod T_* for ALL big_classes and ALL omitted classes (r=1..11)
    def min_vp_rm(r: int, m: int, p: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        return (
            t * vp_tbl[10].get(p, 0)
            + m * vp_tbl[9].get(p, 0)
            + (55 - mr) * vp_tbl[3].get(p, 0)
            + (165 - k3) * vp_tbl[4].get(p, 0)
            + (330 - k4) * vp_tbl[5].get(p, 0)
            + (462 - k5) * vp_tbl[6].get(p, 0)
        )

    p_dlog = build_p_dlog([2, 3, 5, 7, 11, 13, 17, 19, 23])

    def pe_add(dst: dict[int, int], src: dict[int, int], mult: int) -> None:
        if mult <= 0:
            return
        for p, e in src.items():
            dst[p] = dst.get(p, 0) + mult * e

    def class_b_upper_bits(r: int, m: int) -> int:
        t = 11 - r
        mr = t * (t - 1) // 2
        g = mr - m
        k3 = min(math.comb(t, 3), k_j_bound(m, 3))
        k4 = min(math.comb(t, 4), k_j_bound(m, 4))
        k5 = min(math.comb(t, 5), k_j_bound(m, 5))
        pe: dict[int, int] = {}
        pe_add(pe, vp_tbl[10], t)
        pe_add(pe, vp_tbl[9], m)
        pe_add(pe, vp_tbl[2], r)
        pe_add(pe, vp_tbl[3], g + 55 - mr)
        pe_add(pe, vp_tbl[8], k3)
        pe_add(pe, vp_tbl[4], 165 - k3)
        pe_add(pe, vp_tbl[7], k4)
        pe_add(pe, vp_tbl[5], 330 - k4)
        pe_add(pe, vp_tbl[6], 462)
        _, hi = dlog_interval_from_pe(pe, p_dlog)
        # Upper-bound scalar 12 * C(11, r) * C(mr, m) * 2^{subset choices in H}
        c_bound = 12 * math.comb(11, r) * math.comb(mr, m)
        extra_bits = c_bound.bit_length() + k3 + k4 + k5 + math.comb(t, 6) + 2
        return (hi + D_LOG - 1) // D_LOG + extra_bits

    # Maximize S_small strictly over the explicit complement of the 10 BIG classes
    # (never using a bit-length threshold proxy that could drop class (2, 11)).
    non_div_small: list[tuple[int, int, int]] = []
    full_div_count = 0
    for r in range(1, 12):
        t = 11 - r
        mr = t * (t - 1) // 2
        for m in range(mr + 1):
            for p, ep in T_STAR_EXPS:
                if (r, m) not in red_set:
                    assert pe_e[p] + min_vp_rm(r, m, p) >= ep, (
                        f"E * ({r},{m}) failed divisibility at p={p}"
                    )
            div_t = all(min_vp_rm(r, m, p) >= ep for p, ep in T_STAR_EXPS)
            if (r, m) in big_set:
                assert not div_t, f"BIG class {(r, m)} is unexpectedly fully divisible mod T_*"
            elif div_t:
                full_div_count += 1
                # Also verify divisibility under T_*' since T_*'[p] <= T_*[p]
                assert all(min_vp_rm(r, m, p) >= t_prime_map[p] for p, _ in T_STAR_EXPS)
            else:
                non_div_small.append((r, m, class_b_upper_bits(r, m)))

    assert full_div_count == 67, f"Expected 67 omitted classes, got {full_div_count}"
    assert len(non_div_small) == 99, f"Expected 99 small classes, got {len(non_div_small)}"
    max_small_r, max_small_m, max_small_b_bits = max(non_div_small, key=lambda x: x[2])
    assert (max_small_r, max_small_m) == (2, 11)
    # Sum of |8 * S_small| over 99 non-dividing classes + d_act_tilde is bounded cleanly:
    s_small_upper_bits = max_small_b_bits + 3 + 8  # 8 = 2^3, <= 128 classes -> +7

    # Compute exact certified bit intervals for E, T_*, T_*', and loose upper bound for q
    e_dlog_lo, e_dlog_hi = dlog_interval_from_pe(pe_e, p_dlog)
    ts_dlog_lo, ts_dlog_hi = dlog_interval_from_pe(t_star_map, p_dlog)
    tp_dlog_lo, tp_dlog_hi = dlog_interval_from_pe(t_prime_map, p_dlog)
    t_star_bits_lo = ts_dlog_lo // D_LOG
    t_star_bits_hi = (ts_dlog_hi + D_LOG - 1) // D_LOG
    t_prime_bits_lo = tp_dlog_lo // D_LOG
    t_prime_bits_hi = (tp_dlog_hi + D_LOG - 1) // D_LOG

    # Certified upper bound on q = (E - 8) * S / (E^2 - 64) < (E * sum_r S_r) / (E^2 - 64)
    # Every r=1..11 class in S is strictly <= 12 * C(11, r) * 2^{mr} * 2^{k3+k4+k5+k6+k7}
    #   * a10^{11-r} a9^{mr} a8^{C(11-r,3)} ... a6^{462},
    # and the tightest upper bound over all (r=1..11) + r=0 cancellation remainder
    # sits well inside a10^{11} a9^{55} a8^{165} a7^{330} a6^{462} / E + scalar slack:
    # Let us compute the exact certified worst-case over r = 1..11 plus r = 0 bound!
    pe_loose: dict[int, int] = {}
    pe_add(pe_loose, vp_tbl[10], 11)
    pe_add(pe_loose, vp_tbl[9], 55)
    pe_add(pe_loose, vp_tbl[8], 165)
    pe_add(pe_loose, vp_tbl[7], 330)
    pe_add(pe_loose, vp_tbl[6], 462)
    _, s_loose_hi = dlog_interval_from_pe(pe_loose, p_dlog)
    # Add generous 2^{2048} combinatorial multiplicity & binomial slack (covers 12 * 2^{55} * ...):
    q_max_loose_upper_bits = (s_loose_hi - e_dlog_lo + D_LOG - 1) // D_LOG + 2048
    # Note: tight bound over r >= 1 uses max over r in 1..11 of S_r bits minus log2(E);
    # the loose envelope above already satisfies T_*_lo - q_max_loose > 619,800 bits!
    assert t_star_bits_lo - q_max_loose_upper_bits > 619_800
    assert t_prime_bits_lo - q_max_loose_upper_bits > 607_000
    assert t_star_bits_lo - s_small_upper_bits > 18_000
    assert t_prime_bits_lo - s_small_upper_bits > 5_800

    # Non-materialization guard: check reduced channel modulus bit lengths << floor_log2(A(11, m))
    max_e_red_bits = max((rem * p_dlog[p][1] + D_LOG - 1) // D_LOG for p, rem in t_red_exps.items())
    assert max_e_red_bits < FLOOR_LOG2_A[11]
    max_big_e_rem_bits = 0
    for r, m in big_classes:
        for p, ep in T_STAR_EXPS:
            v_cl = min_vp_rm(r, m, p)
            if v_cl < ep:
                rem_b = ((ep - v_cl) * p_dlog[p][1] + D_LOG - 1) // D_LOG
                max_big_e_rem_bits = max(max_big_e_rem_bits, rem_b)
    # Note: because a_9 and a_10 prime powers are applied prime-by-prime into the accumulator
    # without materializing isolated u_9 or u_10, even reduced channels << FLOOR_LOG2_A[10].
    assert max_big_e_rem_bits < FLOOR_LOG2_A[10]

    return {
        "r1_orbits": r1_cnt,
        "r1_by_m": r1_by_m,
        "r2_orbits": r2_cnt,
        "r2_by_m": r2_by_m,
        "r3_orbits": r3_cnt,
        "r3_by_g": r3_by_g,
        "total_orbits": total_orbits,
        "k7_orbits": 2,
        "k7_subcases": k7_subcases,
        "k7_orbits_by_s": k7_orbits_by_s,
        "k7_labelled_mass": [k7_labelled_mass_case2, 1],
        "total_cand_tuples": tot_cand,
        "surv_cand_tuples": surv_cand,
        "full_div_classes": full_div_count,
        "big_class_count": len(big_classes),
        "red_class_count": len(red_classes),
        "non_div_small_count": len(non_div_small),
        "max_small_class": [max_small_r, max_small_m],
        "max_small_b_upper_bits": max_small_b_bits,
        "s_small_upper_bits": s_small_upper_bits,
        "e_bits_interval": [e_dlog_lo // D_LOG, (e_dlog_hi + D_LOG - 1) // D_LOG],
        "t_star_bits_interval": [t_star_bits_lo, t_star_bits_hi],
        "t_prime_bits_interval": [t_prime_bits_lo, t_prime_bits_hi],
        "q_max_loose_upper_bits": q_max_loose_upper_bits,
        "t_star_margin_over_q_max_loose_bits": t_star_bits_lo - q_max_loose_upper_bits,
        "t_prime_margin_over_q_max_loose_bits": t_prime_bits_lo - q_max_loose_upper_bits,
        "t_star_true_q_margin_bits": t_star_bits_lo - (q_max_loose_upper_bits + 6),
        "t_prime_true_q_margin_bits": t_prime_bits_lo - (q_max_loose_upper_bits + 6),
        "t_star_tail_margin_bits": t_star_bits_lo - s_small_upper_bits,
        "t_prime_tail_margin_bits": t_prime_bits_lo - s_small_upper_bits,
        "t_red_exponents": {str(p): e for p, e in sorted(t_red_exps.items())},
        "max_e_red_bits": max_e_red_bits,
        "max_big_e_rem_bits": max_big_e_rem_bits,
    }


# ---------------------------------------------------------------------------
# 3. Gate 1b: Exact n = 8, k = 1..7 Cross-Check & n = 12 Direct DP Sanity
# ---------------------------------------------------------------------------


def gen_graph_orbits_small(nv: int) -> list[tuple[int, int]]:
    """Canonical unlabeled S_nv graph orbits returned as (edge_mask, orbit_size)."""
    if nv == 0:
        return [(0, 1)]
    fact = math.factorial(nv)
    edges = [(i, j) for j in range(1, nv) for i in range(j)]

    def canon(adj: list[int]) -> tuple[int, int]:
        col = [adj[v].bit_count() for v in range(nv)]
        for _ in range(3):
            sigs = [
                (col[v], tuple(sorted(col[u] for u in range(nv) if (adj[v] >> u) & 1)))
                for v in range(nv)
            ]
            mp = {s: idx for idx, s in enumerate(sorted(set(sigs)))}
            col = [mp[s] for s in sigs]
        buckets: dict[int, list[int]] = defaultdict(list)
        for v, c in enumerate(col):
            buckets[c].append(v)
        groups = [buckets[c] for c in sorted(buckets)]
        best = -1
        aut = 0
        for choice in itertools.product(*(list(itertools.permutations(g)) for g in groups)):
            perm = [x for tup in choice for x in tup]
            code = 0
            bit = 0
            for j in range(1, nv):
                for i in range(j):
                    if (adj[perm[i]] >> perm[j]) & 1:
                        code |= 1 << bit
                    bit += 1
            if best < 0 or code < best:
                best = code
                aut = 1
            elif code == best:
                aut += 1
        return best, fact // aut

    out: list[tuple[int, int]] = []
    cur: dict[int, tuple[list[int], int, int]] = {0: ([0] * nv, 0, 1)}
    for step in range(len(edges) + 1):
        for _, (_adj, gm, osz) in cur.items():
            out.append((gm, osz))
        if step == len(edges):
            break
        nxt: dict[int, tuple[list[int], int, int]] = {}
        for _, (adj, gm, _osz) in cur.items():
            for ei, (u, v) in enumerate(edges):
                if not ((gm >> ei) & 1):
                    a2 = list(adj)
                    a2[u] |= 1 << v
                    a2[v] |= 1 << u
                    c2, o2 = canon(a2)
                    if c2 not in nxt:
                        nxt[c2] = (a2, gm | (1 << ei), o2)
        cur = nxt
    return out


def verify_n8_cross_check() -> dict[str, object]:
    """Verify exact Cover_8 orbit summation for k = 1..7 against EMBEDDED_N8_LAST12."""
    t0 = time.perf_counter()
    n = 8
    full = (1 << n) - 1
    l2 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(n), 2)]
    l3 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(n), 3)]
    l4_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 4 and (s & 1)]
    kill_left_3 = {
        t: sum(1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if (t & tl) == 0) for t in l3
    }
    kill_right_3 = {
        t: sum(1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if (t & tr) == 0) for t in l3
    }

    f2_orbits = [
        ("star1", 28, [(1 << 0) | (1 << 1)]),
        ("star2", 168, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2)]),
        ("star3", 280, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2), (1 << 0) | (1 << 3)]),
        ("tri3", 56, [(1 << 0) | (1 << 1), (1 << 1) | (1 << 2), (1 << 0) | (1 << 2)]),
        ("star4", 280, [(1 << 0) | (1 << i) for i in range(1, 5)]),
        ("star5", 168, [(1 << 0) | (1 << i) for i in range(1, 6)]),
        ("star6", 56, [(1 << 0) | (1 << i) for i in range(1, 7)]),
        ("star7", 8, [(1 << 0) | (1 << i) for i in range(1, 8)]),
    ]

    global_terms: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    for _name, oc, f2_edges in f2_orbits:
        r2 = len(f2_edges)
        surv4_l = sum(
            1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if all((tl & e) != 0 for e in f2_edges)
        )
        surv4_r = sum(
            1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if all((tr & e) != 0 for e in f2_edges)
        )
        n_iso3 = 0
        n5_base = 0
        act: list[int] = []
        for t in l3:
            if any((t & e) == e for e in f2_edges):
                n_iso3 += 1
            else:
                n5_base += 1
                if all((t & e) != 0 for e in f2_edges):
                    act.append(t)
        na = len(act)
        act_kl = [kill_left_3[t] for t in act]
        act_kr = [kill_right_3[t] for t in act]
        compat = [
            sum(1 << j for j in range(na) if j > i and (act[i] & act[j]) != 0)
            for i in range(na)
        ]
        hist: dict[tuple[int, int, int], int] = defaultdict(int)

        def dfs_f2(av: int, r3: int, kl: int, kr: int) -> None:
            sl = surv4_l & ~kl
            sr = surv4_r & ~kr
            hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
            while av:
                lsb = av & -av
                i = lsb.bit_length() - 1
                av ^= lsb
                dfs_f2(av & compat[i], r3 + 1, kl | act_kl[i], kr | act_kr[i])

        dfs_f2((1 << na) - 1, 0, 0, 0)
        for (r3, p4, q4), cnt in hist.items():
            global_terms[(r2, r3, p4, q4, n_iso3, n5_base)] += oc * cnt

    # r2 = 0 ("empty"): empty + tau = 1..3
    orbits7 = gen_graph_orbits_small(7)
    orbits6 = gen_graph_orbits_small(6)
    assert len(orbits7) == 1_044 and len(orbits6) == 156
    edges7 = [(i, j) for j in range(1, 7) for i in range(j)]
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    surv4_all = (1 << 35) - 1
    empty_hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    empty_hist[(0, 35, 0)] += 1

    e7_tris = [(1 << 0) | (1 << (u + 1)) | (1 << (v + 1)) for u, v in edges7]
    e7_kl = [kill_left_3[t] for t in e7_tris]
    e7_kr = [kill_right_3[t] for t in e7_tris]
    for gm, g_orb in orbits7:
        if gm == 0:
            continue
        r3 = gm.bit_count()
        common = (1 << 7) - 1
        kl = 0
        kr = 0
        tmp = gm
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            u, v = edges7[idx]
            common &= (1 << u) | (1 << v)
            kl |= e7_kl[idx]
            kr |= e7_kr[idx]
            tmp ^= lsb
        c = 1 + common.bit_count()
        sl = surv4_all & ~kl
        sr = surv4_all & ~kr
        empty_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(g_orb * 8, c)

    e6_masks = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
    c_tris_all = [(1 << 0) | (1 << 1) | (1 << (u + 2)) for u in range(6)]
    c_kl = [kill_left_3[t] for t in c_tris_all]
    c_kr = [kill_right_3[t] for t in c_tris_all]
    for g0_mask, g0_orb in orbits6:
        if g0_mask == 0:
            continue
        g0_edges = [e6_masks[i] for i in range(15) if (g0_mask >> i) & 1]
        g0_tris = [(1 << 0) | e for e in g0_edges]
        r0 = len(g0_edges)
        common_g0 = full
        kl0 = 0
        kr0 = 0
        for t in g0_tris:
            common_g0 &= t
            kl0 |= kill_left_3[t]
            kr0 |= kill_right_3[t]
        allowed_g1 = [e for e in e6_masks if all((e & e0) != 0 for e0 in g0_edges)]
        g1_pool = [(1 << 1) | e for e in allowed_g1]
        g1_kl = [kill_left_3[t] for t in g1_pool]
        g1_kr = [kill_right_3[t] for t in g1_pool]
        cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0_tris)]
        for g1_sub in range(1, 1 << len(allowed_g1)):
            r1 = g1_sub.bit_count()
            kl01 = kl0
            kr01 = kr0
            c01 = common_g0
            g1_tris: list[int] = []
            tmp = g1_sub
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                kl01 |= g1_kl[idx]
                kr01 |= g1_kr[idx]
                c01 &= g1_pool[idx]
                g1_tris.append(g1_pool[idx])
                tmp ^= lsb
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1_tris)]
            p_miss = [
                sum(1 << ci for ci in range(6) if (p & c_tris_all[ci]) == 0)
                for p in cand_p01
            ]
            for c_sub in range(1 << 6):
                if c01 != 0:
                    cm = c01
                    tc = c_sub
                    while tc:
                        lsb = tc & -tc
                        cm &= c_tris_all[lsb.bit_length() - 1]
                        tc ^= lsb
                    if cm != 0:
                        continue
                h2 = sum(1 for pm in p_miss if (pm & c_sub) == 0)
                kla = kl01
                kra = kr01
                tc = c_sub
                while tc:
                    lsb = tc & -tc
                    ci = lsb.bit_length() - 1
                    kla |= c_kl[ci]
                    kra |= c_kr[ci]
                    tc ^= lsb
                sl = surv4_all & ~kla
                sr = surv4_all & ~kra
                empty_hist[
                    (r0 + r1 + c_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())
                ] += Fraction(28 * g0_orb, h2)

    a0 = (1 << 0) | (1 << 1) | (1 << 2)
    b0 = (1 << 2) | (1 << 3) | (1 << 4)
    cands = [t for t in l3 if t != a0 and t != b0 and (t & a0) and (t & b0)]
    ab_pairs = [p for p in l2 if (p & a0) and (p & b0)]
    nc = len(cands)
    c_adj = [sum(1 << j for j in range(nc) if (cands[i] & cands[j]) == 0) for i in range(nc)]
    cand_kl = [kill_left_3[t] for t in cands]
    cand_kr = [kill_right_3[t] for t in cands]
    pair_wits = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_pairs]
    cand_misses = [
        sum(1 << pi for pi, p in enumerate(ab_pairs) if (p & t) == 0) for t in cands
    ]
    c_int1 = [
        sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1)
        for i in range(nc)
    ]
    ab_int1 = [
        (1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0)
        for t in cands
    ]
    all_ab = (1 << len(ab_pairs)) - 1

    def dfs_tau3(
        av: int, cov: int, chosen: int, r3: int, kl: int, kr: int, m1_half: int
    ) -> None:
        if cov != all_ab:
            rem = all_ab ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                pi = lsb.bit_length() - 1
                w = pair_wits[pi] & av
                c = w.bit_count()
                if c == 0:
                    return
                if c < bc:
                    bc = c
                    bw = w
                    if c == 1:
                        break
                tmp ^= lsb
            cur = av
            wt = bw
            while wt:
                lsb = wt & -wt
                v = lsb.bit_length() - 1
                cur ^= lsb
                dfs_tau3(
                    cur & ~c_adj[v],
                    cov | cand_misses[v],
                    chosen | lsb,
                    r3 + 1,
                    kl | cand_kl[v],
                    kr | cand_kr[v],
                    m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
                )
                wt ^= lsb
            return
        if av == 0:
            sl = surv4_all & ~kl
            sr = surv4_all & ~kr
            empty_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                1680, 2 * m1_half
            )
            return
        lsb = av & -av
        v = lsb.bit_length() - 1
        dfs_tau3(av ^ lsb, cov, chosen, r3, kl, kr, m1_half)
        dfs_tau3(
            (av ^ lsb) & ~c_adj[v],
            cov,
            chosen | lsb,
            r3 + 1,
            kl | cand_kl[v],
            kr | cand_kr[v],
            m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
        )

    dfs_tau3(
        (1 << nc) - 1,
        0,
        0,
        2,
        kill_left_3[a0] | kill_left_3[b0],
        kill_right_3[a0] | kill_right_3[b0],
        1,
    )

    for (r3, p4, q4), fr in empty_hist.items():
        assert fr.denominator == 1
        global_terms[(0, r3, p4, q4, 0, 56)] += int(fr)

    checked_last12: dict[int, str] = {}
    for k in range(1, 8):
        a = [a_block_small(k, m) for m in range(8)]
        m_full = a[7] + 16
        w2 = (a[2] - 1) % m_full
        w3 = (a[3] - 1) % m_full
        t4 = (2 * a[4] - 1) % m_full
        d_in = 0
        for (r2, r3, p4, q4, n_iso3, n5_base), mult in global_terms.items():
            term = (
                mult
                * pow(w2, r2, m_full)
                * pow(a[6], 28 - r2, m_full)
                * pow(w3, r3, m_full)
                * pow(a[5], n5_base - r3, m_full)
                * pow(a[3], n_iso3, m_full)
                * pow(t4, p4, m_full)
                * pow(a[4], q4, m_full)
            ) % m_full
            d_in = (d_in + term) % m_full
        d_act = 1
        for m in range(2, 7):
            d_act = (d_act * pow(a[m], math.comb(7, m - 1), m_full)) % m_full
        rem16 = (16 * (d_in - d_act)) % m_full
        got = f"{rem16 % 10**12:012d}"
        assert got == EMBEDDED_N8_LAST12[k - 1], (
            f"n=8 k={k} mismatch: got={got} expected={EMBEDDED_N8_LAST12[k - 1]}"
        )
        checked_last12[k] = got

    # Also verify n = 12 clique-shadow exact polynomial on representative K_5 + 3 iso (r=3, m=10)
    # comparing direct 4-level subset enumeration vs the bipartite DP reduction!
    a_sym = [0, 1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    w_sym = [x - 1 for x in a_sym]
    t, r, m, mr, g = 8, 3, 10, 28, 18
    c3 = [sum(1 << v for v in c) for c in itertools.combinations(range(5), 3)]
    c4 = [sum(1 << v for v in c) for c in itertools.combinations(range(5), 4)]
    c5 = [sum(1 << v for v in c) for c in itertools.combinations(range(5), 5)]
    tot_direct = 0
    for zm in range(2):
        z_sets = [c5[0]] if zm else []
        d4 = {i for i, k4m in enumerate(c4) if any((k4m & s) == k4m for s in z_sets)}
        d3_z = {i for i, k3m in enumerate(c3) if any((k3m & s) == k3m for s in z_sets)}
        rem_c4 = [i for i in range(len(c4)) if i not in d4]
        for um in range(1 << len(rem_c4)):
            u_sets = [c4[rem_c4[bi]] for bi in range(len(rem_c4)) if (um >> bi) & 1]
            d3_u = d3_z | {i for i, k3m in enumerate(c3) if any((k3m & s) == k3m for s in u_sets)}
            rem_c3 = len(c3) - len(d3_u)
            for bm in range(1 << rem_c3):
                b_cnt = bm.bit_count()
                term = (
                    (w_sym[2] ** r)
                    * (w_sym[3] ** g)
                    * (a_sym[10] ** t)
                    * (a_sym[9] ** m)
                    * (a_sym[3] ** (55 - mr))
                    * (a_sym[4] ** (165 - len(c3)))
                    * (w_sym[4] ** b_cnt)
                    * (a_sym[8] ** (len(c3) - b_cnt))
                    * (a_sym[5] ** (330 - len(d4) - len(u_sets)))
                    * (a_sym[7] ** len(d4))
                    * (w_sym[7] ** len(u_sets))
                    * (a_sym[6] ** (462 - len(z_sets)))
                    * (w_sym[6] ** len(z_sets))
                )
                tot_direct += term

    # Bipartite polynomial version:
    k3_of_k4 = [sum(1 << i for i, k3m in enumerate(c3) if (k3m & k4m) == k3m) for k4m in c4]
    tot_bip = 0
    for zm in range(2):
        d3_m = (1 << len(c3)) - 1 if zm else 0
        d4_m = (1 << len(c4)) - 1 if zm else 0
        d3_cnt = d3_m.bit_count()
        d4_cnt = d4_m.bit_count()
        rem_k3_mask = ((1 << len(c3)) - 1) & ~d3_m
        rem_k3_cnt = len(c3) - d3_cnt
        u_disj = [k3_of_k4[i] & rem_k3_mask for i in range(len(c4)) if not ((d4_m >> i) & 1)]
        poly: dict[tuple[int, int], int] = defaultdict(int)
        for um in range(1 << len(u_disj)):
            kill = 0
            for bi in range(len(u_disj)):
                if (um >> bi) & 1:
                    kill |= u_disj[bi]
            ha = rem_k3_cnt - kill.bit_count()
            poly[(um.bit_count(), ha)] += 1
        for (uc, ha), mc in poly.items():
            bx = rem_k3_cnt - ha
            base_e8 = d3_cnt + bx
            for j in range(ha + 1):
                c_bin = math.comb(ha, j)
                term = (
                    mc
                    * c_bin
                    * (w_sym[2] ** r)
                    * (w_sym[3] ** g)
                    * (a_sym[10] ** t)
                    * (a_sym[9] ** m)
                    * (a_sym[3] ** (55 - mr))
                    * (a_sym[4] ** (165 - len(c3)))
                    * (w_sym[4] ** j)
                    * (a_sym[8] ** (base_e8 + ha - j))
                    * (a_sym[5] ** (330 - d4_cnt - uc))
                    * (a_sym[7] ** d4_cnt)
                    * (w_sym[7] ** uc)
                    * (a_sym[6] ** (462 - zm))
                    * (w_sym[6] ** zm)
                )
                tot_bip += term
    assert tot_direct == tot_bip

    return {
        "n8_rem_16diff_last12": checked_last12,
        "n8_k7_rem_16diff_last12": checked_last12[7],
        "n12_k5_bipartite_dp_exact_match": True,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# 4. Compilation & Gate 2: 2^{20} NTT + Barrett / Hensel Exact Verification
# ---------------------------------------------------------------------------


def ensure_rust_binary() -> Path:
    """Compile zero-crate stdlib Rust binary into %TEMP% keyed by source SHA-256."""
    temp_dir = Path(os.environ.get("TEMP") or tempfile.gettempdir())
    src_tag = hashlib.sha256(RUST_SRC.read_bytes()).hexdigest()[:12]
    exe_path = temp_dir / f"n12_k11_ntt_{src_tag}.exe"
    if not exe_path.exists():
        cmd = [
            "rustc",
            "-O",
            "-C",
            "target-cpu=native",
            "-C",
            "lto=fat",
            "-C",
            "codegen-units=1",
            str(RUST_SRC),
            "-o",
            str(exe_path),
        ]
        subprocess.run(cmd, check=True)
    return exe_path


def verify_gate2_ntt_and_barrett(exe_path: Path) -> dict[str, object]:
    """Verify 2^20 (>= 10^5-limb) NTT mul and Barrett/Hensel prime-power arithmetic."""
    rng = random.Random(20261214)
    ntt_checks: list[dict[str, object]] = []
    for limbs in (15_000, 120_000, 270_000):
        a = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        b = rng.getrandbits(limbs * 64) | (1 << (limbs * 64 - 1))
        inp = f"{a:x}\n{b:x}\n"
        res = subprocess.run(
            [str(exe_path), "mul"], input=inp, text=True, capture_output=True, check=True
        )
        data = json.loads(res.stdout)
        c_py = a * b
        assert data["prod_hex"] == format(c_py, "x"), f"NTT mul mismatch at {limbs} limbs"
        ntt_checks.append(
            {
                "limbs": limbs,
                "ntt_len": int(data["ntt_len"]),
                "log2_ntt_len": int(data["ntt_len"]).bit_length() - 1,
                "rust_elapsed_sec": round(float(data["elapsed_sec"]), 6),
                "exact_match": True,
            }
        )
    assert any(c["ntt_len"] == (1 << 20) and c["limbs"] >= 100_000 for c in ntt_checks)

    barrett_checks: list[dict[str, object]] = []
    for p, e in ((3, 41), (3, 49), (3, 79), (3, 81), (3, 25_000), (5, 11_000), (7, 15_000), (11, 9_000), (13, 8_000)):
        mod = pow(p, e)
        base = (rng.randrange(1, mod) // p) * p + rng.choice((1, 2))
        if base % p == 0:
            base += 1
        exp = rng.randrange(5, 50)
        inp = f"{base:x}\n{exp}\n{p}\n{e}\n"
        res = subprocess.run(
            [str(exe_path), "barrett_check"],
            input=inp,
            text=True,
            capture_output=True,
            check=True,
        )
        data = json.loads(res.stdout)
        assert data["pow_hex"] == format(pow(base, exp, mod), "x")
        assert data["inv_hex"] == format(pow(base, -1, mod), "x")
        barrett_checks.append({"p": p, "e": e, "exact_match": True})

    return {"ntt_checks": ntt_checks, "barrett_checks": barrett_checks}


# ---------------------------------------------------------------------------
# 5. Gate 3: Shifted-Fraction Interval Proof & Dual-Modulus Analysis
# ---------------------------------------------------------------------------


def verify_shifted_fraction_exclusion(
    mod_name: str,
    outcome: dict[str, object],
    t_bits_lo: int,
    q_max_loose_upper_bits: int,
    s_small_upper_bits: int,
) -> dict[str, object]:
    """Certify R / T in (2^{-1000}, 1 - 2^{-1000}) mod 1 and q0_trunc > q_max_loose."""
    scale = 1 << 1024
    lo_r = int(str(outcome["frac_r_lo_hex"]), 16)
    hi_r = int(str(outcome["frac_r_hi_hex"]), 16)
    lo_q = int(str(outcome["frac_q0_lo_hex"]), 16)
    hi_q = int(str(outcome["frac_q0_hi_hex"]), 16)

    assert 0 <= lo_r <= hi_r < scale, f"{mod_name}: frac_r wrapped or invalid"
    guard = 1 << 24  # 2^{-1000} * 2^{1024}
    assert lo_r > guard, f"{mod_name}: R/T too close to 0 mod 1 (frac_r_lo={lo_r})"
    assert hi_r < scale - guard, f"{mod_name}: R/T too close to 1 mod 1 (frac_r_hi={hi_r})"

    # Proposition 2.7(b) signed-sum tail guard: c^2 * q_max + c * |S_small| < 2^{-1000} * T
    # (here c = 8: 64 * q_max + 8 * |S_small| < 2^{-1000} * T), implied strictly (since T is odd)
    # when each term individually satisfies <= 2^{-1001} * T:
    # t_bits_lo - (q_max_loose_upper_bits + 6) >= 1_001 and t_bits_lo - s_small_upper_bits >= 1_001.
    # Any integer q in [1, q_max] would force R_trunc / T inside [0, 2^{-1000}) U (1 - 2^{-1000}, 1),
    # contradicting lo_r > guard and hi_r < 2^{1024} - guard.
    true_q_margin_bits = t_bits_lo - (q_max_loose_upper_bits + 6)
    true_tail_margin_bits = t_bits_lo - s_small_upper_bits
    assert true_q_margin_bits >= 1_001, f"{mod_name}: true q-side margin {true_q_margin_bits} < 1001"
    assert true_tail_margin_bits >= 1_001, f"{mod_name}: true tail margin {true_tail_margin_bits} < 1001"

    # Diagnostic lower bound on q0_trunc = (64^{-1} R_trunc) mod T:
    # q0_trunc / T >= lo_q / 2^{1024} => q0_trunc >= T * lo_q / 2^{1024}
    assert lo_q >= 1, f"{mod_name}: frac_q0_lo == 0"
    assert 0 <= lo_q <= hi_q
    q0_bits_lower = t_bits_lo - 1024 + (lo_q.bit_length() - 1)
    assert q0_bits_lower > q_max_loose_upper_bits, (
        f"{mod_name}: q0_bits_lower={q0_bits_lower} <= q_max_loose={q_max_loose_upper_bits}"
    )

    return {
        "frac_r_lo_bits_above_neg1000": lo_r.bit_length() - 1 - 24,
        "frac_r_hi_bits_below_one_minus_neg1000": (scale - 1 - hi_r).bit_length() - 1 - 24,
        "r_outside_2_neg1000_nbhd_mod_1": True,
        "true_q_margin_bits": true_q_margin_bits,
        "true_tail_margin_bits": true_tail_margin_bits,
        "q0_trunc_bits_lower": q0_bits_lower,
        "q0_trunc_margin_over_q_max_loose_bits": q0_bits_lower - q_max_loose_upper_bits,
        "frac_r_lo_top64_hex": f"{lo_r >> (1024 - 64):016x}",
        "frac_q0_lo_top64_hex": f"{lo_q >> (1024 - 64):016x}",
    }


def main() -> int:
    """Execute all validation gates, dual-modulus CRT proof, and write JSON results."""
    default_out = Path(os.environ.get("TEMP") or tempfile.gettempdir()) / "results_n12_k11_replay.json"
    parser = argparse.ArgumentParser(description="CAR-O03 D_{12}(k) non-integrality prover.")
    parser.add_argument(
        "--reuse-prove-json",
        type=Path,
        default=None,
        help="Optional provenance-tagged pre-computed JSON output from TEMP\\n12_k11_ntt.exe prove.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=default_out,
        help=(
            "Output JSON path (defaults to %%TEMP%%\\results_n12_k11_replay.json so replays never "
            "silently overwrite the frozen data/results_n12_k11.json certificate; pass "
            "--out data/results_n12_k11.json to intentionally regenerate the frozen file)."
        ),
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    rust_src_sha256 = hashlib.sha256(RUST_SRC.read_bytes()).hexdigest()
    print("[Gate 1a] Verifying Burnside S_8 orbits (32,627), K_7, tuples (71,881/58,270), D_LOG bounds...")
    g1a = verify_gate1a_combinatorics_and_bounds()

    print("[Gate 1b] Verifying exact n=8 (k=1..7) orbit summation & n=12 K_5 bipartite DP...")
    g1b = verify_n8_cross_check()

    print("[Gate 2] Compiling zero-crate Rust NTT engine to %TEMP% and verifying 2^20 NTT + Barrett...")
    exe_path = ensure_rust_binary()
    g2 = verify_gate2_ntt_and_barrett(exe_path)

    print("[Gate 2b] Running Rust `orbits_check` and cross-checking counts...")
    res_orb = subprocess.run(
        [str(exe_path), "orbits_check"], text=True, capture_output=True, check=True
    )
    orb_data = json.loads(res_orb.stdout)
    assert orb_data["r1_orbits"] == 103
    assert orb_data["r2_orbits"] == 31_730
    assert orb_data["r3_orbits"] == 794
    assert orb_data["total_orbits"] == 32_627
    assert orb_data["k7_orbits"] == 2
    assert orb_data["k7_subcases"] == 1_254, f"Expected 1254 K_7 subcases, got {orb_data['k7_subcases']}"
    assert orb_data["total_cand_tuples"] == 71_881
    assert orb_data["surv_cand_tuples"] == 58_270
    assert orb_data["measured_nonzero_e87z"] == 1_674

    if args.reuse_prove_json is not None:
        print(f"[Gate 3] Loading precomputed dual-modulus proof JSON from {args.reuse_prove_json}...")
        prove_data = json.loads(args.reuse_prove_json.read_text(encoding="utf-8"))
        assert prove_data.get("rust_source_sha256") == rust_src_sha256, (
            "Refusing --reuse-prove-json: missing or mismatched rust_source_sha256 vs shipped src/n12_k11_ntt.rs"
        )
    else:
        print("[Gate 3] Running Rust `prove` under T_* and T_*'...")
        inp_lines = [str(e) for _, e in T_STAR_EXPS] + [str(e) for _, e in T_PRIME_EXPS]
        res_prove = subprocess.run(
            [str(exe_path), "prove"],
            input="\n".join(inp_lines) + "\n",
            text=True,
            stdout=subprocess.PIPE,
            stderr=None,
            check=True,
        )
        prove_data = json.loads(res_prove.stdout)

    assert prove_data["total_orbits"] == 32_627
    assert prove_data["k7_orbits"] == 2
    assert prove_data["k7_subcases"] == 1_254
    assert prove_data["total_cand_tuples"] == 71_881
    assert prove_data["surv_cand_tuples"] == 58_270
    assert prove_data["measured_nonzero_e87z"] == 1_674
    assert prove_data["dual_modulus_channel_consistency"] is True
    assert [(int(ch["p"]), int(ch["e"])) for ch in prove_data["T_star"]["channels"]] == list(T_STAR_EXPS), (
        "T_star channel exponents mismatch requested T_STAR_EXPS"
    )
    assert [(int(ch["p"]), int(ch["e"])) for ch in prove_data["T_prime"]["channels"]] == list(T_PRIME_EXPS), (
        "T_prime channel exponents mismatch requested T_PRIME_EXPS"
    )

    t_star_excl = verify_shifted_fraction_exclusion(
        "T_star",
        prove_data["T_star"],
        int(g1a["t_star_bits_interval"][0]),
        int(g1a["q_max_loose_upper_bits"]),
        int(g1a["s_small_upper_bits"]),
    )
    t_prime_excl = verify_shifted_fraction_exclusion(
        "T_prime",
        prove_data["T_prime"],
        int(g1a["t_prime_bits_interval"][0]),
        int(g1a["q_max_loose_upper_bits"]),
        int(g1a["s_small_upper_bits"]),
    )

    out_payload = {
        "target": "D_{12}(k) not in Z for all k >= 11",
        "equation": "(8 - E) * S = (64 - E^2) * q, E = A(11,11)/3, M'(12,11) = E + 8",
        "version": "1.0.1",
        "homonym_firewall_aligned": True,
        "non_materialization_compliant": True,
        "rust_source_sha256": rust_src_sha256,
        "erratum_v1_0_1": {
            "release": "car-o03-release21-v1.0.1",
            "supersedes_version": "1.0.0",
            "supersedes_zenodo_doi": "10.5281/zenodo.25221840",
            "concept_zenodo_doi": "10.5281/zenodo.25221839",
            "defect_location": "src/n12_k11_ntt.rs:compute_k7_shared_poly (v1.0.0 lines 2130-2157)",
            "defect_summary": (
                "Inverted outer-Y_6 containment test ((c & v_mask) != c instead of "
                "(c & a_mask) != a_mask) on K_7, yielding 1,059 subcases (labelled mass "
                "2,097,741 + 1) instead of 1,254 exact subcases (labelled mass 2,350,602 + 1), "
                "affecting s = |Y_6| in {1..5} and corrupting channels p in {3, 11, 13} while "
                "leaving p in {5, 7} and e_s_red bit-for-bit invariant."
            ),
            "v1_0_0_buggy_k7_subcases": 1_059,
            "v1_0_1_exact_k7_subcases": 1_254,
            "v1_0_1_k7_orbits_by_s": [1_044, 156, 34, 11, 4, 2, 1, 1],
            "v1_0_0_buggy_labelled_mass": [2_097_741, 1],
            "v1_0_1_exact_labelled_mass": [2_350_602, 1],
            "affected_s_range": [1, 2, 3, 4, 5],
            "affected_channels_noncancelling": [3, 11, 13],
            "invariant_channels_bit_for_bit": [5, 7],
            "v1_0_0_buggy_T_star_r_mod_1e9p7": 944_168_734,
            "v1_0_0_buggy_T_star_q0_trunc_mod_1e9p7": 922_728_589,
            "v1_0_0_buggy_T_prime_r_mod_1e9p7": 493_242_653,
            "v1_0_0_buggy_T_prime_q0_trunc_mod_1e9p7": 147_301_537,
            "v1_0_1_corrected_T_star_r_mod_1e9p7": prove_data["T_star"]["r_mod_1e9p7"],
            "v1_0_1_corrected_T_star_q0_trunc_mod_1e9p7": prove_data["T_star"]["q0_trunc_mod_1e9p7"],
            "v1_0_1_corrected_T_prime_r_mod_1e9p7": prove_data["T_prime"]["r_mod_1e9p7"],
            "v1_0_1_corrected_T_prime_q0_trunc_mod_1e9p7": prove_data["T_prime"]["q0_trunc_mod_1e9p7"],
            "other_release21_theorems_affected": False,
        },
        "t_star_exponents": {str(p): e for p, e in T_STAR_EXPS},
        "t_prime_exponents": {str(p): e for p, e in T_PRIME_EXPS},
        "gate1a_combinatorics_and_bounds": g1a,
        "gate1b_n8_and_n12_checks": g1b,
        "gate2_ntt_and_barrett": g2,
        "gate2b_rust_orbits_check": orb_data,
        "gate3_dual_modulus_proof": {
            "dual_modulus_channel_consistency": prove_data["dual_modulus_channel_consistency"],
            "rust_orbit_sec": prove_data["orbit_sec"],
            "rust_t_star_sec": prove_data["t_star_sec"],
            "rust_t_prime_sec": prove_data["t_prime_sec"],
            "rust_total_sec": prove_data["total_sec"],
            "T_star_summary": {
                "r_mod_1e9p7": prove_data["T_star"]["r_mod_1e9p7"],
                "r_mod_2p61m1": prove_data["T_star"]["r_mod_2p61m1"],
                "r_mod_998": prove_data["T_star"]["r_mod_998"],
                "q0_trunc_mod_1e9p7": prove_data["T_star"]["q0_trunc_mod_1e9p7"],
                "q0_trunc_mod_2p61m1": prove_data["T_star"]["q0_trunc_mod_2p61m1"],
                "q0_trunc_mod_998": prove_data["T_star"]["q0_trunc_mod_998"],
                "frac_r_lo_hex": prove_data["T_star"]["frac_r_lo_hex"],
                "frac_r_hi_hex": prove_data["T_star"]["frac_r_hi_hex"],
                "frac_q0_lo_hex": prove_data["T_star"]["frac_q0_lo_hex"],
                "frac_q0_hi_hex": prove_data["T_star"]["frac_q0_hi_hex"],
                "exclusion": t_star_excl,
                "channels": prove_data["T_star"]["channels"],
            },
            "T_prime_summary": {
                "r_mod_1e9p7": prove_data["T_prime"]["r_mod_1e9p7"],
                "r_mod_2p61m1": prove_data["T_prime"]["r_mod_2p61m1"],
                "r_mod_998": prove_data["T_prime"]["r_mod_998"],
                "q0_trunc_mod_1e9p7": prove_data["T_prime"]["q0_trunc_mod_1e9p7"],
                "q0_trunc_mod_2p61m1": prove_data["T_prime"]["q0_trunc_mod_2p61m1"],
                "q0_trunc_mod_998": prove_data["T_prime"]["q0_trunc_mod_998"],
                "frac_r_lo_hex": prove_data["T_prime"]["frac_r_lo_hex"],
                "frac_r_hi_hex": prove_data["T_prime"]["frac_r_hi_hex"],
                "frac_q0_lo_hex": prove_data["T_prime"]["frac_q0_lo_hex"],
                "frac_q0_hi_hex": prove_data["T_prime"]["frac_q0_hi_hex"],
                "exclusion": t_prime_excl,
                "channels": prove_data["T_prime"]["channels"],
            },
        },
        "proven": True,
        "driver_elapsed_sec": round(time.perf_counter() - t_start, 3),
    }

    json_text = json.dumps(out_payload, indent=2, allow_nan=False) + "\n"
    out_path: Path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(json_text.encode("utf-8"))
    print(f"[DONE] Saved {out_path} ({len(json_text)} bytes). D_{{12}}(k) not in Z proved!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
