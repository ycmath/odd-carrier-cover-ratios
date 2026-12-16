#!/usr/bin/env python3
"""CAR-O03 Frontier Assault on (9, 1) (D_9(1) not in Z).

Pure Python stdlib (int / Fraction / math only; zero floats in exact checks).
Strict adherence to the 28-item Homonym Firewall:
- Always write D_n(k) with parentheses and explicit (k).
- Align (n, k) pairs to O_{k,n}, distinguishing |L(n, k)|, fiber_n(k), |O_{k,n}|.
- Distinguish M(n, k) = A(k, n-1) + 2n and M'(n, k) = M(n, k) / gcd(M(n, k), 2n).
- NEVER materialize exact big-integer a_block(k, m) for m >= 9.

Packaged in src/ (reads/writes relative to ../data/).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.set_int_max_str_digits(2_000_000)

DATA_DIR = Path(__file__).resolve().parents[1] / "data"

EMBEDDED_B_N7 = ("165918", "062918", "073468", "354003", "047176", "056652")
EMBEDDED_N8_LAST12 = (
    "253895255265",
    "048942829322",
    "876808102715",
    "285619575938",
    "872372660902",
    "069907546584",
    "356284777427",
)

# Audited reference residues mod P = M'(9, 1) = 3^{126} + 2
REF_R2_GE2_MOD_P = 418799816488528119240482113465791404609099510847920837411659
REF_R2_1_MOD_P = 44676797146623241568170911776099983884835675738425174807147
REF_G9_R2_GE1_MOD_P = 578853771368211622739171534818274865918487268498034195736309
REF_TAU3_MOD_P = 292969199254060415772244728388698385086922605654465595282710
REF_REM_TARGET_AFTER_TAU3 = 553574695748408575810310702536305019410178529676647845427071
REF_KG94_C0_TO_C8 = [1, 126, 7560, 287700, 7803810, 160753950, 2616523644, 34570138320, 378003718575]


# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Number-Theoretic Primitives
# ---------------------------------------------------------------------------


def stirling2(n: int, b: int) -> int:
    """Exact Stirling number of the second kind S(n, b)."""
    if n == 0 and b == 0:
        return 1
    if n <= 0 or b <= 0 or b > n:
        return 0
    dp = [[0] * (b + 1) for _ in range(n + 1)]
    dp[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, min(i, b) + 1):
            dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    return dp[n][b]


def a_block_small(k: int, m: int) -> int:
    """Exact A(k, m) strictly guarded to m <= 8 (never materializes m >= 9)."""
    assert 0 <= m <= 8, f"Refusing exact a_block materialization for m={m} >= 9"
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans *= (2 * b + 1) ** exp
    return ans


D_LOG_GUARD = 100_000


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    """Exact prime-power factorization {p: exponent} of A(k, m)."""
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


@lru_cache(maxsize=None)
def int_log2_bounds(base: int, d_log: int = D_LOG_GUARD) -> tuple[int, int]:
    """Return (lo, hi) with 2^lo <= base^{d_log} < 2^hi and hi = lo + 1."""
    b_len = (base ** d_log).bit_length()
    return b_len - 1, b_len


def pe_log2_bounds(pe: dict[int, int], d_log: int = D_LOG_GUARD) -> tuple[int, int]:
    """Pure-integer outward bounds [lo, hi) for d_log * log2(prod p^e)."""
    lo = 0
    hi = 0
    for base, exp in pe.items():
        if exp:
            bl, bh = int_log2_bounds(base, d_log)
            lo += exp * bl
            hi += exp * bh
    return lo, hi


def a_block_log2(k: int, m: int) -> int:
    """Pure-integer lower bound on floor(log2 A(k, m)) without floats or materializing A(k, m)."""
    a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
    return a_lb // D_LOG_GUARD


def a_block_mod(k: int, m: int, mod: int) -> int:
    """Exact A(k, m) mod mod for arbitrary m without materializing large A(k, m)."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG_GUARD) - 1, (
            f"Refusing a_block_mod(k={k}, m={m}) when mod_bits={mod.bit_length()}"
        )
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


def d_act_formula_small(k: int, n: int) -> int:
    """Exact active product d_act(n, k) = prod_{m=2}^{n-2} A(k, m)^{C(n-1, m-1)} for n <= 10."""
    assert n <= 10
    ans = 1
    for m in range(2, n - 1):
        ans *= a_block_small(k, m) ** math.comb(n - 1, m - 1)
    return ans


def reduced_modulus_small(n: int, k: int) -> tuple[int, int, int]:
    """Return (M(n, k), gcd(M(n, k), 2n), M'(n, k)) for n <= 9."""
    assert n <= 9
    ek = a_block_small(k, n - 1)
    m_full = ek + 2 * n
    g = math.gcd(m_full, 2 * n)
    return m_full, g, m_full // g


def vp(x: int, p: int) -> int:
    """Exact p-adic valuation v_p(x) for positive integer x."""
    assert x > 0
    cnt = 0
    while x % p == 0:
        x //= p
        cnt += 1
    return cnt


def ceil_log2_int_ratio(num: int, den: int) -> int:
    """Exact integer bit-length ceil(log2(num / den))."""
    if num <= den:
        return 0
    return ((num - 1) // den).bit_length()


def probe_m_prime_9_1() -> dict[str, object]:
    """Deterministic Pocklington primality proof for P = M'(9, 1) = 3^{126} + 2."""
    t0 = time.perf_counter()
    m_full, g_91, mp_91 = reduced_modulus_small(9, 1)
    assert g_91 == 9
    assert mp_91 == (3**126) + 2
    assert (a_block_mod(1, 8, mp_91) + 18) % mp_91 == 0
    assert mp_91 % 8 == 3

    f_primes = [2, 5, 29, 73, 2857, 16493, 530713, 1180369, 109688713]
    f_part = 1
    for q in f_primes:
        assert q >= 2 and all(q % d != 0 for d in range(2, math.isqrt(q) + 1))
        f_part *= q
    assert (mp_91 - 1) % f_part == 0
    r_cofactor = (mp_91 - 1) // f_part
    assert f_part * f_part > mp_91
    assert math.gcd(f_part, r_cofactor) == 1

    witness = None
    for a in range(2, 50):
        if pow(a, mp_91 - 1, mp_91) != 1:
            continue
        if all(math.gcd(pow(a, (mp_91 - 1) // q, mp_91) - 1, mp_91) == 1 for q in f_primes):
            witness = a
            break
    assert witness == 14

    gcds = [math.gcd(mp_91, a_block_small(1, m) - 1) for m in range(2, 8)]
    assert all(g == 1 for g in gcds)
    a1 = [1, 1] + [a_block_small(1, m) for m in range(2, 8)]
    g9_1 = (a1[7] ** 28) * (a1[6] ** 56) * (a1[5] ** 70)
    assert math.gcd(g9_1, mp_91) == 1

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "M_prime_9_1_digits": len(str(mp_91)),
        "M_prime_9_1_bits": mp_91.bit_length(),
        "M_prime_9_1_mod_8": mp_91 % 8,
        "pocklington_F_primes": f_primes,
        "pocklington_witness": witness,
        "pocklington_prime_verified": True,
        "gcd_G9_Mp91": 1,
    }


# ---------------------------------------------------------------------------
# 2. Exact S_nv Graph Orbit Generator (nv <= 8) with WL-1 Refinement
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def generate_graph_orbits(nv: int, max_edges: int | None = None) -> tuple[tuple[int, int], ...]:
    """Return tuple of (canonical_edge_mask, orbit_size) for S_nv graph orbits."""
    if nv == 8 and max_edges is None:
        all28 = (1 << 28) - 1
        half = generate_graph_orbits(8, max_edges=14)
        full_reps: dict[int, int] = {}
        for gmask, orb in half:
            full_reps[gmask] = orb
            if gmask.bit_count() < 14:
                full_reps[all28 ^ gmask] = orb
        assert len(full_reps) == 12346
        assert sum(full_reps.values()) == (1 << 28)
        return tuple(full_reps.items())
    if nv <= 1:
        return ((0, 1),)
    edges = [(i, j) for j in range(1, nv) for i in range(j)]
    fact_cache = [math.factorial(k) for k in range(nv + 1)]

    def canon_and_aut(n_cur: int, mask: int) -> tuple[int, int]:
        adj = [0] * n_cur
        m_e = n_cur * (n_cur - 1) // 2
        for idx in range(m_e):
            if (mask >> idx) & 1:
                u, v = edges[idx]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        col = [adj[u].bit_count() for u in range(n_cur)]
        for _ in range(3):
            sigs = [
                (col[u], tuple(sorted(col[w] for w in range(n_cur) if (adj[u] >> w) & 1)))
                for u in range(n_cur)
            ]
            uniq = sorted(set(sigs))
            if len(uniq) == n_cur:
                order = sorted(range(n_cur), key=lambda u: sigs[u])
                cur = 0
                idx = 0
                for j in range(1, n_cur):
                    aj = adj[order[j]]
                    for i in range(j):
                        if (aj >> order[i]) & 1:
                            cur |= 1 << idx
                        idx += 1
                return cur, 1
            mp = {s: i for i, s in enumerate(uniq)}
            col = [mp[s] for s in sigs]

        by_c: dict[int, list[int]] = defaultdict(list)
        for u, c in enumerate(col):
            by_c[c].append(u)
        groups = [by_c[c] for c in sorted(by_c)]
        g_perms = [list(itertools.permutations(g)) for g in groups]
        best = -1
        aut = 0
        for ch in itertools.product(*g_perms):
            perm = [v for tup in ch for v in tup]
            cur = 0
            idx = 0
            for j in range(1, n_cur):
                aj = adj[perm[j]]
                for i in range(j):
                    if (aj >> perm[i]) & 1:
                        cur |= 1 << idx
                    idx += 1
            if best == -1 or cur < best:
                best = cur
                aut = 1
            elif cur == best:
                aut += 1
        return best, aut

    cur_reps = {0: 1}
    for n_cur in range(2, nv + 1):
        base = (n_cur - 1) * (n_cur - 2) // 2
        nxt: dict[int, int] = {}
        fact_nc = fact_cache[n_cur]
        for pm in cur_reps:
            pm_edges = pm.bit_count()
            for ext in range(1 << (n_cur - 1)):
                if max_edges is not None and pm_edges + ext.bit_count() > max_edges:
                    continue
                nm = pm | (ext << base)
                can, aut = canon_and_aut(n_cur, nm)
                if can not in nxt:
                    nxt[can] = fact_nc // aut
        cur_reps = nxt

    if max_edges is None:
        expected = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346}
        assert len(cur_reps) == expected[nv], (nv, len(cur_reps))
        assert sum(cur_reps.values()) == (1 << (nv * (nv - 1) // 2))
    return tuple(cur_reps.items())


# ---------------------------------------------------------------------------
# 3. Exact Polynomial, Frontier DP, & Deletion-Contraction Evaluators
# ---------------------------------------------------------------------------


def build_cover_graph(n: int, subsets: list[int]) -> list[int]:
    """Adjacency bitmasks for Cover_n on primal subset masks."""
    full = (1 << n) - 1
    m = len(subsets)
    adj = [0] * m
    for i in range(m):
        si = subsets[i]
        for j in range(i + 1, m):
            if (si | subsets[j]) == full:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def bivariate_indep_poly(adj: list[int], is_type_a: list[bool]) -> dict[tuple[int, int], int]:
    """Exact sum_{I indep} x^{|I cap A|} y^{|I cap B|} via component memoization."""
    m = len(adj)
    visited = [False] * m
    comp_polys: list[dict[tuple[int, int], int]] = []
    for start in range(m):
        if visited[start]:
            continue
        comp: list[int] = []
        stack = [start]
        visited[start] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            nb = adj[u]
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                if not visited[w]:
                    visited[w] = True
                    stack.append(w)
                nb ^= lsb
        c_idx = {v: i for i, v in enumerate(comp)}
        c_m = len(comp)
        c_adj = [0] * c_m
        c_type = [is_type_a[v] for v in comp]
        for i, v in enumerate(comp):
            nb = adj[v]
            nm = 0
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                nm |= 1 << c_idx[w]
                nb ^= lsb
            c_adj[i] = nm

        memo: dict[int, dict[tuple[int, int], int]] = {}

        def solve(rem: int) -> dict[tuple[int, int], int]:
            if rem == 0:
                return {(0, 0): 1}
            cached = memo.get(rem)
            if cached is not None:
                return cached
            best_v = -1
            best_deg = -1
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                deg = (c_adj[v] & rem).bit_count()
                if deg > best_deg:
                    best_deg = deg
                    best_v = v
                tmp ^= lsb
            if best_deg == 0:
                na = 0
                nb_cnt = 0
                tmp = rem
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    if c_type[v]:
                        na += 1
                    else:
                        nb_cnt += 1
                    tmp ^= lsb
                res: dict[tuple[int, int], int] = {}
                for ia in range(na + 1):
                    ca = math.comb(na, ia)
                    for ib in range(nb_cnt + 1):
                        res[(ia, ib)] = ca * math.comb(nb_cnt, ib)
                memo[rem] = res
                return res
            p_exc = solve(rem ^ (1 << best_v))
            p_inc = solve(rem & ~(c_adj[best_v] | (1 << best_v)))
            out = dict(p_exc)
            da = 1 if c_type[best_v] else 0
            db = 0 if c_type[best_v] else 1
            for (ia, ib), coeff in p_inc.items():
                nk = (ia + da, ib + db)
                out[nk] = out.get(nk, 0) + coeff
            memo[rem] = out
            return out

        comp_polys.append(solve((1 << c_m) - 1))

    poly: dict[tuple[int, int], int] = {(0, 0): 1}
    for cp in comp_polys:
        nxt: dict[tuple[int, int], int] = {}
        for (a1, b1), v1 in poly.items():
            for (a2, b2), v2 in cp.items():
                nk = (a1 + a2, b1 + b2)
                nxt[nk] = nxt.get(nk, 0) + v1 * v2
        poly = nxt
    return poly


def solve_1d_bip_univar(u_disj: list[int], n_r: int) -> dict[int, int]:
    """Exact univariate independence polynomial for bipartite side U killing subsets of R."""
    nu = len(u_disj)
    if nu == 0:
        return {r: math.comb(n_r, r) for r in range(n_r + 1)}
    union_d = 0
    for d in u_disj:
        union_d |= d
    if union_d == 0:
        out: dict[int, int] = defaultdict(int)
        for uc in range(nu + 1):
            cu = math.comb(nu, uc)
            for rc in range(n_r + 1):
                out[uc + rc] += cu * math.comb(n_r, rc)
        return dict(out)

    r_act_mask = union_d
    iso_r = n_r - r_act_mask.bit_count()
    u_act = [d & r_act_mask for d in u_disj if (d & r_act_mask) != 0]
    iso_u = nu - len(u_act)
    nu_act = len(u_act)
    na_act = r_act_mask.bit_count()

    r_verts: list[int] = []
    tmp = r_act_mask
    while tmp:
        lsb = tmp & -tmp
        r_verts.append(lsb.bit_length() - 1)
        tmp ^= lsb

    raw: dict[int, int] = defaultdict(int)
    if nu_act <= 15:
        kill_dp = [0] * (1 << nu_act)
        for i in range(nu_act):
            bit = 1 << i
            dm = u_act[i]
            for m in range(bit):
                kill_dp[bit | m] = kill_dp[m] | dm
        biv: dict[tuple[int, int], int] = defaultdict(int)
        for m in range(1 << nu_act):
            ha = na_act - kill_dp[m].bit_count()
            biv[(m.bit_count(), ha)] += 1
        for (uc, ha), mult in biv.items():
            for j in range(ha + 1):
                raw[uc + j] += mult * math.comb(ha, j)
    else:
        u_nbs: list[set[int]] = []
        r_deg: dict[int, int] = {j: 0 for j in r_verts}
        for dm in u_act:
            s: set[int] = set()
            tm = dm
            while tm:
                lsb = tm & -tm
                j = lsb.bit_length() - 1
                s.add(j)
                r_deg[j] += 1
                tm ^= lsb
            u_nbs.append(s)

        rem_u = set(range(nu_act))
        order: list[int] = []
        act_r: set[int] = set()
        while rem_u:
            bv = min(
                rem_u,
                key=lambda v: (
                    sum(1 for j in u_nbs[v] if j not in act_r and r_deg[j] > 1)
                    - sum(1 for j in u_nbs[v] if r_deg[j] == 1),
                    len(u_nbs[v]),
                ),
            )
            order.append(bv)
            rem_u.remove(bv)
            for j in u_nbs[bv]:
                r_deg[j] -= 1
                if r_deg[j] == 0:
                    act_r.discard(j)
                else:
                    act_r.add(j)

        fp: dict[int, int] = {}
        lp: dict[int, int] = {}
        for t, v in enumerate(order):
            for j in u_nbs[v]:
                if j not in fp:
                    fp[j] = t
                lp[j] = t

        sh = nu_act + na_act + 4
        dp: dict[int, int] = {0: 1}
        for t, v in enumerate(order):
            aa = 0
            fm = 0
            for j in r_verts:
                if fp[j] <= t < lp[j]:
                    aa |= 1 << j
                if lp[j] == t:
                    fm |= 1 << j
            am = u_act[v]
            fc = fm.bit_count()
            comb_fc = [math.comb(fc, j) for j in range(fc + 1)]
            nxt: dict[int, int] = {}
            for s, val in dp.items():
                k1 = (s & fm).bit_count()
                f1 = fc - k1
                ns1 = s & aa
                add1 = val
                for j in range(1, f1 + 1):
                    add1 += (val * comb_fc[j] if f1 == fc else val * math.comb(f1, j)) << (sh * j)
                nxt[ns1] = nxt.get(ns1, 0) + add1

                s2 = s | am
                k2 = (s2 & fm).bit_count()
                f2 = fc - k2
                ns2 = s2 & aa
                add2 = val << sh
                for j in range(1, f2 + 1):
                    add2 += (val * comb_fc[j] if f2 == fc else val * math.comb(f2, j)) << (sh * (1 + j))
                nxt[ns2] = nxt.get(ns2, 0) + add2
            dp = nxt

        ans = dp[0]
        mask_deg = (1 << sh) - 1
        for d in range(nu_act + na_act + 1):
            c = ans & mask_deg
            ans >>= sh
            if c:
                raw[d] += c

    tot_iso = iso_u + iso_r
    if tot_iso == 0:
        return dict(raw)
    out2: dict[int, int] = defaultdict(int)
    iso_c = [math.comb(tot_iso, j) for j in range(tot_iso + 1)]
    for d, mult in raw.items():
        for j, cj in enumerate(iso_c):
            out2[d + j] += mult * cj
    return dict(out2)


def _greedy_frontier_order_seed(
    adj: list[int],
    seed: int = 0,
    trials: int = 1,
) -> tuple[list[int], list[int], list[int], int, tuple[int, ...]]:
    """Find low-frontier vertex ordering; seed==0, trials==1 is deterministic canonical greedy."""
    m = len(adj)
    if trials == 1 and seed == 0:
        rem_m = (1 << m) - 1
        act_m = 0
        order: list[int] = []
        rdeg = [a.bit_count() for a in adj]
        while rem_m:
            rem_no_act = rem_m & ~act_m
            best_u = -1
            best_k = (10**9, 10**9)
            tr = rem_m
            while tr:
                lsb = tr & -tr
                u = lsb.bit_length() - 1
                tr ^= lsb
                k = ((adj[u] & rem_no_act).bit_count() - ((act_m >> u) & 1), rdeg[u])
                if k < best_k:
                    best_k = k
                    best_u = u
            order.append(best_u)
            rem_m ^= 1 << best_u
            act_m &= ~(1 << best_u)
            nb = adj[best_u] & rem_m
            act_m |= nb
            while nb:
                lsb = nb & -nb
                rdeg[lsb.bit_length() - 1] -= 1
                nb ^= lsb
    else:
        rng = random.Random(seed)
        best_w = 10**9
        best_sum = 10**18
        order = list(range(m))
        for tr_i in range(trials):
            rem_m = (1 << m) - 1
            act_m = 0
            cur_ord: list[int] = []
            rdeg = [a.bit_count() for a in adj]
            while rem_m:
                rem_no_act = rem_m & ~act_m
                best_u = -1
                best_k3 = (10**9, 10**9, 2.0)
                tr = rem_m
                while tr:
                    lsb = tr & -tr
                    u = lsb.bit_length() - 1
                    tr ^= lsb
                    delta = (adj[u] & rem_no_act).bit_count() - ((act_m >> u) & 1)
                    tie = -rdeg[u] if (tr_i & 1) else rdeg[u]
                    k3 = (delta, tie, rng.random())
                    if k3 < best_k3:
                        best_k3 = k3
                        best_u = u
                cur_ord.append(best_u)
                rem_m ^= 1 << best_u
                act_m &= ~(1 << best_u)
                nb = adj[best_u] & rem_m
                act_m |= nb
                while nb:
                    lsb = nb & -nb
                    rdeg[lsb.bit_length() - 1] -= 1
                    nb ^= lsb
            pos = [0] * m
            for t, v in enumerate(cur_ord):
                pos[v] = t
            reach = 0
            mw = 0
            sp = 0
            for t, v in enumerate(cur_ord):
                above = ~((1 << (t + 1)) - 1)
                oa = 0
                a = adj[v]
                while a:
                    lsb = a & -a
                    oa |= 1 << pos[lsb.bit_length() - 1]
                    a ^= lsb
                reach = (reach | (oa & above)) & above
                w = reach.bit_count()
                if w > mw:
                    mw = w
                sp += 1 << min(w, 30)
            if (mw, sp) < (best_w, best_sum):
                best_w = mw
                best_sum = sp
                order = cur_ord

    pos = [0] * m
    for t, v in enumerate(order):
        pos[v] = t
    ord_adj = [0] * m
    for t, v in enumerate(order):
        mk = 0
        a = adj[v]
        while a:
            lsb = a & -a
            mk |= 1 << pos[lsb.bit_length() - 1]
            a ^= lsb
        ord_adj[t] = mk

    aa_list: list[int] = []
    fut_list: list[int] = []
    reach = 0
    max_w = 0
    for t in range(m):
        above = ~((1 << (t + 1)) - 1)
        fut = ord_adj[t] & above
        reach = (reach | fut) & above
        w = reach.bit_count()
        if w > max_w:
            max_w = w
        aa_list.append(reach)
        fut_list.append(fut)
    return ord_adj, aa_list, fut_list, max_w, tuple(order)


def _solve_comp_poly_kronecker(
    adj: list[int],
    pre_order: tuple[list[int], list[int], list[int], int, tuple[int, ...]] | None = None,
) -> list[int]:
    """Exact univariate independence polynomial of connected component adj via Kronecker DP."""
    m = len(adj)
    _, aa_list, fut_list, _, _ = (
        pre_order if pre_order is not None else _greedy_frontier_order_seed(adj)
    )
    sh = m + 4
    dp: dict[int, int] = {0: 1}
    for t in range(m):
        aa = aa_list[t]
        fut = fut_list[t]
        tbit = 1 << t
        nxt: dict[int, int] = {}
        nxt_get = nxt.get
        for s, val in dp.items():
            ns1 = s & aa
            nxt[ns1] = nxt_get(ns1, 0) + val
            if not (s & tbit):
                ns2 = (s | fut) & aa
                nxt[ns2] = nxt_get(ns2, 0) + (val << sh)
        dp = nxt
    ans = dp.get(0, 0)
    mask_deg = (1 << sh) - 1
    out = [0] * (m + 1)
    for d in range(m + 1):
        out[d] = ans & mask_deg
        ans >>= sh
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _eval_comp_scalar_mod(
    adj: list[int],
    z_mod: int,
    mod: int,
    pre_order: tuple[list[int], list[int], list[int], int, tuple[int, ...]],
) -> tuple[int, int]:
    """Evaluate I(C, z_mod) mod mod via frontier DP; return (value_mod, max_states)."""
    m = len(adj)
    _, aa_list, fut_list, _, _ = pre_order
    dp: dict[int, int] = {0: 1}
    max_states = 1
    for t in range(m):
        aa = aa_list[t]
        fut = fut_list[t]
        tbit = 1 << t
        nxt: dict[int, int] = {}
        nxt_get = nxt.get
        for s, val in dp.items():
            ns1 = s & aa
            nxt[ns1] = (nxt_get(ns1, 0) + val) % mod
            if not (s & tbit):
                ns2 = (s | fut) & aa
                nxt[ns2] = (nxt_get(ns2, 0) + val * z_mod) % mod
        dp = nxt
        if len(dp) > max_states:
            max_states = len(dp)
    return dp.get(0, 0) % mod, max_states


def make_del_contr_evaluator(disj_all: list[int], z_mod: int, mod: int):
    """Build memoized deletion-contraction evaluator for I_H(z_mod) mod mod."""
    memo: dict[int, int] = {0: 1}
    one_plus_z = (1 + z_mod) % mod

    def eval_dc(mask: int) -> int:
        res = memo.get(mask)
        if res is not None:
            return res
        if (mask & (mask - 1)) == 0:
            memo[mask] = one_plus_z
            return one_plus_z
        iso = 0
        best_v = -1
        best_d = 0
        rem = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (disj_all[v] & mask).bit_count()
            if d == 0:
                iso += 1
            else:
                rem |= lsb
                if d > best_d:
                    best_d = d
                    best_v = v
            tmp ^= lsb
        if rem == 0:
            ans = pow(one_plus_z, iso, mod)
            memo[mask] = ans
            return ans
        if iso:
            ans = (pow(one_plus_z, iso, mod) * eval_dc(rem)) % mod
            memo[mask] = ans
            return ans
        vb = 1 << best_v
        ans = (eval_dc(mask ^ vb) + z_mod * eval_dc(mask & ~(vb | disj_all[best_v]))) % mod
        memo[mask] = ans
        return ans

    return eval_dc


def build_comp_adj(cmask: int, disj_all: list[int]) -> list[int]:
    """Build induced adjacency list on bit-vertices of cmask."""
    verts: list[int] = []
    tc = cmask
    while tc:
        lsb = tc & -tc
        verts.append(lsb.bit_length() - 1)
        tc ^= lsb
    mc = len(verts)
    vmap = {v: i for i, v in enumerate(verts)}
    cadj = [0] * mc
    for i, v in enumerate(verts):
        nb = disj_all[v] & cmask
        m_i = 0
        while nb:
            lsb = nb & -nb
            m_i |= 1 << vmap[lsb.bit_length() - 1]
            nb ^= lsb
        cadj[i] = m_i
    return cadj


def solve_graph_indep_mod(
    actm: int,
    disj_all: list[int],
    z_mod: int,
    mod: int,
    comp_val_cache: dict[int, int],
    comp_poly_cache: dict[int, list[int]],
    hard_stats: dict[int, dict[str, int]] | None = None,
    dual_verify_hard: bool = True,
    dc_checker=None,
    dc_checks_done: list[int] | None = None,
) -> int:
    """Evaluate I_H(z_mod) mod mod via component decomposition + Kronecker/dual-order DP."""
    if actm == 0:
        return 1
    n_iso = 0
    n_k2 = 0
    big_comps: list[int] = []
    vis = 0
    tmp = actm
    while tmp:
        lsb = tmp & -tmp
        u0 = lsb.bit_length() - 1
        tmp ^= lsb
        if (vis >> u0) & 1:
            continue
        nb0 = disj_all[u0] & actm
        if nb0 == 0:
            vis |= lsb
            n_iso += 1
            continue
        if (nb0 & (nb0 - 1)) == 0:
            v0 = nb0.bit_length() - 1
            if (disj_all[v0] & actm) == lsb:
                vis |= lsb | nb0
                n_k2 += 1
                continue
        q = [u0]
        cmask = lsb
        vis |= lsb
        qi = 0
        while qi < len(q):
            u = q[qi]
            qi += 1
            nb = disj_all[u] & actm & ~vis
            while nb:
                nl = nb & -nb
                v = nl.bit_length() - 1
                vis |= nl
                cmask |= nl
                q.append(v)
                nb ^= nl
        big_comps.append(cmask)

    ans = 1
    if n_iso:
        ans = (ans * pow((1 + z_mod) % mod, n_iso, mod)) % mod
    if n_k2:
        ans = (ans * pow((1 + 2 * z_mod) % mod, n_k2, mod)) % mod

    for cmask in big_comps:
        cval = comp_val_cache.get(cmask)
        if cval is not None:
            ans = (ans * cval) % mod
            continue
        cadj = build_comp_adj(cmask, disj_all)
        pre1 = _greedy_frontier_order_seed(cadj, seed=0, trials=1)
        w1 = pre1[3]
        if w1 <= 15:
            poly = _solve_comp_poly_kronecker(cadj, pre_order=pre1)
            comp_poly_cache[cmask] = poly
            cval = 0
            for c in reversed(poly):
                cval = (cval * z_mod + c) % mod
            if dc_checker is not None and dc_checks_done is not None and len(cadj) <= 24 and dc_checks_done[0] < 30:
                assert cval == dc_checker(cmask), "Kronecker vs deletion-contraction mismatch"
                dc_checks_done[0] += 1
        else:
            pre_a = _greedy_frontier_order_seed(cadj, seed=17, trials=40)
            if pre_a[3] <= 15:
                poly = _solve_comp_poly_kronecker(cadj, pre_order=pre_a)
                comp_poly_cache[cmask] = poly
                cval = 0
                for c in reversed(poly):
                    cval = (cval * z_mod + c) % mod
            else:
                cval, ms_a = _eval_comp_scalar_mod(cadj, z_mod, mod, pre_a)
                ms_b = 0
                w_b = pre_a[3]
                if dual_verify_hard:
                    pre_b = _greedy_frontier_order_seed(cadj, seed=709, trials=40)
                    if pre_b[4] == pre_a[4]:
                        pre_b = _greedy_frontier_order_seed(cadj, seed=1337, trials=15)
                    assert pre_b[4] != pre_a[4]
                    cval_b, ms_b = _eval_comp_scalar_mod(cadj, z_mod, mod, pre_b)
                    assert cval == cval_b, "Dual-ordering frontier DP mismatch!"
                    w_b = pre_b[3]
                if hard_stats is not None:
                    hard_stats[cmask] = {
                        "vertices": len(cadj),
                        "w_a": pre_a[3],
                        "w_b": w_b,
                        "max_states_a": ms_a,
                        "max_states_b": ms_b,
                    }
        comp_val_cache[cmask] = cval
        ans = (ans * cval) % mod
    return ans


# ---------------------------------------------------------------------------
# 4. Generic r_2 = 0 Triple-Family (tau = 0, 1, 2, 3) & Exact n = 7, 8 Cross-Checks
# ---------------------------------------------------------------------------


def generic_f3_r2_zero_summary(n: int) -> tuple[dict[tuple[int, int, int, int], int], Counter[int], dict[int, int]]:
    """Enumerate ALL r_2 = 0 intersecting triple families F_3 on [n] via b_3=0..2 & tau=1,2,3.

    Returns:
      - exact_counts_by_tau: {tau: total_count} (b_3 >= 3 split by tau; plus b_3=0..2)
      - count_by_b3: Counter {b_3: exact_family_count}
      - folded_terms (for n = 7, 8): {(b_3, nb, no): exact_int_mult}
    """
    full = (1 << n) - 1
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    count_by_b3: Counter[int] = Counter()
    tau_counts: dict[int, int] = {0: 1, 1: 0, 2: 0, 3: 0}

    # For n = 7: L_4 complements are [7] \ T (35 pairs).
    # For n = 8: L_4 splits into 35 complementary pairs (tl, tr).
    l4_pairs = (
        [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 4 and (s & 1)]
        if n == 8
        else []
    )
    all35 = (1 << 35) - 1
    kill_l4_l = (
        {t: sum(1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if (t & tl) == 0) for t in l3}
        if n == 8
        else {}
    )
    kill_l4_r = (
        {t: sum(1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if (t & tr) == 0) for t in l3}
        if n == 8
        else {}
    )
    folded_terms: dict[tuple[int, int, int], int] = defaultdict(int)

    def record_family(tau_id: int, b3: int, mult_f: Fraction, kl: int, kr: int) -> None:
        assert mult_f.denominator == 1
        m_int = int(mult_f)
        count_by_b3[b3] += m_int
        tau_counts[tau_id] += m_int
        if n == 7:
            folded_terms[(b3, 0, 35 - b3)] += m_int
        elif n == 8:
            sl = all35 & ~kl
            sr = all35 & ~kr
            folded_terms[(b3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += m_int

    # b_3 = 0
    record_family(0, 0, Fraction(1), 0, 0)

    # b_3 = 1
    m_b1 = math.comb(n, 3)
    t_0 = l3[0]
    record_family(
        1,
        1,
        Fraction(m_b1),
        kill_l4_l.get(t_0, 0),
        kill_l4_r.get(t_0, 0),
    )

    # b_3 = 2: adj (sharing 2 pts) and disj (sharing 1 pt)
    t_adj = (1 << 0) | (1 << 1) | (1 << 3)
    t_disj = (1 << 2) | (1 << 3) | (1 << 4)
    m_adj = math.comb(n, 2) * math.comb(n - 2, 2)
    m_disj = n * math.comb(n - 1, 2) * math.comb(n - 3, 2) // 2
    record_family(
        1,
        2,
        Fraction(m_adj),
        kill_l4_l.get(t_0, 0) | kill_l4_l.get(t_adj, 0),
        kill_l4_r.get(t_0, 0) | kill_l4_r.get(t_adj, 0),
    )
    record_family(
        1,
        2,
        Fraction(m_disj),
        kill_l4_l.get(t_0, 0) | kill_l4_l.get(t_disj, 0),
        kill_l4_r.get(t_0, 0) | kill_l4_r.get(t_disj, 0),
    )

    # tau = 1, b_3 >= 3 via generate_graph_orbits(n - 1)
    orbs_nm1 = generate_graph_orbits(n - 1)
    e_nm1 = [(1 << (u + 1)) | (1 << (v + 1)) for v in range(1, n - 1) for u in range(v)]
    e_tris = [(1 << 0) | e for e in e_nm1]
    e_kl = [kill_l4_l.get(t, 0) for t in e_tris]
    e_kr = [kill_l4_r.get(t, 0) for t in e_tris]
    all_above0 = ((1 << n) - 1) ^ 1
    for gmask, gorb in orbs_nm1:
        b3 = gmask.bit_count()
        if b3 < 3:
            continue
        common = all_above0
        kl = 0
        kr = 0
        tmp = gmask
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            common &= e_nm1[ei]
            kl |= e_kl[ei]
            kr |= e_kr[ei]
            tmp ^= lsb
        h1 = 1 + common.bit_count()
        assert (n * gorb) % h1 == 0
        record_family(1, b3, Fraction((n * gorb) // h1), kl, kr)

    # tau = 2, b_3 >= 3 via generate_graph_orbits(n - 2)
    orbs_nm2 = generate_graph_orbits(n - 2)
    p_nm2 = [(i, j) for j in range(1, n - 2) for i in range(j)]
    p_nm2_m = [sum(1 << (x + 2) for x in p) for p in p_nm2]
    num_p_nm2 = len(p_nm2)
    all_p_nm2 = (1 << num_p_nm2) - 1
    hit_p_by_p = [
        sum(1 << j for j, p2 in enumerate(p_nm2_m) if (p1 & p2) != 0) for p1 in p_nm2_m
    ]
    c_tris = [(1 << 0) | (1 << 1) | (1 << (w + 2)) for w in range(n - 2)]
    c_kl = [kill_l4_l.get(t, 0) for t in c_tris]
    c_kr = [kill_l4_r.get(t, 0) for t in c_tris]
    cm_common = [full] + [0] * ((1 << (n - 2)) - 1)
    cm_kl = [0] * (1 << (n - 2))
    cm_kr = [0] * (1 << (n - 2))
    for b in range(n - 2):
        bit = 1 << b
        cm_common[bit] = 1 << (b + 2)
        kl_b = c_kl[b]
        kr_b = c_kr[b]
        for m in range(bit):
            cm_kl[bit | m] = cm_kl[m] | kl_b
            cm_kr[bit | m] = cm_kr[m] | kr_b

    tau2_acc: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    tau2_b3_acc: dict[int, Fraction] = defaultdict(Fraction)
    c_n_2 = math.comb(n, 2)
    for g0m, g0o in orbs_nm2:
        if g0m == 0:
            continue
        kl0 = 0
        kr0 = 0
        ag1_m = all_p_nm2
        v0 = full
        g0t: list[int] = []
        for idx in range(num_p_nm2):
            if (g0m >> idx) & 1:
                t = 1 | p_nm2_m[idx]
                g0t.append(t)
                kl0 |= kill_l4_l.get(t, 0)
                kr0 |= kill_l4_r.get(t, 0)
                ag1_m &= hit_p_by_p[idx]
                v0 &= t
        b3_0 = len(g0t)
        cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0t)]
        ag1 = [idx for idx in range(num_p_nm2) if (ag1_m >> idx) & 1]
        if b3_0 == 1:
            eu, ev = p_nm2[g0m.bit_length() - 1]
            rest = [i for i in range(n - 2) if i != eu and i != ev]
            ag1_edge_to_bit = {frozenset(p_nm2[idx]): i for i, idx in enumerate(ag1)}
            perms = []
            for p01 in ((eu, ev), (ev, eu)):
                for p_rest in itertools.permutations(rest):
                    mp = {eu: p01[0], ev: p01[1]}
                    for r_i, v_r in enumerate(rest):
                        mp[v_r] = p_rest[r_i]
                    perms.append(
                        [ag1_edge_to_bit[frozenset((mp[p_nm2[idx][0]], mp[p_nm2[idx][1]]))] for idx in ag1]
                    )
            g1_orbs: dict[int, int] = {}
            for g1s in range(1, 1 << len(ag1)):
                best = g1s
                for bm in perms:
                    cur = 0
                    for j in range(len(ag1)):
                        if (g1s >> j) & 1:
                            cur |= 1 << bm[j]
                    if cur < best:
                        best = cur
                g1_orbs[best] = g1_orbs.get(best, 0) + 1
            g1_items = list(g1_orbs.items())
        else:
            g1_items = [(g1s, 1) for g1s in range(1, 1 << len(ag1))]

        for g1s, g1_mult in g1_items:
            kl1 = kl0
            kr1 = kr0
            b3_1 = b3_0 + g1s.bit_count()
            v1 = v0
            g1t: list[int] = []
            for k_i in range(len(ag1)):
                if (g1s >> k_i) & 1:
                    t = 2 | p_nm2_m[ag1[k_i]]
                    g1t.append(t)
                    kl1 |= kill_l4_l.get(t, 0)
                    kr1 |= kill_l4_r.get(t, 0)
                    v1 &= t
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1t)]
            p_miss = [sum(1 << ci for ci in range(n - 2) if (p & c_tris[ci]) == 0) for p in cand_p01]
            for cm in range(1 << (n - 2)):
                b3 = b3_1 + cm.bit_count()
                if b3 < 3 or (v1 & cm_common[cm]) != 0:
                    continue
                h2 = sum(1 for pm in p_miss if (pm & cm) == 0)
                w_frac = Fraction(c_n_2 * g0o * g1_mult, h2)
                tau2_b3_acc[b3] += w_frac
                if n == 7:
                    tau2_acc[(b3, 0, 35 - b3)] += w_frac
                elif n == 8:
                    sl = all35 & ~(kl1 | cm_kl[cm])
                    sr = all35 & ~(kr1 | cm_kr[cm])
                    tau2_acc[(b3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += w_frac

    for b3, fval in tau2_b3_acc.items():
        assert fval.denominator == 1
        count_by_b3[b3] += int(fval)
        tau_counts[2] += int(fval)
    if n in (7, 8):
        for (b3, nb, no), fval in tau2_acc.items():
            assert fval.denominator == 1
            folded_terms[(b3, nb, no)] += int(fval)

    # tau = 3, b_3 >= 3 via dfs_tau3(n)
    a0, b0 = 7, 28
    cands = [t for t in l3 if t != a0 and t != b0 and (t & a0) and (t & b0)]
    ab_pairs = [p for p in l2 if (p & a0) and (p & b0)]
    nc = len(cands)
    c_adj = [sum(1 << j for j in range(nc) if (cands[i] & cands[j]) == 0) for i in range(nc)]
    c_kl = [kill_l4_l.get(t, 0) for t in cands]
    c_kr = [kill_l4_r.get(t, 0) for t in cands]
    pair_wits = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_pairs]
    cand_misses = [sum(1 << pi for pi, p in enumerate(ab_pairs) if (p & t) == 0) for t in cands]
    c_int1 = [sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1) for i in range(nc)]
    ab_int1 = [(1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0) for t in cands]
    all_ab = (1 << len(ab_pairs)) - 1
    tau3_acc: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    tau3_b3_acc: dict[int, Fraction] = defaultdict(Fraction)
    w_pair_n = m_disj

    def dfs_tau3(avail: int, cov: int, chosen: int, b3: int, kl: int, kr: int, m1_half: int) -> None:
        if cov != all_ab:
            rem = all_ab ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                pi = lsb.bit_length() - 1
                w = pair_wits[pi] & avail
                c = w.bit_count()
                if c == 0:
                    return
                if c < bc:
                    bc = c
                    bw = w
                    if c == 1:
                        break
                tmp ^= lsb
            cur = avail
            wt = bw
            while wt:
                lsb = wt & -wt
                v = lsb.bit_length() - 1
                cur ^= lsb
                dfs_tau3(
                    cur & ~c_adj[v],
                    cov | cand_misses[v],
                    chosen | lsb,
                    b3 + 1,
                    kl | c_kl[v],
                    kr | c_kr[v],
                    m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
                )
                wt ^= lsb
            return
        if avail == 0:
            wf = Fraction(w_pair_n, m1_half)
            tau3_b3_acc[b3] += wf
            if n == 7:
                tau3_acc[(b3, 0, 35 - b3)] += wf
            elif n == 8:
                sl = all35 & ~kl
                sr = all35 & ~kr
                tau3_acc[(b3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += wf
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        dfs_tau3(avail ^ lsb, cov, chosen, b3, kl, kr, m1_half)
        dfs_tau3(
            (avail ^ lsb) & ~c_adj[v],
            cov,
            chosen | lsb,
            b3 + 1,
            kl | c_kl[v],
            kr | c_kr[v],
            m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
        )

    dfs_tau3(
        (1 << nc) - 1,
        0,
        0,
        2,
        kill_l4_l.get(a0, 0) | kill_l4_l.get(b0, 0),
        kill_l4_r.get(a0, 0) | kill_l4_r.get(b0, 0),
        1,
    )
    for b3, fval in tau3_b3_acc.items():
        assert fval.denominator == 1
        count_by_b3[b3] += int(fval)
        tau_counts[3] += int(fval)
    if n in (7, 8):
        for (b3, nb, no), fval in tau3_acc.items():
            assert fval.denominator == 1
            folded_terms[(b3, nb, no)] += int(fval)

    return tau_counts, count_by_b3, dict(folded_terms)


def verify_n7_and_n8_crosschecks() -> dict[str, object]:
    """Mandatory cross-check of ALL generic sector evaluators against exact n = 7 and n = 8."""
    t0 = time.perf_counter()

    # --- 1. Exact n = 7 cross-check (k = 1..6) ---
    full7 = (1 << 7) - 1
    l5_7 = [s for s in range(1, full7) if s.bit_count() == 5]
    l4_7 = [s for s in range(1, full7) if s.bit_count() == 4]
    l3_7 = [s for s in range(1, full7) if s.bit_count() == 3]
    l5_adj = build_cover_graph(7, l5_7)
    ind5: list[int] = []

    def dfs5(idx: int, forb: int, cur: int) -> None:
        if idx == 21:
            ind5.append(cur)
            return
        dfs5(idx + 1, forb, cur)
        if not (forb & (1 << idx)):
            dfs5(idx + 1, forb | l5_adj[idx], cur | (1 << idx))

    dfs5(0, 0, 0)
    l5_comp = [full7 ^ s for s in l5_7]
    orb7_r2_ge1: dict[str, tuple[int, int]] = {}
    for mask in ind5:
        if mask == 0:
            continue
        r = mask.bit_count()
        if r == 3:
            es = [l5_comp[i] for i in range(21) if (mask >> i) & 1]
            key = "star3" if (es[0] & es[1] & es[2]) else "tri3"
        else:
            key = f"star{r}"
        if key not in orb7_r2_ge1:
            orb7_r2_ge1[key] = (mask, 1)
        else:
            rm, cnt = orb7_r2_ge1[key]
            orb7_r2_ge1[key] = (rm, cnt + 1)

    r2_ge1_data7 = []
    for _key, (mask5, oc) in sorted(orb7_r2_ge1.items()):
        aes = [l5_comp[i] for i in range(21) if (mask5 >> i) & 1]
        r5 = mask5.bit_count()
        surv_l4 = [v for v in l4_7 if all((p & v) != p for p in aes)]
        surv_l4_set = set(surv_l4)
        surv_l3 = [c for c in l3_7 if all((p & c) != p for p in aes)]
        surv_l3_set = set(surv_l3)
        hw = [(full7 ^ v) in surv_l3_set for v in surv_l4]
        iso_l3 = sum(1 for c in surv_l3 if (full7 ^ c) not in surv_l4_set)
        adj4 = build_cover_graph(7, surv_l4)
        poly = bivariate_indep_poly(adj4, hw)
        r2_ge1_data7.append((oc, r5, sum(hw), iso_l3, poly))

    # Exhaustive brute-force intersecting F_3 on [7] for count_by_b3 check
    adj7_3 = [sum(1 << j for j in range(35) if (l3_7[i] & l3_7[j]) == 0) for i in range(35)]
    bf_b3_7: Counter[int] = Counter()

    def dfs7_bf(idx: int, forb: int, sz: int) -> None:
        if idx == 35:
            bf_b3_7[sz] += 1
            return
        dfs7_bf(idx + 1, forb, sz)
        if not ((forb >> idx) & 1):
            dfs7_bf(idx + 1, forb | adj7_3[idx], sz + 1)

    dfs7_bf(0, 0, 0)
    tau7_cnts, gen_b3_7, folded_n7 = generic_f3_r2_zero_summary(7)
    assert gen_b3_7 == bf_b3_7, "n=7 generic F_3 tau=1,2,3 + b_3=0..2 mismatch vs brute force!"
    assert sum(gen_b3_7.values()) == 1278686

    # Verify our Frontier DP solver reproduces exact c_tot_7[0..15] on KG(7, 3)
    kg73_poly = _solve_comp_poly_kronecker(adj7_3)
    for d in range(16):
        val_d = kg73_poly[d] if d < len(kg73_poly) else 0
        assert val_d == bf_b3_7[d]

    for k in range(1, 7):
        w2 = a_block_small(k, 2) - 1
        a5 = a_block_small(k, 5)
        w3 = a_block_small(k, 3) - 1
        a4 = a_block_small(k, 4)
        d_in = 0
        for oc, r5, n_a, iso_l3, poly in r2_ge1_data7:
            s4 = sum(
                coeff * (w3 ** (ia + ib)) * (a4 ** (n_a - ia))
                for (ia, ib), coeff in poly.items()
            )
            d_in += oc * (w2**r5) * (a5 ** (21 - r5)) * (a4**iso_l3) * s4
        for (b3, _nb, no), mult in folded_n7.items():
            d_in += mult * (a5**21) * (w3**b3) * (a4**no)
        d_act = d_act_formula_small(k, 7)
        rem7 = (14 * (d_in - d_act)) % (a_block_small(k, 6) + 14)
        assert f"{rem7 % 10**6:06d}" == EMBEDDED_B_N7[k - 1]

    # --- 2. Exact n = 8 cross-check (k = 1..7) ---
    full8 = (1 << 8) - 1
    l3_8 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(8), 3)]
    l4_8_pairs = [(s, full8 ^ s) for s in range(1, 1 << 8) if s.bit_count() == 4 and (s & 1)]
    f2_orbits8: list[tuple[str, int, list[int]]] = [
        ("star1", 28, [(1 << 0) | (1 << 1)]),
        ("star2", 168, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2)]),
        ("star3", 280, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2), (1 << 0) | (1 << 3)]),
        ("tri3", 56, [(1 << 0) | (1 << 1), (1 << 1) | (1 << 2), (1 << 0) | (1 << 2)]),
        ("star4", 280, [(1 << 0) | (1 << i) for i in range(1, 5)]),
        ("star5", 168, [(1 << 0) | (1 << i) for i in range(1, 6)]),
        ("star6", 56, [(1 << 0) | (1 << i) for i in range(1, 7)]),
        ("star7", 8, [(1 << 0) | (1 << i) for i in range(1, 8)]),
    ]
    kill_left_3 = {
        t: sum(1 << pi for pi, (tl, _tr) in enumerate(l4_8_pairs) if (t & tl) == 0) for t in l3_8
    }
    kill_right_3 = {
        t: sum(1 << pi for pi, (_tl, tr) in enumerate(l4_8_pairs) if (t & tr) == 0) for t in l3_8
    }
    global_terms8: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    orbits6 = generate_graph_orbits(6)
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    e6_masks = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]

    for name, orb_cnt, f2_edges in f2_orbits8:
        r2 = len(f2_edges)
        surv4_l = sum(
            1 << pi for pi, (tl, _tr) in enumerate(l4_8_pairs) if all((tl & e) != 0 for e in f2_edges)
        )
        surv4_r = sum(
            1 << pi for pi, (_tl, tr) in enumerate(l4_8_pairs) if all((tr & e) != 0 for e in f2_edges)
        )
        n5_base = 0
        n_iso3 = 0
        active_3: list[int] = []
        for t in l3_8:
            if any((t & e) == e for e in f2_edges):
                n_iso3 += 1
            else:
                n5_base += 1
                if all((t & e) != 0 for e in f2_edges):
                    active_3.append(t)
        inner8: dict[tuple[int, int, int], int] = defaultdict(int)
        if name == "star1":
            for g0_mask, g0_orb in orbits6:
                g0_edges = [e6_masks[i] for i in range(15) if (g0_mask >> i) & 1]
                r0 = len(g0_edges)
                kl0 = 0
                kr0 = 0
                for e in g0_edges:
                    t = (1 << 0) | e
                    kl0 |= kill_left_3[t]
                    kr0 |= kill_right_3[t]
                if g0_mask == 0:
                    for g1_mask, g1_orb in orbits6:
                        kl1 = 0
                        kr1 = 0
                        tmp = g1_mask
                        while tmp:
                            lsb = tmp & -tmp
                            t = (1 << 1) | e6_masks[lsb.bit_length() - 1]
                            kl1 |= kill_left_3[t]
                            kr1 |= kill_right_3[t]
                            tmp ^= lsb
                        sl = surv4_l & ~kl1
                        sr = surv4_r & ~kr1
                        inner8[(g1_mask.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g1_orb
                else:
                    allowed_g1 = [e for e in e6_masks if all((e & e0) != 0 for e0 in g0_edges)]
                    g1_kl = [kill_left_3[(1 << 1) | e] for e in allowed_g1]
                    g1_kr = [kill_right_3[(1 << 1) | e] for e in allowed_g1]
                    for g1_sub in range(1 << len(allowed_g1)):
                        kl = kl0
                        kr = kr0
                        tmp = g1_sub
                        while tmp:
                            lsb = tmp & -tmp
                            idx = lsb.bit_length() - 1
                            kl |= g1_kl[idx]
                            kr |= g1_kr[idx]
                            tmp ^= lsb
                        sl = surv4_l & ~kl
                        sr = surv4_r & ~kr
                        inner8[(r0 + g1_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g0_orb
        else:
            na = len(active_3)
            a_adj = [sum(1 << j for j in range(na) if (active_3[i] & active_3[j]) == 0) for i in range(na)]
            a_kl = [kill_left_3[t] for t in active_3]
            a_kr = [kill_right_3[t] for t in active_3]

            def dfs_sm(idx: int, forb: int, r3: int, kl: int, kr: int) -> None:
                if idx == na:
                    sl = surv4_l & ~kl
                    sr = surv4_r & ~kr
                    inner8[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
                    return
                dfs_sm(idx + 1, forb, r3, kl, kr)
                if not (forb & (1 << idx)):
                    dfs_sm(idx + 1, forb | a_adj[idx], r3 + 1, kl | a_kl[idx], kr | a_kr[idx])

            dfs_sm(0, 0, 0, 0, 0)

        for (r3, nb, no), mult in inner8.items():
            global_terms8[(r2, n_iso3, r3, n5_base - r3, nb, no)] += orb_cnt * mult

    tau8_cnts, gen_b3_8, folded_n8 = generic_f3_r2_zero_summary(8)
    for (b3, nb, no), mult in folded_n8.items():
        global_terms8[(0, 0, b3, 56 - b3, nb, no)] += mult

    for k in range(1, 8):
        a = [1, 1] + [a_block_small(k, m) for m in range(2, 8)]
        w2 = a[2] - 1
        w3 = a[3] - 1
        t4 = 2 * a[4] - 1
        d_in = 0
        for (r2, e3_a, e3_w, e5_a, nb, no), coeff in global_terms8.items():
            d_in += (
                coeff
                * (w2**r2)
                * (a[6] ** (28 - r2))
                * (a[3] ** e3_a)
                * (w3**e3_w)
                * (a[5] ** e5_a)
                * (t4**nb)
                * (a[4] ** no)
            )
        d_act = d_act_formula_small(k, 8)
        rem16 = (16 * (d_in - d_act)) % (a[7] + 16)
        assert f"{rem16 % 10**12:012d}" == EMBEDDED_N8_LAST12[k - 1]

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "n7_exact_k1_to_6_match": True,
        "n7_total_intersecting_F3": sum(gen_b3_7.values()),
        "n7_tau_counts": tau7_cnts,
        "n7_KG73_frontier_dp_match": True,
        "n8_exact_k1_to_7_match": True,
        "n8_total_intersecting_F3": sum(gen_b3_8.values()),
        "n8_tau_counts": tau8_cnts,
    }


# ---------------------------------------------------------------------------
# 5. n = 9 Sector Builders & Exact Mod-P Closures
# ---------------------------------------------------------------------------


def build_n9_r2_ge1_profiles() -> tuple[dict[tuple[int, int, int, int, int], int], dict[tuple[int, int, int, int, int], int], dict[str, object]]:
    """Build exact n = 9 profiles for r_2 >= 2 and r_2 = 1 cleanly."""
    t0 = time.perf_counter()
    n = 9
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    sup4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3}
    hit4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3}
    all126 = (1 << 126) - 1

    prof_ge2: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    prof_ge2[(3, iso3_tri, 0, b4_tri, 0)] += math.comb(n, 3)

    for r2 in range(2, 9):
        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        mult_p = n * math.comb(n - 1, r2)
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p_m = 0
        h4_p_m = all126
        for e in p_es:
            b4_p_m |= sum(1 << i for i, x in enumerate(l4) if (x & e) == e)
            h4_p_m &= sum(1 << i for i, x in enumerate(l4) if (x & e) != 0)
        rem_pts = list(range(r2 + 1, n))
        leaves_m = sum(1 << u for u in range(1, r2 + 1))
        out3 = [t for t in l3 if not (t & 1) and (t & leaves_m) == leaves_m]
        rem_edges = [(1 << rem_pts[i]) | (1 << rem_pts[j]) for j in range(1, len(rem_pts)) for i in range(j)]
        for gmask, gorb in generate_graph_orbits(len(rem_pts)):
            gin = [1 | rem_edges[i] for i in range(len(rem_edges)) if (gmask >> i) & 1]
            ok_out = [t for t in out3 if all((t & g) != 0 for g in gin)]
            for osub in range(1 << len(ok_out)):
                f3_ts = gin + [ok_out[i] for i in range(len(ok_out)) if (osub >> i) & 1]
                bm = b4_p_m
                hm = h4_p_m
                for t in f3_ts:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                ra_m = hm & ~bm
                l4_ok = [i for i in range(126) if ((ra_m >> i) & 1) and (l4[i] & 1)]
                r4_ok = [i for i in range(126) if ((ra_m >> i) & 1) and not (l4[i] & 1)]
                u_side, r_side = (l4_ok, r4_ok) if len(l4_ok) <= len(r4_ok) else (r4_ok, l4_ok)
                u_disj = [sum(1 << j for j, r_i in enumerate(r_side) if (l4[u_i] & l4[r_i]) == 0) for u_i in u_side]
                for isz, mult in solve_1d_bip_univar(u_disj, len(r_side)).items():
                    prof_ge2[(r2, iso3_p, len(f3_ts), bm.bit_count(), isz)] += mult_p * gorb * mult

    p7 = [(i, j) for j in range(1, 7) for i in range(j)]
    p7_m = [sum(1 << (x + 2) for x in p) for p in p7]
    t7_m = [sum(1 << (x + 2) for x in c) for c in itertools.combinations(range(7), 3)]
    all35 = (1 << 35) - 1
    all21 = (1 << 21) - 1
    sup_t_by_p = [sum(1 << i for i, t in enumerate(t7_m) if (t & p) == p) for p in p7_m]
    hit_t_by_p = [sum(1 << i for i, t in enumerate(t7_m) if (t & p) != 0) for p in p7_m]
    hit_p_by_p = [sum(1 << j for j, p2 in enumerate(p7_m) if (p1 & p2) != 0) for p1 in p7_m]
    orbs7 = generate_graph_orbits(7)
    agg_canon: dict[tuple[int, int, int, int], int] = defaultdict(int)
    for g0m, g0o in orbs7:
        if g0m == 0:
            for g1m, g1o in orbs7:
                w = 36 if g1m == 0 else 72 * g1o
                sup1 = 0
                hit1 = all35
                for pi in range(21):
                    if (g1m >> pi) & 1:
                        sup1 |= sup_t_by_p[pi]
                        hit1 &= hit_t_by_p[pi]
                rm = all35 & ~sup1
                a_m, b_m = (hit1, rm) if hit1 <= rm else (rm, hit1)
                agg_canon[(g1m.bit_count(), 21 + sup1.bit_count(), a_m, b_m)] += w
        else:
            sup0 = 0
            hit0 = all35
            ag1_m = all21
            for pi in range(21):
                if (g0m >> pi) & 1:
                    sup0 |= sup_t_by_p[pi]
                    hit0 &= hit_t_by_p[pi]
                    ag1_m &= hit_p_by_p[pi]
            lm_0 = all35 & ~sup0
            ag1 = [idx for idx in range(21) if (ag1_m >> idx) & 1]
            for g1s in range(1, 1 << len(ag1)):
                sup1 = 0
                hit1 = all35
                for k in range(len(ag1)):
                    if (g1s >> k) & 1:
                        pi = ag1[k]
                        sup1 |= sup_t_by_p[pi]
                        hit1 &= hit_t_by_p[pi]
                lm = lm_0 & hit1
                rm = hit0 & ~sup1
                a_m, b_m = (lm, rm) if lm <= rm else (rm, lm)
                agg_canon[(g0m.bit_count() + g1s.bit_count(), 21 + sup0.bit_count() + sup1.bit_count(), a_m, b_m)] += 36 * g0o

    bip_cache: dict[tuple[int, int], dict[int, int]] = {}
    prof_r1: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
    for (b3, b4_tot, a_m, b_m), mult in agg_canon.items():
        poly = bip_cache.get((a_m, b_m))
        if poly is None:
            li = [i for i in range(35) if (a_m >> i) & 1]
            ri = [i for i in range(35) if (b_m >> i) & 1]
            u_s, r_s = (li, ri) if len(li) <= len(ri) else (ri, li)
            u_d = [sum(1 << j for j, ri_v in enumerate(r_s) if (t7_m[ui_v] & t7_m[ri_v]) == 0) for ui_v in u_s]
            poly = solve_1d_bip_univar(u_d, len(r_s))
            bip_cache[(a_m, b_m)] = poly
        for isz, pcnt in poly.items():
            prof_r1[(1, 7, b3, b4_tot, isz)] += mult * pcnt

    return dict(prof_ge2), dict(prof_r1), {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "r2_ge2_terms": len(prof_ge2),
        "r2_eq_1_terms": len(prof_r1),
        "r2_eq_1_unique_bipartite": len(bip_cache),
    }


def eval_n9_r2_ge1_and_v3(
    prof_ge2: dict[tuple[int, int, int, int, int], int],
    prof_r1: dict[tuple[int, int, int, int, int], int],
    mp91: int,
) -> dict[str, object]:
    """Verify exact (9, 1) r_2 >= 1 residues mod P and exact v_3 valuation 562 / 5266."""
    a1 = [1, 1] + [a_block_small(1, m) for m in range(2, 8)]

    def eval_prof_mod(prof: dict[tuple[int, int, int, int, int], int], mod: int) -> int:
        tot = 0
        for (r2, iso3, b3, b4, isz), mult in prof.items():
            tot = (
                tot
                + (mult % mod)
                * pow(a1[2] - 1, r2, mod)
                * pow(a1[7], 8 - r2, mod)
                * pow(a1[3], iso3, mod)
                * pow(a1[3] - 1, b3, mod)
                * pow(a1[6], 28 - iso3 - b3, mod)
                * pow(a1[4], b4, mod)
                * pow(a1[4] - 1, isz, mod)
                * pow(a1[5], 56 - b4 - isz, mod)
            ) % mod
        return tot

    r_ge2 = eval_prof_mod(prof_ge2, mp91)
    r_1 = eval_prof_mod(prof_r1, mp91)
    d_act_tilde = (pow(a1[2], 8, mp91) * pow(a1[3], 28, mp91) * pow(a1[4], 56, mp91)) % mp91
    g9_mod = (pow(a1[7], 28, mp91) * pow(a1[6], 56, mp91) * pow(a1[5], 70, mp91)) % mp91
    comb_g9 = (g9_mod * (r_ge2 + r_1 - d_act_tilde)) % mp91
    assert r_ge2 == REF_R2_GE2_MOD_P
    assert r_1 == REF_R2_1_MOD_P
    assert comb_g9 == REF_G9_R2_GE1_MOD_P

    mod3_563 = 3**563
    min_by_r2: dict[int, int] = {}
    sum_563 = 0
    for prof in (prof_ge2, prof_r1):
        for (r2, iso3, b3, b4, isz), mult in prof.items():
            v3_t = vp(mult, 3) + (8 - r2) * 64 + iso3 * 4 + (28 - iso3 - b3) * 32 + b4 * 8 + (56 - b4 - isz) * 16
            if r2 not in min_by_r2 or v3_t < min_by_r2[r2]:
                min_by_r2[r2] = v3_t
            if v3_t < 563:
                sum_563 = (
                    sum_563
                    + (mult % mod3_563)
                    * pow(a1[2] - 1, r2, mod3_563)
                    * pow(a1[7], 8 - r2, mod3_563)
                    * pow(a1[3], iso3, mod3_563)
                    * pow(a1[3] - 1, b3, mod3_563)
                    * pow(a1[6], 28 - iso3 - b3, mod3_563)
                    * pow(a1[4], b4, mod3_563)
                    * pow(a1[4] - 1, isz, mod3_563)
                    * pow(a1[5], 56 - b4 - isz, mod3_563)
                ) % mod3_563
    assert [min_by_r2[r] for r in range(1, 9)] == [926, 886, 842, 794, 742, 686, 626, 562]
    d_act_563 = (pow(a1[2], 8, mod3_563) * pow(a1[3], 28, mod3_563) * pow(a1[4], 56, mod3_563)) % mod3_563
    net_563 = (sum_563 - d_act_563) % mod3_563
    assert net_563 % (3**562) == 0 and (net_563 // (3**562)) % 3 == 1
    assert 28 * 64 + 56 * 32 + 70 * 16 + 562 == 5266

    return {
        "tilde_r2_ge2_mod_P": str(r_ge2),
        "tilde_r2_1_mod_P": str(r_1),
        "d_act_tilde_mod_P": str(d_act_tilde),
        "tilde_r2_ge1_net_mod_P": str((r_ge2 + r_1 - d_act_tilde) % mp91),
        "G9_delta_r2_ge1_mod_P": str(comb_g9),
        "v3_tilde_Delta": 562,
        "v3_Delta": 5266,
    }


def eval_n9_r2_zero_sectors_mod_p(mp91: int) -> dict[str, object]:
    """Close r_2 = 0 sectors tau = 3, tau = 2, tau = 1, and b_3 = 2 exactly mod P = M'(9, 1)."""
    t_all = time.perf_counter()
    n = 9
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    sup4 = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3}
    hit4 = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3}
    all126 = (1 << 126) - 1
    disj_all = [sum(1 << j for j in range(126) if (l4[i] & l4[j]) == 0) for i in range(126)]

    z_4 = ((3**8 - 1) * pow(3**16, -1, mp91)) % mp91
    inv_cache: dict[int, int] = {}

    def inv_mod(m: int) -> int:
        res = inv_cache.get(m)
        if res is None:
            res = pow(m, -1, mp91)
            inv_cache[m] = res
        return res

    def term_weight(b3: int, b4: int) -> int:
        assert 0 <= b4 <= 56
        exp3 = 2304 - 32 * b3 - 8 * b4
        return (pow(3, exp3, mp91) * pow(80, b3, mp91)) % mp91

    comp_val_cache: dict[int, int] = {}
    comp_poly_cache: dict[int, list[int]] = {}
    hard_stats: dict[int, dict[str, int]] = {}
    dc_eval = make_del_contr_evaluator(disj_all, z_4, mp91)
    dc_checks_done = [0]

    # --- A. r_2 = 0, tau(F_3) = 3 ---
    t_t3 = time.perf_counter()
    a0, b0 = 7, 28
    cands = [t for t in l3 if t != a0 and t != b0 and (t & a0) and (t & b0)]
    ab_pairs = [p for p in l2 if (p & a0) and (p & b0)]
    nc = len(cands)
    c_adj = [sum(1 << j for j in range(nc) if (cands[i] & cands[j]) == 0) for i in range(nc)]
    c_sup4 = [sup4[t] for t in cands]
    c_hit4 = [hit4[t] for t in cands]
    pair_wits = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_pairs]
    cand_misses = [sum(1 << pi for pi, p in enumerate(ab_pairs) if (p & t) == 0) for t in cands]
    c_int1 = [sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1) for i in range(nc)]
    ab_int1 = [(1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0) for t in cands]
    all_ab = (1 << len(ab_pairs)) - 1

    tau3_b3_frac: dict[int, Fraction] = defaultdict(Fraction)
    tau3_masks: set[int] = set()
    tau3_completions = 0
    tau3_max_act4 = 0
    tau3_mod = 0

    def dfs_tau3(avail: int, cov: int, chosen: int, b3: int, bm: int, hm: int, m1_half: int) -> None:
        nonlocal tau3_completions, tau3_max_act4, tau3_mod
        if cov != all_ab:
            rem = all_ab ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                pi = lsb.bit_length() - 1
                w = pair_wits[pi] & avail
                c = w.bit_count()
                if c == 0:
                    return
                if c < bc:
                    bc = c
                    bw = w
                    if c == 1:
                        break
                tmp ^= lsb
            cur = avail
            wt = bw
            while wt:
                lsb = wt & -wt
                v = lsb.bit_length() - 1
                cur ^= lsb
                dfs_tau3(
                    cur & ~c_adj[v],
                    cov | cand_misses[v],
                    chosen | lsb,
                    b3 + 1,
                    bm | c_sup4[v],
                    hm & c_hit4[v],
                    m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
                )
                wt ^= lsb
            return
        if avail == 0:
            tau3_completions += 1
            tau3_b3_frac[b3] += Fraction(1890, m1_half)
            actm = hm & ~bm
            tau3_masks.add(actm)
            if actm.bit_count() > tau3_max_act4:
                tau3_max_act4 = actm.bit_count()
            ih_dc = dc_eval(actm)
            ih_dp = solve_graph_indep_mod(
                actm, disj_all, z_4, mp91, comp_val_cache, comp_poly_cache, hard_stats, True
            )
            assert ih_dc == ih_dp
            tau3_mod = (tau3_mod + term_weight(b3, bm.bit_count()) * ih_dc * 1890 * inv_mod(m1_half)) % mp91
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        dfs_tau3(avail ^ lsb, cov, chosen, b3, bm, hm, m1_half)
        dfs_tau3(
            (avail ^ lsb) & ~c_adj[v],
            cov,
            chosen | lsb,
            b3 + 1,
            bm | c_sup4[v],
            hm & c_hit4[v],
            m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
        )

    dfs_tau3((1 << nc) - 1, 0, 0, 2, sup4[a0] | sup4[b0], hit4[a0] & hit4[b0], 1)
    assert tau3_completions == 4937 and len(tau3_masks) == 1203 and tau3_max_act4 == 24
    tau3_b3_hist = {k: int(v) for k, v in sorted(tau3_b3_frac.items()) if v.denominator == 1}
    assert tau3_b3_hist == {6: 10080, 7: 91800, 8: 181440, 9: 146160, 10: 43134}
    assert tau3_mod == REF_TAU3_MOD_P
    dt_t3 = time.perf_counter() - t_t3
    print(f"  [n=9] tau=3 closed mod P in {dt_t3:.2f}s (472,614 families)", flush=True)

    # --- B. r_2 = 0, tau(F_3) = 2 ---
    t_t2 = time.perf_counter()
    orbs7 = generate_graph_orbits(7)
    p7 = [(i, j) for j in range(1, 7) for i in range(j)]
    p7_m = [sum(1 << (x + 2) for x in p) for p in p7]
    hit_p_by_p = [sum(1 << j for j, p2 in enumerate(p7_m) if (p1 & p2) != 0) for p1 in p7_m]
    c_tris = [(1 << 0) | (1 << 1) | (1 << (w + 2)) for w in range(7)]
    c_sup = [sup4[t] for t in c_tris]
    c_hit = [hit4[t] for t in c_tris]
    cm_sup = [0] * 128
    cm_hit = [all126] * 128
    cm_common = [511] + [0] * 127
    for b in range(7):
        bit = 1 << b
        sp = c_sup[b]
        ht = c_hit[b]
        cm_common[bit] = 1 << (b + 2)
        for m in range(bit):
            cm_sup[bit | m] = cm_sup[m] | sp
            cm_hit[bit | m] = cm_hit[m] & ht

    only01 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 3)
    no01 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 0)
    lr_mask = all126 ^ only01 ^ no01
    all21 = (1 << 21) - 1
    one_plus_z = (1 + z_4) % mp91

    tau2_b3_frac: dict[int, Fraction] = defaultdict(Fraction)
    noniso_val_cache: dict[int, int] = {}
    tau2_mod = 0
    tau2_nonzero_q = 0
    tau2_zero_q_batches = 0

    for g0m, g0o in orbs7:
        if g0m == 0:
            continue
        b4_0 = 0
        hm_0 = all126
        ag1_m = all21
        v0 = 511
        g0t: list[int] = []
        for idx in range(21):
            if (g0m >> idx) & 1:
                t = 1 | p7_m[idx]
                g0t.append(t)
                b4_0 |= sup4[t]
                hm_0 &= hit4[t]
                ag1_m &= hit_p_by_p[idx]
                v0 &= t
        b3_0 = len(g0t)
        cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0t)]
        ag1 = [idx for idx in range(21) if (ag1_m >> idx) & 1]
        if b3_0 == 1:
            eu, ev = p7[g0m.bit_length() - 1]
            rest = [i for i in range(7) if i != eu and i != ev]
            ag1_edge_to_bit = {frozenset(p7[idx]): i for i, idx in enumerate(ag1)}
            perms = []
            for p01 in ((eu, ev), (ev, eu)):
                for p26 in itertools.permutations(rest):
                    mp = {eu: p01[0], ev: p01[1]}
                    for r_i, v_r in enumerate(rest):
                        mp[v_r] = p26[r_i]
                    perms.append([ag1_edge_to_bit[frozenset((mp[p7[idx][0]], mp[p7[idx][1]]))] for idx in ag1])
            g1_orbs: dict[int, int] = {}
            for g1s in range(1, 1 << len(ag1)):
                best = g1s
                for bm in perms:
                    cur = 0
                    for j in range(len(ag1)):
                        if (g1s >> j) & 1:
                            cur |= 1 << bm[j]
                    if cur < best:
                        best = cur
                g1_orbs[best] = g1_orbs.get(best, 0) + 1
            g1_items = list(g1_orbs.items())
        else:
            g1_items = [(g1s, 1) for g1s in range(1, 1 << len(ag1))]

        for g1s, g1_mult in g1_items:
            b4_1 = b4_0
            hm_1 = hm_0
            b3_1 = b3_0 + g1s.bit_count()
            v1 = v0
            g1t: list[int] = []
            for k_i in range(len(ag1)):
                if (g1s >> k_i) & 1:
                    t = 2 | p7_m[ag1[k_i]]
                    g1t.append(t)
                    b4_1 |= sup4[t]
                    hm_1 &= hit4[t]
                    v1 &= t
            lr = (hm_1 & ~b4_1) & lr_mask
            q_base = (hm_1 & ~b4_1) & no01
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1t)]
            p_miss = [sum(1 << ci for ci in range(7) if (p & c_tris[ci]) == 0) for p in cand_p01]

            zero_q_batches: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
            for cm in range(128):
                b3 = b3_1 + cm.bit_count()
                if b3 < 3 or (v1 & cm_common[cm]) != 0:
                    continue
                h2 = sum(1 for pm in p_miss if (pm & cm) == 0)
                w_frac = Fraction(36 * g0o * g1_mult, h2)
                tau2_b3_frac[b3] += w_frac
                qm = q_base & cm_hit[cm]
                b4_m_tot = b4_1 | cm_sup[cm]
                b4 = b4_m_tot.bit_count()
                v01_m = (hm_1 & ~b4_m_tot) & only01
                v01_cnt = v01_m.bit_count()
                if qm == 0:
                    zero_q_batches[(b3, b4, v01_cnt)] += w_frac
                else:
                    tau2_nonzero_q += 1
                    iso_01 = 0
                    noniso_act = lr | qm
                    tv = v01_m
                    while tv:
                        lsb = tv & -tv
                        idx_v = lsb.bit_length() - 1
                        tv ^= lsb
                        if (disj_all[idx_v] & qm) == 0:
                            iso_01 += 1
                        else:
                            noniso_act |= lsb
                    ih_ni = noniso_val_cache.get(noniso_act)
                    if ih_ni is None:
                        ih_ni = solve_graph_indep_mod(
                            noniso_act,
                            disj_all,
                            z_4,
                            mp91,
                            comp_val_cache,
                            comp_poly_cache,
                            hard_stats,
                            True,
                            dc_eval,
                            dc_checks_done,
                        )
                        noniso_val_cache[noniso_act] = ih_ni
                    ih_tot = (ih_ni * pow(one_plus_z, iso_01, mp91)) % mp91
                    num_w = (36 * g0o * g1_mult) % mp91
                    tau2_mod = (tau2_mod + term_weight(b3, b4) * ih_tot * num_w * inv_mod(h2)) % mp91

            if zero_q_batches:
                tau2_zero_q_batches += len(zero_q_batches)
                ih_lr = noniso_val_cache.get(lr)
                if ih_lr is None:
                    ih_lr = solve_graph_indep_mod(
                        lr,
                        disj_all,
                        z_4,
                        mp91,
                        comp_val_cache,
                        comp_poly_cache,
                        hard_stats,
                        True,
                        dc_eval,
                        dc_checks_done,
                    )
                    noniso_val_cache[lr] = ih_lr
                for (b3, b4, v01_cnt), w_batch in zero_q_batches.items():
                    ih_tot = (ih_lr * pow(one_plus_z, v01_cnt, mp91)) % mp91
                    w_mod = ((w_batch.numerator % mp91) * inv_mod(w_batch.denominator)) % mp91
                    tau2_mod = (tau2_mod + term_weight(b3, b4) * ih_tot * w_mod) % mp91

    tau2_b3_hist = {k: int(v) for k, v in sorted(tau2_b3_frac.items())}
    assert all(v.denominator == 1 for v in tau2_b3_frac.values())
    assert tau2_b3_hist[3] == 13860
    dt_t2 = time.perf_counter() - t_t2
    print(
        f"  [n=9] tau=2 closed mod P in {dt_t2:.2f}s (families={sum(tau2_b3_hist.values())}, comps={len(comp_val_cache)})",
        flush=True,
    )

    # --- C. r_2 = 0, tau(F_3) = 1 (b_3 >= 3) ---
    t_t1 = time.perf_counter()
    orbs8 = generate_graph_orbits(8)
    edges8_19 = [(1 << (u + 1)) | (1 << (v + 1)) for v in range(1, 8) for u in range(v)]
    e8_tris = [(1 << 0) | e for e in edges8_19]
    e8_sup4 = [sup4[t] for t in e8_tris]
    e8_hit4 = [hit4[t] for t in e8_tris]
    tau1_b3_hist: Counter[int] = Counter()
    tau1_mod = 0
    tau1_masks_seen: dict[int, int] = {}

    for gmask, gorb in orbs8:
        b3 = gmask.bit_count()
        if b3 < 3:
            continue
        common = 510
        bm = 0
        hm = all126
        tmp = gmask
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            common &= edges8_19[ei]
            bm |= e8_sup4[ei]
            hm &= e8_hit4[ei]
            tmp ^= lsb
        h1 = 1 + common.bit_count()
        assert (9 * gorb) % h1 == 0
        w_t1 = (9 * gorb) // h1
        tau1_b3_hist[b3] += w_t1
        actm = hm & ~bm
        ih_1 = tau1_masks_seen.get(actm)
        if ih_1 is None:
            ih_1 = solve_graph_indep_mod(
                actm,
                disj_all,
                z_4,
                mp91,
                comp_val_cache,
                comp_poly_cache,
                hard_stats,
                True,
                dc_eval,
                dc_checks_done,
            )
            tau1_masks_seen[actm] = ih_1
        tau1_mod = (tau1_mod + term_weight(b3, bm.bit_count()) * ih_1 * (w_t1 % mp91)) % mp91

    # Verify tau = 1 b_3-by-b_3 counts against exact inclusion-exclusion on [9]
    for b3 in range(3, 29):
        ie_expected = 9 * math.comb(28, b3) - 36 * math.comb(7, b3) + 84 * math.comb(1, b3)
        assert tau1_b3_hist[b3] == ie_expected, (b3, tau1_b3_hist[b3], ie_expected)

    # Verify exact b_3 = 3 and b_3 = 4 total intersecting counts across tau = 1 + 2 + 3
    assert tau1_b3_hist[3] + tau2_b3_hist[3] == 42084
    adj3_9 = [sum(1 << j for j in range(84) if (l3[i] & l3[j]) == 0) for i in range(84)]
    exact_b3_4 = 0
    all84 = (1 << 84) - 1
    for i in range(84):
        fi = adj3_9[i]
        for j in range(i + 1, 84):
            if (fi >> j) & 1:
                continue
            fij = fi | adj3_9[j]
            for k in range(j + 1, 84):
                if (fij >> k) & 1:
                    continue
                fijk = fij | adj3_9[k]
                above = all84 ^ ((1 << (k + 1)) - 1)
                exact_b3_4 += (above & ~fijk).bit_count()
    assert tau1_b3_hist[4] + tau2_b3_hist[4] == exact_b3_4 == 386001
    dt_t1 = time.perf_counter() - t_t1
    print(
        f"  [n=9] tau=1 closed mod P in {dt_t1:.2f}s (unique_masks={len(tau1_masks_seen)}, comps={len(comp_val_cache)})",
        flush=True,
    )

    # --- D. r_2 = 0, b_3 = 2 (adj: 756, disj: 1,890) ---
    t_b2 = time.perf_counter()
    b3_2_mod = 0
    b3_2_details: dict[str, dict[str, object]] = {}
    for lbl, mult_2, f3_pair in [("adj", 756, [7, 11]), ("disj", 1890, [7, 28])]:
        bm = sup4[f3_pair[0]] | sup4[f3_pair[1]]
        hm = hit4[f3_pair[0]] & hit4[f3_pair[1]]
        actm = hm & ~bm
        b4 = bm.bit_count()
        cadj = build_comp_adj(actm, disj_all)
        pre_a = _greedy_frontier_order_seed(cadj, seed=29, trials=300)
        pre_b = _greedy_frontier_order_seed(cadj, seed=911, trials=300)
        assert pre_a[4] != pre_b[4]
        val_a, ms_a = _eval_comp_scalar_mod(cadj, z_4, mp91, pre_a)
        val_b, ms_b = _eval_comp_scalar_mod(cadj, z_4, mp91, pre_b)
        assert val_a == val_b, f"b3=2 {lbl} dual-order mismatch"
        contrib = (term_weight(2, b4) * val_a * mult_2) % mp91
        b3_2_mod = (b3_2_mod + contrib) % mp91
        b3_2_details[lbl] = {
            "multiplicity": mult_2,
            "b4": b4,
            "act4_vertices": len(cadj),
            "w_a": pre_a[3],
            "w_b": pre_b[3],
            "max_states_a": ms_a,
            "max_states_b": ms_b,
            "I_H_mod_P": str(val_a),
            "contrib_mod_P": str(contrib),
        }
    dt_b2 = time.perf_counter() - t_b2
    print(f"  [n=9] b_3=2 closed mod P in {dt_b2:.2f}s (dual-ordering verified)", flush=True)

    return {
        "elapsed_sec": round(time.perf_counter() - t_all, 3),
        "tau3": {
            "elapsed_sec": round(dt_t3, 3),
            "completions": tau3_completions,
            "unique_masks": len(tau3_masks),
            "max_act4": tau3_max_act4,
            "families_by_b3": tau3_b3_hist,
            "total_families": sum(tau3_b3_hist.values()),
            "mod_P": str(tau3_mod),
        },
        "tau2": {
            "elapsed_sec": round(dt_t2, 3),
            "nonzero_q_cases": tau2_nonzero_q,
            "zero_q_batches": tau2_zero_q_batches,
            "unique_noniso_masks": len(noniso_val_cache),
            "families_by_b3": {str(k): v for k, v in tau2_b3_hist.items()},
            "total_families": sum(tau2_b3_hist.values()),
            "mod_P": str(tau2_mod),
        },
        "tau1": {
            "elapsed_sec": round(dt_t1, 3),
            "unique_masks": len(tau1_masks_seen),
            "total_families": sum(tau1_b3_hist.values()),
            "b3_3_to_4_verified_exact": True,
            "mod_P": str(tau1_mod),
        },
        "b3_2": {
            "elapsed_sec": round(dt_b2, 3),
            "details": b3_2_details,
            "mod_P": str(b3_2_mod),
        },
        "stats": {
            "total_unique_big_comps": len(comp_val_cache),
            "kronecker_easy_comps": len(comp_poly_cache),
            "hard_dual_order_comps": len(hard_stats),
            "hard_max_width": max((d["w_a"] for d in hard_stats.values()), default=0),
            "hard_max_states": max((d["max_states_a"] for d in hard_stats.values()), default=0),
            "dc_crosschecked_comps": dc_checks_done[0],
        },
    }


# ---------------------------------------------------------------------------
# 6. Orbit-Reduced Cluster Expansion for KG(9, 4) & H_1 (b_3 = 1) + I_{tau<=1}
# ---------------------------------------------------------------------------


def _graph_canon_key(la: list[int]) -> tuple[int, ...]:
    """WL-1 canonical graph isomorphism key for connected graphs up to ~12 vertices."""
    k = len(la)
    if k <= 2:
        return (k, sum(a.bit_count() for a in la))
    col = [a.bit_count() for a in la]
    for _ in range(3):
        sigs = [(col[u], tuple(sorted(col[w] for w in range(k) if (la[u] >> w) & 1))) for u in range(k)]
        uniq = sorted(set(sigs))
        mp = {s: i for i, s in enumerate(uniq)}
        col = [mp[s] for s in sigs]
        if len(uniq) == k:
            order = sorted(range(k), key=lambda u: col[u])
            pos = [0] * k
            for i, u in enumerate(order):
                pos[u] = i
            return tuple(sum(1 << pos[w] for w in range(k) if (la[u] >> w) & 1) for u in order)
    by_c: dict[int, list[int]] = defaultdict(list)
    for u, c in enumerate(col):
        by_c[c].append(u)
    groups = [by_c[c] for c in sorted(by_c)]
    prod_sz = 1
    for g in groups:
        for i in range(2, len(g) + 1):
            prod_sz *= i
    if prod_sz <= 64:
        best: tuple[int, ...] | None = None
        for ch in itertools.product(*(itertools.permutations(g) for g in groups)):
            perm = [v for tup in ch for v in tup]
            pos = [0] * k
            for i, u in enumerate(perm):
                pos[u] = i
            t = tuple(sum(1 << pos[w] for w in range(k) if (la[u] >> w) & 1) for u in perm)
            if best is None or t < best:
                best = t
        assert best is not None
        return best
    order = [u for g in groups for u in g]
    pos = [0] * k
    for i, u in enumerate(order):
        pos[u] = i
    return tuple(sum(1 << pos[w] for w in range(k) if (la[u] >> w) & 1) for u in order)


def _cluster_expansion_coeffs(
    adj: list[int],
    group_perms: list[list[int]],
    band_defs: list[tuple[int, int, int]],
    max_d: int,
    verify_sz: int = 7,
) -> list[int]:
    """Compute log(I(G, z)) coeffs up to z^{max_d} via group-orbit clusters + non-cut extension."""
    g_order = len(group_perms)
    to_rep = {r: defaultdict(list) for r, _bm, _cnt in band_defs}
    for p in group_perms:
        for r, _bm, _cnt in band_defs:
            to_rep[r][p.index(r)].append(p)

    def canon_cluster(mask: int) -> tuple[int, int]:
        r = band_defs[-1][0]
        band = mask & band_defs[-1][1]
        for r_cand, b_mask, _cnt in band_defs:
            part = mask & b_mask
            if part:
                r = r_cand
                band = part
                break
        verts: list[int] = []
        tm = mask
        while tm:
            lb = tm & -tm
            verts.append(lb.bit_length() - 1)
            tm ^= lb
        bverts: list[int] = []
        tb = band
        while tb:
            lb = tb & -tb
            bverts.append(lb.bit_length() - 1)
            tb ^= lb
        best: int | None = None
        aut = 0
        for v in bverts:
            for p in to_rep[r][v]:
                nm = 0
                for x in verts:
                    nm |= 1 << p[x]
                if best is None or nm < best:
                    best = nm
                    aut = 1
                elif nm == best:
                    aut += 1
        assert best is not None
        return best, g_order // aut

    orbs_by_sz: list[dict[int, int]] = [
        {},
        {1 << r: cnt for r, _bm, cnt in band_defs},
    ]
    for sz in range(2, max_d):
        nxt: dict[int, int] = {}
        for m in orbs_by_sz[sz - 1]:
            nb = 0
            tm = m
            while tm:
                lb = tm & -tm
                nb |= adj[lb.bit_length() - 1]
                tm ^= lb
            nb &= ~m
            while nb:
                lb = nb & -nb
                nb ^= lb
                nm = m | lb
                if nm in nxt:
                    continue
                cm, orb = canon_cluster(nm)
                if cm not in nxt:
                    nxt[cm] = orb
        orbs_by_sz.append(nxt)

    l_scale = math.lcm(*range(1, max_d + 1))
    local_cache: dict[tuple[tuple[int, ...], int], list[int]] = {}

    def get_loc_adj(mask: int) -> list[int]:
        verts: list[int] = []
        tm = mask
        while tm:
            lb = tm & -tm
            verts.append(lb.bit_length() - 1)
            tm ^= lb
        k = len(verts)
        la = [0] * k
        for i in range(k):
            ai = adj[verts[i]]
            for j in range(i + 1, k):
                if (ai >> verts[j]) & 1:
                    la[i] |= 1 << j
                    la[j] |= 1 << i
        return la

    def c_scaled(loc_adj: list[int], d_need: int) -> list[int]:
        key = (_graph_canon_key(loc_adj), d_need)
        cached = local_cache.get(key)
        if cached is not None:
            return cached
        k_sz = len(loc_adj)
        if k_sz == 1:
            res = [0] + [((-1) ** (d - 1)) * (l_scale // d) for d in range(1, d_need + 1)]
            local_cache[key] = res
            return res
        dp_poly = [[1] + [0] * d_need for _ in range(1 << k_sz)]
        for i in range(k_sz):
            bit = 1 << i
            li = loc_adj[i]
            for u_m in range(bit, 1 << k_sz):
                if u_m & bit:
                    pe = dp_poly[u_m ^ bit]
                    pi = dp_poly[(u_m ^ bit) & ~li]
                    cur = dp_poly[u_m]
                    for d in range(1, d_need + 1):
                        cur[d] = pe[d] + pi[d - 1]
        c_tot = [0] * (d_need + 1)
        for u_m in range(1, 1 << k_sz):
            sign = -1 if ((k_sz - u_m.bit_count()) & 1) else 1
            p = dp_poly[u_m]
            kl = [0] * (d_need + 1)
            for kd in range(1, d_need + 1):
                sv = kd * p[kd]
                for j in range(1, kd):
                    sv -= kl[j] * p[kd - j]
                kl[kd] = sv
                c_tot[kd] += sign * sv * (l_scale // kd)
        local_cache[key] = c_tot
        return c_tot

    def non_cut_count(la: list[int]) -> int:
        k = len(la)
        full = (1 << k) - 1
        cnt = 0
        for skip in range(k):
            rem = full ^ (1 << skip)
            start = 1 if skip == 0 else 0
            vis = 1 << start
            q = [start]
            qi = 0
            while qi < len(q):
                u = q[qi]
                qi += 1
                nb = la[u] & rem & ~vis
                while nb:
                    lb = nb & -nb
                    vis |= lb
                    q.append(lb.bit_length() - 1)
                    nb ^= lb
            if vis == rem:
                cnt += 1
        return cnt

    tot_log = [Fraction(0)] * (max_d + 1)
    for sz in range(1, max_d):
        for m, orb in orbs_by_sz[sz].items():
            cs = c_scaled(get_loc_adj(m), max_d)
            for d in range(sz, max_d + 1):
                if cs[d]:
                    tot_log[d] += orb * cs[d]

    # Cross-check non_cut_count identity at verify_sz
    if verify_sz < max_d:
        direct_v = sum(
            orb * c_scaled(get_loc_adj(m), verify_sz)[verify_sz]
            for m, orb in orbs_by_sz[verify_sz].items()
        )
        ext_v = Fraction(0)
        for m, orb in orbs_by_sz[verify_sz - 1].items():
            nb = 0
            tm = m
            while tm:
                lb = tm & -tm
                nb |= adj[lb.bit_length() - 1]
                tm ^= lb
            nb &= ~m
            while nb:
                lb = nb & -nb
                nb ^= lb
                la = get_loc_adj(m | lb)
                ext_v += Fraction(orb * c_scaled(la, verify_sz)[verify_sz], non_cut_count(la))
        assert ext_v == direct_v

    # Expand orbs_by_sz[max_d - 1] -> max_d via non_cut_count
    for m, orb in orbs_by_sz[max_d - 1].items():
        nb = 0
        tm = m
        while tm:
            lb = tm & -tm
            nb |= adj[lb.bit_length() - 1]
            tm ^= lb
        nb &= ~m
        while nb:
            lb = nb & -nb
            nb ^= lb
            la = get_loc_adj(m | lb)
            tot_log[max_d] += Fraction(orb * c_scaled(la, max_d)[max_d], non_cut_count(la))

    log_g = [Fraction(0)] * (max_d + 1)
    for d in range(1, max_d + 1):
        assert tot_log[d].denominator == 1
        log_g[d] = Fraction(int(tot_log[d]), l_scale)
    c_g = [Fraction(0)] * (max_d + 1)
    c_g[0] = Fraction(1)
    for d in range(1, max_d + 1):
        c_g[d] = sum(j * log_g[j] * c_g[d - j] for j in range(1, d + 1)) / d
        assert c_g[d].denominator == 1
    return [int(x) for x in c_g]


def compute_extended_ck_and_tau1_kg94(mp91: int) -> dict[str, object]:
    """Compute I_{tau<=1}(KG(9,4)), c_0..c_{10}(KG(9,4)), and c_0..c_9(H_1), with KG(7,3) checks."""
    t0 = time.perf_counter()

    # 1. Cross-check cluster expansion on KG(7, 3) (all c_0..c_8 vs exact)
    l3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    v0_7 = 7
    g28_7 = (
        [x for x in l3_7 if (x & v0_7).bit_count() == 1]
        + [x for x in l3_7 if (x & v0_7).bit_count() == 2]
    )
    # Wait: in KG(7,3), a 3-set in N_bar(v_0) hits v_0 in 1 or 2 pts (4 + 12 = 16? No: 3*C(4,2) + 3*4 = 18 + 12 = 30 sets!)
    assert len(g28_7) == 30
    idx7 = {x: i for i, x in enumerate(g28_7)}
    adj7_nbar = [sum(1 << j for j in range(30) if (g28_7[i] & g28_7[j]) == 0) for i in range(30)]
    perms7 = []
    for p3 in itertools.permutations(range(3)):
        for p4 in itertools.permutations(range(3, 7)):
            mp = list(p3) + list(p4)
            perm = [0] * 30
            for i, x in enumerate(g28_7):
                nx = 0
                for b in range(7):
                    if (x >> b) & 1:
                        nx |= 1 << mp[b]
                perm[i] = idx7[nx]
            perms7.append(perm)
    c_nbar7 = _cluster_expansion_coeffs(
        adj7_nbar, perms7, [(0, (1 << 18) - 1, 18), (18, ((1 << 12) - 1) << 18, 12)], max_d=7, verify_sz=6
    )
    c_kg73_ce = [1] + [(35 * c_nbar7[d - 1]) // d for d in range(1, 9)]
    adj7_full = [sum(1 << j for j in range(35) if (l3_7[i] & l3_7[j]) == 0) for i in range(35)]
    poly7_exact = _solve_comp_poly_kronecker(adj7_full)
    assert c_kg73_ce == poly7_exact[:9]

    # 2. Exact closed form for tau(F_4) <= 1 in KG(9, 4) (cross-checked on KG(7, 3) above)
    c_kg94_tau1 = [1] + [0] * 56
    for s in range(1, 5):
        sgn = 1 if (s & 1) else -1
        m_sz = math.comb(9 - s, 4 - s)
        coef = math.comb(9, s)
        for d in range(1, m_sz + 1):
            c_kg94_tau1[d] += sgn * coef * math.comb(m_sz, d)
    assert c_kg94_tau1[0] == 1 and c_kg94_tau1[1] == 126 and c_kg94_tau1[2] == 7560
    assert c_kg94_tau1[54] == 13860 and c_kg94_tau1[55] == 504 and c_kg94_tau1[56] == 9

    a1 = [1, 1] + [a_block_small(1, m) for m in range(2, 8)]
    w4 = a1[4] - 1
    b3_0_tau1_mod_p = (
        pow(a1[7], 8, mp91)
        * pow(a1[6], 28, mp91)
        * (
            9 * pow(a1[5] + w4, 56, mp91)
            - 36 * pow(a1[5], 35, mp91) * pow(a1[5] + w4, 21, mp91)
            + 84 * pow(a1[5], 50, mp91) * pow(a1[5] + w4, 6, mp91)
            - 126 * w4 * pow(a1[5], 55, mp91)
            - 56 * pow(a1[5], 56, mp91)
        )
    ) % mp91
    b3_0_tau1_sum_check = (
        pow(a1[7], 8, mp91)
        * pow(a1[6], 28, mp91)
        * sum(c_kg94_tau1[j] * pow(w4, j, mp91) * pow(a1[5], 56 - j, mp91) for j in range(57))
    ) % mp91
    assert b3_0_tau1_mod_p == b3_0_tau1_sum_check

    # 3. KG(9, 4) c_0..c_10 via S_4 x S_5 cluster expansion on N_bar(v_0)
    t_kg = time.perf_counter()
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 4)]
    v0 = 0b000001111
    t1_sets = [x for x in l4 if (x & v0).bit_count() == 1]
    t2_sets = [x for x in l4 if (x & v0).bit_count() == 2]
    t3_sets = [x for x in l4 if (x & v0).bit_count() == 3]
    g120 = t1_sets + t2_sets + t3_sets
    idx120 = {x: i for i, x in enumerate(g120)}
    adj120 = [sum(1 << j for j in range(120) if (g120[i] & g120[j]) == 0) for i in range(120)]
    perms120 = []
    for p4 in itertools.permutations(range(4)):
        for p5 in itertools.permutations(range(4, 9)):
            mp = list(p4) + list(p5)
            perm = [0] * 120
            for i, x in enumerate(g120):
                nx = 0
                for b in range(9):
                    if (x >> b) & 1:
                        nx |= 1 << mp[b]
                perm[i] = idx120[nx]
            perms120.append(perm)
    c_nbar = _cluster_expansion_coeffs(
        adj120,
        perms120,
        [
            (0, (1 << 40) - 1, 40),
            (40, ((1 << 60) - 1) << 40, 60),
            (100, ((1 << 20) - 1) << 100, 20),
        ],
        max_d=9,
        verify_sz=8,
    )
    c_kg94: list[int] = [1]
    for d in range(1, 11):
        val = 126 * c_nbar[d - 1]
        assert val % d == 0
        c_kg94.append(val // d)
    assert c_kg94[:9] == REF_KG94_C0_TO_C8
    dt_kg = time.perf_counter() - t_kg
    print(f"  [n=9] KG(9,4) c_0..c_10 computed in {dt_kg:.2f}s: c_9={c_kg94[9]}, c_10={c_kg94[10]}", flush=True)

    # 4. H_1 (b_3 = 1, 105 verts) c_0..c_9 via S_3 x S_6 cluster expansion
    t_h1 = time.perf_counter()
    h1_sets = [x for x in l4 if 1 <= (x & 7).bit_count() <= 2]
    assert len(h1_sets) == 105
    h1_idx = {x: i for i, x in enumerate(h1_sets)}
    adj_h1 = [sum(1 << j for j in range(105) if (h1_sets[i] & h1_sets[j]) == 0) for i in range(105)]
    perms_h1 = []
    for p3 in itertools.permutations(range(3)):
        for p6 in itertools.permutations(range(3, 9)):
            mp = list(p3) + list(p6)
            perm = [0] * 105
            for i, x in enumerate(h1_sets):
                nx = 0
                for b in range(9):
                    if (x >> b) & 1:
                        nx |= 1 << mp[b]
                perm[i] = h1_idx[nx]
            perms_h1.append(perm)
    s1_first = min(i for i, x in enumerate(h1_sets) if (x & 7).bit_count() == 1)
    s2_first = min(i for i, x in enumerate(h1_sets) if (x & 7).bit_count() == 2)
    s1_mask = sum(1 << i for i, x in enumerate(h1_sets) if (x & 7).bit_count() == 1)
    s2_mask = sum(1 << i for i, x in enumerate(h1_sets) if (x & 7).bit_count() == 2)
    c_h1 = _cluster_expansion_coeffs(
        adj_h1,
        perms_h1,
        [(s1_first, s1_mask, 60), (s2_first, s2_mask, 45)],
        max_d=9,
        verify_sz=8,
    )
    assert c_h1[:4] == [1, 105, 5220, 163610]
    dt_h1 = time.perf_counter() - t_h1
    print(f"  [n=9] H_1 (b_3=1) c_0..c_9 computed in {dt_h1:.2f}s: c_9={c_h1[9]}", flush=True)

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "kg73_cluster_expansion_c0_to_c8_match": True,
        "kg94_c0_to_c10": c_kg94,
        "kg94_tau1_le_exact_c0_to_c10": c_kg94_tau1[:11],
        "kg94_tau2_ge_exact_c0_to_c10": [c_kg94[j] - c_kg94_tau1[j] for j in range(11)],
        "b3_0_tau1_le_mod_P": str(b3_0_tau1_mod_p),
        "h1_b3_1_c0_to_c9": c_h1,
    }


# ---------------------------------------------------------------------------
# 7. Updated Target Residue, Centered Bound, & Mixed-CRT Tradeoff Profile
# ---------------------------------------------------------------------------


def analyze_updated_target_and_mixed_crt(
    mp91: int,
    r2_ge1_res: dict[str, object],
    r2_zero_res: dict[str, object],
    ck_res: dict[str, object],
) -> dict[str, object]:
    """Combine all newly closed mod-P residues, shrink q_rem, and profile T = 3^A * 2^D * 5^C * 41^B."""
    a1 = [1, 1] + [a_block_small(1, m) for m in range(2, 8)]
    w3 = a1[3] - 1
    w4 = a1[4] - 1

    r_ge1_net = int(r2_ge1_res["tilde_r2_ge1_net_mod_P"])
    r_tau3 = int(r2_zero_res["tau3"]["mod_P"])
    r_tau2 = int(r2_zero_res["tau2"]["mod_P"])
    r_tau1 = int(r2_zero_res["tau1"]["mod_P"])
    r_b3_2 = int(r2_zero_res["b3_2"]["mod_P"])

    # Sanity check against previous target after tau=3
    assert (-r_ge1_net - r_tau3) % mp91 == REF_REM_TARGET_AFTER_TAU3

    # Target remaining for (b_3 = 0 + b_3 = 1) after closing tau = 1, 2, 3 and b_3 = 2!
    rem_target_b3_0_1 = (-r_ge1_net - r_tau3 - r_tau2 - r_tau1 - r_b3_2) % mp91

    # Centered contributions inside b_3 = 0 (all tau<=1 + c_0..c_10^{tau>=2}) and b_3 = 1 (c_0..c_9)
    b3_0_tau1_mod = int(ck_res["b3_0_tau1_le_mod_P"])
    c_tau2_ge = ck_res["kg94_tau2_ge_exact_c0_to_c10"]
    b3_0_low_tau2_mod = (
        pow(a1[7], 8, mp91)
        * pow(a1[6], 28, mp91)
        * sum(c_tau2_ge[j] * pow(w4, j, mp91) * pow(a1[5], 56 - j, mp91) for j in range(11))
    ) % mp91
    c_h1 = ck_res["h1_b3_1_c0_to_c9"]
    b3_1_low_mod = (
        84
        * pow(a1[7], 8, mp91)
        * w3
        * pow(a1[6], 27, mp91)
        * pow(a1[4], 6, mp91)
        * sum(c_h1[i] * pow(w4, i, mp91) * pow(a1[5], 50 - i, mp91) for i in range(10))
    ) % mp91

    known_all_mod = (
        r_ge1_net + r_tau3 + r_tau2 + r_tau1 + r_b3_2 + b3_0_tau1_mod + b3_0_low_tau2_mod + b3_1_low_mod
    ) % mp91
    rem_target_after_centered = (-known_all_mod) % mp91

    # Rigorous remainder upper bound U_rem:
    # - b_3 = 0, tau >= 2, 11 <= j <= 53 (Hilton-Milner: tau>=2 in KG(9,4) has size <= 53):
    #   c_j^{(tau >= 2)} <= C(126, j) - c_j^{(tau <= 1)}.
    c_kg94_tau1 = [1] + [0] * 56
    for s in range(1, 5):
        sgn = 1 if (s & 1) else -1
        m_sz = math.comb(9 - s, 4 - s)
        coef = math.comb(9, s)
        for d in range(1, m_sz + 1):
            c_kg94_tau1[d] += sgn * coef * math.comb(m_sz, d)
    ub_b3_0 = (a1[7] ** 8) * (a1[6] ** 28) * sum(
        (math.comb(126, j) - c_kg94_tau1[j]) * (w4**j) * (a1[5] ** (56 - j))
        for j in range(11, 54)
    )
    # - b_3 = 1, i >= 10: H_1 has 105 vertices (45 independent + 10 disjoint C_6's, max IS <= 50)
    ub_b3_1 = (
        84
        * (a1[7] ** 8)
        * w3
        * (a1[6] ** 27)
        * (a1[4] ** 6)
        * sum(math.comb(105, i) * (w4**i) * (a1[5] ** (50 - i)) for i in range(10, 51))
    )
    u_rem_new = ub_b3_0 + ub_b3_1
    q_rem_new = (u_rem_new + known_all_mod) // mp91
    q_rem_pure = u_rem_new // mp91

    # Compare against prior centered q_rem baseline (3,382 bits, 3^{2134})
    e3_need = (q_rem_new.bit_length() * 1000) // 1584
    while (3**e3_need) <= q_rem_new:
        e3_need += 1
    while (3 ** (e3_need - 1)) > q_rem_new:
        e3_need -= 1

    # Exact Mixed-CRT Tradeoff Profile: T = 3^A * 2^D * 5^C * 41^B > q_rem(K_0, K_1)
    # Using K_0 = j_0 (centering b_3=0 through j_0-1) and K_1 >= 10 (centering b_3=1 through K_1-1).
    # For T_non3 = 6560^K (D = 5*K, C = K, B = K) with K = K_0:
    # Note b_3 = 1 vanishes mod 6560^K whenever i >= K_1 (if K_1 >= K), OR if K_1 < K we need b_3 = 1 for i < K.
    l3 = math.log(3)
    l3_p = math.log(mp91) / l3
    l3_6560 = math.log(6560) / l3
    tradeoff_rows: list[dict[str, object]] = []
    for k0 in (9, 11, 14, 18, 22, 26, 30, 35, 40, 44, 48, 52):
        p0_tail = (a1[7] ** 8) * (a1[6] ** 28) * sum(
            (math.comb(126, j) - c_kg94_tau1[j]) * (w4**j) * (a1[5] ** (56 - j))
            for j in range(k0, 54)
        )
        # Suppose b_3=1 is centered up to K_1 = min(k0, 50) (or closed)
        k1 = min(k0, 51)
        p1_tail = (
            84
            * (a1[7] ** 8)
            * w3
            * (a1[6] ** 27)
            * (a1[4] ** 6)
            * sum(math.comb(105, i) * (w4**i) * (a1[5] ** (50 - i)) for i in range(k1, 51))
        )
        u_tot = max(1, p0_tail + p1_tail)
        l3_q = math.log(u_tot) / l3 - l3_p
        a_need = math.ceil(l3_q - k0 * l3_6560 + 1e-9)
        imin3_b0 = (2304 - a_need) // 16 + 1
        imin3_b1 = (2225 - a_need) // 16 + 1
        tradeoff_rows.append(
            {
                "K_center": k0,
                "T_non3_label": f"6560^{k0}",
                "T_non3_bits": (6560**k0).bit_length(),
                "q_rem_bits": (u_tot // mp91).bit_length(),
                "A_3adic_needed": a_need,
                "b3_0_3adic_min_isz": imin3_b0,
                "b3_0_3adic_max_isz": 53,
                "b3_1_3adic_min_isz": imin3_b1,
                "middle_band_gap_b3_0": (
                    "NONE (3-adic tail empty)"
                    if imin3_b0 > 53
                    else (f"[{k0}, {imin3_b0 - 1}]" if k0 < imin3_b0 else "CLOSED")
                ),
            }
        )

    # Also evaluate max possible non-3-adic factor 2^{5*56}*5^{56}*41^{56} = 6560^{56} (~710 bits)
    max_pure_6560_56_bits = (6560**56).bit_length()
    return {
        "rem_target_after_tau1_tau2_tau3_b3_2_mod_P": str(rem_target_b3_0_1),
        "b3_0_low_tau2_c0_to_c10_mod_P": str(b3_0_low_tau2_mod),
        "b3_1_low_c0_to_c9_mod_P": str(b3_1_low_mod),
        "rem_target_after_centered_mod_P": str(rem_target_after_centered),
        "ub_b3_0_bits": ub_b3_0.bit_length(),
        "ub_b3_1_bits": ub_b3_1.bit_length(),
        "U_rem_new_bits": u_rem_new.bit_length(),
        "q_rem_pure_bits": q_rem_pure.bit_length(),
        "q_rem_new_bits": q_rem_new.bit_length(),
        "prior_q_rem_bits": 3382,
        "bits_saved_vs_prior": 3382 - q_rem_new.bit_length(),
        "needed_pure_3_adic_T_exp": e3_need,
        "prior_needed_3_adic_T_exp": 2134,
        "max_6560_56_bits": max_pure_6560_56_bits,
        "mixed_crt_tradeoff_profile": tradeoff_rows,
        "obstruction_summary": (
            "Any T = 3^A * 2^D * 5^C * 41^B with D <= 5*K, C <= K, B <= K requires A >= ~2178 - 16*K + log3(C(126,K)), "
            "leaving an unbridged KG(9,4) tau>=2 middle band [K, L-1] with L = (2304 - A)//16 + 1 <= 53 for all K <= 48; "
            "even 6560^56 is only 711 bits vs 3,364-bit q_rem, and D > 280 or C,B > 56 fails to truncate KG(9,4)."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="CAR-O03 (9, 1) full assault & exact sector closures")
    parser.add_argument("--skip-n78", action="store_true", help="Skip n=7,8 cross-check stage (debug only)")
    args = parser.parse_args()

    t_start = time.perf_counter()
    print("[Stage 1] Verifying P = M'(9, 1) = 3^{126} + 2 Pocklington primality...", flush=True)
    prime_res = probe_m_prime_9_1()
    mp91 = (3**126) + 2

    if args.skip_n78:
        n78_res: dict[str, object] = {"skipped": True}
    else:
        print("[Stage 2] Running mandatory n = 7 (k=1..6) and n = 8 (k=1..7) exact cross-checks...", flush=True)
        n78_res = verify_n7_and_n8_crosschecks()
        print(f"  n = 7 & n = 8 cross-checks PASSED in {n78_res['elapsed_sec']}s", flush=True)

    print("[Stage 3] Rebuilding n = 9 r_2 >= 1 & verifying exact v_3 = 562 / 5266...", flush=True)
    prof_ge2, prof_r1, meta_r1 = build_n9_r2_ge1_profiles()
    r2_ge1_res = eval_n9_r2_ge1_and_v3(prof_ge2, prof_r1, mp91)
    print(f"  r_2 >= 1 & v_3 = 562/5266 PASSED in {meta_r1['elapsed_sec']}s", flush=True)

    print("[Stage 4] Closing r_2 = 0 sectors tau=3, tau=2, tau=1, and b_3=2 mod P...", flush=True)
    r2_zero_res = eval_n9_r2_zero_sectors_mod_p(mp91)

    print("[Stage 5] Computing I_{tau<=1}(KG(9,4)), c_0..c_10(KG(9,4)), and c_0..c_9(H_1)...", flush=True)
    ck_res = compute_extended_ck_and_tau1_kg94(mp91)

    print("[Stage 6] Updating target residue, q_rem, and Mixed-CRT tradeoff profile...", flush=True)
    crt_res = analyze_updated_target_and_mixed_crt(mp91, r2_ge1_res, r2_zero_res, ck_res)

    out = {
        "pair": "(9, 1)",
        "orbit_notation": "O_{1,9}",
        "status": "OPEN (irreducible middle-band wall at b_3 = 0,1; r_2=0 b_3 >= 2 & tau=1,2,3 CLOSED mod P)",
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "prime_certificate": prime_res,
        "n7_n8_crosschecks": n78_res,
        "r2_ge1_meta": meta_r1,
        "r2_ge1_and_v3": r2_ge1_res,
        "r2_zero_closed_sectors_mod_P": r2_zero_res,
        "extended_ck_and_tau1_kg94": ck_res,
        "updated_target_and_mixed_crt": crt_res,
    }

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    res_path = DATA_DIR / "results_n9_k1.json"
    with res_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(out, indent=2) + "\n")
    print(f"[Saved] {res_path} in {out['total_elapsed_sec']}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
