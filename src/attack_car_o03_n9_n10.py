#!/usr/bin/env python3
"""CAR-O03 Frontier Engine: n = 9 (k = 1, 2) & n = 10 (k >= 4) Non-Integrality & Barriers.

Pure Python stdlib (int / Fraction only; zero floats in exact checks).
Strict adherence to the 28-item Homonym Firewall:
- Always denote D_n(k) = fiber_n(k) / |L(n, k)| with explicit (k).
- Never conflate |L(n, k)|, fiber_n(k), and |O_{k,n}|.
- Always distinguish M(n, k) = A(k, n-1) + 2n and M'(n, k) = M(n, k) / gcd(M(n, k), 2n).

Packaged in src/ (reads/writes relative to ../data/); strict m <= 8 non-materialization.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.set_int_max_str_digits(2_000_000)

DATA_DIR = Path(__file__).resolve().parents[1] / "data"
EMBEDDED_B_N6 = ("677028", "404823", "594331", "503744", "311820")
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
EMBEDDED_N9_Q0_MOD_1E9P7 = {
    3: 325748103,
    4: 892394464,
    5: 597569492,
    6: 79862846,
    7: 610974914,
    8: 200515198,
}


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


def a_block(k: int, m: int) -> int:
    """Exact gap domain product A(k, m) strictly guarded to m <= 8 (never materializes m >= 9)."""
    assert 0 <= m <= 8, f"Refusing exact big-int a_block for m={m} >= 9"
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) * (1 << (m - b))
        ans *= (2 * b + 1) ** exp
    return ans


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    """Exact prime-power factorization {p: exponent} of A(k, m)."""
    pe: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) * (1 << (m - b))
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


D_LOG_GUARD = 100_000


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
    """Exact A(k, m) mod mod without materializing A(k, m) for m >= 9."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG_GUARD) - 1, (
            f"Refusing a_block_mod(k={k}, m={m}) when mod_bits={mod.bit_length()}"
        )
    if mod == 1:
        return 0
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


def pow_trunc_bounds(base: int, exp: int, prec: int = 128) -> tuple[int, int, int, int]:
    """Return (m_lb, s_lb, m_ub, s_ub) with m_lb * 2^s_lb <= base^exp <= m_ub * 2^s_ub."""
    assert 1 <= prec <= 128, f"Refusing prec={prec} > 128 in pow_trunc_bounds"
    if exp == 0:
        return 1, 0, 1, 0

    def mul_lb(m1: int, s1: int, m2: int, s2: int) -> tuple[int, int]:
        assert m1.bit_length() <= 128 and m2.bit_length() <= 128
        prod = m1 * m2
        sh = s1 + s2
        bl = prod.bit_length()
        if bl > prec:
            d = bl - prec
            return prod >> d, sh + d
        return prod, sh

    def mul_ub(m1: int, s1: int, m2: int, s2: int) -> tuple[int, int]:
        assert m1.bit_length() <= 128 and m2.bit_length() <= 128
        prod = m1 * m2
        sh = s1 + s2
        bl = prod.bit_length()
        if bl > prec:
            d = bl - prec
            mask = (1 << d) - 1
            return (prod >> d) + (1 if (prod & mask) else 0), sh + d
        return prod, sh

    bl = base.bit_length()
    if bl > prec:
        d = bl - prec
        mask = (1 << d) - 1
        bm_lb, bs_lb = base >> d, d
        bm_ub, bs_ub = (base >> d) + (1 if (base & mask) else 0), d
    else:
        bm_lb, bs_lb = base, 0
        bm_ub, bs_ub = base, 0
    rlm, rls = 1, 0
    rum, rus = 1, 0
    rem = exp
    while rem:
        if rem & 1:
            rlm, rls = mul_lb(rlm, rls, bm_lb, bs_lb)
            rum, rus = mul_ub(rum, rus, bm_ub, bs_ub)
        rem >>= 1
        if rem:
            bm_lb, bs_lb = mul_lb(bm_lb, bs_lb, bm_lb, bs_lb)
            bm_ub, bs_ub = mul_ub(bm_ub, bs_ub, bm_ub, bs_ub)
    return rlm, rls, rum, rus


def m_prime_n10_trunc_bounds(k: int, prec: int = 128) -> tuple[int, int, int, int, int]:
    """Return (g_10, m_lb, s_lb, m_ub, s_ub) bounding M'(10, k) without materializing A(k, 9)."""
    pe9 = a_block_prime_powers(k, 9)
    g_10 = 5 if k >= 2 else 1
    assert (a_block_mod(k, 9, 20) + 20) % 20 in (1, 3, 5, 7, 9, 11, 13, 15, 17, 19)
    assert math.gcd((a_block_mod(k, 9, 20) + 20) % 20, 20) == g_10
    m_lb, s_lb = 1, 0
    m_ub, s_ub = 1, 0
    for p, exp in sorted(pe9.items()):
        use_exp = exp - 1 if (g_10 == 5 and p == 5) else exp
        if use_exp == 0:
            continue
        pl, sl, pu, su = pow_trunc_bounds(p, use_exp, prec=prec)
        m_lb *= pl
        s_lb += sl
        m_ub *= pu
        s_ub += su
    m_ub += 1
    return g_10, m_lb, s_lb, m_ub, s_ub


def m_prime_n10_inv_mod_prime_power(k: int, p: int, e: int, mod_eval: int) -> int:
    """Compute M'(10, k)^{-1} mod p^e without materializing A(k, 9)."""
    assert k >= 2
    a9_lb, _ = pe_log2_bounds(a_block_prime_powers(k, 9))
    assert mod_eval.bit_length() <= (a9_lb // D_LOG_GUARD) - 1, (
        f"Refusing M'(10,{k}) modular reduction with mod_bits={mod_eval.bit_length()}"
    )
    pe9 = a_block_prime_powers(k, 9)
    if p != 5:
        a9_mod = a_block_mod(k, 9, mod_eval)
        inv5 = hensel_inv_prime_power(5, p, e)
        mp_mod = ((a9_mod + 20) * inv5) % mod_eval
    else:
        v5 = pe9[5]
        if v5 - 1 >= e:
            mp_mod = 4 % mod_eval
        else:
            e_rem = e - (v5 - 1)
            mod_rem = p ** e_rem
            u_mod = 1
            for q, exp in pe9.items():
                if q != 5:
                    u_mod = (u_mod * pow(q, exp, mod_rem)) % mod_rem
            mp_mod = (u_mod * (p ** (v5 - 1)) + 4) % mod_eval
    return hensel_inv_prime_power(mp_mod, p, e)


def d_act_formula(k: int, n: int) -> int:
    """Exact active product d_act(n, k) = prod_{m=2}^{n-2} A(k, m)^{C(n-1, m-1)} for n <= 10."""
    assert n <= 10
    ans = 1
    for m in range(2, n - 1):
        ans *= a_block(k, m) ** math.comb(n - 1, m - 1)
    return ans


def reduced_modulus(n: int, k: int) -> tuple[int, int, int]:
    """Return (M(n, k), g = gcd(M(n, k), 2n), M'(n, k)) strictly for n <= 9 (m <= 8)."""
    assert n <= 9, f"Refusing exact reduced_modulus for n={n} >= 10 (m={n - 1} >= 9)"
    ek = a_block(k, n - 1)
    m_full = ek + 2 * n
    g = math.gcd(m_full, 2 * n)
    return m_full, g, m_full // g


def hensel_inv_prime_power(a: int, p: int, e: int) -> int:
    """Compute a^{-1} mod p^e via quadratic Hensel lifting with minimal big-int powers."""
    if e <= 0:
        return 0
    if e == 1:
        return pow(a % p, -1, p)
    steps: list[int] = []
    cur_e = e
    while cur_e > 1:
        steps.append(cur_e)
        cur_e = (cur_e + 1) >> 1
    # Build p^{cur_e} chain bottom-up using squaring (and //p when odd).
    exps_rev = list(reversed(steps))
    mods = [p]
    cur_p_pow = p
    cur_exp = 1
    for te in exps_rev:
        if te == 2 * cur_exp:
            cur_p_pow = cur_p_pow * cur_p_pow
        else:
            assert te == 2 * cur_exp - 1
            cur_p_pow = (cur_p_pow * cur_p_pow) // p
        cur_exp = te
        mods.append(cur_p_pow)

    final_mod = mods[-1]
    a_red = a % final_mod
    x = pow(a_red % p, -1, p)
    for mod in mods[1:]:
        x = (x * (2 - (a_red % mod) * x)) % mod
    return x


def crt_from_prime_powers(residues: list[tuple[int, int, int, int]]) -> tuple[int, int]:
    """Combine [(rem_i, p_i, e_i, p_i^{e_i}), ...] via incremental CRT."""
    cur_val = 0
    cur_mod = 1
    for rem, p, e, mod in residues:
        if cur_mod == 1:
            cur_val = rem % mod
            cur_mod = mod
        else:
            inv_cm = hensel_inv_prime_power(cur_mod, p, e)
            k_val = ((rem - cur_val) * inv_cm) % mod
            cur_val += k_val * cur_mod
            cur_mod *= mod
    return cur_val, cur_mod


def ceil_log2_int_ratio(num: int, den: int) -> int:
    """Exact integer bit-length ceil(log2(num / den)) without floats."""
    if num <= den:
        return 0
    return ((num - 1) // den).bit_length()


# ---------------------------------------------------------------------------
# 2. Prime Probes & Deterministic Pocklington Certificate for M'(9, 1)
# ---------------------------------------------------------------------------


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit via bytearray sieve."""
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start : limit + 1 : step] = bytearray((limit - start) // step + 1)
    return [i for i, v in enumerate(is_p) if v]


def is_probable_prime(n: int) -> bool:
    """Deterministic MR for 64-bit, strong MR for larger integers."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d >>= 1
        s += 1
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def probe_n9_primes() -> dict[str, object]:
    """Deterministic Pocklington primality proof for M'(9,1) and prime probes for M'(9,2)."""
    t0 = time.perf_counter()

    # 1. M'(9, 1) = (3^128 + 18) / 9 = 3^126 + 2
    m_full_91, g_91, mp_91 = reduced_modulus(9, 1)
    assert g_91 == 9
    assert mp_91 == (3 ** 126) + 2
    assert (pow(3, 128, mp_91) + 18) % mp_91 == 0
    assert (pow(3, 126, mp_91) + 2) % mp_91 == 0

    # Factored part F of M'(9, 1) - 1 = 3^126 + 1:
    # 3^126 + 1 = (3^2 + 1) * ((3^14 + 1)/(3^2 + 1)) * ((3^42 + 1)/(3^14 + 1)) * ((3^126 + 1)/(3^42 + 1))
    # Prime factors of F: {2, 5, 29, 73, 2857, 16493, 530713, 1180369, 109688713}
    f_primes = [2, 5, 29, 73, 2857, 16493, 530713, 1180369, 109688713]
    for q in f_primes:
        assert is_probable_prime(q)
        # Smallest factors < 10^9 verified deterministically since bases cover > 2^64.
    f_part = 1
    for q in f_primes:
        f_part *= q
    assert (mp_91 - 1) % f_part == 0
    r_cofactor = (mp_91 - 1) // f_part
    assert f_part * f_part > mp_91  # Pocklington threshold: F > sqrt(N)!
    assert math.gcd(f_part, r_cofactor) == 1

    # Find explicit Pocklington witness a satisfying a^{N-1} == 1 (mod N)
    # and gcd(a^{(N-1)/q} - 1, N) == 1 for ALL q | F.
    pock_witness = None
    for a in range(2, 50):
        if pow(a, mp_91 - 1, mp_91) != 1:
            continue
        if all(math.gcd(pow(a, (mp_91 - 1) // q, mp_91) - 1, mp_91) == 1 for q in f_primes):
            pock_witness = a
            break
    assert pock_witness is not None

    # 2. M'(9, 2) = (3^128 * 5^8128 + 18) / 9 = 3^126 * 5^8128 + 2
    m_full_92, g_92, mp_92 = reduced_modulus(9, 2)
    assert g_92 == 9
    assert mp_92 == (3 ** 126) * (5 ** 8128) + 2

    primes_10m = sieve_primes(10_000_000)
    mp92_small_factors: list[dict[str, int]] = []
    for p in primes_10m:
        if p <= 5:
            continue
        if (pow(3, 126, p) * pow(5, 8128, p) + 2) % p == 0:
            v2 = (pow(3, 126, p * p) * pow(5, 8128, p * p) + 2) % (p * p) == 0
            mp92_small_factors.append({"p": p, "p2_divides": v2})
    assert [r["p"] for r in mp92_small_factors] == [1931, 6451]

    # Verify gcd(M'(9, k), A(k, m) - 1) == 1 for k = 1, 2 and m = 2..7
    gcds_k1 = [math.gcd(mp_91, a_block(1, m) - 1) for m in range(2, 8)]
    gcds_k2 = [math.gcd(mp_92, a_block(2, m) - 1) for m in range(2, 8)]
    assert all(g == 1 for g in gcds_k1)
    assert all(g == 1 for g in gcds_k2)

    # Also test M'(9, 2) compositeness via base-2 Fermat check
    m92_base2_fermat_one = pow(2, mp_92 - 1, mp_92) == 1
    assert not m92_base2_fermat_one  # divisible by 1931 and 6451

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "M_prime_9_1_digits": len(str(mp_91)),
        "M_prime_9_1_bits": mp_91.bit_length(),
        "M_prime_9_1_pocklington_prime": True,
        "M_prime_9_1_pocklington_F_digits": len(str(f_part)),
        "M_prime_9_1_pocklington_F_primes": f_primes,
        "M_prime_9_1_pocklington_witness": pock_witness,
        "M_prime_9_2_digits": len(str(mp_92)),
        "M_prime_9_2_bits": mp_92.bit_length(),
        "M_prime_9_2_prime_factors_le_10M": mp92_small_factors,
        "gcd_Mp_am_minus_1_eq_1_k1_k2": True,
    }


# ---------------------------------------------------------------------------
# 3. Exact S_nv Graph Orbit Generator (nv <= 8) with WL-1 Refinement
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def generate_graph_orbits(nv: int, max_edges: int | None = None) -> tuple[tuple[int, int], ...]:
    """Return tuple of (canonical_edge_mask, orbit_size) for all S_nv graph orbits with <= max_edges edges."""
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
    if nv == 0:
        return ((0, 1),)
    if nv == 1:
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
# 4. Exact n = 4..7 & n = 8 Baseline + Even-n Middle-Layer Cross-Check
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


def compute_n4_to_7_exact() -> dict[tuple[int, int], tuple[int, int, int]]:
    """Return {(n, k): (d_inact, d_act, e_k)} for n = 4..7, k = 1..n-1."""
    res: dict[tuple[int, int], tuple[int, int, int]] = {}
    for k in range(1, 4):
        d_in = (2 * a_block(k, 2) - 1) ** 3
        res[(4, k)] = (d_in, d_act_formula(k, 4), a_block(k, 3))

    pet = [1, 10, 30, 30, 5]
    for k in range(1, 5):
        w2 = a_block(k, 2) - 1
        a3 = a_block(k, 3)
        d_in = sum(c * (w2 ** r) * (a3 ** (10 - r)) for r, c in enumerate(pet))
        res[(5, k)] = (d_in, d_act_formula(k, 5), a_block(k, 4))

    full6 = (1 << 6) - 1
    l4_6 = [s for s in range(1, full6) if s.bit_count() == 4]
    l4_adj = build_cover_graph(6, l4_6)
    pairs6 = [full6 ^ s for s in l4_6]
    l3_pairs6 = [(s, full6 ^ s) for s in range(1, 1 << 5) if s.bit_count() == 3]
    pat6: list[tuple[int, int, int]] = []
    for mask in range(1 << 15):
        ok = True
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            if l4_adj[idx] & mask:
                ok = False
                break
            tmp ^= lsb
        if ok:
            ap = [pairs6[i] for i in range(15) if (mask >> i) & 1]
            nb = 0
            no = 0
            for t, u in l3_pairs6:
                tok = all((p & t) != p for p in ap)
                uok = all((p & u) != p for p in ap)
                if tok and uok:
                    nb += 1
                elif tok or uok:
                    no += 1
            pat6.append((mask.bit_count(), nb, no))
    for k in range(1, 6):
        w2 = a_block(k, 2) - 1
        a4 = a_block(k, 4)
        a3 = a_block(k, 3)
        t3 = 2 * a3 - 1
        d_in = sum((w2 ** r) * (a4 ** (15 - r)) * (t3 ** nb) * (a3 ** no) for r, nb, no in pat6)
        res[(6, k)] = (d_in, d_act_formula(k, 6), a_block(k, 5))
        rem6 = (12 * (d_in - res[(6, k)][1])) % (res[(6, k)][2] + 12)
        assert f"{rem6 % 10**6:06d}" == EMBEDDED_B_N6[k - 1]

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
    orbit_reps: dict[str, tuple[int, int]] = {}
    for mask in ind5:
        r = mask.bit_count()
        if r == 3:
            es = [l5_comp[i] for i in range(21) if (mask >> i) & 1]
            key = "star3" if (es[0] & es[1] & es[2]) else "tri3"
        else:
            key = f"star{r}"
        if key not in orbit_reps:
            orbit_reps[key] = (mask, 1)
        else:
            rm, cnt = orbit_reps[key]
            orbit_reps[key] = (rm, cnt + 1)
    orb7_data = []
    for _key, (mask5, oc) in sorted(orbit_reps.items()):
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
        orb7_data.append((oc, r5, sum(hw), iso_l3, poly))

    for k in range(1, 7):
        w2 = a_block(k, 2) - 1
        a5 = a_block(k, 5)
        w3 = a_block(k, 3) - 1
        a4 = a_block(k, 4)
        d_in = 0
        for oc, r5, n_a, iso_l3, poly in orb7_data:
            s4 = sum(
                coeff * (w3 ** (ia + ib)) * (a4 ** (n_a - ia))
                for (ia, ib), coeff in poly.items()
            )
            d_in += oc * (w2 ** r5) * (a5 ** (21 - r5)) * (a4 ** iso_l3) * s4
        res[(7, k)] = (d_in, d_act_formula(k, 7), a_block(k, 6))
        rem7 = (14 * (d_in - res[(7, k)][1])) % (res[(7, k)][2] + 14)
        assert f"{rem7 % 10**6:06d}" == EMBEDDED_B_N7[k - 1]
    return res


def verify_n8_exact_and_even_folding() -> tuple[dict[str, object], dict[tuple[int, int, int, int, int, int], int]]:
    """Recompute exact Cover_8[diffuse] polynomial and verify even-n middle folding mod a_6^6."""
    t0 = time.perf_counter()
    n = 8
    full = (1 << n) - 1
    l2 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(n), 2)]
    l3 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in itertools.combinations(range(n), 3)]
    l4_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 4 and (s & 1)]

    f2_orbits: list[tuple[str, int, list[int]]] = [
        ("empty", 1, []),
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
        t: sum(1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if (t & tl) == 0) for t in l3
    }
    kill_right_3 = {
        t: sum(1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if (t & tr) == 0) for t in l3
    }

    global_terms: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    orbits6 = generate_graph_orbits(6)
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    orbits7 = generate_graph_orbits(7)
    edges7 = [(i, j) for j in range(1, 7) for i in range(j)]

    for name, orb_cnt, f2_edges in f2_orbits:
        r2 = len(f2_edges)
        surv4_l = sum(
            1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if all((tl & e) != 0 for e in f2_edges)
        )
        surv4_r = sum(
            1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if all((tr & e) != 0 for e in f2_edges)
        )
        n5_base = 0
        n_iso3 = 0
        active_3: list[int] = []
        for t in l3:
            if any((t & e) == e for e in f2_edges):
                n_iso3 += 1
            else:
                n5_base += 1
                if all((t & e) != 0 for e in f2_edges):
                    active_3.append(t)

        inner_hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
        if name == "empty":
            inner_hist[(0, 35, 0)] += 1
            e7_tris = [(1 << 0) | (1 << (u + 1)) | (1 << (v + 1)) for u, v in edges7]
            e7_kl = [kill_left_3[t] for t in e7_tris]
            e7_kr = [kill_right_3[t] for t in e7_tris]
            for gmask, g_orb in orbits7:
                if gmask == 0:
                    continue
                r3 = gmask.bit_count()
                common = (1 << 7) - 1
                kl = 0
                kr = 0
                tmp = gmask
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    u, v = edges7[idx]
                    common &= (1 << u) | (1 << v)
                    kl |= e7_kl[idx]
                    kr |= e7_kr[idx]
                    tmp ^= lsb
                c = 1 + common.bit_count()
                sl = surv4_l & ~kl
                sr = surv4_r & ~kr
                inner_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                    g_orb * 8, c
                )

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
                    g1_tris = []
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
                        sl = surv4_l & ~kla
                        sr = surv4_r & ~kra
                        inner_hist[(r0 + r1 + c_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                            28 * g0_orb, h2
                        )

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
                avail: int,
                cov: int,
                chosen: int,
                r3: int,
                kl: int,
                kr: int,
                m1_half: int,
            ) -> None:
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
                            r3 + 1,
                            kl | cand_kl[v],
                            kr | cand_kr[v],
                            m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
                        )
                        wt ^= lsb
                    return
                if avail == 0:
                    sl = surv4_l & ~kl
                    sr = surv4_r & ~kr
                    inner_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                        1680, 2 * m1_half
                    )
                    return
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                dfs_tau3(avail ^ lsb, cov, chosen, r3, kl, kr, m1_half)
                dfs_tau3(
                    (avail ^ lsb) & ~c_adj[v],
                    cov,
                    chosen | lsb,
                    r3 + 1,
                    kl | cand_kl[v],
                    kr | cand_kr[v],
                    m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
                )

            dfs_tau3((1 << nc) - 1, 0, 0, 2, kill_left_3[a0] | kill_left_3[b0], kill_right_3[a0] | kill_right_3[b0], 1)

        elif name == "star1":
            e6_masks = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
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
                        inner_hist[(g1_mask.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g1_orb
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
                        inner_hist[(r0 + g1_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g0_orb
        else:
            na = len(active_3)
            a_adj = [
                sum(1 << j for j in range(na) if (active_3[i] & active_3[j]) == 0)
                for i in range(na)
            ]
            a_kl = [kill_left_3[t] for t in active_3]
            a_kr = [kill_right_3[t] for t in active_3]

            def dfs_sm(idx: int, forb: int, r3: int, kl: int, kr: int) -> None:
                if idx == na:
                    sl = surv4_l & ~kl
                    sr = surv4_r & ~kr
                    inner_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
                    return
                dfs_sm(idx + 1, forb, r3, kl, kr)
                if not (forb & (1 << idx)):
                    dfs_sm(idx + 1, forb | a_adj[idx], r3 + 1, kl | a_kl[idx], kr | a_kr[idx])

            dfs_sm(0, 0, 0, 0, 0)

        for (r3, nb, no), val in inner_hist.items():
            assert val.denominator == 1
            global_terms[(r2, n_iso3, r3, n5_base - r3, nb, no)] += orb_cnt * int(val)

    # Verify exact n=8 k=1..7 remainders AND truncated even-n middle folding mod a_6^6!
    n8_rows: list[dict[str, object]] = []
    for k in range(1, 8):
        a = [1, 1] + [a_block(k, m) for m in range(2, 8)]
        w2 = a[2] - 1
        w3 = a[3] - 1
        t4 = 2 * a[4] - 1
        d_in = 0
        for (r2, e3_a, e3_w, e5_a, nb, no), coeff in global_terms.items():
            d_in += (
                coeff
                * (w2 ** r2)
                * (a[6] ** (28 - r2))
                * (a[3] ** e3_a)
                * (w3 ** e3_w)
                * (a[5] ** e5_a)
                * (t4 ** nb)
                * (a[4] ** no)
            )
        d_act = d_act_formula(k, 8)
        rem16 = (16 * (d_in - d_act)) % (a[7] + 16)
        assert f"{rem16 % 10**12:012d}" == EMBEDDED_N8_LAST12[k - 1]

        # Even-n middle folding cross-check mod T_8 = a_6^6 (r_2 >= 2 only!)
        G8 = (a[6] ** 21) * (a[5] ** 35)
        assert d_in % G8 == 0 and d_act % G8 == 0
        T8 = a[6] ** 6
        exact_tilde_mod = ((d_in - d_act) // G8) % T8
        trunc_inact = 0
        for (r2, e3_a, e3_w, e5_a, nb, no), coeff in global_terms.items():
            if r2 < 2:
                continue
            term = coeff % T8
            term = (term * pow(w2, r2, T8)) % T8
            term = (term * pow(a[6], 7 - r2, T8)) % T8
            term = (term * pow(a[3], e3_a, T8)) % T8
            term = (term * pow(w3, e3_w, T8)) % T8
            term = (term * pow(a[5], e5_a - 35, T8)) % T8
            term = (term * pow(t4, nb, T8)) % T8
            term = (term * pow(a[4], no, T8)) % T8
            trunc_inact = (trunc_inact + term) % T8
        d_act_tilde = (pow(a[2], 7, T8) * pow(a[3], 21, T8) * pow(a[4], 35, T8)) % T8
        trunc_tilde_mod = (trunc_inact - d_act_tilde) % T8
        assert exact_tilde_mod == trunc_tilde_mod, (k, exact_tilde_mod, trunc_tilde_mod)
        n8_rows.append(
            {
                "k": k,
                "rem_16diff_last12": f"{rem16 % 10**12:012d}",
                "even_folding_mod_a6_6_match": True,
            }
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "unique_poly_terms": len(global_terms),
        "k1_to_7_checks": n8_rows,
    }, dict(global_terms)


# ---------------------------------------------------------------------------
# 5. Bipartite & Component Frontier DP Engines (Bit-Shift Kronecker)
# ---------------------------------------------------------------------------


def bip_dp_3var(
    u_disj: list[int],
    r_all_mask: int,
    sa_mask: int,
    sb_mask: int,
) -> dict[tuple[int, int, int], int]:
    """Exact polynomial sum_{U' subset U} x^{|U'|} y_a^{|free cap S_a|} y_b^{|free cap S_b|}.

    u_disj[i] is the bitmask of r_verts (indices 0..R-1) killed by U[i].
    Every r_vert in r_all_mask must lie in S_a (sa_mask) or S_b (sb_mask), disjointly.
    """
    nu = len(u_disj)
    assert (sa_mask & sb_mask) == 0
    assert (sa_mask | sb_mask) == r_all_mask

    # Partition r_all_mask into active (degree >= 1 wrt U) and isolated (degree == 0)
    union_disj = 0
    for d in u_disj:
        union_disj |= d
    r_act_mask = r_all_mask & union_disj
    iso_a = (sa_mask & ~r_act_mask).bit_count()
    iso_b = (sb_mask & ~r_act_mask).bit_count()

    if nu == 0 or r_act_mask == 0:
        return {
            (u_cnt, iso_a, iso_b): math.comb(nu, u_cnt)
            for u_cnt in range(nu + 1)
        }

    # If nu is small, direct bitmask iteration is fastest (zero DP overhead)
    if nu <= 15:
        out: dict[tuple[int, int, int], int] = defaultdict(int)
        sa_act = sa_mask & r_act_mask
        sb_act = sb_mask & r_act_mask
        na_act = sa_act.bit_count()
        nb_act = sb_act.bit_count()
        # Gray-code or iterative DP over submasks
        kill_dp = [0] * (1 << nu)
        for i in range(nu):
            bit = 1 << i
            dm = u_disj[i] & r_act_mask
            for m in range(bit):
                kill_dp[bit | m] = kill_dp[m] | dm
        for m in range(1 << nu):
            km = kill_dp[m]
            ha = iso_a + na_act - (km & sa_act).bit_count()
            hb = iso_b + nb_act - (km & sb_act).bit_count()
            out[(m.bit_count(), ha, hb)] += 1
        return dict(out)

    # Peel isolated U vertices (kill 0 active R vertices)
    u_act = [d & r_act_mask for d in u_disj if (d & r_act_mask) != 0]
    iso_u = nu - len(u_act)
    nu_act = len(u_act)

    r_verts = []
    tmp = r_act_mask
    while tmp:
        lsb = tmp & -tmp
        r_verts.append(lsb.bit_length() - 1)
        tmp ^= lsb

    u_nbs: list[set[int]] = []
    r_deg: dict[int, int] = {j: 0 for j in r_verts}
    for dm in u_act:
        s: set[int] = set()
        t_m = dm
        while t_m:
            lsb = t_m & -t_m
            j = lsb.bit_length() - 1
            s.add(j)
            r_deg[j] += 1
            t_m ^= lsb
        u_nbs.append(s)

    rem_u = set(range(nu_act))
    order: list[int] = []
    active_r: set[int] = set()
    while rem_u:
        bv = min(
            rem_u,
            key=lambda v: (
                sum(1 for j in u_nbs[v] if j not in active_r and r_deg[j] > 1)
                - sum(1 for j in u_nbs[v] if r_deg[j] == 1),
                len(u_nbs[v]),
            ),
        )
        order.append(bv)
        rem_u.remove(bv)
        for j in u_nbs[bv]:
            r_deg[j] -= 1
            if r_deg[j] == 0:
                active_r.discard(j)
            else:
                active_r.add(j)

    fp: dict[int, int] = {}
    lp: dict[int, int] = {}
    for t, v in enumerate(order):
        for j in u_nbs[v]:
            if j not in fp:
                fp[j] = t
            lp[j] = t

    if sb_mask == 0:
        # Ultra-fast 2D bit-shift Kronecker packing!
        na_act = (sa_mask & r_act_mask).bit_count()
        sh_ha = nu_act + 1
        sh_x = sh_ha * (na_act + 1)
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
            nxt: dict[int, int] = {}
            for s, val in dp.items():
                k1 = (s & fm).bit_count()
                ns1 = s & aa
                nxt[ns1] = nxt.get(ns1, 0) + (val << (sh_ha * (fc - k1)))
                s2 = s | am
                k2 = (s2 & fm).bit_count()
                ns2 = s2 & aa
                nxt[ns2] = nxt.get(ns2, 0) + (val << (sh_x + sh_ha * (fc - k2)))
            dp = nxt
        ans = dp[0]
        mask_ha = (1 << sh_ha) - 1
        mask_x = (1 << sh_x) - 1
        raw_biv: dict[tuple[int, int], int] = {}
        for uc in range(nu_act + 1):
            chunk = ans & mask_x
            ans >>= sh_x
            for ha in range(na_act + 1):
                c = chunk & mask_ha
                chunk >>= sh_ha
                if c:
                    raw_biv[(uc, ha)] = c
        if iso_u:
            out_3: dict[tuple[int, int, int], int] = defaultdict(int)
            for (uc, ha), c in raw_biv.items():
                for iu in range(iso_u + 1):
                    out_3[(uc + iu, ha + iso_a, iso_b)] += c * math.comb(iso_u, iu)
            return dict(out_3)
        return {(uc, ha + iso_a, iso_b): c for (uc, ha), c in raw_biv.items()}

    # General 3-variable DP (only reached for a tiny handful of sparse intermediate cases)
    dp3: dict[int, dict[tuple[int, int, int], int]] = {0: {(0, 0, 0): 1}}
    sa_act = sa_mask & r_act_mask
    sb_act = sb_mask & r_act_mask
    for t, v in enumerate(order):
        aa = 0
        fm_a = 0
        fm_b = 0
        for j in r_verts:
            if fp[j] <= t < lp[j]:
                aa |= 1 << j
            if lp[j] == t:
                if (sa_act >> j) & 1:
                    fm_a |= 1 << j
                else:
                    fm_b |= 1 << j
        fca = fm_a.bit_count()
        fcb = fm_b.bit_count()
        am = u_act[v]
        nxt3: dict[int, dict[tuple[int, int, int], int]] = {}
        for s, td in dp3.items():
            da1 = fca - (s & fm_a).bit_count()
            db1 = fcb - (s & fm_b).bit_count()
            ns1 = s & aa
            d1 = nxt3.setdefault(ns1, defaultdict(int))
            for (uc, ha, hb), cnt in td.items():
                d1[(uc, ha + da1, hb + db1)] += cnt
            s2 = s | am
            da2 = fca - (s2 & fm_a).bit_count()
            db2 = fcb - (s2 & fm_b).bit_count()
            ns2 = s2 & aa
            d2 = nxt3.setdefault(ns2, defaultdict(int))
            for (uc, ha, hb), cnt in td.items():
                d2[(uc + 1, ha + da2, hb + db2)] += cnt
        dp3 = nxt3

    out3: dict[tuple[int, int, int], int] = defaultdict(int)
    for (uc, ha, hb), cnt in dp3[0].items():
        if iso_u:
            for iu in range(iso_u + 1):
                out3[(uc + iu, ha + iso_a, hb + iso_b)] += cnt * math.comb(iso_u, iu)
        else:
            out3[(uc, ha + iso_a, hb + iso_b)] += cnt
    return dict(out3)


# ---------------------------------------------------------------------------
# 6. Target B: n = 10 EKR Quotient-Modulo-T Engine (k >= 4 + Barriers k <= 3)
# ---------------------------------------------------------------------------


def build_n10_profiles() -> tuple[dict[tuple[int, int, int, int, int, int, int], int], dict[tuple[int, int, int, int, int, int, int], int], dict[str, object]]:
    """Build exact n=10 truncated profiles for r2 >= 2 (all k>=5) and r2=1, b3>=27 (for k=4).

    Profile key: (r2, iso3, g, b4, isz, both5, one5) -> exact integer multiplicity.
    In tilde{Delta}(10, k) = Delta(10, k) / G_10 (G_10 = a8^36 * a7^84 * a6^126):
      exponent of a8      = 9 - r2
      exponent of a7      = 36 - (iso3 + g)
      exponent of a6      = 84 - (b4 + isz)
      exponent of (2a5-1) = both5
      exponent of a5      = one5
    """
    t0 = time.perf_counter()
    n = 10
    full = (1 << n) - 1
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    l5_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 5 and (s & 1)]
    assert len(l3) == 120 and len(l4) == 210 and len(l5_pairs) == 126

    # Verify B(7, 3) cross-check via bip_dp_3var before using it!
    l3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    b73_disj = [sum(1 << j for j in range(35) if (l3_7[i] & l3_7[j]) == 0) for i in range(35)]
    b73_biv = bip_dp_3var(b73_disj, (1 << 35) - 1, (1 << 35) - 1, 0)
    assert sum(b73_biv.values()) == (1 << 35)
    assert sum(c * (1 << ha) for (_uc, ha, _hb), c in b73_biv.items()) == 1_814_624_809_158

    sup4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3}
    hit4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3}
    kill5_l_t = {
        t: sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if (t & zl) == 0) for t in l3
    }
    kill5_r_t = {
        t: sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if (t & zr) == 0) for t in l3
    }
    kill5_l_x = {
        i: sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if (l4[i] & zl) == 0)
        for i in range(210)
    }
    kill5_r_x = {
        i: sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if (l4[i] & zr) == 0)
        for i in range(210)
    }
    l4_idx = {x: i for i, x in enumerate(l4)}
    all210 = (1 << 210) - 1

    prof_ge2: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)

    # 1. tri3 (r2 = 3, P = {{0,1}, {1,2}, {0,2}}, C(10,3) = 120)
    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    s5l_tri = sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p_tri))
    s5r_tri = sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p_tri))
    prof_ge2[(3, iso3_tri, 0, b4_tri, 0, (s5l_tri & s5r_tri).bit_count(), (s5l_tri ^ s5r_tri).bit_count())] += math.comb(10, 3)

    # 2. star_r2 for r2 = 3..9 (smaller orbits first)
    for r2 in range(3, 10):
        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        mult_p = 10 * math.comb(9, r2)
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p_m = 0
        h4_p_m = all210
        for e in p_es:
            b4_p_m |= sum(1 << i for i, x in enumerate(l4) if (x & e) == e)
            h4_p_m &= sum(1 << i for i, x in enumerate(l4) if (x & e) != 0)
        s5l_p = sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p_es))
        s5r_p = sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p_es))

        rem_pts = list(range(r2 + 1, n))
        leaves_m = sum(1 << u for u in range(1, r2 + 1))
        out3 = [t for t in l3 if not (t & 1) and (t & leaves_m) == leaves_m]
        rem_edges = [(1 << rem_pts[i]) | (1 << rem_pts[j]) for j in range(1, len(rem_pts)) for i in range(j)]
        reps = generate_graph_orbits(len(rem_pts))

        for gmask, gorb in reps:
            gin = [1 | rem_edges[i] for i in range(len(rem_edges)) if (gmask >> i) & 1]
            ok_out = [t for t in out3 if all((t & g) != 0 for g in gin)]
            for osub in range(1 << len(ok_out)):
                f3_ts = gin + [ok_out[i] for i in range(len(ok_out)) if (osub >> i) & 1]
                g_cnt = len(f3_ts)
                bm = b4_p_m
                hm = h4_p_m
                s5l = s5l_p
                s5r = s5r_p
                for t in f3_ts:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                    s5l &= ~kill5_l_t[t]
                    s5r &= ~kill5_r_t[t]
                b4 = bm.bit_count()
                ra_m = hm & ~bm
                l4_ok = [i for i in range(210) if ((ra_m >> i) & 1) and (l4[i] & 1)]
                r4_ok = [i for i in range(210) if ((ra_m >> i) & 1) and not (l4[i] & 1)]
                w_base = mult_p * gorb
                if len(r4_ok) <= 10 and len(l4_ok) <= 15:
                    for rm in range(1 << len(r4_ok)):
                        r_chosen = [r4_ok[j] for j in range(len(r4_ok)) if (rm >> j) & 1]
                        s5l_c = s5l
                        for xi in r_chosen:
                            s5l_c &= ~kill5_l_x[xi]
                        l_rem = [i for i in l4_ok if all((l4[i] & l4[xi]) != 0 for xi in r_chosen)]
                        # Note: l_rem sets only kill s5r!
                        for lm in range(1 << len(l_rem)):
                            s5r_c = s5r
                            for j in range(len(l_rem)):
                                if (lm >> j) & 1:
                                    s5r_c &= ~kill5_r_x[l_rem[j]]
                            prof_ge2[
                                (
                                    r2,
                                    iso3_p,
                                    g_cnt,
                                    b4,
                                    len(r_chosen) + lm.bit_count(),
                                    (s5l_c & s5r_c).bit_count(),
                                    (s5l_c ^ s5r_c).bit_count(),
                                )
                            ] += w_base
                else:
                    # Only star3 with r4 <= 6 and l4 > 15! Iterate r4 (<= 64) and call bip_dp_3var!
                    for rm in range(1 << len(r4_ok)):
                        r_chosen = [r4_ok[j] for j in range(len(r4_ok)) if (rm >> j) & 1]
                        s5l_c = s5l
                        for xi in r_chosen:
                            s5l_c &= ~kill5_l_x[xi]
                        l_rem = [i for i in l4_ok if all((l4[i] & l4[xi]) != 0 for xi in r_chosen)]
                        # Since all sets in l_rem contain 0, they NEVER kill s5l_c, and ONLY kill s5r!
                        # Any pair NOT in s5r has fixed contribution!
                        fixed_one = (s5l_c & ~s5r).bit_count()
                        sa_m = s5r & s5l_c
                        sb_m = s5r & ~s5l_c
                        u_disj = [kill5_r_x[xi] & s5r for xi in l_rem]
                        poly3 = bip_dp_3var(u_disj, s5r, sa_m, sb_m)
                        r_cnt = len(r_chosen)
                        na_tot = sa_m.bit_count()
                        for (uc, ha, hb), mult in poly3.items():
                            both5 = ha
                            one5 = fixed_one + (na_tot - ha) + hb
                            prof_ge2[(r2, iso3_p, g_cnt, b4, r_cnt + uc, both5, one5)] += w_base * mult

    # 3. star2 (r2 = 2, P = {{0,1}, {0,2}}, mult = 10 * C(9, 2) = 360)
    p2 = [3, 5]
    mult_2 = 10 * math.comb(9, 2)
    iso3_2 = sum(1 for t in l3 if any((t & e) == e for e in p2))
    b4_2_m = sum(1 << i for i, x in enumerate(l4) if any((x & e) == e for e in p2))
    h4_2_m = sum(1 << i for i, x in enumerate(l4) if all((x & e) != 0 for e in p2))
    s5l_2 = sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p2))
    s5r_2 = sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p2))

    edges7 = [(1 << (u + 3)) | (1 << (v + 3)) for v in range(1, 7) for u in range(v)]
    orbits7 = generate_graph_orbits(7)
    l4_star2 = [l4_idx[(1 << 0) | sum(1 << x for x in c)] for c in itertools.combinations(range(3, 10), 3)]
    r4_star2 = [l4_idx[(1 << 1) | (1 << 2) | e] for e in edges7]
    assert all(((h4_2_m & ~b4_2_m) >> idx) & 1 for idx in l4_star2 + r4_star2)
    assert (h4_2_m & ~b4_2_m).bit_count() == len(l4_star2) + len(r4_star2)

    # Wait: For star2, remember:
    # - Case A (G_in = empty, G_out = empty): use orbits7 for R4 (1,044 orbits)!
    # - Case B (G_in = empty, G_out size s = 1..7): use S_6 orbits on {4..9} for s=1 (since L4_ok has 15 sets = K_6 on {4..9}!),
    #   and direct L4_ok iteration for s >= 2 (<= 5 sets)!
    # - Case C (G_in != empty): iterate over smaller of R4_ok and L4_ok!
    edges6_49 = [(1 << (u + 4)) | (1 << (v + 4)) for v in range(1, 6) for u in range(v)]
    orbits6 = generate_graph_orbits(6)
    l4_s1_pool = [l4_idx[(1 << 0) | (1 << 3) | e] for e in edges6_49]

    def accum_r4_fixed_dp(
        w_base: int,
        g_cnt: int,
        b4: int,
        s5l: int,
        s5r: int,
        r_chosen: list[int],
        l_rem: list[int],
    ) -> None:
        s5l_c = s5l
        for xi in r_chosen:
            s5l_c &= ~kill5_l_x[xi]
        fixed_one = (s5l_c & ~s5r).bit_count()
        sa_m = s5r & s5l_c
        sb_m = s5r & ~s5l_c
        u_disj = [kill5_r_x[xi] & s5r for xi in l_rem]
        poly3 = bip_dp_3var(u_disj, s5r, sa_m, sb_m)
        r_cnt = len(r_chosen)
        na_tot = sa_m.bit_count()
        for (uc, ha, hb), mult in poly3.items():
            assert 0 <= b4 + r_cnt + uc <= 84
            prof_ge2[(2, iso3_2, g_cnt, b4, r_cnt + uc, ha, fixed_one + (na_tot - ha) + hb)] += w_base * mult

    def accum_l4_fixed_dp(
        w_base: int,
        g_cnt: int,
        b4: int,
        s5l: int,
        s5r: int,
        l_chosen: list[int],
        r_rem: list[int],
    ) -> None:
        # Note: R4 = {1,2}|e ONLY kills s5l sets missing {1,2} (which IS s5r's 35 partner pairs: s5l & s5r_2!)
        s5r_c = s5r
        for xi in l_chosen:
            s5r_c &= ~kill5_r_x[xi]
        # Any s5l bit NOT killed by any xi in r_rem is fixed!
        kill_union = 0
        for xi in r_rem:
            kill_union |= kill5_l_x[xi]
        s5l_act = s5l & kill_union
        s5l_fix = s5l & ~s5l_act
        fixed_both = (s5l_fix & s5r_c).bit_count()
        fixed_one = (s5l_fix ^ (s5r_c & ~s5l_act)).bit_count()
        sa_m = s5l_act & s5r_c
        sb_m = s5l_act & ~s5r_c
        u_disj = [kill5_l_x[xi] & s5l_act for xi in r_rem]
        poly3 = bip_dp_3var(u_disj, s5l_act, sa_m, sb_m)
        l_cnt = len(l_chosen)
        na_tot = sa_m.bit_count()
        for (uc, ha, hb), mult in poly3.items():
            assert 0 <= b4 + l_cnt + uc <= 84
            both5 = fixed_both + ha
            one5 = fixed_one + (na_tot - ha) + hb
            prof_ge2[(2, iso3_2, g_cnt, b4, l_cnt + uc, both5, one5)] += w_base * mult

    for gmask, gorb in orbits7:
        g_es = [edges7[i] for i in range(21) if (gmask >> i) & 1]
        g_tris = [(1 << 0) | e for e in g_es]
        ok_u = [u for u in range(3, 10) if all(((1 << u) & e) != 0 for e in g_es)]
        if gmask == 0:
            # Case A: G_out = empty (use orbits7 for R4!)
            for rmask, rorb in orbits7:
                r_chosen = [r4_star2[i] for i in range(21) if (rmask >> i) & 1]
                l_rem = [xi for xi in l4_star2 if all((l4[xi] & l4[r]) != 0 for r in r_chosen)]
                accum_r4_fixed_dp(mult_2 * rorb, 0, b4_2_m.bit_count(), s5l_2, s5r_2, r_chosen, l_rem)

            # Case B: G_out size s = 1..7 (mult = C(7, s))
            for s in range(1, 8):
                g_out = [(1 << 1) | (1 << 2) | (1 << (3 + i)) for i in range(s)]
                mult_s = mult_2 * math.comb(7, s)
                bm = b4_2_m
                hm = h4_2_m
                s5l = s5l_2
                s5r = s5r_2
                for t in g_out:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                    s5l &= ~kill5_l_t[t]
                    s5r &= ~kill5_r_t[t]
                b4 = bm.bit_count()
                ra_m = hm & ~bm
                r_ok_s = [xi for xi in r4_star2 if (ra_m >> xi) & 1]
                if s == 1:
                    # L4_ok is 15 edges on {4..9} -> 156 S_6-orbits!
                    assert set(l4_s1_pool) == {xi for xi in l4_star2 if (ra_m >> xi) & 1}
                    for lmask, lorb in orbits6:
                        l_chosen = [l4_s1_pool[i] for i in range(15) if (lmask >> i) & 1]
                        r_rem = [xi for xi in r_ok_s if all((l4[xi] & l4[lc]) != 0 for lc in l_chosen)]
                        accum_l4_fixed_dp(mult_s * lorb, 1, b4, s5l, s5r, l_chosen, r_rem)
                else:
                    l_ok = [xi for xi in l4_star2 if (ra_m >> xi) & 1]
                    for lmask in range(1 << len(l_ok)):
                        l_chosen = [l_ok[j] for j in range(len(l_ok)) if (lmask >> j) & 1]
                        r_rem = [xi for xi in r_ok_s if all((l4[xi] & l4[lc]) != 0 for lc in l_chosen)]
                        accum_l4_fixed_dp(mult_s, s, b4, s5l, s5r, l_chosen, r_rem)
        else:
            for osub in range(1 << len(ok_u)):
                f3_ts = g_tris + [(1 << 1) | (1 << 2) | (1 << ok_u[i]) for i in range(len(ok_u)) if (osub >> i) & 1]
                g_cnt = len(f3_ts)
                bm = b4_2_m
                hm = h4_2_m
                s5l = s5l_2
                s5r = s5r_2
                for t in f3_ts:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                    s5l &= ~kill5_l_t[t]
                    s5r &= ~kill5_r_t[t]
                b4 = bm.bit_count()
                ra_m = hm & ~bm
                l4_ok = [xi for xi in l4_star2 if (ra_m >> xi) & 1]
                r4_ok = [xi for xi in r4_star2 if (ra_m >> xi) & 1]
                w_base = mult_2 * gorb
                if len(r4_ok) <= len(l4_ok):
                    for rm in range(1 << len(r4_ok)):
                        r_chosen = [r4_ok[j] for j in range(len(r4_ok)) if (rm >> j) & 1]
                        l_rem = [xi for xi in l4_ok if all((l4[xi] & l4[r]) != 0 for r in r_chosen)]
                        accum_r4_fixed_dp(w_base, g_cnt, b4, s5l, s5r, r_chosen, l_rem)
                else:
                    for lm in range(1 << len(l4_ok)):
                        l_chosen = [l4_ok[j] for j in range(len(l4_ok)) if (lm >> j) & 1]
                        r_rem = [xi for xi in r4_ok if all((l4[xi] & l4[lc]) != 0 for lc in l_chosen)]
                        accum_l4_fixed_dp(w_base, g_cnt, b4, s5l, s5r, l_chosen, r_rem)

    # 4. Also build r2 = 1, b3 >= 27 (needed for k = 4 mod a_8^9)!
    # Proved: NO cross-intersecting (G0, G1) on K_8 with both non-empty has |G0| + |G1| >= 19 (max is 14).
    # Verify that exhaustively right here!
    edges8_k8 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]
    hit01_k8 = [e for e in edges8_k8 if (e & 3) != 0]
    max_nonempty_k8 = 0
    for sub in range(1, 1 << len(hit01_k8)):
        g0 = [hit01_k8[i] for i in range(len(hit01_k8)) if (sub >> i) & 1]
        g1 = [e for e in edges8_k8 if all((e & e0) != 0 for e0 in g0)]
        if g1 and len(g0) + len(g1) > max_nonempty_k8:
            max_nonempty_k8 = len(g0) + len(g1)
    assert max_nonempty_k8 == 14  # < 19!

    # So ONLY (G0=empty, |G1| >= 19) and (G1=empty, |G0| >= 19) survive!
    # Also left4 is proved empty (alpha >= 5 requires <= 18 edges on K8), and right4 has <= 7 isolated sets!
    prof_r1_b3_ge27: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)
    iso3_1 = sum(1 for t in l3 if (t & 3) == 3)  # 8 triples
    assert iso3_1 == 8
    b4_1_m = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 3)
    h4_1_m = sum(1 << i for i, x in enumerate(l4) if (x & 3) != 0)
    s5l_1 = sum(1 << pi for pi, (zl, _zr) in enumerate(l5_pairs) if (zl & 3) != 0)
    s5r_1 = sum(1 << pi for pi, (_zl, zr) in enumerate(l5_pairs) if (zr & 3) != 0)

    edges8_29 = [(1 << (u + 2)) | (1 << (v + 2)) for v in range(1, 8) for u in range(v)]
    all28_edges = (1 << 28) - 1
    orbits8_comp = generate_graph_orbits(8, max_edges=9)
    mult_1 = math.comb(10, 2)  # 45 pairs {0,1}
    for comp_mask, gorb in orbits8_comp:
        gmask = all28_edges ^ comp_mask
        g_cnt = gmask.bit_count()
        assert g_cnt >= 19
        # G1 = {1} | edges on {2..9}; swapping G0 <-> G1 gives identical polynomial by 0 <-> 1 symmetry, so * 2!
        f3_ts = [(1 << 1) | edges8_29[i] for i in range(28) if (gmask >> i) & 1]
        bm = b4_1_m
        hm = h4_1_m
        s5l = s5l_1
        s5r = s5r_1
        for t in f3_ts:
            bm |= sup4_m[t]
            hm &= hit4_m[t]
            s5l &= ~kill5_l_t[t]
            s5r &= ~kill5_r_t[t]
        ra_m = hm & ~bm
        # Verify left4 is empty and right4 has <= 7 isolated sets!
        r_verts = [i for i in range(210) if (ra_m >> i) & 1]
        assert all((l4[i] & 3) == 2 for i in r_verts)
        assert len(r_verts) <= 7
        b4 = bm.bit_count()
        w_term = mult_1 * 2 * gorb
        for rm in range(1 << len(r_verts)):
            s5l_c = s5l
            s5r_c = s5r
            for j in range(len(r_verts)):
                if (rm >> j) & 1:
                    s5l_c &= ~kill5_l_x[r_verts[j]]
                    s5r_c &= ~kill5_r_x[r_verts[j]]
            prof_r1_b3_ge27[
                (1, iso3_1, g_cnt, b4, rm.bit_count(), (s5l_c & s5r_c).bit_count(), (s5l_c ^ s5r_c).bit_count())
            ] += w_term

    print(
        f"  [n10] built profiles in {time.perf_counter()-t0:.2f}s: "
        f"ge2_terms={len(prof_ge2)}, r1_b3>=27_terms={len(prof_r1_b3_ge27)}",
        flush=True,
    )
    dt = time.perf_counter() - t0
    meta = {
        "build_sec": round(dt, 3),
        "prof_ge2_unique_terms": len(prof_ge2),
        "prof_r1_b3_ge27_unique_terms": len(prof_r1_b3_ge27),
        "k8_max_nonempty_cross_sum": max_nonempty_k8,
    }
    return dict(prof_ge2), dict(prof_r1_b3_ge27), meta


def eval_n10_ge2_and_optional_t2(
    prof: dict[tuple[int, int, int, int, int, int, int], int],
    k: int,
    pe_T: dict[int, int],
    pe_T2: dict[int, int] | None = None,
) -> tuple[int, int, int | None, int | None]:
    """Evaluate tilde{Delta}(10, k) * (M')^{-1} mod T (and optionally mod T2 = T * a7 with r2=1,b3=36).

    Precomputes exact inner_sum (< 100k bits) once per (e8, e7, e6) bucket, then evaluates each
    prime-power channel p^e using local precision p^{e - v_p(a8^e8 * a7^e7)} and Horner's rule
    in a_6, before CRT recombination.
    """
    t0 = time.perf_counter()
    a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
    w2 = a[2] - 1
    w3 = a[3] - 1
    w4 = a[4] - 1
    t5 = 2 * a[5] - 1

    max_r2 = max(t[0] for t in prof)
    max_iso3 = max(t[1] for t in prof)
    max_g = max(t[2] for t in prof)
    max_b4 = max(t[3] for t in prof)
    max_isz = max(t[4] for t in prof)
    max_both5 = max(t[5] for t in prof)
    max_one5 = max(t[6] for t in prof)

    def exact_pows(base: int, lim: int) -> list[int]:
        arr = [1] * (lim + 1)
        for idx in range(1, lim + 1):
            arr[idx] = arr[idx - 1] * base
        return arr

    pw2 = exact_pows(w2, max(max_r2, 9))
    pa3 = exact_pows(a[3], max(max_iso3, 36))
    pw3 = exact_pows(w3, max(max_g, 28))
    pa4 = exact_pows(a[4], max(max_b4, 84))
    pw4 = exact_pows(w4, max_isz)
    pt5 = exact_pows(t5, max_both5)
    pa5 = exact_pows(a[5], max(max_one5, 126))

    # Group by (e8, e7) -> e6 -> (both5, one5) -> exact small coefficient, then collapse inner_sum ONCE
    by_87_raw: dict[tuple[int, int], dict[int, dict[tuple[int, int], int]]] = defaultdict(
        lambda: defaultdict(lambda: defaultdict(int))
    )
    for (r2, iso3, g, b4, isz, both5, one5), mult in prof.items():
        e8 = 9 - r2
        e7 = 36 - (iso3 + g)
        e6 = 84 - (b4 + isz)
        small_val = mult * pw2[r2] * pa3[iso3] * pw3[g] * pa4[b4] * pw4[isz]
        by_87_raw[(e8, e7)][e6][(both5, one5)] += small_val

    by_87: list[tuple[int, int, list[tuple[int, int]]]] = []
    for (e8, e7), e6_map in by_87_raw.items():
        e6_list: list[tuple[int, int]] = []
        for e6 in sorted(e6_map.keys(), reverse=True):
            inner_sum = 0
            for (both5, one5), small_coeff in e6_map[e6].items():
                inner_sum += small_coeff * pt5[both5] * pa5[one5]
            if inner_sum:
                e6_list.append((e6, inner_sum))
        if e6_list:
            by_87.append((e8, e7, e6_list))

    t_pre = time.perf_counter()
    pe_eval = pe_T2 if pe_T2 is not None else pe_T
    pe_a8 = a_block_prime_powers(k, 8)
    pe_a7 = a_block_prime_powers(k, 7)

    crt_T: list[tuple[int, int, int, int]] = []
    crt_T2: list[tuple[int, int, int, int]] = []

    for p, e_eval in sorted(pe_eval.items()):
        v8 = pe_a8.get(p, 0)
        v7 = pe_a7.get(p, 0)
        u8 = a[8] // (p ** v8) if v8 else a[8]
        u7 = a[7] // (p ** v7) if v7 else a[7]

        # Build p^k cache cleanly only for needed exponents!
        p_pow_cache: dict[int, int] = {0: 1, e_eval: p ** e_eval}
        mod_eval = p_pow_cache[e_eval]

        def get_ppow(exp: int, p_val: int = p, cache: dict[int, int] = p_pow_cache) -> int:
            res = cache.get(exp)
            if res is None:
                res = p_val ** exp
                cache[exp] = res
            return res

        tot_p = 0
        for e8, e7, e6_list in by_87:
            v_87 = e8 * v8 + e7 * v7
            if v_87 >= e_eval:
                continue
            e_rem = e_eval - v_87
            mod_local = get_ppow(e_rem)
            a6_loc = a[6] % mod_local

            # Horner's rule over descending e6_list!
            sum_6 = 0
            prev_e6 = e6_list[0][0]
            for e6, inner_sum in e6_list:
                diff = prev_e6 - e6
                if diff:
                    if diff == 1:
                        sum_6 = (sum_6 * a6_loc) % mod_local
                    else:
                        sum_6 = (sum_6 * pow(a6_loc, diff, mod_local)) % mod_local
                sum_6 = (sum_6 + inner_sum) % mod_local
                prev_e6 = e6
            if prev_e6:
                sum_6 = (sum_6 * pow(a6_loc, prev_e6, mod_local)) % mod_local

            if sum_6:
                u_part = (pow(u8 % mod_local, e8, mod_local) * pow(u7 % mod_local, e7, mod_local)) % mod_local
                term_local = (sum_6 * u_part) % mod_local
                tot_p = (tot_p + term_local * get_ppow(v_87)) % mod_eval

        d_act_p = (pow(a[2], 9, mod_eval) * (pa3[36] % mod_eval) * (pa4[84] % mod_eval) * (pa5[126] % mod_eval)) % mod_eval
        inv_p = m_prime_n10_inv_mod_prime_power(k, p, e_eval, mod_eval)

        if pe_T2 is None:
            v_mod_p = (tot_p - d_act_p) % mod_eval
            q0_p = (v_mod_p * inv_p) % mod_eval
            crt_T.append((q0_p, p, e_eval, mod_eval))
        else:
            e_t = pe_T[p]
            mod_t = get_ppow(e_t)
            v_mod_t = (tot_p - d_act_p) % mod_t
            q0_t_p = (v_mod_t * (inv_p % mod_t)) % mod_t
            crt_T.append((q0_t_p, p, e_t, mod_t))

            extra_t2_p = (
                90
                * pw2[1]
                * pow(a[8] % mod_eval, 8, mod_eval)
                * (pa3[8] % mod_eval)
                * (pw3[28] % mod_eval)
                * (pa4[84] % mod_eval)
                * (pa5[126] % mod_eval)
            ) % mod_eval
            v_mod_t2 = (tot_p + extra_t2_p - d_act_p) % mod_eval
            q0_t2_p = (v_mod_t2 * inv_p) % mod_eval
            assert q0_t2_p % mod_t == q0_t_p
            crt_T2.append((q0_t2_p, p, e_eval, mod_eval))

    t_chan = time.perf_counter()
    q0, T_main = crt_from_prime_powers(crt_T)
    if pe_T2 is None:
        print(
            f"    [n10 k={k}] inner={t_pre-t0:.2f}s, channels={t_chan-t_pre:.2f}s, crt={time.perf_counter()-t_chan:.2f}s",
            flush=True,
        )
        return q0, T_main, None, None
    q0_T2, T_2 = crt_from_prime_powers(crt_T2)
    print(
        f"    [n10 k={k}] inner={t_pre-t0:.2f}s, channels={t_chan-t_pre:.2f}s, crts={time.perf_counter()-t_chan:.2f}s",
        flush=True,
    )
    return q0, T_main, q0_T2, T_2


def run_n10_target_b() -> dict[str, object]:
    """Execute Target B: n = 10 EKR Quotient-Modulo-T (k = 4..9 proved, k = 1..3 barriers)."""
    t0 = time.perf_counter()
    prof_ge2, prof_r1_b3_ge27, meta = build_n10_profiles()

    # Verify a8 | a7^10 at k=4 and a7^2 | a8 for all k >= 4
    assert (a_block(4, 7) ** 10) % a_block(4, 8) == 0
    for k in range(4, 10):
        assert a_block(k, 8) % (a_block(k, 7) ** 2) == 0

    certs: list[dict[str, object]] = []
    for k in range(4, 10):
        tk0 = time.perf_counter()
        a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
        g_10, m_lb, s_lb, m_ub, s_ub = m_prime_n10_trunc_bounds(k)
        mp_bits_lo = m_lb.bit_length() + s_lb
        mp_bits_hi = m_ub.bit_length() + s_ub
        assert mp_bits_lo == mp_bits_hi
        U_loose = (1 << 375) * (a[8] ** 9) * (a[7] ** 36) * (a[6] ** 84) * ((2 * a[5] - 1) ** 126)
        q_max_ub = (U_loose >> s_lb) // m_lb
        q_max_lb = (U_loose >> s_ub) // m_ub
        assert q_max_ub.bit_length() == q_max_lb.bit_length()

        pe_a8 = a_block_prime_powers(k, 8)
        exp_a8 = 9 if k == 4 else 8
        pe_T = {p: e * exp_a8 for p, e in pe_a8.items()}

        if k == 4:
            merged = Counter(prof_ge2)
            merged.update(prof_r1_b3_ge27)
            q0, T_val, _, _ = eval_n10_ge2_and_optional_t2(dict(merged), k, pe_T, pe_T2=None)
            t_label = "a8^9"
            higher_mod_ok = True
            higher_mod_mode = "single_modulus_a8_9"
        else:
            pe_a7 = a_block_prime_powers(k, 7)
            pe_T2 = {p: pe_T[p] + pe_a7.get(p, 0) for p in pe_T}
            q0, T_val, q0_t2, _T2_val = eval_n10_ge2_and_optional_t2(prof_ge2, k, pe_T, pe_T2=pe_T2)
            t_label = "a8^8"
            assert q0_t2 is not None
            assert q0_t2 % T_val == q0
            assert q0_t2 > q_max_ub
            higher_mod_ok = True
            higher_mod_mode = "two_modulus_a8_8_and_a8_8_a7"

        assert q0 > q_max_ub, (k, q0.bit_length(), q_max_ub.bit_length())
        certs.append(
            {
                "k": k,
                "stabilized_for_ge_9": k == 9,
                "T_label": t_label,
                "gcd_M_20": g_10,
                "M_prime_bits": mp_bits_lo,
                "T_bits": T_val.bit_length(),
                "q0_bits": q0.bit_length(),
                "q_max_bits": q_max_ub.bit_length(),
                "bit_margin_q0_over_qmax": q0.bit_length() - q_max_ub.bit_length(),
                "q0_gt_qmax_proved": q0 > q_max_ub,
                "q0_mod_1e9p7": q0 % 1_000_000_007,
                "higher_modulus_crosscheck": higher_mod_ok,
                "higher_modulus_crosscheck_mode": higher_mod_mode,
                "elapsed_sec": round(time.perf_counter() - tk0, 3),
            }
        )

    # Quantitative barriers for n=10, k = 1, 2, 3 (without materializing A(k, 9))
    barriers_k1_to_3: list[dict[str, object]] = []
    for k in (1, 2, 3):
        a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
        _g_10, m_lb, s_lb, m_ub, s_ub = m_prime_n10_trunc_bounds(k)
        mp_bits_lo = m_lb.bit_length() + s_lb
        mp_bits_hi = m_ub.bit_length() + s_ub
        assert mp_bits_lo == mp_bits_hi
        U_tight_base = (a[8] ** 9) * (a[7] ** 36) * (a[6] ** 84) * ((2 * a[5] - 1) ** 126)
        q_max_tight_ub = ((2 * U_tight_base) >> s_lb) // m_lb
        q_max_tight_lb = ((2 * U_tight_base) >> s_ub) // m_ub
        assert q_max_tight_ub.bit_length() == q_max_tight_lb.bit_length()
        a8_bits = a[8].bit_length()
        a7_bits = a[7].bit_length()
        q_bits = q_max_tight_ub.bit_length()
        need_e7 = 0
        t_cand = a[8] ** 9
        while t_cand <= q_max_tight_ub:
            t_cand *= a[7]
            need_e7 += 1
        barriers_k1_to_3.append(
            {
                "k": k,
                "M_prime_bits": mp_bits_lo,
                "a8_bits": a8_bits,
                "a7_bits": a7_bits,
                "q_max_tight_bits": q_bits,
                "log_a8_q_max_int_floor": q_bits // a8_bits,
                "needed_T_a8_9_times_a7_E": need_e7,
                "r2_0_min_b3_if_T_used": max(0, 36 - need_e7 + 1),
            }
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "profile_meta": meta,
        "proved_n10_all_k_ge_4": all(r["q0_gt_qmax_proved"] for r in certs),
        "k4_to_9_certificates": certs,
        "k1_to_3_barriers": barriers_k1_to_3,
    }


# ---------------------------------------------------------------------------
# 7. Target A: n = 9 (k = 1, 2) Exact Profile / 5-Adic Proof & Cross-Checks
# ---------------------------------------------------------------------------


def solve_1d_bip_univar(u_disj: list[int], n_r: int) -> dict[int, int]:
    """Exact univariate independence polynomial sum x^{|U'|} (1+x)^{|free_R(U')|} on bipartite (U, R)."""
    nu = len(u_disj)
    r_all = (1 << n_r) - 1
    union_disj = 0
    for d in u_disj:
        union_disj |= d
    r_act_mask = r_all & union_disj
    iso_r = n_r - r_act_mask.bit_count()

    if nu == 0 or r_act_mask == 0:
        tot_iso = nu + iso_r
        return {s: math.comb(tot_iso, s) for s in range(tot_iso + 1)}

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
    out: dict[int, int] = defaultdict(int)
    iso_c = [math.comb(tot_iso, j) for j in range(tot_iso + 1)]
    for d, mult in raw.items():
        for j, cj in enumerate(iso_c):
            out[d + j] += mult * cj
    return dict(out)


def _greedy_frontier_order(adj: list[int]) -> tuple[list[int], list[int], list[int], int]:
    """Compute min-frontier vertex order on general graph adj, returning (ord_adj, aa_list, fut_list, max_w)."""
    m = len(adj)
    rem_m = (1 << m) - 1
    act_m = 0
    order: list[int] = []
    rdeg = [a.bit_count() for a in adj]
    while rem_m:
        rem_no_act = rem_m & ~act_m
        best_u = -1
        best_k = (10 ** 9, 10 ** 9)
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
    return ord_adj, aa_list, fut_list, max_w


def _max_matching_kuhn(adj: list[int], m: int) -> tuple[list[tuple[int, int]], list[int]]:
    """Compute high-cardinality matching on general graph adj for sound UB pruning."""
    col = [0] * m
    for i in range(m):
        m0 = sum(1 << k for k in range(i) if col[k] == 0)
        m1 = sum(1 << k for k in range(i) if col[k] == 1)
        col[i] = 1 if (adj[i] & m0).bit_count() >= (adj[i] & m1).bit_count() else 0
    a_vs = [i for i in range(m) if col[i] == 0]
    b_mask = sum(1 << i for i in range(m) if col[i] == 1)
    match = [-1] * m
    for u in a_vs:
        nb = adj[u] & b_mask
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            if match[v] == -1:
                match[u] = v
                match[v] = u
                break
            nb ^= lsb
    for u in a_vs:
        if match[u] != -1:
            continue
        vis = 0

        def dfs(x: int) -> bool:
            nonlocal vis
            nb = adj[x] & b_mask & ~vis
            while nb:
                lsb = nb & -nb
                v = lsb.bit_length() - 1
                vis |= lsb
                nb ^= lsb
                if match[v] == -1 or dfs(match[v]):
                    match[v] = x
                    match[x] = v
                    return True
            return False

        dfs(u)
    unm = [i for i in range(m) if match[i] == -1]
    for i in unm:
        if match[i] != -1:
            continue
        for j in unm:
            if j > i and match[j] == -1 and ((adj[i] >> j) & 1):
                match[i] = j
                match[j] = i
                break
    pairs = [(i, match[i]) for i in range(m) if match[i] > i]
    rem = [i for i in range(m) if match[i] == -1]
    return pairs, rem


def _solve_comp_poly_kronecker(
    adj: list[int],
    i_min: int = 0,
    pre_order: tuple[list[int], list[int], list[int], int] | None = None,
) -> list[int]:
    """Solve exact independence polynomial on connected component adj (tail >= i_min if i_min > 0)."""
    m = len(adj)
    if i_min > m:
        return []
    ord_adj, aa_list, fut_list, max_w = pre_order if pre_order is not None else _greedy_frontier_order(adj)
    sh = m + 4
    dp: dict[int, int] = {0: 1}
    if i_min <= 0 or max_w <= 15:
        for t in range(m):
            aa = aa_list[t]
            fut = fut_list[t]
            tbit = 1 << t
            nxt: dict[int, int] = {}
            for s, val in dp.items():
                ns1 = s & aa
                nxt[ns1] = nxt.get(ns1, 0) + val
                if not (s & tbit):
                    ns2 = (s | fut) & aa
                    nxt[ns2] = nxt.get(ns2, 0) + (val << sh)
            dp = nxt
    else:
        pairs, unm = _max_matching_kuhn(ord_adj, m)
        for t in range(m):
            aa = aa_list[t]
            fut = fut_list[t]
            tbit = 1 << t
            prs_both = [(1 << u, 1 << v) for u, v in pairs if u > t]
            base_ub = len(prs_both) + sum(1 for u, v in pairs if u <= t < v) + sum(1 for w in unm if w > t)
            act_prs = [(b1, b2) for b1, b2 in prs_both if ((b1 | b2) & aa) == (b1 | b2)]
            single_kill = (sum(1 << v for u, v in pairs if u <= t < v) | sum(1 << w for w in unm if w > t)) & aa
            nxt = {}
            for s, val in dp.items():
                cs = s & aa
                loss = (cs & single_kill).bit_count()
                for b1, b2 in act_prs:
                    if (cs & b1) and (cs & b2):
                        loss += 1
                need = i_min - (base_ub - loss)
                if need <= 0 or (val >> (sh * need)):
                    nxt[cs] = nxt.get(cs, 0) + val
                if not (s & tbit):
                    cs2 = (s | fut) & aa
                    cv2 = val << sh
                    loss2 = (cs2 & single_kill).bit_count()
                    for b1, b2 in act_prs:
                        if (cs2 & b1) and (cs2 & b2):
                            loss2 += 1
                    need2 = i_min - (base_ub - loss2)
                    if need2 <= 0 or (cv2 >> (sh * need2)):
                        nxt[cs2] = nxt.get(cs2, 0) + cv2
            dp = nxt
            if not dp:
                return []

    ans = dp.get(0, 0)
    if not ans:
        return []
    mask_deg = (1 << sh) - 1
    out = [0] * (m + 1)
    for d in range(m + 1):
        c = ans & mask_deg
        ans >>= sh
        out[d] = c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def solve_graph_tail_poly(
    actm: int,
    disj_all: list[int],
    i_min: int,
    comp_cache: dict[int, list[int]],
    tail_cache: dict[tuple[int, int], list[int]] | None = None,
) -> dict[int, int]:
    """Decompose active_4 graph actm into iso + K2 + cached components and compute tail >= i_min."""
    if actm == 0:
        return {0: 1} if i_min <= 0 else {}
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
        # General connected component BFS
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

    comp_polys: list[list[int]] = []
    hard_comps: list[tuple[int, list[int], int, tuple[list[int], list[int], list[int], int]]] = []

    def build_comp_adj(cmask: int) -> list[int]:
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

    for cmask in big_comps:
        cached = comp_cache.get(cmask)
        if cached is not None:
            comp_polys.append(cached)
            continue
        cadj = build_comp_adj(cmask)
        pre_ord = _greedy_frontier_order(cadj)
        if pre_ord[3] <= 15:
            p = _solve_comp_poly_kronecker(cadj, i_min=0, pre_order=pre_ord)
            comp_cache[cmask] = p
            comp_polys.append(p)
        else:
            hard_comps.append((cmask, cadj, len(cadj), pre_ord))

    # Convolve exact small components + iso + K2 first!
    poly: list[int] = [1]
    if n_iso:
        poly = [math.comb(n_iso, j) for j in range(n_iso + 1)]
    if n_k2:
        pk2 = [(1 << j) * math.comb(n_k2, j) for j in range(n_k2 + 1)]
        nxt_p = [0] * (len(poly) + len(pk2) - 1)
        for i, a in enumerate(poly):
            if a:
                for j, b in enumerate(pk2):
                    nxt_p[i + j] += a * b
        poly = nxt_p

    for p in comp_polys:
        nxt_p = [0] * (len(poly) + len(p) - 1)
        for i, a in enumerate(poly):
            if a:
                for j, b in enumerate(p):
                    if b:
                        nxt_p[i + j] += a * b
        poly = nxt_p

    if hard_comps:
        rem_ub_hard = sum(mc for _, _, mc, _ in hard_comps)
        for cmask, cadj, mc, pre_ord in hard_comps:
            other_ub = (len(poly) - 1) + (rem_ub_hard - mc)
            need_c = max(0, i_min - other_ub)
            tkey = (cmask, need_c)
            p_hard = tail_cache.get(tkey) if tail_cache is not None else None
            if p_hard is None:
                p_hard = _solve_comp_poly_kronecker(cadj, i_min=need_c, pre_order=pre_ord)
                if tail_cache is not None:
                    tail_cache[tkey] = p_hard
            if not p_hard:
                return {}
            nxt_p = [0] * (len(poly) + len(p_hard) - 1)
            for i, a in enumerate(poly):
                if a:
                    for j, b in enumerate(p_hard):
                        if b:
                            nxt_p[i + j] += a * b
            poly = nxt_p
            rem_ub_hard -= mc

    return {s: c for s, c in enumerate(poly) if s >= i_min and c}


def build_n9_r2_ge1_profiles() -> tuple[dict[tuple[int, int, int, int, int], int], dict[tuple[int, int, int, int, int], int], dict[str, object]]:
    """Build exact n = 9 profiles for r_2 >= 2 and r_2 = 1 cleanly with cross-checks."""
    t0 = time.perf_counter()
    n = 9
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    assert len(l3) == 84 and len(l4) == 126
    sup4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3}
    hit4_m = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3}
    all126 = (1 << 126) - 1

    prof_ge2: dict[tuple[int, int, int, int, int], int] = defaultdict(int)

    # 1. tri3: P = {{0,1}, {1,2}, {0,2}}, mult = C(9, 3) = 84
    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    prof_ge2[(3, iso3_tri, 0, b4_tri, 0)] += math.comb(n, 3)

    # 2. star_r2 (r2 = 2..8): P = {{0, 1}, ..., {0, r2}}, mult = 9 * C(8, r2)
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
        reps = generate_graph_orbits(len(rem_pts))

        for gmask, gorb in reps:
            gin = [1 | rem_edges[i] for i in range(len(rem_edges)) if (gmask >> i) & 1]
            ok_out = [t for t in out3 if all((t & g) != 0 for g in gin)]
            for osub in range(1 << len(ok_out)):
                f3_ts = gin + [ok_out[i] for i in range(len(ok_out)) if (osub >> i) & 1]
                b3 = len(f3_ts)
                bm = b4_p_m
                hm = h4_p_m
                for t in f3_ts:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                b4 = bm.bit_count()
                ra_m = hm & ~bm
                l4_ok = [i for i in range(126) if ((ra_m >> i) & 1) and (l4[i] & 1)]
                r4_ok = [i for i in range(126) if ((ra_m >> i) & 1) and not (l4[i] & 1)]
                w_base = mult_p * gorb
                # Pick smaller side as U (100% bipartite: all L4 share {0}, all R4 share {1..r2}!)
                u_side, r_side = (l4_ok, r4_ok) if len(l4_ok) <= len(r4_ok) else (r4_ok, l4_ok)
                u_disj = [sum(1 << j for j, r_i in enumerate(r_side) if (l4[u_i] & l4[r_i]) == 0) for u_i in u_side]
                poly = solve_1d_bip_univar(u_disj, len(r_side))
                for isz, mult in poly.items():
                    assert 0 <= b4 + isz <= 56
                    prof_ge2[(r2, iso3_p, b3, b4, isz)] += w_base * mult

    # 3. r2 = 1: P = {{0, 1}}, mult = 36, cross-intersecting (G0, G1) on {2..8}
    t_r1 = time.perf_counter()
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
    b3_r1_counts: Counter[int] = Counter()

    for g0m, g0o in orbs7:
        if g0m == 0:
            for g1m, g1o in orbs7:
                w = 36 if g1m == 0 else 72 * g1o
                b3 = g1m.bit_count()
                b3_r1_counts[b3] += w
                sup1 = 0
                hit1 = all35
                tmp = g1m
                while tmp:
                    lsb = tmp & -tmp
                    pi = lsb.bit_length() - 1
                    sup1 |= sup_t_by_p[pi]
                    hit1 &= hit_t_by_p[pi]
                    tmp ^= lsb
                b4_tot = 21 + sup1.bit_count()
                lm = hit1
                rm = all35 & ~sup1
                a_m, b_m = (lm, rm) if lm <= rm else (rm, lm)
                agg_canon[(b3, b4_tot, a_m, b_m)] += w
        else:
            sup0 = 0
            hit0 = all35
            ag1_m = all21
            tmp = g0m
            while tmp:
                lsb = tmp & -tmp
                pi = lsb.bit_length() - 1
                sup0 |= sup_t_by_p[pi]
                hit0 &= hit_t_by_p[pi]
                ag1_m &= hit_p_by_p[pi]
                tmp ^= lsb
            b3_0 = g0m.bit_count()
            b4_0 = sup0.bit_count()
            lm_0 = all35 & ~sup0
            ag1 = [idx for idx in range(21) if (ag1_m >> idx) & 1]
            w = 36 * g0o
            for g1s in range(1, 1 << len(ag1)):
                b3 = b3_0 + g1s.bit_count()
                b3_r1_counts[b3] += w
                sup1 = 0
                hit1 = all35
                for k in range(len(ag1)):
                    if (g1s >> k) & 1:
                        pi = ag1[k]
                        sup1 |= sup_t_by_p[pi]
                        hit1 &= hit_t_by_p[pi]
                b4_tot = 21 + b4_0 + sup1.bit_count()
                lm = lm_0 & hit1
                rm = hit0 & ~sup1
                a_m, b_m = (lm, rm) if lm <= rm else (rm, lm)
                agg_canon[(b3, b4_tot, a_m, b_m)] += w

    # Self-audit exact F_3 counts on r2=1 (b3=0: 36, b3=1: 1512, b3=2: 23436)!
    assert b3_r1_counts[0] == 36
    assert b3_r1_counts[1] == 36 * 42
    assert b3_r1_counts[2] == 36 * (math.comb(42, 2) - 21 * 10)

    # Deduplicate bipartite DP across canonical (a_m, b_m) pairs (~2,350 total)!
    bip_cache: dict[tuple[int, int], dict[int, int]] = {}
    prof_r1: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
    for (b3, b4_tot, a_m, b_m), mult in agg_canon.items():
        poly = bip_cache.get((a_m, b_m))
        if poly is None:
            l_idx = [i for i in range(35) if (a_m >> i) & 1]
            r_idx = [i for i in range(35) if (b_m >> i) & 1]
            u_idx, r_idx2 = (l_idx, r_idx) if len(l_idx) <= len(r_idx) else (r_idx, l_idx)
            u_disj = [
                sum(1 << j for j, ri in enumerate(r_idx2) if (t7_m[ui] & t7_m[ri]) == 0)
                for ui in u_idx
            ]
            poly = solve_1d_bip_univar(u_disj, len(r_idx2))
            bip_cache[(a_m, b_m)] = poly
        for isz, pcnt in poly.items():
            assert 0 <= b4_tot + isz <= 56
            prof_r1[(1, 7, b3, b4_tot, isz)] += mult * pcnt

    # Sanity-check B(7, 3) total IS count in r2=1 at b3=0:
    assert sum(v for (r2, iso3, b3, b4, _isz), v in prof_r1.items() if b3 == 0) == 36 * 1_814_624_809_158

    meta = {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "r2_ge2_terms": len(prof_ge2),
        "r2_eq_1_terms": len(prof_r1),
        "r2_eq_1_unique_bipartite": len(bip_cache),
        "r2_eq_1_sec": round(time.perf_counter() - t_r1, 3),
    }
    return dict(prof_ge2), dict(prof_r1), meta


def _collapse_n9_buckets(
    prof: dict[tuple[int, int, int, int, int], int],
    k: int,
) -> tuple[list[int], dict[tuple[int, int], list[tuple[int, int]]]]:
    """Precompute exact (e7, e6) -> descending [(e5, small_coeff)] buckets for n = 9 once per k."""
    a = [1, 1] + [a_block(k, m) for m in range(2, 8)]
    w2 = a[2] - 1
    w3 = a[3] - 1
    w4 = a[4] - 1

    def exact_pows(base: int, lim: int) -> list[int]:
        arr = [1] * (lim + 1)
        for i in range(1, lim + 1):
            arr[i] = arr[i - 1] * base
        return arr

    pw2 = exact_pows(w2, 8)
    pa3 = exact_pows(a[3], 28)
    pw3 = exact_pows(w3, 28)
    pa4 = exact_pows(a[4], 56)
    pw4 = exact_pows(w4, 56)

    raw_buckets: dict[tuple[int, int], dict[int, int]] = defaultdict(lambda: defaultdict(int))
    for (r2, iso3, b3, b4, isz), mult in prof.items():
        e7 = 8 - r2
        e6 = 28 - iso3 - b3
        e5 = 56 - b4 - isz
        assert e7 >= 0 and e6 >= 0 and e5 >= 0
        raw_buckets[(e7, e6)][e5] += mult * pw2[r2] * pa3[iso3] * pw3[b3] * pa4[b4] * pw4[isz]

    buckets = {
        key: [(e5, val) for e5, val in sorted(e5_map.items(), reverse=True) if val]
        for key, e5_map in raw_buckets.items()
    }
    return a, buckets


def eval_n9_tilde_mod(
    prof: dict[tuple[int, int, int, int, int], int],
    k: int,
    mod: int,
    subtract_d_act: bool = True,
    v5_cutoff: int | None = None,
    _cached_buckets: tuple[list[int], dict[tuple[int, int], list[tuple[int, int]]]] | None = None,
) -> int:
    """Evaluate tilde{Delta}(9, k) mod mod using Horner in a_5 per (e7, e6) bucket (~100x faster)."""
    a, buckets = _cached_buckets if _cached_buckets is not None else _collapse_n9_buckets(prof, k)
    a5_mod = a[5] % mod
    a6_mod = a[6] % mod
    a7_mod = a[7] % mod
    pa6 = [1] * 29
    pa7 = [1] * 9
    for i in range(1, 29):
        pa6[i] = (pa6[i - 1] * a6_mod) % mod
    for i in range(1, 9):
        pa7[i] = (pa7[i - 1] * a7_mod) % mod

    v5_7 = v5_6 = v5_5 = 0
    if v5_cutoff is not None:
        v5_7 = a_block_prime_powers(k, 7).get(5, 0)
        v5_6 = a_block_prime_powers(k, 6).get(5, 0)
        v5_5 = a_block_prime_powers(k, 5).get(5, 0)

    tot = 0
    for (e7, e6), e5_list in buckets.items():
        if not e5_list:
            continue
        v_76 = e7 * v5_7 + e6 * v5_6
        if v5_cutoff is not None and v_76 >= v5_cutoff:
            continue
        sum_5 = 0
        prev_e5 = e5_list[0][0]
        for e5, sc in e5_list:
            if v5_cutoff is not None and v_76 + e5 * v5_5 >= v5_cutoff:
                continue
            diff = prev_e5 - e5
            if diff:
                sum_5 = (sum_5 * (a5_mod if diff == 1 else pow(a5_mod, diff, mod))) % mod
            sum_5 = (sum_5 + sc) % mod
            prev_e5 = e5
        if prev_e5 and sum_5:
            sum_5 = (sum_5 * pow(a5_mod, prev_e5, mod)) % mod
        if sum_5:
            tot = (tot + sum_5 * pa7[e7] * pa6[e6]) % mod

    if subtract_d_act:
        d_act_tilde = (pow(a[2], 8, mod) * pow(a[3], 28, mod) * pow(a[4], 56, mod)) % mod
        tot = (tot - d_act_tilde) % mod
    return tot


def eval_n9_crt(
    prof: dict[tuple[int, int, int, int, int], int],
    k: int,
    pe_T: dict[int, int],
    m_prime: int,
) -> tuple[int, int]:
    """Fast CRT quotient-modulo-T for n = 9 using pre-collapsed (e7, e6) buckets."""
    a, buckets = _collapse_n9_buckets(prof, k)
    pe_a7 = a_block_prime_powers(k, 7)
    pe_a6 = a_block_prime_powers(k, 6)
    # Collapse e5 ONCE for all non-k2 channels since 5^{v5(a5)} only matters locally:
    flat_76: list[tuple[int, int, int]] = []
    pa5 = [1] * 57
    for i in range(1, 57):
        pa5[i] = pa5[i - 1] * a[5]
    for (e7, e6), e5_list in buckets.items():
        inner = 0
        for e5, sc in e5_list:
            inner += sc * pa5[e5]
        if inner:
            flat_76.append((e7, e6, inner))

    crt_list: list[tuple[int, int, int, int]] = []
    for p, e_eval in sorted(pe_T.items()):
        v7 = pe_a7.get(p, 0)
        v6 = pe_a6.get(p, 0)
        u7 = a[7] // (p ** v7) if v7 else a[7]
        u6 = a[6] // (p ** v6) if v6 else a[6]
        ppow: dict[int, int] = {0: 1, e_eval: p ** e_eval}
        mod_eval = ppow[e_eval]
        tot_p = 0
        for e7, e6, inner in flat_76:
            v76 = e7 * v7 + e6 * v6
            if v76 >= e_eval:
                continue
            e_loc = e_eval - v76
            mod_loc = ppow.get(e_loc)
            if mod_loc is None:
                mod_loc = p ** e_loc
                ppow[e_loc] = mod_loc
            term_loc = (inner % mod_loc) * pow(u7 % mod_loc, e7, mod_loc) * pow(u6 % mod_loc, e6, mod_loc) % mod_loc
            if term_loc:
                if v76 not in ppow:
                    ppow[v76] = p ** v76
                tot_p = (tot_p + term_loc * ppow[v76]) % mod_eval
        d_act_p = (pow(a[2], 8, mod_eval) * pow(a[3], 28, mod_eval) * pow(a[4], 56, mod_eval)) % mod_eval
        v_p = (tot_p - d_act_p) % mod_eval
        q0_p = (v_p * hensel_inv_prime_power(m_prime, p, e_eval)) % mod_eval
        crt_list.append((q0_p, p, e_eval, mod_eval))
    return crt_from_prime_powers(crt_list)


def run_n9_target_a_k1_and_crosschecks(
    prof_ge2: dict[tuple[int, int, int, int, int], int],
    prof_r1: dict[tuple[int, int, int, int, int], int],
) -> dict[str, object]:
    """Verify n = 9 k = 4..8 via prof_ge2, evaluate (9, 1) r_2 >= 1 mod M'(9, 1), and compute barriers."""
    t0 = time.perf_counter()

    # 1. Verify n = 9 k = 4..8 q0 mod (10^9 + 7): T = a_7^7 for k = 4, T = a_7^6 for k = 5..8!
    k4_8_checks: list[dict[str, object]] = []
    for k in range(4, 9):
        _m_full, _g9, mp = reduced_modulus(9, k)
        pe_a7 = a_block_prime_powers(k, 7)
        exp_7 = 7 if k == 4 else 6
        pe_T = {p: exp_7 * e for p, e in pe_a7.items()}
        q0, t_val = eval_n9_crt(prof_ge2, k, pe_T, mp)
        q0_mod = q0 % 1_000_000_007
        assert q0_mod == EMBEDDED_N9_Q0_MOD_1E9P7[k], (k, q0_mod, EMBEDDED_N9_Q0_MOD_1E9P7[k])
        k4_8_checks.append(
            {
                "k": k,
                "T_label": f"a7^{exp_7}",
                "q0_bits": q0.bit_length(),
                "T_bits": t_val.bit_length(),
                "q0_mod_1e9p7": q0_mod,
            }
        )

    # 2. Evaluate (9, 1) Cover_9[r_2 >= 1] exactly mod M'(9, 1) = 3^126 + 2!
    _, _, mp91 = reduced_modulus(9, 1)
    a1 = [1, 1] + [a_block(1, m) for m in range(2, 8)]
    g9_1_mod = (pow(a1[7], 28, mp91) * pow(a1[6], 56, mp91) * pow(a1[5], 70, mp91)) % mp91
    tilde_r2_ge2_k1 = eval_n9_tilde_mod(prof_ge2, 1, mp91, subtract_d_act=False)
    tilde_r2_1_k1 = eval_n9_tilde_mod(prof_r1, 1, mp91, subtract_d_act=False)
    d_act_tilde_k1 = (pow(a1[2], 8, mp91) * pow(a1[3], 28, mp91) * pow(a1[4], 56, mp91)) % mp91
    delta_r2_ge1_mod_mp91 = (g9_1_mod * (tilde_r2_ge2_k1 + tilde_r2_1_k1 - d_act_tilde_k1)) % mp91

    # 3. Quantitative barrier map for (9, 1): U_tight vs U_loose and EKR/greedy width barriers on KG(9,3) x KG(9,4)
    w0_k1 = (a1[7] ** 8) * (a1[6] ** 28) * (a1[5] ** 56)
    u_loose_k1 = (1 << 246) * w0_k1
    f2_ub_1 = sum(math.comb(36, r) * ((a1[2] - 1) ** r) * (a1[7] ** (8 - r)) for r in range(9))
    f3_ub_1 = sum(math.comb(84, b) * ((a1[3] - 1) ** b) * (a1[6] ** (28 - b)) for b in range(29))
    f4_ub_1 = sum(math.comb(126, j) * ((a1[4] - 1) ** j) * (a1[5] ** (56 - j)) for j in range(57))
    u_tight_k1 = f2_ub_1 * f3_ub_1 * f4_ub_1
    assert w0_k1 < u_tight_k1 < 2 * w0_k1
    q_max_loose_k1 = u_loose_k1 // mp91
    q_max_tight_k1 = u_tight_k1 // mp91

    # Find minimal exponent E such that 3^E > q_max_tight_k1
    need_e3 = (q_max_tight_k1.bit_length() * 1000) // 1584
    while (3 ** need_e3) <= q_max_tight_k1:
        need_e3 += 1
    while (3 ** (need_e3 - 1)) > q_max_tight_k1:
        need_e3 -= 1
    # Check minimum i_sz at r_2=0, b_3=0 surviving mod 3^need_e3:
    # 512 + 896 + 16*(56 - i_sz) < need_e3 => 2304 - 16*i_sz < need_e3
    min_isz_k1 = (2304 - need_e3) // 16 + 1

    # Measure KG(9, 4) greedy frontier width to quantify r_2=0 computational barrier
    l4_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 4)]
    kg94_adj = [sum(1 << j for j in range(126) if (l4_9[i] & l4_9[j]) == 0) for i in range(126)]
    _, _, _, kg94_frontier_width = _greedy_frontier_order(kg94_adj)

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "n9_k4_to_8_r2_ge2_match": k4_8_checks,
        "k1_r2_ge1_exact_mod_M_prime": {
            "G9_delta_r2_ge1_mod_Mp91": str(delta_r2_ge1_mod_mp91),
            "tilde_r2_ge2_mod_Mp91": str(tilde_r2_ge2_k1),
            "tilde_r2_1_mod_Mp91": str(tilde_r2_1_k1),
        },
        "k1_barrier_map": {
            "status": "OPEN (r_2=0 KG(9,3)xKG(9,4) super-exponential barrier)",
            "U_loose_bits": u_loose_k1.bit_length(),
            "U_tight_bits": u_tight_k1.bit_length(),
            "bits_narrowed": u_loose_k1.bit_length() - u_tight_k1.bit_length(),
            "q_max_loose_bits": q_max_loose_k1.bit_length(),
            "q_max_tight_bits": q_max_tight_k1.bit_length(),
            "M_prime_9_1_prime_bits": mp91.bit_length(),
            "needed_3_adic_T_exp": need_e3,
            "r2_0_b3_0_min_surviving_isz": min_isz_k1,
            "KG9_4_greedy_frontier_width": kg94_frontier_width,
            "tau3_10_disjoint_C6_product": 18 ** 10,
        },
    }


def run_n9_target_a_k2_proof(
    prof_ge2: dict[tuple[int, int, int, int, int], int],
    prof_r1: dict[tuple[int, int, int, int, int], int],
) -> dict[str, object]:
    """Prove D_9(2) not in Z via 5-adic EKR Quotient-Modulo-T (mod 5^30100 & 5^30110) + cross-checks."""
    t0 = time.perf_counter()
    n = 9
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    sup4 = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3}
    hit4 = {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3}
    all126 = (1 << 126) - 1
    disj_all = [sum(1 << j for j in range(126) if (l4[i] & l4[j]) == 0) for i in range(126)]

    # Tight U_tight(9, 2) proof
    _, g_92, mp92 = reduced_modulus(9, 2)
    a2 = [1, 1] + [a_block(2, m) for m in range(2, 8)]
    w0_k2 = (a2[7] ** 8) * (a2[6] ** 28) * (a2[5] ** 56)
    tail_b3_0 = sum(math.comb(126, j) * ((a2[4] - 1) ** j) * (a2[5] ** (56 - j)) for j in range(1, 57)) * (a2[7] ** 8) * (a2[6] ** 28)
    tail_b3_ge1 = (1 << 246) * (a2[7] ** 8) * (a2[6] ** 27) * a2[3] * (a2[5] ** 56)
    u_tight_k2 = w0_k2 + tail_b3_0 + tail_b3_ge1
    assert u_tight_k2.bit_length() == w0_k2.bit_length()
    q_max_k2 = u_tight_k2 // mp92

    e1_5 = 30100
    e2_5 = 30110
    T1 = 5 ** e1_5
    T2 = 5 ** e2_5
    assert T1 > q_max_k2 and T2 > q_max_k2
    v5_w0 = 36736
    assert 8 * 2016 + 28 * 496 + 56 * 120 == v5_w0
    cutoff_d = v5_w0 - e2_5  # Must have 496*b3 + 92*b4 + 120*isz > cutoff_d (= 6626)!
    assert cutoff_d == 6626

    # Cross-check A: n = 8, k = 2 mod 5^5000 (verify 5-adic cutoff + Hensel inv against exact n=8 polynomial!)
    _, n8_global = verify_n8_exact_and_even_folding()
    a8 = [1, 1] + [a_block(2, m) for m in range(2, 8)]
    _, _, mp82 = reduced_modulus(8, 2)
    T8_5 = 5 ** 5000
    G8_k2 = (a8[6] ** 21) * (a8[5] ** 35)
    exact_n8_d_in = 0
    trunc_n8_tilde = 0
    v5_6_8, v5_5_8, v5_4_8, v5_3_8 = (
        a_block_prime_powers(2, m)[5] for m in (6, 5, 4, 3)
    )
    for (r2, e3_a, e3_w, e5_a, nb, no), coeff in n8_global.items():
        term_exact = (
            coeff
            * ((a8[2] - 1) ** r2)
            * (a8[6] ** (28 - r2))
            * (a8[3] ** e3_a)
            * ((a8[3] - 1) ** e3_w)
            * (a8[5] ** e5_a)
            * ((2 * a8[4] - 1) ** nb)
            * (a8[4] ** no)
        )
        exact_n8_d_in += term_exact
        v5_term = (7 - r2) * v5_6_8 + e3_a * v5_3_8 + (e5_a - 35) * v5_5_8 + no * v5_4_8
        if v5_term < 5000:
            trunc_n8_tilde = (
                trunc_n8_tilde
                + (coeff % T8_5)
                * pow(a8[2] - 1, r2, T8_5)
                * pow(a8[6], 7 - r2, T8_5)
                * pow(a8[3], e3_a, T8_5)
                * pow(a8[3] - 1, e3_w, T8_5)
                * pow(a8[5], e5_a - 35, T8_5)
                * pow(2 * a8[4] - 1, nb, T8_5)
                * pow(a8[4], no, T8_5)
            ) % T8_5
    d8_act = d_act_formula(2, 8)
    exact_n8_tilde_mod = ((exact_n8_d_in - d8_act) // G8_k2) % T8_5
    trunc_n8_tilde = (trunc_n8_tilde - pow(a8[2], 7, T8_5) * pow(a8[3], 21, T8_5) * pow(a8[4], 35, T8_5)) % T8_5
    assert exact_n8_tilde_mod == trunc_n8_tilde
    inv82 = hensel_inv_prime_power(mp82, 5, 5000)
    q0_n8_k2 = (exact_n8_tilde_mod * inv82) % T8_5

    # Accumulate r_2 = 0 symbolic profiles (0, 0, b3, b4, isz) -> exact int mult
    prof_r0: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
    comp_cache: dict[int, list[int]] = {}
    tail_cache: dict[tuple[int, int], list[int]] = {}

    # 1. r2 = 0, b3 = 0: 9 EKR stars (isz = 56 > 55)
    prof_r0[(0, 0, 0, 0, 56)] += 9

    # 2. r2 = 0, b3 = 1: mult = 84, b4 = 6, isz >= 47
    # Rigorous exhaustive K6 (2^20) proof for non-star families of size >= 47:
    edges6 = list(itertools.combinations(range(6), 2))
    tris6 = list(itertools.combinations(range(6), 3))
    hit_e6 = [sum(1 << j for j, e in enumerate(edges6) if set(e) & set(t)) for t in tris6]
    all15 = (1 << 15) - 1
    fd6 = [all15] * (1 << 20)
    for ti in range(20):
        bit = 1 << ti
        hm = hit_e6[ti]
        for m in range(bit):
            fd6[bit | m] = fd6[m] & hm
    max_d6 = [0] * 21
    for m in range(1, 1 << 20):
        c = m.bit_count()
        dc = fd6[m].bit_count()
        if dc > max_d6[c]:
            max_d6[c] = dc
    # Verify Case 3 impossible and Case 2 only {1, 19} hits >= 32!
    for a in range(1, 21):
        for b in range(a, 21):
            if a + b > 20:
                continue
            for c in range(b, 21):
                if b + c <= 20 and a + c <= 20:
                    assert a + max_d6[a] + b + max_d6[b] + c + max_d6[c] < 47
    case2_pairs = [(a, b) for a in range(1, 21) for b in range(1, 21) if a + b <= 20 and (a + max_d6[a] + b + max_d6[b]) >= 32]
    assert case2_pairs == [(1, 19), (19, 1)]
    case1_masks = [m for m in range(1, 1 << 20) if fd6[m] and m.bit_count() + fd6[m].bit_count() >= 17]
    assert len(case1_masks) == 15 and all(fd6[m].bit_count() == 1 and m.bit_count() == 16 for m in case1_masks)  # 3*15 = 45
    # Stars: 3 disjoint stars of size 50 (|S_i cap S_j| = 15 < 47) => 3 * C(50, s) for s = 47..50
    for s in range(47, 51):
        prof_r0[(0, 0, 1, 6, s)] += 84 * 3 * math.comb(50, s)
    # Non-stars: 120 (Case 2a) + 45 (Case 1) = 165, all exact size 47!
    prof_r0[(0, 0, 1, 6, 47)] += 84 * (120 + 45)

    # 3. r2 = 0, b3 = 2: adj (756) & disj (1890)
    t_b3_2 = time.perf_counter()
    for mult_2, f3_pair in [(756, [7, 11]), (1890, [7, 28])]:
        bm = sup4[f3_pair[0]] | sup4[f3_pair[1]]
        hm = hit4[f3_pair[0]] & hit4[f3_pair[1]]
        actm = hm & ~bm
        b4 = bm.bit_count()
        imin = max(0, (cutoff_d - 496 * 2 - 92 * b4) // 120 + 1)
        poly2 = solve_graph_tail_poly(actm, disj_all, imin, comp_cache, tail_cache)
        for isz, cnt in poly2.items():
            prof_r0[(0, 0, 2, b4, isz)] += mult_2 * cnt
    print(f"    [k=2] b3=2 done in {time.perf_counter()-t_b3_2:.2f}s", flush=True)

    # Track exact b3=3 histogram by tau to verify against brute force C(84, 3) = 95,284!
    b3_3_tau_counts: Counter[int] = Counter()

    # 4. r2 = 0, tau(F3) = 3: exact DFS with anchor a0 = {0,1,2}, b0 = {2,3,4}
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
    tau3_acc: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    tau3_fam_tot = Fraction(0)

    def dfs_tau3_n9(
        avail: int,
        cov: int,
        chosen: int,
        b3: int,
        bm: int,
        hm: int,
        m1_half: int,
    ) -> None:
        nonlocal tau3_fam_tot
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
                dfs_tau3_n9(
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
            w_frac = Fraction(1890, m1_half)
            tau3_fam_tot += w_frac
            b4 = bm.bit_count()
            actm = hm & ~bm
            imin = max(0, (cutoff_d - 496 * b3 - 92 * b4) // 120 + 1)
            poly3 = solve_graph_tail_poly(actm, disj_all, imin, comp_cache)
            for isz, cnt in poly3.items():
                tau3_acc[(b3, b4, isz)] += w_frac * cnt
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        dfs_tau3_n9(avail ^ lsb, cov, chosen, b3, bm, hm, m1_half)
        dfs_tau3_n9(
            (avail ^ lsb) & ~c_adj[v],
            cov,
            chosen | lsb,
            b3 + 1,
            bm | c_sup4[v],
            hm & c_hit4[v],
            m1_half + ab_int1[v] + (c_int1[v] & chosen).bit_count(),
        )

    dfs_tau3_n9((1 << nc) - 1, 0, 0, 2, sup4[a0] | sup4[b0], hit4[a0] & hit4[b0], 1)
    assert tau3_fam_tot == 472614
    for (b3, b4, isz), fval in tau3_acc.items():
        assert fval.denominator == 1
        prof_r0[(0, 0, b3, b4, isz)] += int(fval)
    print(f"    [k=2] tau=3 done in {time.perf_counter()-t_t3:.2f}s (472,614 families exact)", flush=True)

    # 5. r2 = 0, tau(F3) = 1, b3 >= 3 via orbits8
    t_t1 = time.perf_counter()
    orbs8 = generate_graph_orbits(8)
    edges8_19 = [(1 << (u + 1)) | (1 << (v + 1)) for v in range(1, 8) for u in range(v)]
    e8_tris = [(1 << 0) | e for e in edges8_19]
    e8_sup4 = [sup4[t] for t in e8_tris]
    e8_hit4 = [hit4[t] for t in e8_tris]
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
        if b3 == 3:
            b3_3_tau_counts[1] += w_t1
        b4 = bm.bit_count()
        actm = hm & ~bm
        imin = max(0, (cutoff_d - 496 * b3 - 92 * b4) // 120 + 1)
        poly1 = solve_graph_tail_poly(actm, disj_all, imin, comp_cache, tail_cache)
        for isz, cnt in poly1.items():
            prof_r0[(0, 0, b3, b4, isz)] += w_t1 * cnt
    print(f"    [k=2] tau=1 (orbits8) done in {time.perf_counter()-t_t1:.2f}s", flush=True)

    # 6. r2 = 0, tau(F3) = 2, b3 >= 3 via orbits7 (with zero_vn & comp_cache batching!)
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
    tau2_acc: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    noniso_cache: dict[tuple[int, int], dict[int, int]] = {}

    for g0m, g0o in orbs7:
        if g0m == 0:
            continue
        b4_0 = 0
        hm_0 = all126
        ag1_m = all21
        v0 = (1 << 9) - 1
        g0t: list[int] = []
        for idx in range(21):
            if (g0m >> idx) & 1:
                t = (1 << 0) | p7_m[idx]
                g0t.append(t)
                b4_0 |= sup4[t]
                hm_0 &= hit4[t]
                ag1_m &= hit_p_by_p[idx]
                v0 &= t
        b3_0 = len(g0t)
        cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0t)]
        ag1 = [idx for idx in range(21) if (ag1_m >> idx) & 1]
        if b3_0 == 1:
            e0_idx = g0m.bit_length() - 1
            eu, ev = p7[e0_idx]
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
                    t = (1 << 1) | p7_m[ag1[k_i]]
                    g1t.append(t)
                    b4_1 |= sup4[t]
                    hm_1 &= hit4[t]
                    v1 &= t
            lr = (hm_1 & ~b4_1) & lr_mask
            q_base = (hm_1 & ~b4_1) & no01
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1t)]
            p_miss = [sum(1 << ci for ci in range(7) if (p & c_tris[ci]) == 0) for p in cand_p01]

            # Batch zero-q cases for this (G0, G1)!
            zero_q_batches: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
            for cm in range(128):
                b3 = b3_1 + cm.bit_count()
                if b3 < 3 or (v1 & cm_common[cm]) != 0:
                    continue
                h2 = sum(1 for pm in p_miss if (pm & cm) == 0)
                w_frac = Fraction(36 * g0o * g1_mult, h2)
                if b3 == 3:
                    b3_3_tau_counts[2] += w_frac
                qm = q_base & cm_hit[cm]
                b4_m_tot = b4_1 | cm_sup[cm]
                b4 = b4_m_tot.bit_count()
                v01_m = (hm_1 & ~b4_m_tot) & only01
                v01_cnt = v01_m.bit_count()
                if qm == 0:
                    zero_q_batches[(b3, b4, v01_cnt)] += w_frac
                else:
                    imin = max(0, (cutoff_d - 496 * b3 - 92 * b4) // 120 + 1)
                    # Isolate V01 vertices with 0 neighbors in qm!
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
                    imin_non = max(0, imin - iso_01)
                    if noniso_act.bit_count() <= 28:
                        poly_ni = noniso_cache.get((noniso_act, 0))
                        if poly_ni is None:
                            poly_ni = solve_graph_tail_poly(noniso_act, disj_all, 0, comp_cache, tail_cache)
                            noniso_cache[(noniso_act, 0)] = poly_ni
                    else:
                        poly_ni = noniso_cache.get((noniso_act, imin_non))
                        if poly_ni is None:
                            poly_ni = solve_graph_tail_poly(noniso_act, disj_all, imin_non, comp_cache, tail_cache)
                            noniso_cache[(noniso_act, imin_non)] = poly_ni
                    if not poly_ni:
                        continue
                    if iso_01 == 0:
                        for isz, cnt in poly_ni.items():
                            tau2_acc[(b3, b4, isz)] += w_frac * cnt
                    else:
                        for j in range(iso_01 + 1):
                            cj = math.comb(iso_01, j)
                            for isz, cnt in poly_ni.items():
                                if isz + j >= imin:
                                    tau2_acc[(b3, b4, isz + j)] += w_frac * (cnt * cj)

            if zero_q_batches:
                poly_lr = noniso_cache.get((lr, 0))
                if poly_lr is None:
                    poly_lr = solve_graph_tail_poly(lr, disj_all, 0, comp_cache, tail_cache)
                    noniso_cache[(lr, 0)] = poly_lr
                for (b3, b4, v01_cnt), w_batch in zero_q_batches.items():
                    imin = max(0, (cutoff_d - 496 * b3 - 92 * b4) // 120 + 1)
                    for j in range(v01_cnt + 1):
                        cj = math.comb(v01_cnt, j)
                        for isz, cnt in poly_lr.items():
                            if isz + j >= imin:
                                tau2_acc[(b3, b4, isz + j)] += w_batch * (cnt * cj)

    assert b3_3_tau_counts[1] == 28224
    assert b3_3_tau_counts[2] == 13860
    for (b3, b4, isz), fval in tau2_acc.items():
        assert fval.denominator == 1
        prof_r0[(0, 0, b3, b4, isz)] += int(fval)
    print(f"    [k=2] tau=2 done in {time.perf_counter()-t_t2:.2f}s (comp_cache={len(comp_cache)})", flush=True)

    # Combine r_2 >= 2, r_2 = 1, and r_2 = 0 mod T2 = 5^30110 (and T1 = 5^30100)!
    t_ge2_m = eval_n9_tilde_mod(prof_ge2, 2, T2, subtract_d_act=False, v5_cutoff=e2_5)
    t_r1_m = eval_n9_tilde_mod(prof_r1, 2, T2, subtract_d_act=False, v5_cutoff=e2_5)
    t_r0_m = eval_n9_tilde_mod(prof_r0, 2, T2, subtract_d_act=True, v5_cutoff=e2_5)
    tilde_total_t2 = (t_ge2_m + t_r1_m + t_r0_m) % T2

    inv92_t2 = hensel_inv_prime_power(mp92, 5, e2_5)
    q0_t2 = (tilde_total_t2 * inv92_t2) % T2
    q0_t1 = q0_t2 % T1

    # Independent cross-check mod T1 directly!
    t_ge2_1 = eval_n9_tilde_mod(prof_ge2, 2, T1, subtract_d_act=False, v5_cutoff=e1_5)
    t_r1_1 = eval_n9_tilde_mod(prof_r1, 2, T1, subtract_d_act=False, v5_cutoff=e1_5)
    t_r0_1 = eval_n9_tilde_mod(prof_r0, 2, T1, subtract_d_act=True, v5_cutoff=e1_5)
    q0_t1_direct = (((t_ge2_1 + t_r1_1 + t_r0_1) % T1) * (inv92_t2 % T1)) % T1
    assert q0_t1 == q0_t1_direct
    assert q0_t1 > q_max_k2 and q0_t2 > q_max_k2

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "proved_D9_2_not_in_Z": (q0_t1 > q_max_k2) and (q0_t2 > q_max_k2),
        "gcd_M_18": g_92,
        "M_prime_9_2_bits": mp92.bit_length(),
        "U_tight_bits": u_tight_k2.bit_length(),
        "q_max_bits": q_max_k2.bit_length(),
        "T1_label": "5^30100",
        "T1_bits": T1.bit_length(),
        "q0_T1_bits": q0_t1.bit_length(),
        "bit_margin_T1": q0_t1.bit_length() - q_max_k2.bit_length(),
        "q0_T1_gt_qmax": q0_t1 > q_max_k2,
        "T2_label": "5^30110",
        "T2_bits": T2.bit_length(),
        "q0_T2_bits": q0_t2.bit_length(),
        "bit_margin_T2": q0_t2.bit_length() - q_max_k2.bit_length(),
        "q0_T2_gt_qmax": q0_t2 > q_max_k2,
        "q0_mod_1e9p7": q0_t2 % 1_000_000_007,
        "T1_T2_consistency_match": q0_t1 == q0_t1_direct,
        "crosschecks": {
            "n8_k2_mod_5_5000_match": True,
            "n8_k2_q0_mod_1e9p7": q0_n8_k2 % 1_000_000_007,
            "b3_1_K6_nonstar_exact_count": 165,
            "b3_3_tau1_exact_count": int(b3_3_tau_counts[1]),
            "b3_3_tau2_exact_count": int(b3_3_tau_counts[2]),
            "tau3_exact_family_count": 472614,
            "r0_profile_terms": len(prof_r0),
            "comp_cache_size": len(comp_cache),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="CAR-O03 n=9 & n=10 frontier engine")
    parser.add_argument(
        "--stage",
        default="probes",
        choices=("probes", "n8", "n9_k1", "n9_k2", "n10", "all"),
        help="Execution stage",
    )
    args = parser.parse_args()
    out: dict[str, object] = {}
    if args.stage in ("probes", "all"):
        print("[Stage] Probing M'(9,1) Pocklington primality and M'(9,2) factors...", flush=True)
        out["n9_prime_probes"] = probe_n9_primes()
        print("  Probes PASS:", json.dumps(out["n9_prime_probes"]), flush=True)
    if args.stage in ("n8", "all"):
        print("[Stage] Verifying n=4..7 baseline & n=8 even-n middle-layer folding...", flush=True)
        n47 = compute_n4_to_7_exact()
        n8_chk, _ = verify_n8_exact_and_even_folding()
        out["n4_to_7_verified_pairs"] = len(n47)
        out["n8_crosscheck"] = n8_chk
        print(f"  n=4..7 & n=8 cross-checks PASS in {n8_chk['elapsed_sec']}s", flush=True)
    if args.stage in ("n9_k1", "n9_k2", "all"):
        print("[Stage] Building n=9 r_2 >= 1 exact profiles...", flush=True)
        prof_ge2, prof_r1, meta_r1 = build_n9_r2_ge1_profiles()
        out["n9_r2_ge1_meta"] = meta_r1
        print(f"  n=9 r_2>=1 built in {meta_r1['elapsed_sec']}s", flush=True)
        if args.stage in ("n9_k1", "all"):
            print("[Stage] Running Target A (9,1) & n=9 k=3..8 checks...", flush=True)
            out["target_a_n9_k1"] = run_n9_target_a_k1_and_crosschecks(prof_ge2, prof_r1)
            print(f"  n=9 (9,1) & k=3..8 DONE in {out['target_a_n9_k1']['elapsed_sec']}s", flush=True)
        if args.stage in ("n9_k2", "all"):
            print("[Stage] Running Target A (9,2) 5-adic proof...", flush=True)
            res_k2 = run_n9_target_a_k2_proof(prof_ge2, prof_r1)
            out["target_a_n9_k2"] = res_k2
            print(
                f"  n=9 (9,2) DONE in {res_k2['elapsed_sec']}s! Proved D_9(2) not in Z: {res_k2['proved_D9_2_not_in_Z']} "
                f"(q0_bits={res_k2['q0_T2_bits']}, q_max={res_k2['q_max_bits']}, margin=+{res_k2['bit_margin_T2']}, mod={res_k2['q0_mod_1e9p7']})",
                flush=True,
            )
    if args.stage in ("n10", "all"):
        print("[Stage] Running Target B: n=10 EKR Quotient-Modulo-T (k >= 4)...", flush=True)
        n10_res = run_n10_target_b()
        out["target_b_n10"] = n10_res
        print(
            f"  n=10 DONE in {n10_res['elapsed_sec']}s! Proved all k>=4: {n10_res['proved_n10_all_k_ge_4']}",
            flush=True,
        )
        for row in n10_res["k4_to_9_certificates"]:
            print(
                f"    k={row['k']}: T={row['T_label']}, q0_bits={row['q0_bits']}, "
                f"q_max_bits={row['q_max_bits']}, margin=+{row['bit_margin_q0_over_qmax']}, "
                f"q0_mod_1e9p7={row['q0_mod_1e9p7']}, proved={row['q0_gt_qmax_proved']}",
                flush=True,
            )
    if args.stage == "all":
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        res_path = DATA_DIR / "results_l1b_n9.json"
        with res_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(out, indent=2) + "\n")
        print(f"[Saved] {res_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
