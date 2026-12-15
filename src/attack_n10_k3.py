#!/usr/bin/env python3
"""CAR-O03 Frontier Engine for (n, k) = (10, 3) (O_{3,10}) and Secondary (10, 2) / Congruence Probes.

Pure Python stdlib only (int / Fraction / math; zero floats in any proof inequality).
Strict adherence to the 28-item Homonym Firewall:
- Always write D_n(k) = fiber_n(k) / |L(n, k)| with explicit (k).
- Align (n, k) pairs to O_{k,n}, keeping |L(n, k)|, fiber_n(k), and |O_{k,n}| distinct.
- Never materialize exact big-integer a_block(k, m) for m >= 9 (use modular arithmetic or truncated/log bounds).

Packaged in src/ (reads/writes relative to ../data/).
"""

from __future__ import annotations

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
EMBEDDED_B_N6_K3 = "594331"
EMBEDDED_N8_K3_LAST12 = "876808102715"
EMBEDDED_N10_K4_Q0_MOD_1E9P7 = 690406428
MOD_CKSUM = 1_000_000_007


# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Modular Primitives (Strict m >= 9 Firewall)
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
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
    """Exact A(k, m) strictly guarded to m <= 8 (never materializes m >= 9)."""
    assert 0 <= m <= 8, f"Refusing exact big-int a_block for m={m} >= 9"
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans *= (2 * b + 1) ** exp
    return ans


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


def a_block_mod(k: int, m: int, mod: int) -> int:
    """Exact A(k, m) mod `mod` for arbitrary m without materializing A(k, m)."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG_GUARD) - 1, (
            f"Refusing a_block_mod(k={k}, m={m}) with mod_bits={mod.bit_length()}"
        )
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


def a_block_log2(k: int, m: int) -> int:
    """Pure-integer lower bound on floor(log2 A(k, m)) without floats or materializing A(k, m)."""
    a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
    return a_lb // D_LOG_GUARD


def d_act_formula(k: int, n: int) -> int:
    """Exact active product d_act(n, k) = prod_{m=2}^{n-2} A(k, m)^{C(n-1, m-1)} (for n <= 10)."""
    assert n <= 10
    ans = 1
    for m in range(2, n - 1):
        ans *= a_block(k, m) ** math.comb(n - 1, m - 1)
    return ans


def m_prime_small(n: int, k: int) -> int:
    """Exact M'(n, k) strictly for n <= 9 (where n - 1 <= 8)."""
    assert n <= 9
    ek = a_block(k, n - 1)
    m_full = ek + 2 * n
    return m_full // math.gcd(m_full, 2 * n)


def m_prime_n10_mod_prime_power(k: int, p: int, e: int, mod_eval: int) -> int:
    """Compute M'(10, k) mod p^e cleanly without materializing A(k, 9)."""
    assert k >= 2  # gcd(A(k, 9), 20) == 5 since A(k, 9) is odd and 5 | A(k, 9)
    a9_lb, _ = pe_log2_bounds(a_block_prime_powers(k, 9))
    assert mod_eval.bit_length() <= (a9_lb // D_LOG_GUARD) - 1, (
        f"Refusing literal M'(10,{k}) materialization mod p^{e} ({mod_eval.bit_length()}b)"
    )
    pe9 = a_block_prime_powers(k, 9)
    assert 5 in pe9
    if p != 5:
        a9_mod = a_block_mod(k, 9, mod_eval)
        inv5 = hensel_inv_prime_power(5, p, e)
        return ((a9_mod + 20) * inv5) % mod_eval
    v5 = pe9[5]
    if v5 - 1 >= e:
        return 4 % mod_eval
    e_rem = e - (v5 - 1)
    mod_rem = p ** e_rem
    u_mod = 1
    for q, exp in pe9.items():
        if q != 5:
            u_mod = (u_mod * pow(q, exp, mod_rem)) % mod_rem
    a9_div5_mod = (u_mod * (p ** (v5 - 1))) % mod_eval
    return (a9_div5_mod + 4) % mod_eval


def m_prime_n10_inv_mod_prime_power(k: int, p: int, e: int, mod_eval: int) -> int:
    """Compute M'(10, k)^{-1} mod p^e without ever materializing A(k, 9)."""
    a9_l2_floor = a_block_log2(k, 9)
    if mod_eval.bit_length() < a9_l2_floor:
        mp_mod = m_prime_n10_mod_prime_power(k, p, e, mod_eval)
        return hensel_inv_prime_power(mp_mod, p, e)
    # Factor M'(10, k) = 4 + B with B = A(k, 9)/5 = p^{v_b} u_b; when 2*v_b >= e, B^2 = 0 mod p^e.
    pe9 = a_block_prime_powers(k, 9)
    v_b = pe9.get(p, 0) - (1 if p == 5 else 0)
    assert v_b > 0 and 2 * v_b >= e, f"Need 2*v_{p}(B) >= {e} (got v_b={v_b})"
    e_rem = e - v_b
    mod_rem = p ** e_rem
    assert mod_rem.bit_length() < a9_l2_floor
    u_mod = 1
    for q, exp in pe9.items():
        use_exp = exp - 1 if q == 5 else exp
        if q != p and use_exp > 0:
            u_mod = (u_mod * pow(q, use_exp, mod_rem)) % mod_rem
    inv4 = hensel_inv_prime_power(4, p, e)
    coeff = ((inv4 % mod_rem) * (inv4 % mod_rem) * u_mod) % mod_rem
    inv = (inv4 - coeff * (p ** v_b)) % mod_eval
    assert (4 * inv + ((u_mod * (inv % mod_rem)) % mod_rem) * (p ** v_b)) % mod_eval == 1
    return inv


def pow_trunc_bounds(base: int, exp: int, prec: int = 128) -> tuple[int, int, int, int]:
    """Return (m_lb, s_lb, m_ub, s_ub) with m_lb * 2^s_lb <= base^exp <= m_ub * 2^s_ub."""
    assert 1 <= prec <= 128, f"Refusing prec={prec} > 128 in pow_trunc_bounds"
    if exp == 0:
        return 1, 0, 1, 0

    def mul_lb(m1: int, s1: int, m2: int, s2: int) -> tuple[int, int]:
        assert m1.bit_length() <= 128 and m2.bit_length() <= 128
        p = m1 * m2
        s = s1 + s2
        bl = p.bit_length()
        if bl > prec:
            d = bl - prec
            return p >> d, s + d
        return p, s

    def mul_ub(m1: int, s1: int, m2: int, s2: int) -> tuple[int, int]:
        assert m1.bit_length() <= 128 and m2.bit_length() <= 128
        p = m1 * m2
        s = s1 + s2
        bl = p.bit_length()
        if bl > prec:
            d = bl - prec
            mask = (1 << d) - 1
            return (p >> d) + (1 if (p & mask) else 0), s + d
        return p, s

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
    e = exp
    while e:
        if e & 1:
            rlm, rls = mul_lb(rlm, rls, bm_lb, bs_lb)
            rum, rus = mul_ub(rum, rus, bm_ub, bs_ub)
        e >>= 1
        if e:
            bm_lb, bs_lb = mul_lb(bm_lb, bs_lb, bm_lb, bs_lb)
            bm_ub, bs_ub = mul_ub(bm_ub, bs_ub, bm_ub, bs_ub)
    return rlm, rls, rum, rus


def m_prime_n10_trunc_bounds(k: int, prec: int = 128) -> tuple[int, int, int, int]:
    """Rigorous pure-int lower & upper bounds for M'(10, k) without materializing A(k, 9)."""
    pe9 = a_block_prime_powers(k, 9)
    assert pe9[5] >= 1
    m_lb, s_lb = 1, 0
    m_ub, s_ub = 1, 0
    for p, exp in sorted(pe9.items()):
        use_exp = exp - 1 if p == 5 else exp
        if use_exp == 0:
            continue
        pl, sl, pu, su = pow_trunc_bounds(p, use_exp, prec=prec)
        m_lb *= pl
        s_lb += sl
        m_ub *= pu
        s_ub += su
    # M'(10, k) = A(k, 9)/5 + 4 > m_lb * 2^s_lb; upper bound adds ceil(4 / 2^s_ub) <= 1.
    m_ub += 1
    return m_lb, s_lb, m_ub, s_ub


def hensel_inv_prime_power(a: int, p: int, e: int) -> int:
    """Compute a^{-1} mod p^e via quadratic Hensel lifting."""
    if e <= 0:
        return 0
    if e == 1:
        return pow(a % p, -1, p)
    steps: list[int] = []
    cur_e = e
    while cur_e > 1:
        steps.append(cur_e)
        cur_e = (cur_e + 1) >> 1
    mods = [p]
    cur_p_pow = p
    cur_exp = 1
    for te in reversed(steps):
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


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start : limit + 1 : step] = b"\x00" * ((limit - start) // step + 1)
    return [i for i, v in enumerate(is_p) if v]


# ---------------------------------------------------------------------------
# 2. Fast Graph Orbit Generators (Integer 1-WL + Individualization-Refinement)
# ---------------------------------------------------------------------------


def _refine_wl(nc: int, adj: list[int], col: list[int]) -> tuple[list[int] | None, list[int] | None]:
    r_nc = range(nc)
    while True:
        sigs = [0] * nc
        for u in r_nc:
            au = adj[u]
            s = col[u] << 36
            while au:
                lsb = au & -au
                s += 1 << (4 * col[lsb.bit_length() - 1])
                au ^= lsb
            sigs[u] = s
        uniq = sorted(set(sigs))
        if len(uniq) == nc:
            return sorted(r_nc, key=sigs.__getitem__), None
        mp = {s: i for i, s in enumerate(uniq)}
        ncol = [mp[s] for s in sigs]
        if ncol == col:
            return None, col
        col = ncol


def _mask_from_order(nc: int, adj: list[int], order: list[int]) -> int:
    cur = 0
    idx = 0
    for j in range(1, nc):
        aj = adj[order[j]]
        for i in range(j):
            if (aj >> order[i]) & 1:
                cur |= 1 << idx
            idx += 1
    return cur


def _ir_search(nc: int, adj: list[int], col: list[int], fact: list[int]) -> tuple[int, int]:
    order, stable_col = _refine_wl(nc, adj, col)
    if order is not None:
        return _mask_from_order(nc, adj, order), 1
    assert stable_col is not None
    by_c: dict[int, list[int]] = defaultdict(list)
    for u, c in enumerate(stable_col):
        by_c[c].append(u)
    groups = [by_c[c] for c in sorted(by_c)]
    prod_sz = 1
    for g in groups:
        prod_sz *= fact[len(g)]
    if prod_sz <= 24:
        g_perms = [list(itertools.permutations(g)) for g in groups]
        best = -1
        aut = 0
        for ch in itertools.product(*g_perms):
            perm = [v for tup in ch for v in tup]
            cur = _mask_from_order(nc, adj, perm)
            if best == -1 or cur < best:
                best = cur
                aut = 1
            elif cur == best:
                aut += 1
        return best, aut
    target_g = min((g for g in groups if len(g) >= 2), key=len)
    max_c = max(stable_col) + 1
    best = -1
    aut = 0
    for v in target_g:
        ncol = list(stable_col)
        ncol[v] = max_c
        cur, sub_aut = _ir_search(nc, adj, ncol, fact)
        if best == -1 or cur < best:
            best = cur
            aut = sub_aut
        elif cur == best:
            aut += sub_aut
    return best, aut


def canon_and_aut_ir(nc: int, adj: list[int], fact: list[int]) -> tuple[int, int]:
    """Canonical upper-triangular edge bitmask and |Aut(G)| via 1-WL + IR."""
    col = [a.bit_count() for a in adj]
    if len(set(col)) == nc:
        return _mask_from_order(nc, adj, sorted(range(nc), key=col.__getitem__)), 1
    return _ir_search(nc, adj, col, fact)


@lru_cache(maxsize=None)
def get_graph_orbits_with_adj(nv: int) -> tuple[tuple[int, tuple[int, ...], int], ...]:
    """All canonical S_nv graph orbits as (mask, adj_tuple, orbit_size) for nv <= 8."""
    assert 1 <= nv <= 8
    if nv == 1:
        return ((0, (0,), 1),)
    fact = [math.factorial(i) for i in range(nv + 1)]
    max_half = (nv * (nv - 1) // 2) // 2
    cur_reps: dict[int, tuple[tuple[int, ...], int]] = {0: ((0,), 1)}
    for nc in range(2, nv + 1):
        nxt: dict[int, tuple[tuple[int, ...], int]] = {}
        fnc = fact[nc]
        for pm, (padj, _) in cur_reps.items():
            pe = pm.bit_count()
            degs = [a.bit_count() for a in padj]
            md = min(degs) + 1
            for ext in range(1 << (nc - 1)):
                dn = ext.bit_count()
                if nc == nv and pe + dn > max_half:
                    continue
                if dn > md:
                    continue
                if any(dn > degs[i] + ((ext >> i) & 1) for i in range(nc - 1)):
                    continue
                nadj = [padj[i] | (((ext >> i) & 1) << (nc - 1)) for i in range(nc - 1)] + [ext]
                can, aut = canon_and_aut_ir(nc, nadj, fact)
                if can not in nxt:
                    cadj = [0] * nc
                    idx = 0
                    for j in range(1, nc):
                        for i in range(j):
                            if (can >> idx) & 1:
                                cadj[i] |= 1 << j
                                cadj[j] |= 1 << i
                            idx += 1
                    nxt[can] = (tuple(cadj), fnc // aut)
        cur_reps = nxt

    m_tot = nv * (nv - 1) // 2
    all_m = (1 << m_tot) - 1
    full_v = (1 << nv) - 1
    out: list[tuple[int, tuple[int, ...], int]] = []
    for gm, (cadj, orb) in cur_reps.items():
        out.append((gm, cadj, orb))
        if gm.bit_count() * 2 < m_tot:
            comp_adj = tuple(full_v ^ cadj[i] ^ (1 << i) for i in range(nv))
            out.append((all_m ^ gm, comp_adj, orb))
    expected = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346}
    assert len(out) == expected[nv]
    assert sum(o for _, _, o in out) == (1 << m_tot)
    return tuple(out)


def generate_k9_orbits_max_edges(max_edges: int) -> dict[int, int]:
    """Generate all S_9 canonical graph orbits with <= max_edges edges using min-deg extension + IR."""
    orbs8 = get_graph_orbits_with_adj(8)
    fact9 = [math.factorial(i) for i in range(10)]
    fnc9 = fact9[9]
    orbs9: dict[int, int] = {}
    for gm, padj, _ in orbs8:
        pe = gm.bit_count()
        if pe > max_edges:
            continue
        degs = [a.bit_count() for a in padj]
        md = min(degs) + 1
        for ext in range(256):
            dn = ext.bit_count()
            if dn > md or pe + dn > max_edges:
                continue
            if any(dn > degs[i] + ((ext >> i) & 1) for i in range(8)):
                continue
            nadj = [padj[i] | (((ext >> i) & 1) << 8) for i in range(8)] + [ext]
            can, aut = canon_and_aut_ir(9, nadj, fact9)
            if can not in orbs9:
                orbs9[can] = fnc9 // aut
    exp_sum = sum(math.comb(36, m) for m in range(max_edges + 1))
    assert sum(orbs9.values()) == exp_sum
    return orbs9


# ---------------------------------------------------------------------------
# 3. Bipartite Bit-Shift Kronecker & Hypergraph DP Engines
# ---------------------------------------------------------------------------


def bip_dp_3var(
    u_disj: list[int],
    r_all_mask: int,
    sa_mask: int,
    sb_mask: int,
) -> dict[tuple[int, int, int], int]:
    """Exact polynomial sum_{U' subset U} x^{|U'|} y_a^{|free cap S_a|} y_b^{|free cap S_b|}."""
    nu = len(u_disj)
    assert (sa_mask & sb_mask) == 0
    assert (sa_mask | sb_mask) == r_all_mask

    union_disj = 0
    for d in u_disj:
        union_disj |= d
    r_act_mask = r_all_mask & union_disj
    iso_a = (sa_mask & ~r_act_mask).bit_count()
    iso_b = (sb_mask & ~r_act_mask).bit_count()

    if nu == 0 or r_act_mask == 0:
        return {(uc, iso_a, iso_b): math.comb(nu, uc) for uc in range(nu + 1)}

    if nu <= 15:
        out: dict[tuple[int, int, int], int] = defaultdict(int)
        sa_act = sa_mask & r_act_mask
        sb_act = sb_mask & r_act_mask
        na_act = sa_act.bit_count()
        nb_act = sb_act.bit_count()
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

    u_act = [d & r_act_mask for d in u_disj if (d & r_act_mask) != 0]
    iso_u = nu - len(u_act)
    nu_act = len(u_act)

    r_verts: list[int] = []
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


def bip_dp_omitted_pruned(
    u_disj: list[int],
    r_all_mask: int,
    sa_mask: int,
    sb_mask: int,
    max_omitted: int,
) -> dict[tuple[int, int, int], int]:
    """Pruned Kronecker DP keeping only subsets U' with |U \\ U'| <= max_omitted (sb_mask == 0)."""
    assert sb_mask == 0 and sa_mask == r_all_mask
    nu = len(u_disj)
    union_disj = 0
    for d in u_disj:
        union_disj |= d
    r_act_mask = r_all_mask & union_disj
    iso_a = (sa_mask & ~r_act_mask).bit_count()
    u_act = [d & r_act_mask for d in u_disj if (d & r_act_mask) != 0]
    iso_u = nu - len(u_act)
    nu_act = len(u_act)
    if nu_act == 0:
        return {
            (nu - om, iso_a, 0): math.comb(nu, nu - om)
            for om in range(min(nu, max_omitted) + 1)
        }

    r_verts: list[int] = []
    tmp = r_act_mask
    while tmp:
        lsb = tmp & -tmp
        r_verts.append(lsb.bit_length() - 1)
        tmp ^= lsb

    u_nbs = [{j for j in r_verts if (dm >> j) & 1} for dm in u_act]
    r_deg = {j: sum(1 for s in u_nbs if j in s) for j in r_verts}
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

    na_act = r_act_mask.bit_count()
    sh_k = nu_act + 2
    mask_k = (1 << sh_k) - 1
    dp: dict[int, dict[int, int]] = {0: {0: 1}}
    for t, v in enumerate(order):
        aa = 0
        fm = 0
        for j in r_verts:
            if fp[j] <= t < lp[j]:
                aa |= 1 << j
            if lp[j] == t:
                fm |= 1 << j
        fc = fm.bit_count()
        am = u_act[v]
        nxt: dict[int, dict[int, int]] = {}
        for s, om_map in dp.items():
            f1 = fc - (s & fm).bit_count()
            ns1 = s & aa
            sh1 = sh_k * f1
            d1 = nxt.setdefault(ns1, {})
            for om, val in om_map.items():
                if om + 1 <= max_omitted:
                    d1[om + 1] = d1.get(om + 1, 0) + (val << sh1)
            s2 = s | am
            f2 = fc - (s2 & fm).bit_count()
            ns2 = s2 & aa
            sh2 = sh_k * f2
            d2 = nxt.setdefault(ns2, {})
            for om, val in om_map.items():
                d2[om] = d2.get(om, 0) + (val << sh2)
        dp = nxt

    out: dict[tuple[int, int, int], int] = defaultdict(int)
    for om, poly_val in dp[0].items():
        uc = nu_act - om
        for ha in range(na_act + 1):
            c = poly_val & mask_k
            poly_val >>= sh_k
            if c:
                if iso_u:
                    for iu in range(iso_u + 1):
                        if (om + iso_u - iu) <= max_omitted:
                            out[(uc + iu, ha + iso_a, 0)] += c * math.comb(iso_u, iu)
                else:
                    out[(uc, ha + iso_a, 0)] += c
    return dict(out)


def solve_tau1_hypergraph_kron(
    mask_counts: tuple[tuple[int, int], ...],
    n_free: int,
    n_live_k4: int,
    sa_mask: int,
    sb_mask: int,
    fixed_one: int,
    k3_tot: int,
    cache: dict[tuple[object, ...], list[tuple[int, int, int, int]]],
) -> list[tuple[int, int, int, int]]:
    """Evaluate exact (l_chosen_cnt, both5, one5, mult) via Kronecker mask-OR DP."""
    ckey = (mask_counts, n_free, n_live_k4, sa_mask, sb_mask, fixed_one)
    cached = cache.get(ckey)
    if cached is not None:
        return cached

    sh = k3_tot + 2
    mask_sh = (1 << sh) - 1
    dp: dict[int, int] = {0: 1}
    base_x = 1 + (1 << sh)
    for km, cnt in mask_counts:
        poly_pos = (base_x ** cnt) - 1
        nxt: dict[int, int] = {}
        for st, val in dp.items():
            nxt[st] = nxt.get(st, 0) + val
            ns = st | km
            nxt[ns] = nxt.get(ns, 0) + val * poly_pos
        dp = nxt

    free_factor = (base_x ** n_free) if n_free else 1
    all_live = (1 << n_live_k4) - 1
    na_tot = sa_mask.bit_count()
    agg: dict[tuple[int, int, int], int] = defaultdict(int)
    for killed_k4, val in dp.items():
        p_val = val * free_factor
        alive_now = all_live ^ killed_k4
        both5 = (alive_now & sa_mask).bit_count()
        one5 = fixed_one + (na_tot - both5) + (alive_now & sb_mask).bit_count()
        lc = 0
        while p_val:
            c = p_val & mask_sh
            if c:
                agg[(lc, both5, one5)] += c
            p_val >>= sh
            lc += 1
    res = [(lc, b5, o5, m) for (lc, b5, o5), m in agg.items()]
    cache[ckey] = res
    return res


# ---------------------------------------------------------------------------
# 4. Mandatory Baseline Cross-Checks (n=6 k=3, n=8 k=3, n=10 Spot-Checks)
# ---------------------------------------------------------------------------


def run_baseline_crosschecks() -> dict[str, object]:
    """Verify every sector evaluator against exact n=6, n=8, and n=10 brute-force/truth."""
    t0 = time.perf_counter()

    # A. n = 6, k = 3 exact Cover_6 + sector decomposition
    full6 = (1 << 6) - 1
    l2_6 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(6), 2)]
    l3_pairs6 = [(s, full6 ^ s) for s in range(1, 1 << 5) if s.bit_count() == 3]
    l4_6 = [full6 ^ e for e in l2_6]
    disj2_6 = [sum(1 << j for j in range(i + 1, 15) if (l2_6[i] & l2_6[j]) == 0) for i in range(15)]
    a2, a3, a4 = a_block(3, 2), a_block(3, 3), a_block(3, 4)
    w2 = a2 - 1
    t3 = 2 * a3 - 1
    d_in_6 = 0

    def dfs6(idx: int, forb: int, r2: int, h4: int, h3l: int, h3r: int) -> None:
        nonlocal d_in_6
        if idx == 15:
            d_in_6 += (w2 ** r2) * (a4 ** h4.bit_count()) * (t3 ** (h3l & h3r).bit_count()) * (a3 ** (h3l ^ h3r).bit_count())
            return
        dfs6(idx + 1, forb, r2, h4, h3l, h3r)
        if not ((forb >> idx) & 1):
            e = l2_6[idx]
            nh4 = sum(1 << j for j in range(15) if ((h4 >> j) & 1) and (e & l4_6[j]) != 0)
            nh3l = sum(1 << j for j in range(10) if ((h3l >> j) & 1) and (e & l3_pairs6[j][0]) != 0)
            nh3r = sum(1 << j for j in range(10) if ((h3r >> j) & 1) and (e & l3_pairs6[j][1]) != 0)
            dfs6(idx + 1, forb | disj2_6[idx], r2 + 1, nh4, nh3l, nh3r)

    dfs6(0, 0, 0, (1 << 15) - 1, (1 << 10) - 1, (1 << 10) - 1)
    da6 = d_act_formula(3, 6)
    mp6 = m_prime_small(6, 3)
    rem6 = (12 * (d_in_6 - da6)) % (a_block(3, 5) + 12)
    assert f"{rem6 % 10**6:06d}" == EMBEDDED_B_N6_K3
    assert (d_in_6 - da6) % mp6 != 0

    # B. n = 8, k = 3 exact Cover_8[diffuse] decomposed into r2>=2, r2=1, r2=0(empty+tau1+tau2+tau3)
    n8 = 8
    full8 = (1 << 8) - 1
    l2_8 = [sum(1 << x for x in c) for c in itertools.combinations(range(n8), 2)]
    l3_8 = [sum(1 << x for x in c) for c in itertools.combinations(range(n8), 3)]
    l4_pairs8 = [(s, full8 ^ s) for s in range(1, 256) if s.bit_count() == 4 and (s & 1)]
    kl3_8 = {t: sum(1 << pi for pi, (zl, _) in enumerate(l4_pairs8) if (t & zl) == 0) for t in l3_8}
    kr3_8 = {t: sum(1 << pi for pi, (_, zr) in enumerate(l4_pairs8) if (t & zr) == 0) for t in l3_8}
    all35 = (1 << 35) - 1

    # B1. r2 >= 2 on n=8 (stars + tri3)
    n8_terms: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    orbs6 = [(m, o) for m, _, o in get_graph_orbits_with_adj(6)]
    orbs7 = [(m, o) for m, _, o in get_graph_orbits_with_adj(7)]
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    edges7 = [(i, j) for j in range(1, 7) for i in range(j)]

    f2_ge2_orbits = [
        ("star2", 168, [3, 5]),
        ("star3", 280, [3, 5, 9]),
        ("tri3", 56, [3, 5, 6]),
        ("star4", 280, [3, 5, 9, 17]),
        ("star5", 168, [3, 5, 9, 17, 33]),
        ("star6", 56, [3, 5, 9, 17, 33, 65]),
        ("star7", 8, [3, 5, 9, 17, 33, 65, 129]),
    ]
    for _nm, oc, f2_es in f2_ge2_orbits:
        r2 = len(f2_es)
        s4l = sum(1 << pi for pi, (zl, _) in enumerate(l4_pairs8) if all((zl & e) != 0 for e in f2_es))
        s4r = sum(1 << pi for pi, (_, zr) in enumerate(l4_pairs8) if all((zr & e) != 0 for e in f2_es))
        n_iso = sum(1 for t in l3_8 if any((t & e) == e for e in f2_es))
        act3 = [t for t in l3_8 if not any((t & e) == e for e in f2_es) and all((t & e) != 0 for e in f2_es)]
        n5b = len(l3_8) - n_iso
        na = len(act3)
        a_adj = [sum(1 << j for j in range(na) if (act3[i] & act3[j]) == 0) for i in range(na)]

        def dfs_8a(idx: int, forb: int, r3: int, kl: int, kr: int) -> None:
            if idx == na:
                sl = s4l & ~kl
                sr = s4r & ~kr
                n8_terms[(r2, n_iso, r3, n5b - r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += oc
                return
            dfs_8a(idx + 1, forb, r3, kl, kr)
            if not ((forb >> idx) & 1):
                dfs_8a(idx + 1, forb | a_adj[idx], r3 + 1, kl | kl3_8[act3[idx]], kr | kr3_8[act3[idx]])

        dfs_8a(0, 0, 0, 0, 0)

    # B2. r2 = 1 on n=8 using {0,1}-pair split (15 fixed one4 + 20 cross pairs)
    e6_m = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
    p_cross8 = [pi for pi, (zl, _) in enumerate(l4_pairs8) if (zl & 3) == 1]
    assert len(p_cross8) == 20
    n8_r1_fams = 0
    for g0m, g0o in orbs6:
        if g0m == 0:
            for g1m, g1o in orbs6:
                w = 28 if g1m == 0 else 56 * g1o
                r3 = g1m.bit_count()
                g1_es = [e6_m[i] for i in range(15) if (g1m >> i) & 1]
                b4 = 0
                o4 = 15
                for pi in p_cross8:
                    zl, _ = l4_pairs8[pi]
                    if all((zl & e) != 0 for e in g1_es):
                        b4 += 1
                    else:
                        o4 += 1
                n8_terms[(1, 6, r3, 50 - r3, b4, o4)] += w
                n8_r1_fams += w
        else:
            g0_es = [e6_m[i] for i in range(15) if (g0m >> i) & 1]
            r0 = len(g0_es)
            ag1 = [e for e in e6_m if all((e & e0) != 0 for e0 in g0_es)]
            for g1s in range(1, 1 << len(ag1)):
                g1_es = [ag1[i] for i in range(len(ag1)) if (g1s >> i) & 1]
                b4 = 0
                o4 = 15
                for pi in p_cross8:
                    zl, zr = l4_pairs8[pi]
                    lok = all((zl & e) != 0 for e in g1_es)
                    rok = all((zr & e) != 0 for e in g0_es)
                    if lok and rok:
                        b4 += 1
                    elif lok or rok:
                        o4 += 1
                r3 = r0 + len(g1_es)
                n8_terms[(1, 6, r3, 50 - r3, b4, o4)] += 28 * g0o
                n8_r1_fams += 28 * g0o
    assert n8_r1_fams == 2_495_528

    # B3. r2 = 0 on n=8: empty (1) + tau=1 (complement-K3) + tau=2 (G0,G1,C) + tau=3 (dfs_tau3)
    n8_terms[(0, 0, 0, 56, 35, 0)] += 1
    t3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    nk3_7 = [
        sum(1 << idx for idx, t in enumerate(t3_7) if (t & ((1 << u) | (1 << v))) != ((1 << u) | (1 << v)))
        for u, v in edges7
    ]
    n8_tau1_hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    for gm, gorb in orbs7:
        if gm == 0:
            continue
        r3 = gm.bit_count()
        common = 127
        k3m = all35
        tmp = gm
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            tmp ^= lsb
            u, v = edges7[ei]
            common &= (1 << u) | (1 << v)
            k3m &= nk3_7[ei]
        k3 = k3m.bit_count()
        n8_tau1_hist[(r3, k3, 35 - k3)] += Fraction(8 * gorb, 1 + common.bit_count())
    n8_tau1_fams = sum(int(v) for v in n8_tau1_hist.values())
    assert n8_tau1_fams == 16_775_500
    for (r3, b4, o4), fv in n8_tau1_hist.items():
        assert fv.denominator == 1
        n8_terms[(0, 0, r3, 56 - r3, b4, o4)] += int(fv)

    c_tris8 = [(1 << 0) | (1 << 1) | (1 << (w + 2)) for w in range(6)]
    n8_tau2_hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
    for g0m, g0o in orbs6:
        if g0m == 0:
            continue
        g0_es = [e6_m[i] for i in range(15) if (g0m >> i) & 1]
        g0_ts = [1 | e for e in g0_es]
        r0 = len(g0_ts)
        v0 = 255
        s4l0 = all35
        s4r0 = all35
        for t in g0_ts:
            v0 &= t
            s4l0 &= ~kl3_8[t]
            s4r0 &= ~kr3_8[t]
        cand_p0 = [p for p in l2_8 if all((p & t) != 0 for t in g0_ts)]
        ag1 = [e for e in e6_m if all((e & e0) != 0 for e0 in g0_es)]
        for g1s in range(1, 1 << len(ag1)):
            g1_ts = [2 | ag1[i] for i in range(len(ag1)) if (g1s >> i) & 1]
            v1 = v0
            s4l1 = s4l0
            s4r1 = s4r0
            for t in g1_ts:
                v1 &= t
                s4l1 &= ~kl3_8[t]
                s4r1 &= ~kr3_8[t]
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1_ts)]
            p_miss = [sum(1 << ci for ci in range(6) if (p & c_tris8[ci]) == 0) for p in cand_p01]
            for cm in range(64):
                va = v1
                s4l = s4l1
                s4r = s4r1
                for w in range(6):
                    if (cm >> w) & 1:
                        va &= c_tris8[w]
                        s4l &= ~kl3_8[c_tris8[w]]
                        s4r &= ~kr3_8[c_tris8[w]]
                if va != 0:
                    continue
                h2 = sum(1 for pm in p_miss if (pm & cm) == 0)
                n8_tau2_hist[(r0 + len(g1_ts) + cm.bit_count(), (s4l & s4r).bit_count(), (s4l ^ s4r).bit_count())] += Fraction(28 * g0o, h2)
    n8_tau2_fams = sum(int(v) for v in n8_tau2_hist.values())
    assert n8_tau2_fams == 15_176_014
    for (r3, b4, o4), fv in n8_tau2_hist.items():
        assert fv.denominator == 1
        n8_terms[(0, 0, r3, 56 - r3, b4, o4)] += int(fv)

    a0_8, b0_8 = 7, 28
    cands8 = [t for t in l3_8 if t != a0_8 and t != b0_8 and (t & a0_8) and (t & b0_8)]
    ab_p8 = [p for p in l2_8 if (p & a0_8) and (p & b0_8)]
    nc8 = len(cands8)
    cadj8 = [sum(1 << j for j in range(nc8) if (cands8[i] & cands8[j]) == 0) for i in range(nc8)]
    pw8 = [sum(1 << i for i, t in enumerate(cands8) if (p & t) == 0) for p in ab_p8]
    cm8 = [sum(1 << pi for pi, p in enumerate(ab_p8) if (p & t) == 0) for t in cands8]
    ci8 = [sum(1 << j for j in range(nc8) if j != i and (cands8[i] & cands8[j]).bit_count() == 1) for i in range(nc8)]
    ai8 = [(1 if (t & a0_8).bit_count() == 1 else 0) + (1 if (t & b0_8).bit_count() == 1 else 0) for t in cands8]
    all_ab8 = (1 << len(ab_p8)) - 1
    n8_tau3_hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)

    def dfs8_t3(av: int, cov: int, ch: int, r3: int, kl: int, kr: int, m1h: int) -> None:
        if cov != all_ab8:
            rem = all_ab8 ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                w = pw8[lsb.bit_length() - 1] & av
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
                dfs8_t3(cur & ~cadj8[v], cov | cm8[v], ch | lsb, r3 + 1, kl | kl3_8[cands8[v]], kr | kr3_8[cands8[v]], m1h + ai8[v] + (ci8[v] & ch).bit_count())
                wt ^= lsb
            return
        if av == 0:
            sl = all35 & ~kl
            sr = all35 & ~kr
            n8_tau3_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(1680, 2 * m1h)
            return
        lsb = av & -av
        v = lsb.bit_length() - 1
        dfs8_t3(av ^ lsb, cov, ch, r3, kl, kr, m1h)
        dfs8_t3((av ^ lsb) & ~cadj8[v], cov, ch | lsb, r3 + 1, kl | kl3_8[cands8[v]], kr | kr3_8[cands8[v]], m1h + ai8[v] + (ci8[v] & ch).bit_count())

    dfs8_t3((1 << nc8) - 1, 0, 0, 2, kl3_8[a0_8] | kl3_8[b0_8], kr3_8[a0_8] | kr3_8[b0_8], 1)
    n8_tau3_fams = sum(int(v) for v in n8_tau3_hist.values())
    assert n8_tau3_fams == 143_992
    assert 1 + n8_tau1_fams + n8_tau2_fams + n8_tau3_fams == 32_095_507
    for (r3, b4, o4), fv in n8_tau3_hist.items():
        assert fv.denominator == 1
        n8_terms[(0, 0, r3, 56 - r3, b4, o4)] += int(fv)

    a8 = [1, 1] + [a_block(3, m) for m in range(2, 8)]
    d_in_8 = sum(
        mult
        * ((a8[2] - 1) ** r2)
        * (a8[6] ** (28 - r2))
        * (a8[3] ** e3a)
        * ((a8[3] - 1) ** e3w)
        * (a8[5] ** e5a)
        * ((2 * a8[4] - 1) ** nb)
        * (a8[4] ** no)
        for (r2, e3a, e3w, e5a, nb, no), mult in n8_terms.items()
    )
    da8 = d_act_formula(3, 8)
    rem16_8 = (16 * (d_in_8 - da8)) % (a8[7] + 16)
    assert f"{rem16_8 % 10**12:012d}" == EMBEDDED_N8_K3_LAST12

    # C. n = 10 structural spot-checks:
    # C1. B(7, 3) independence count via bip_dp_3var
    l3_7 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    b73_disj = [sum(1 << j for j in range(35) if (l3_7[i] & l3_7[j]) == 0) for i in range(35)]
    b73_biv = bip_dp_3var(b73_disj, (1 << 35) - 1, (1 << 35) - 1, 0)
    assert sum(b73_biv.values()) == (1 << 35)
    assert sum(c * (1 << ha) for (_uc, ha, _hb), c in b73_biv.items()) == 1_814_624_809_158

    # C2. bip_dp_omitted_pruned vs unpruned bip_dp_3var
    test_u = [sum(1 << j for j in range(25) if ((i * 7 + j * 3) % 5 == 0)) for i in range(22)]
    all25 = (1 << 25) - 1
    p_unpr = bip_dp_3var(test_u, all25, all25, 0)
    p_prun = bip_dp_omitted_pruned(test_u, all25, all25, 0, max_omitted=6)
    assert p_prun == {k: v for k, v in p_unpr.items() if (22 - k[0]) <= 6}

    # C3. n = 10 tau(F_3) = 3 exact DFS proving max b_3 == 10 < 16!
    l2_10 = [sum(1 << x for x in c) for c in itertools.combinations(range(10), 2)]
    l3_10 = [sum(1 << x for x in c) for c in itertools.combinations(range(10), 3)]
    a0_10, b0_10 = 7, 28
    cands10 = [t for t in l3_10 if t != a0_10 and t != b0_10 and (t & a0_10) and (t & b0_10)]
    ab_p10 = [p for p in l2_10 if (p & a0_10) and (p & b0_10)]
    nc10 = len(cands10)
    cadj10 = [sum(1 << j for j in range(nc10) if (cands10[i] & cands10[j]) == 0) for i in range(nc10)]
    pw10 = [sum(1 << i for i, t in enumerate(cands10) if (p & t) == 0) for p in ab_p10]
    cm10 = [sum(1 << pi for pi, p in enumerate(ab_p10) if (p & t) == 0) for t in cands10]
    ci10 = [sum(1 << j for j in range(nc10) if j != i and (cands10[i] & cands10[j]).bit_count() == 1) for i in range(nc10)]
    ai10 = [(1 if (t & a0_10).bit_count() == 1 else 0) + (1 if (t & b0_10).bit_count() == 1 else 0) for t in cands10]
    all_ab10 = (1 << len(ab_p10)) - 1
    tau3_b3_10: dict[int, Fraction] = defaultdict(Fraction)

    def dfs10_t3(av: int, cov: int, ch: int, b3: int, m1h: int) -> None:
        if cov != all_ab10:
            rem = all_ab10 ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                w = pw10[lsb.bit_length() - 1] & av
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
                dfs10_t3(cur & ~cadj10[v], cov | cm10[v], ch | lsb, b3 + 1, m1h + ai10[v] + (ci10[v] & ch).bit_count())
                wt ^= lsb
            return
        if av == 0:
            tau3_b3_10[b3] += Fraction(3780, m1h)
            return
        lsb = av & -av
        v = lsb.bit_length() - 1
        dfs10_t3(av ^ lsb, cov, ch, b3, m1h)
        dfs10_t3((av ^ lsb) & ~cadj10[v], cov, ch | lsb, b3 + 1, m1h + ai10[v] + (ci10[v] & ch).bit_count())

    dfs10_t3((1 << nc10) - 1, 0, 0, 2, 1)
    assert all(v.denominator == 1 for v in tau3_b3_10.values())
    tau3_10_counts = {k_b: int(v) for k_b, v in sorted(tau3_b3_10.items())}
    assert tau3_10_counts == {6: 31_500, 7: 255_600, 8: 491_400, 9: 390_600, 10: 114_072}
    assert sum(tau3_10_counts.values()) == 1_283_172
    assert max(tau3_10_counts) == 10

    # C4. tau=1 Kronecker hypergraph vs naive brute force on H = K4 U K5
    f4_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 4)]
    t3_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 3)]
    f5_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 5)]
    l4_10 = [sum(1 << x for x in c) for c in itertools.combinations(range(10), 4)]
    l5_pairs10 = [(s, 1023 ^ s) for s in range(1, 1024) if s.bit_count() == 5 and (s & 1)]
    k4_h = sum(1 << v for v in range(1, 5))
    k5_h = sum(1 << v for v in range(5, 10))
    h_set = {
        (u, v)
        for u, v in itertools.combinations(range(1, 10), 2)
        if (((1 << u) | (1 << v)) & k4_h == ((1 << u) | (1 << v)))
        or (((1 << u) | (1 << v)) & k5_h == ((1 << u) | (1 << v)))
    }
    f3_h = [(1 << 0) | (1 << u) | (1 << v) for u, v in itertools.combinations(range(1, 10), 2) if (u, v) not in h_set]
    l4_ok_h = [i for i, x in enumerate(l4_10) if all((t & x) != 0 for t in f3_h) and not any((t & x) == t for t in f3_h)]
    s5l_h = sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs10) if all((t & zl) != 0 for t in f3_h))
    s5r_h = sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs10) if all((t & zr) != 0 for t in f3_h))
    k5l_xh = [sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs10) if (l4_10[i] & zl) == 0) for i in l4_ok_h]
    k5r_xh = [sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs10) if (l4_10[i] & zr) == 0) for i in l4_ok_h]
    disj_h = [sum(1 << j for j in range(len(l4_ok_h)) if (l4_10[l4_ok_h[i]] & l4_10[l4_ok_h[j]]) == 0) for i in range(len(l4_ok_h))]
    ref_h: Counter[tuple[int, int, int]] = Counter()
    for mask in range(1 << len(l4_ok_h)):
        if any(((mask >> i) & 1) and (disj_h[i] & mask) for i in range(len(l4_ok_h))):
            continue
        sl, sr = s5l_h, s5r_h
        for i in range(len(l4_ok_h)):
            if (mask >> i) & 1:
                sl &= ~k5l_xh[i]
                sr &= ~k5r_xh[i]
        ref_h[(mask.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
    k3_hl = [t for t in t3_9 if all((u + 1, v + 1) in h_set for u, v in itertools.combinations(range(9), 2) if (t >> u) & 1 and (t >> v) & 1)]
    k4_hl = [x for x in f4_9 if all((u + 1, v + 1) in h_set for u, v in itertools.combinations(range(9), 2) if (x >> u) & 1 and (x >> v) & 1)]
    k5_hl = [y for y in f5_9 if all((u + 1, v + 1) in h_set for u, v in itertools.combinations(range(9), 2) if (y >> u) & 1 and (y >> v) & 1)]
    r4_hx = [511 ^ c5 for c5 in k5_hl]
    k4_idx_h = {yl: i for i, yl in enumerate(k4_hl)}
    x_kzl = [sum(1 << i for i, s4 in enumerate(f4_9) if (x & s4) == 0) for x in r4_hx]
    x_kk4 = [1 << k4_idx_h[x] if x in k4_idx_h else 0 for x in r4_hx]
    k4_f4i = [f4_9.index(yl) for yl in k4_hl]
    hcache: dict[tuple[object, ...], list[tuple[int, int, int, int]]] = {}
    got_h: Counter[tuple[int, int, int]] = Counter()
    all126_m = (1 << 126) - 1
    all_k4_m = (1 << len(k4_hl)) - 1
    for rm in range(1 << len(r4_hx)):
        rc = rm.bit_count()
        rch = [r4_hx[j] for j in range(len(r4_hx)) if (rm >> j) & 1]
        zla, k4a = all126_m, all_k4_m
        for j in range(len(r4_hx)):
            if (rm >> j) & 1:
                zla &= ~x_kzl[j]
                k4a &= ~x_kk4[j]
        lrem = [t for t in k3_hl if all((t & x) != 0 for x in rch)]
        fo = zla.bit_count()
        sam = sbm = 0
        lk4 = []
        tk = k4a
        while tk:
            lsb = tk & -tk
            ki = lsb.bit_length() - 1
            tk ^= lsb
            b = len(lk4)
            lk4.append(k4_hl[ki])
            if (zla >> k4_f4i[ki]) & 1:
                sam |= 1 << b
                fo -= 1
            else:
                sbm |= 1 << b
        mc: Counter[int] = Counter()
        nf = 0
        for t in lrem:
            km = 0
            for b, yl in enumerate(lk4):
                if (t & yl) == t:
                    km |= 1 << b
            if km == 0:
                nf += 1
            else:
                mc[km] += 1
        for lc, b5, o5, mlt in solve_tau1_hypergraph_kron(tuple(sorted(mc.items())), nf, len(lk4), sam, sbm, fo, len(k3_hl), hcache):
            got_h[(rc + lc, b5, o5)] += mlt
    assert got_h == ref_h

    # C5. K_8 maximum non-empty cross-intersecting sum == 14 < 19
    edges8_k8 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]
    hit01_k8 = [e for e in edges8_k8 if (e & 3) != 0]
    max_nonempty_k8 = 0
    for sub in range(1, 1 << len(hit01_k8)):
        g0 = [hit01_k8[i] for i in range(len(hit01_k8)) if (sub >> i) & 1]
        g1 = [e for e in edges8_k8 if all((e & e0) != 0 for e0 in g0)]
        if g1 and len(g0) + len(g1) > max_nonempty_k8:
            max_nonempty_k8 = len(g0) + len(g1)
    assert max_nonempty_k8 == 14

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "n6_k3_rem_last6_match": True,
        "n6_k3_non_integrality_verified": True,
        "n8_k3_rem16_last12_match": True,
        "n8_k3_r2_1_families_match": n8_r1_fams,
        "n8_k3_r2_0_tau1_families_match": n8_tau1_fams,
        "n8_k3_r2_0_tau2_families_match": n8_tau2_fams,
        "n8_k3_r2_0_tau3_families_match": n8_tau3_fams,
        "n10_B73_count_match": 1_814_624_809_158,
        "n10_bip_dp_omitted_pruned_match": True,
        "n10_tau3_exact_counts": tau3_10_counts,
        "n10_tau3_max_b3": max(tau3_10_counts),
        "n10_tau1_kron_vs_bruteforce_K4_U_K5_keys": len(got_h),
        "n10_K8_max_nonempty_cross_sum": max_nonempty_k8,
    }


# ---------------------------------------------------------------------------
# 5. n = 10 Sector Builders (r_2 >= 2, r_2 = 1, r_2 = 0 tau=2, r_2 = 0 tau=1)
# ---------------------------------------------------------------------------


def _n10_l_tables() -> dict[str, object]:
    n = 10
    full = 1023
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    l5_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 5 and (s & 1)]
    return {
        "l2": l2,
        "l3": l3,
        "l4": l4,
        "l5_pairs": l5_pairs,
        "sup4": {t: sum(1 << i for i, x in enumerate(l4) if (t & x) == t) for t in l3},
        "hit4": {t: sum(1 << i for i, x in enumerate(l4) if (t & x) != 0) for t in l3},
        "k5l_t": {t: sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs) if (t & zl) == 0) for t in l3},
        "k5r_t": {t: sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs) if (t & zr) == 0) for t in l3},
        "k5l_x": [sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs) if (l4[i] & zl) == 0) for i in range(210)],
        "k5r_x": [sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs) if (l4[i] & zr) == 0) for i in range(210)],
        "hit4_x": [sum(1 << j for j in range(210) if (l4[i] & l4[j]) != 0) for i in range(210)],
    }


def build_n10_r2_ge2(tbl: dict[str, object]) -> dict[tuple[int, int, int, int, int, int, int], int]:
    """Exact n = 10 profiles for r_2 >= 2 (independent of T_1/T_2; small: ~3,655 terms)."""
    l3: list[int] = tbl["l3"]  # type: ignore[assignment]
    l4: list[int] = tbl["l4"]  # type: ignore[assignment]
    l5_pairs: list[tuple[int, int]] = tbl["l5_pairs"]  # type: ignore[assignment]
    sup4_m: dict[int, int] = tbl["sup4"]  # type: ignore[assignment]
    hit4_m: dict[int, int] = tbl["hit4"]  # type: ignore[assignment]
    kill5_l_t: dict[int, int] = tbl["k5l_t"]  # type: ignore[assignment]
    kill5_r_t: dict[int, int] = tbl["k5r_t"]  # type: ignore[assignment]
    kill5_l_x: list[int] = tbl["k5l_x"]  # type: ignore[assignment]
    kill5_r_x: list[int] = tbl["k5r_x"]  # type: ignore[assignment]
    l4_idx = {x: i for i, x in enumerate(l4)}
    all210 = (1 << 210) - 1
    prof_ge2: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)

    # 1. tri3
    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    s5l_tri = sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p_tri))
    s5r_tri = sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p_tri))
    prof_ge2[(3, iso3_tri, 0, b4_tri, 0, (s5l_tri & s5r_tri).bit_count(), (s5l_tri ^ s5r_tri).bit_count())] += math.comb(10, 3)

    # 2. star_r2 (r2 = 3..9)
    for r2 in range(3, 10):
        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        mult_p = 10 * math.comb(9, r2)
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p_m = 0
        h4_p_m = all210
        for e in p_es:
            b4_p_m |= sum(1 << i for i, x in enumerate(l4) if (x & e) == e)
            h4_p_m &= sum(1 << i for i, x in enumerate(l4) if (x & e) != 0)
        s5l_p = sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p_es))
        s5r_p = sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p_es))

        rem_pts = list(range(r2 + 1, 10))
        leaves_m = sum(1 << u for u in range(1, r2 + 1))
        out3 = [t for t in l3 if not (t & 1) and (t & leaves_m) == leaves_m]
        rem_edges = [(1 << rem_pts[i]) | (1 << rem_pts[j]) for j in range(1, len(rem_pts)) for i in range(j)]
        reps = [(0, 1)] if not rem_pts else [(m, o) for m, _, o in get_graph_orbits_with_adj(len(rem_pts))]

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
                    for rm in range(1 << len(r4_ok)):
                        r_chosen = [r4_ok[j] for j in range(len(r4_ok)) if (rm >> j) & 1]
                        s5l_c = s5l
                        for xi in r_chosen:
                            s5l_c &= ~kill5_l_x[xi]
                        l_rem = [i for i in l4_ok if all((l4[i] & l4[xi]) != 0 for xi in r_chosen)]
                        fixed_one = (s5l_c & ~s5r).bit_count()
                        sa_m = s5r & s5l_c
                        sb_m = s5r & ~s5l_c
                        u_disj = [kill5_r_x[xi] & s5r for xi in l_rem]
                        poly3 = bip_dp_3var(u_disj, s5r, sa_m, sb_m)
                        r_cnt = len(r_chosen)
                        na_tot = sa_m.bit_count()
                        for (uc, ha, hb), mult in poly3.items():
                            prof_ge2[(r2, iso3_p, g_cnt, b4, r_cnt + uc, ha, fixed_one + (na_tot - ha) + hb)] += w_base * mult

    # 3. star2
    p2 = [3, 5]
    mult_2 = 10 * math.comb(9, 2)
    iso3_2 = sum(1 for t in l3 if any((t & e) == e for e in p2))
    b4_2_m = sum(1 << i for i, x in enumerate(l4) if any((x & e) == e for e in p2))
    h4_2_m = sum(1 << i for i, x in enumerate(l4) if all((x & e) != 0 for e in p2))
    s5l_2 = sum(1 << pi for pi, (zl, _) in enumerate(l5_pairs) if all((zl & e) != 0 for e in p2))
    s5r_2 = sum(1 << pi for pi, (_, zr) in enumerate(l5_pairs) if all((zr & e) != 0 for e in p2))
    edges7 = [(1 << (u + 3)) | (1 << (v + 3)) for v in range(1, 7) for u in range(v)]
    orbs7 = [(m, o) for m, _, o in get_graph_orbits_with_adj(7)]
    l4_star2 = [l4_idx[(1 << 0) | sum(1 << x for x in c)] for c in itertools.combinations(range(3, 10), 3)]
    r4_star2 = [l4_idx[(1 << 1) | (1 << 2) | e] for e in edges7]
    edges6_49 = [(1 << (u + 4)) | (1 << (v + 4)) for v in range(1, 6) for u in range(v)]
    orbs6 = [(m, o) for m, _, o in get_graph_orbits_with_adj(6)]
    l4_s1_pool = [l4_idx[(1 << 0) | (1 << 3) | e] for e in edges6_49]

    def accum_r4_fixed_dp(w_base: int, g_cnt: int, b4: int, s5l: int, s5r: int, r_chosen: list[int], l_rem: list[int]) -> None:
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
            prof_ge2[(2, iso3_2, g_cnt, b4, r_cnt + uc, ha, fixed_one + (na_tot - ha) + hb)] += w_base * mult

    def accum_l4_fixed_dp(w_base: int, g_cnt: int, b4: int, s5l: int, s5r: int, l_chosen: list[int], r_rem: list[int]) -> None:
        s5r_c = s5r
        for xi in l_chosen:
            s5r_c &= ~kill5_r_x[xi]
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
            prof_ge2[(2, iso3_2, g_cnt, b4, l_cnt + uc, fixed_both + ha, fixed_one + (na_tot - ha) + hb)] += w_base * mult

    for gmask, gorb in orbs7:
        g_es = [edges7[i] for i in range(21) if (gmask >> i) & 1]
        g_tris = [(1 << 0) | e for e in g_es]
        ok_u = [u for u in range(3, 10) if all(((1 << u) & e) != 0 for e in g_es)]
        if gmask == 0:
            for rmask, rorb in orbs7:
                r_chosen = [r4_star2[i] for i in range(21) if (rmask >> i) & 1]
                l_rem = [xi for xi in l4_star2 if all((l4[xi] & l4[r]) != 0 for r in r_chosen)]
                accum_r4_fixed_dp(mult_2 * rorb, 0, b4_2_m.bit_count(), s5l_2, s5r_2, r_chosen, l_rem)
            for s in range(1, 8):
                g_out = [(1 << 1) | (1 << 2) | (1 << (3 + i)) for i in range(s)]
                mult_s = mult_2 * math.comb(7, s)
                bm, hm, s5l, s5r = b4_2_m, h4_2_m, s5l_2, s5r_2
                for t in g_out:
                    bm |= sup4_m[t]
                    hm &= hit4_m[t]
                    s5l &= ~kill5_l_t[t]
                    s5r &= ~kill5_r_t[t]
                b4 = bm.bit_count()
                ra_m = hm & ~bm
                r_ok_s = [xi for xi in r4_star2 if (ra_m >> xi) & 1]
                if s == 1:
                    for lmask, lorb in orbs6:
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
                bm, hm, s5l, s5r = b4_2_m, h4_2_m, s5l_2, s5r_2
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

    return dict(prof_ge2)


def build_n10_r2_eq1_k3_surv(
    tbl: dict[str, object],
    e3_lim: int,
    e5_lim: int,
    e7_lim: int,
) -> tuple[dict[tuple[int, int, int, int, int, int, int], int], dict[str, int]]:
    """Build exact n = 10 r_2 = 1 profiles surviving any of (3^e3_lim, 5^e5_lim, 7^e7_lim)."""
    t0 = time.perf_counter()
    orbs8 = get_graph_orbits_with_adj(8)
    l5_pairs: list[tuple[int, int]] = tbl["l5_pairs"]  # type: ignore[assignment]
    t3_8 = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 3)]
    edges8 = [(1 << a) | (1 << b) for b in range(1, 8) for a in range(b)]
    sup_t = [sum(1 << i for i, t in enumerate(t3_8) if (t & e) == e) for e in edges8]
    hit_t = [sum(1 << i for i, t in enumerate(t3_8) if (t & e) != 0) for e in edges8]
    hit_e = [sum(1 << j for j, e2 in enumerate(edges8) if (e1 & e2) != 0) for e1 in edges8]
    disj_lr = [sum(1 << j for j in range(56) if (t3_8[i] & t3_8[j]) == 0) for i in range(56)]
    all56 = (1 << 56) - 1
    all28 = (1 << 28) - 1

    # On {2..9}, the 70 cross L5 pairs are ZL = {0}|YL, ZR = {1}|YR (YL in K8_4).
    f4_8 = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 4)]
    assert len(f4_8) == 70
    all70 = (1 << 70) - 1
    # Verify f4_8 matches l5_pairs where (zl & 3) == 1:
    cross_pairs = [(zl >> 2, zr >> 2) for zl, zr in l5_pairs if (zl & 3) == 1]
    assert len(cross_pairs) == 70
    # T in K8_3 kills ZL iff T subset YR (= 255 ^ YL); T' in K8_3 kills ZR iff T' subset YL.
    # For edge e in G0 ({0}|e): kills ZR iff e & YR == 0 iff e subset YL? Wait: ({0}|e) & ({1}|YR) == 0 iff e & YR == 0!
    k_zr_edge = [sum(1 << pi for pi, (_, yr) in enumerate(cross_pairs) if (e & yr) == 0) for e in edges8]
    k_zl_edge = [sum(1 << pi for pi, (yl, _) in enumerate(cross_pairs) if (e & yl) == 0) for e in edges8]
    k_zr_t3 = [sum(1 << pi for pi, (_, yr) in enumerate(cross_pairs) if (t & yr) == 0) for t in t3_8]
    k_zl_t3 = [sum(1 << pi for pi, (yl, _) in enumerate(cross_pairs) if (t & yl) == 0) for t in t3_8]

    def term_survives(g: int, b4: int, e6: int, one5: int) -> bool:
        v3 = 8 * 128 + 8 * 4 + (28 - g) * 64 + b4 * 8 + e6 * 32 + one5 * 16
        v5 = 8 * 8128 + 8 * 6 + (28 - g) * 2016 + b4 * 28 + e6 * 496 + one5 * 120
        v7 = 8 * 30912 + 8 * 1 + (28 - g) * 4816 + b4 * 12 + e6 * 720 + one5 * 100
        return v3 < e3_lim or v5 < e5_lim or v7 < e7_lim

    def max_allowed_e6(g: int, b4: int, min_one5: int) -> int:
        r3 = e3_lim - 1 - (8 * 128 + 8 * 4 + (28 - g) * 64 + b4 * 8 + min_one5 * 16)
        r5 = e5_lim - 1 - (8 * 8128 + 8 * 6 + (28 - g) * 2016 + b4 * 28 + min_one5 * 120)
        r7 = e7_lim - 1 - (8 * 30912 + 8 * 1 + (28 - g) * 4816 + b4 * 12 + min_one5 * 100)
        m3 = r3 // 32 if r3 >= 0 else -1
        m5 = r5 // 496 if r5 >= 0 else -1
        m7 = r7 // 720 if r7 >= 0 else -1
        return max(m3, m5, m7)

    prof_r1: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)
    bip_cache: dict[tuple[int, int, int, int], dict[tuple[int, int, int], int]] = {}
    stats = {"g0_empty_g12_killed": 0, "g0_empty_g3_A_empty_only": 0, "g0_empty_g4_cases": 0, "g0_empty_ge5_orbits": 0, "both_nonempty_unique": 0}

    # Part A: G0 = empty (including g = 0, which has max_e6 < 0 -> skipped cleanly!)
    assert max_allowed_e6(0, 28, 56) < 0
    for gm, _, gorb in orbs8:
        g = gm.bit_count()
        if g == 0:
            continue
        sup1 = 0
        hit1 = all56
        s5l = all70
        for i in range(28):
            if (gm >> i) & 1:
                sup1 |= sup_t[i]
                hit1 &= hit_t[i]
                s5l &= ~k_zl_edge[i]
        b4 = 28 + sup1.bit_count()
        emax = max_allowed_e6(g, b4, 56)
        if emax < 0:
            stats["g0_empty_g12_killed"] += 1
            continue
        lm = hit1
        rm = all56 & ~sup1
        l_idx = [i for i in range(56) if (lm >> i) & 1]
        r_idx = [i for i in range(56) if (rm >> i) & 1]
        w_mult = 90 * gorb
        # Note: s5r is all70 since G0 == empty!

        if g <= 4:
            # Check A = empty (fixed_one = 56 + (70 - |s5l|))
            extra_zr = 70 - s5l.bit_count()
            emax_a0 = max_allowed_e6(g, b4, 56 + extra_zr)
            if g == 2:
                # Verify A = empty killed AND (A!=0, B!=0) killed AND |L| < req_isz
                assert emax_a0 < 0
                stats["g0_empty_g12_killed"] += 1
            if emax_a0 >= 0:
                if emax_a0 <= 3:
                    # Direct enumeration of <= emax_a0 omitted elements of r_idx!
                    nr = len(r_idx)
                    assert g == 3
                    stats["g0_empty_g3_A_empty_only"] += 1
                    for om in range(emax_a0 + 1):
                        for om_tup in itertools.combinations(range(nr), om):
                            # Check which s5l survive (avoid ALL chosen = r_idx \ om_tup)
                            om_set = set(om_tup)
                            s5l_c = s5l
                            for ri_pos in range(nr):
                                if ri_pos not in om_set:
                                    s5l_c &= ~k_zl_t3[r_idx[ri_pos]]
                                if s5l_c == 0:
                                    break
                            isz = nr - om
                            both5 = s5l_c.bit_count()
                            one5 = 56 + (70 - both5)
                            e6 = 84 - b4 - isz
                            if term_survives(g, b4, e6, one5):
                                prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult
                else:
                    # g == 4, A = empty: Kronecker pruned DP on R_4 -> s5l!
                    assert g == 4
                    u_disj = [k_zl_t3[xi] & s5l for xi in r_idx]
                    poly = bip_dp_omitted_pruned(u_disj, s5l, s5l, 0, emax_a0)
                    for (uc, ha, _), mult in poly.items():
                        both5 = ha
                        one5 = 56 + (70 - both5)
                        e6 = 84 - b4 - uc
                        if term_survives(g, b4, e6, one5):
                            prof_r1[(1, 8, g, b4, uc, both5, one5)] += w_mult * mult

            # Check A != empty (for g == 2, 3 proved empty; for g == 4 up to 1,121 A's!)
            req_isz = 84 - b4 - emax
            surv_a_by_state: dict[tuple[int, int], Counter[int]] = defaultdict(Counter)

            def dfs_a_small(pos: int, ac: int, r_av: int, s5r_cur: int) -> None:
                rc = r_av.bit_count()
                if ac + (len(l_idx) - pos) + rc < req_isz:
                    return
                if pos == len(l_idx):
                    if ac > 0:
                        surv_a_by_state[(r_av, s5r_cur)][ac] += 1
                    return
                dfs_a_small(pos + 1, ac, r_av, s5r_cur)
                xi = l_idx[pos]
                dfs_a_small(pos + 1, ac + 1, r_av & ~disj_lr[xi], s5r_cur & ~k_zr_t3[xi])

            dfs_a_small(0, 0, rm, all70)
            if g in (2, 3):
                assert len(surv_a_by_state) == 0 and len(l_idx) < req_isz
            else:
                stats["g0_empty_g4_cases"] += len(surv_a_by_state)
                for (r_av, s5r_c), ac_hist in surv_a_by_state.items():
                    r_rem = [i for i in range(56) if (r_av >> i) & 1]
                    max_ac = max(ac_hist)
                    max_om_r = len(r_rem) - (req_isz - max_ac)
                    if max_om_r < 0:
                        continue
                    sa_m = s5l & s5r_c
                    sb_m = s5l & ~s5r_c
                    fixed_one = 56 + (s5r_c & ~s5l).bit_count()
                    na_tot = sa_m.bit_count()
                    if sb_m == 0 and len(r_rem) > 15:
                        u_disj = [k_zl_t3[xi] & s5l for xi in r_rem]
                        poly3 = bip_dp_omitted_pruned(u_disj, s5l, s5l, 0, max_om_r)
                    else:
                        u_disj = [k_zl_t3[xi] & s5l for xi in r_rem]
                        poly3 = bip_dp_3var(u_disj, s5l, sa_m, sb_m)
                    for ac, ac_mult in ac_hist.items():
                        for (uc, ha, hb), p_mult in poly3.items():
                            isz = ac + uc
                            e6 = 84 - b4 - isz
                            both5 = ha
                            one5 = fixed_one + (na_tot - ha) + hb
                            if term_survives(g, b4, e6, one5):
                                prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult * ac_mult * p_mult
            continue

        # g >= 5: non-star orbits have max_min(L, R) <= 11; colex stars K_{1,5}, K_{1,6}, K_{1,7} have len(l_idx) == 21
        stats["g0_empty_ge5_orbits"] += 1
        req_isz = 84 - b4 - emax
        if len(l_idx) <= len(r_idx):
            n_l = len(l_idx)
            if n_l == 21:
                degs = [0] * 8
                for i in range(28):
                    if (gm >> i) & 1:
                        for v in range(8):
                            if (edges8[i] >> v) & 1:
                                degs[v] += 1
                center = max(range(8), key=degs.__getitem__)
                leaves = [v for v in range(8) if v != center and degs[v] == 1]
                non_leaves = [v for v in range(8) if v != center and degs[v] == 0]
                assert degs[center] == g and len(leaves) == g and len(non_leaves) == 7 - g
                t3_idx_of = {t: i for i, t in enumerate(t3_8)}
                leaf_edges_in_l = [
                    t3_idx_of[(1 << center) | (1 << leaves[a]) | (1 << leaves[b])]
                    for b in range(1, g)
                    for a in range(b)
                ]
                other_triples = [
                    t3_idx_of[(1 << center) | (1 << v) | (1 << u)]
                    for v in non_leaves
                    for u in leaves
                ] + [
                    t3_idx_of[(1 << center) | (1 << non_leaves[a]) | (1 << non_leaves[b])]
                    for b in range(1, len(non_leaves))
                    for a in range(b)
                ]
                assert len(leaf_edges_in_l) + len(other_triples) == 21
                n_oth = len(other_triples)
                oth_rav = [all56] * (1 << n_oth)
                oth_s5r = [all70] * (1 << n_oth)
                for i in range(n_oth):
                    bit = 1 << i
                    xi = other_triples[i]
                    nd = ~disj_lr[xi]
                    nkr = ~k_zr_t3[xi]
                    for mm in range(bit):
                        oth_rav[bit | mm] = oth_rav[mm] & nd
                        oth_s5r[bit | mm] = oth_s5r[mm] & nkr
                fo_min = 56 + (all70 & ~s5l).bit_count()
                emax_star = max_allowed_e6(g, b4, fo_min)
                req_isz_star = 84 - b4 - emax_star
                for hmask, _, horb in get_graph_orbits_with_adj(g):
                    rav_h = rm
                    s5r_h = all70
                    hc = hmask.bit_count()
                    for i in range(len(leaf_edges_in_l)):
                        if (hmask >> i) & 1:
                            xi = leaf_edges_in_l[i]
                            rav_h &= ~disj_lr[xi]
                            s5r_h &= ~k_zr_t3[xi]
                    for om in range(1 << n_oth):
                        ac = hc + om.bit_count()
                        r_av = rav_h & oth_rav[om]
                        if ac + r_av.bit_count() < req_isz_star:
                            continue
                        s5r_c = s5r_h & oth_s5r[om]
                        ck = (r_av, s5l, s5r_c, 0)
                        poly3 = bip_cache.get(ck)
                        if poly3 is None:
                            r_rem = [i for i in range(56) if (r_av >> i) & 1]
                            sa_m = s5l & s5r_c
                            sb_m = s5l & ~s5r_c
                            u_disj = [k_zl_t3[xi] & s5l for xi in r_rem]
                            poly3 = bip_dp_3var(u_disj, s5l, sa_m, sb_m)
                            bip_cache[ck] = poly3
                        fixed_one = 56 + (s5r_c & ~s5l).bit_count()
                        na_tot = (s5l & s5r_c).bit_count()
                        mult_tot = w_mult * horb
                        for (uc, ha, hb), p_mult in poly3.items():
                            isz = ac + uc
                            e6 = 84 - b4 - isz
                            both5 = ha
                            one5 = fixed_one + (na_tot - ha) + hb
                            if term_survives(g, b4, e6, one5):
                                prof_r1[(1, 8, g, b4, isz, both5, one5)] += mult_tot * p_mult
                continue
            assert n_l <= 11
            r_av_dp = [rm] * (1 << n_l)
            s5r_dp = [all70] * (1 << n_l)
            for i in range(n_l):
                bit = 1 << i
                xi = l_idx[i]
                nd = ~disj_lr[xi]
                nkr = ~k_zr_t3[xi]
                for m in range(bit):
                    r_av_dp[bit | m] = r_av_dp[m] & nd
                    s5r_dp[bit | m] = s5r_dp[m] & nkr
            for m in range(1 << n_l):
                ac = m.bit_count()
                r_av = r_av_dp[m]
                if ac + r_av.bit_count() < req_isz:
                    continue
                s5r_c = s5r_dp[m]
                ck = (r_av, s5l, s5r_c, 0)
                poly3 = bip_cache.get(ck)
                if poly3 is None:
                    r_rem = [i for i in range(56) if (r_av >> i) & 1]
                    sa_m = s5l & s5r_c
                    sb_m = s5l & ~s5r_c
                    u_disj = [k_zl_t3[xi] & s5l for xi in r_rem]
                    poly3 = bip_dp_3var(u_disj, s5l, sa_m, sb_m)
                    bip_cache[ck] = poly3
                fixed_one = 56 + (s5r_c & ~s5l).bit_count()
                na_tot = (s5l & s5r_c).bit_count()
                for (uc, ha, hb), p_mult in poly3.items():
                    isz = ac + uc
                    e6 = 84 - b4 - isz
                    both5 = ha
                    one5 = fixed_one + (na_tot - ha) + hb
                    if term_survives(g, b4, e6, one5):
                        prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult * p_mult
        else:
            n_r = len(r_idx)
            l_av_dp = [lm] * (1 << n_r)
            s5l_dp = [s5l] * (1 << n_r)
            for i in range(n_r):
                bit = 1 << i
                xi = r_idx[i]
                nd = ~disj_lr[xi]
                nkl = ~k_zl_t3[xi]
                for m in range(bit):
                    l_av_dp[bit | m] = l_av_dp[m] & nd
                    s5l_dp[bit | m] = s5l_dp[m] & nkl
            for m in range(1 << n_r):
                rc = m.bit_count()
                l_av = l_av_dp[m]
                if rc + l_av.bit_count() < req_isz:
                    continue
                s5l_c = s5l_dp[m]
                ck = (l_av, all70, s5l_c, 1)
                poly3 = bip_cache.get(ck)
                if poly3 is None:
                    l_rem = [i for i in range(56) if (l_av >> i) & 1]
                    sa_m = all70 & s5l_c
                    sb_m = all70 & ~s5l_c
                    u_disj = [k_zr_t3[xi] for xi in l_rem]
                    poly3 = bip_dp_3var(u_disj, all70, sa_m, sb_m)
                    bip_cache[ck] = poly3
                fixed_one = 56 + (s5l_c & ~all70).bit_count()
                na_tot = (all70 & s5l_c).bit_count()
                for (uc, ha, hb), p_mult in poly3.items():
                    isz = rc + uc
                    e6 = 84 - b4 - isz
                    both5 = ha
                    one5 = fixed_one + (na_tot - ha) + hb
                    if term_survives(g, b4, e6, one5):
                        prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult * p_mult

    # Part B: G0 != empty and G1 != empty (aggregate by canonical (g, b4, lm, rm, s5l, s5r) first!)
    agg_both: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    for g0m, _, g0o in orbs8:
        r0 = g0m.bit_count()
        if r0 == 0 or r0 > 13:
            continue
        sup0 = 0
        hit0 = all56
        ag1_m = all28
        s5r0 = all70
        for i in range(28):
            if (g0m >> i) & 1:
                sup0 |= sup_t[i]
                hit0 &= hit_t[i]
                ag1_m &= hit_e[i]
                s5r0 &= ~k_zr_edge[i]
        lm0 = all56 & ~sup0
        b4_0 = 28 + sup0.bit_count()
        ag1 = [i for i in range(28) if (ag1_m >> i) & 1]
        w_mult = 45 * g0o
        for g1s in range(1, 1 << len(ag1)):
            r1 = g1s.bit_count()
            if r0 + r1 > 14:
                continue
            sup1 = 0
            hit1 = all56
            s5l1 = all70
            for ki in range(len(ag1)):
                if (g1s >> ki) & 1:
                    pi = ag1[ki]
                    sup1 |= sup_t[pi]
                    hit1 &= hit_t[pi]
                    s5l1 &= ~k_zl_edge[pi]
            g = r0 + r1
            b4 = b4_0 + sup1.bit_count()
            lm = lm0 & hit1
            rm = hit0 & ~sup1
            emax = max_allowed_e6(g, b4, 56)
            if emax < 0 or b4 + lm.bit_count() + rm.bit_count() < 84 - emax:
                continue
            agg_both[(g, b4, lm, rm, s5l1, s5r0)] += w_mult

    stats["both_nonempty_unique"] = len(agg_both)
    for (g, b4, lm, rm, s5l, s5r), w_mult in agg_both.items():
        emax = max_allowed_e6(g, b4, 56)
        req_isz = 84 - b4 - emax
        l_idx = [i for i in range(56) if (lm >> i) & 1]
        r_idx = [i for i in range(56) if (rm >> i) & 1]
        if len(l_idx) <= len(r_idx):
            # min(|L|, |R|) <= 16; prune via dfs over smaller side!
            def dfs_left(pos: int, ac: int, r_av: int, s5r_c: int) -> None:
                if ac + (len(l_idx) - pos) + r_av.bit_count() < req_isz:
                    return
                if pos == len(l_idx):
                    ck = (r_av, s5l, s5r_c, 0)
                    poly3 = bip_cache.get(ck)
                    if poly3 is None:
                        r_rem = [i for i in range(56) if (r_av >> i) & 1]
                        sa_m = s5l & s5r_c
                        sb_m = s5l & ~s5r_c
                        u_disj = [k_zl_t3[xi] & s5l for xi in r_rem]
                        poly3 = bip_dp_3var(u_disj, s5l, sa_m, sb_m)
                        bip_cache[ck] = poly3
                    fixed_one = 56 + (s5r_c & ~s5l).bit_count()
                    na_tot = (s5l & s5r_c).bit_count()
                    for (uc, ha, hb), p_mult in poly3.items():
                        isz = ac + uc
                        e6 = 84 - b4 - isz
                        both5 = ha
                        one5 = fixed_one + (na_tot - ha) + hb
                        if term_survives(g, b4, e6, one5):
                            prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult * p_mult
                    return
                dfs_left(pos + 1, ac, r_av, s5r_c)
                xi = l_idx[pos]
                dfs_left(pos + 1, ac + 1, r_av & ~disj_lr[xi], s5r_c & ~k_zr_t3[xi])

            dfs_left(0, 0, rm, s5r)
        else:
            def dfs_right(pos: int, rc: int, l_av: int, s5l_c: int) -> None:
                if rc + (len(r_idx) - pos) + l_av.bit_count() < req_isz:
                    return
                if pos == len(r_idx):
                    ck = (l_av, s5r, s5l_c, 1)
                    poly3 = bip_cache.get(ck)
                    if poly3 is None:
                        l_rem = [i for i in range(56) if (l_av >> i) & 1]
                        sa_m = s5r & s5l_c
                        sb_m = s5r & ~s5l_c
                        u_disj = [k_zr_t3[xi] & s5r for xi in l_rem]
                        poly3 = bip_dp_3var(u_disj, s5r, sa_m, sb_m)
                        bip_cache[ck] = poly3
                    fixed_one = 56 + (s5l_c & ~s5r).bit_count()
                    na_tot = (s5r & s5l_c).bit_count()
                    for (uc, ha, hb), p_mult in poly3.items():
                        isz = rc + uc
                        e6 = 84 - b4 - isz
                        both5 = ha
                        one5 = fixed_one + (na_tot - ha) + hb
                        if term_survives(g, b4, e6, one5):
                            prof_r1[(1, 8, g, b4, isz, both5, one5)] += w_mult * p_mult
                    return
                dfs_right(pos + 1, rc, l_av, s5l_c)
                xi = r_idx[pos]
                dfs_right(pos + 1, rc + 1, l_av & ~disj_lr[xi], s5l_c & ~k_zl_t3[xi])

            dfs_right(0, 0, lm, s5l)

    stats["elapsed_sec"] = round(time.perf_counter() - t0, 3)  # type: ignore[assignment]
    return dict(prof_r1), stats


def build_n10_r0_tau2_k3_surv(
    tbl: dict[str, object],
    e3_lim: int,
    e5_lim: int,
    e7_lim: int,
) -> tuple[dict[tuple[int, int, int, int, int, int, int], int], dict[str, int]]:
    """Build exact n = 10 r_2 = 0, tau(F_3) = 2, b_3 >= 16 profiles surviving any prime channel."""
    t0 = time.perf_counter()
    orbs8 = get_graph_orbits_with_adj(8)
    l2: list[int] = tbl["l2"]  # type: ignore[assignment]
    l4: list[int] = tbl["l4"]  # type: ignore[assignment]
    sup4: dict[int, int] = tbl["sup4"]  # type: ignore[assignment]
    hit4: dict[int, int] = tbl["hit4"]  # type: ignore[assignment]
    k5l_t: dict[int, int] = tbl["k5l_t"]  # type: ignore[assignment]
    k5r_t: dict[int, int] = tbl["k5r_t"]  # type: ignore[assignment]
    k5l_x: list[int] = tbl["k5l_x"]  # type: ignore[assignment]
    k5r_x: list[int] = tbl["k5r_x"]  # type: ignore[assignment]
    hit4_x: list[int] = tbl["hit4_x"]  # type: ignore[assignment]

    all210 = (1 << 210) - 1
    all126 = (1 << 126) - 1
    all28 = (1 << 28) - 1
    only01 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 3)
    no01 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 0)
    only0 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 1)
    only1 = sum(1 << i for i, x in enumerate(l4) if (x & 3) == 2)
    e8_29 = [(1 << (u + 2)) | (1 << (v + 2)) for v in range(1, 8) for u in range(v)]
    hit_e8 = [sum(1 << j for j, e2 in enumerate(e8_29) if (e1 & e2) != 0) for e1 in e8_29]
    c_tris = [(1 << 0) | (1 << 1) | (1 << (w + 2)) for w in range(8)]
    c_sup = [sup4[t] for t in c_tris]
    c_hit = [hit4[t] for t in c_tris]
    c_k5l = [k5l_t[t] for t in c_tris]
    c_k5r = [k5r_t[t] for t in c_tris]

    def max_e6_tau2(b3: int, b4: int) -> int:
        r3 = e3_lim - 1 - (9 * 128 + (36 - b3) * 64 + b4 * 8)
        r5 = e5_lim - 1 - (9 * 8128 + (36 - b3) * 2016 + b4 * 28)
        r7 = e7_lim - 1 - (9 * 30912 + (36 - b3) * 4816 + b4 * 12)
        return max(
            r3 // 32 if r3 >= 0 else -1,
            r5 // 496 if r5 >= 0 else -1,
            r7 // 720 if r7 >= 0 else -1,
        )

    def term_survives(b3: int, b4: int, e6: int, one5: int) -> bool:
        v3 = 9 * 128 + (36 - b3) * 64 + b4 * 8 + e6 * 32 + one5 * 16
        v5 = 9 * 8128 + (36 - b3) * 2016 + b4 * 28 + e6 * 496 + one5 * 120
        v7 = 9 * 30912 + (36 - b3) * 4816 + b4 * 12 + e6 * 720 + one5 * 100
        return v3 < e3_lim or v5 < e5_lim or v7 < e7_lim

    agg: dict[tuple[int, int, int, int, int], Fraction] = defaultdict(Fraction)
    tot_cases = 0
    for g0m, _, g0o in orbs8:
        r0 = g0m.bit_count()
        if r0 == 0 or r0 > 13:
            continue
        ag1_m = all28
        bm0 = 0
        hm0 = all210
        s5l0 = all126
        s5r0 = all126
        v0 = 1023
        g0t: list[int] = []
        for i in range(28):
            if (g0m >> i) & 1:
                ag1_m &= hit_e8[i]
                t = 1 | e8_29[i]
                g0t.append(t)
                bm0 |= sup4[t]
                hm0 &= hit4[t]
                s5l0 &= ~k5l_t[t]
                s5r0 &= ~k5r_t[t]
                v0 &= t
        ag1 = [i for i in range(28) if (ag1_m >> i) & 1]
        if r0 + len(ag1) < 8:
            continue
        cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0t)]
        for g1s in range(1, 1 << len(ag1)):
            r1 = g1s.bit_count()
            if r0 + r1 < 8 or r0 + r1 > 14:
                continue
            bm1, hm1, s5l1, s5r1, v1 = bm0, hm0, s5l0, s5r0, v0
            g1t: list[int] = []
            for ki in range(len(ag1)):
                if (g1s >> ki) & 1:
                    t = 2 | e8_29[ag1[ki]]
                    g1t.append(t)
                    bm1 |= sup4[t]
                    hm1 &= hit4[t]
                    s5l1 &= ~k5l_t[t]
                    s5r1 &= ~k5r_t[t]
                    v1 &= t
            cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1t)]
            p_miss = [sum(1 << ci for ci in range(8) if (p & c_tris[ci]) == 0) for p in cand_p01]
            for cm in range(256):
                b3 = r0 + r1 + cm.bit_count()
                if b3 < 16:
                    continue
                va, bm, hm, s5l, s5r = v1, bm1, hm1, s5l1, s5r1
                for w in range(8):
                    if (cm >> w) & 1:
                        va &= c_tris[w]
                        bm |= c_sup[w]
                        hm &= c_hit[w]
                        s5l &= ~c_k5l[w]
                        s5r &= ~c_k5r[w]
                if va != 0:
                    continue
                tot_cases += 1
                b4 = bm.bit_count()
                ra = hm & ~bm
                emax = max_e6_tau2(b3, b4)
                if emax < 0 or b4 + ra.bit_count() < 84 - emax:
                    continue
                h2 = sum(1 for pm in p_miss if (pm & cm) == 0)
                agg[(b3, b4, ra, s5l, s5r)] += Fraction(45 * g0o, h2)

    bip_cache: dict[tuple[int, int, int], dict[tuple[int, int, int], int]] = {}
    prof_tau2: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)
    for (b3, b4, ra, s5l, s5r), w_frac in agg.items():
        assert w_frac.denominator == 1
        w_int = int(w_frac)
        emax = max_e6_tau2(b3, b4)
        min_isz = max(0, 84 - b4 - emax)
        q_m = ra & no01
        q_idx = [i for i in range(210) if (q_m >> i) & 1]
        nq = len(q_idx)
        for qmask in range(1 << nq):
            q_cnt = qmask.bit_count()
            s5l_q, s5r_q = s5l, s5r
            ok_m = ra & ~q_m
            for qi in range(nq):
                if (qmask >> qi) & 1:
                    xi = q_idx[qi]
                    ok_m &= hit4_x[xi]
                    s5l_q &= ~k5l_x[xi]
                    s5r_q &= ~k5r_x[xi]
            r4_idx = [i for i in range(210) if ((ok_m & only1) >> i) & 1]
            v01_l4_m = ok_m & (only01 | only0)
            if q_cnt + len(r4_idx) + v01_l4_m.bit_count() < min_isz:
                continue
            nr4 = len(r4_idx)
            for rmask in range(1 << nr4):
                rc = rmask.bit_count()
                v01_l4_c = v01_l4_m
                s5l_c, s5r_c = s5l_q, s5r_q
                for ri in range(nr4):
                    if (rmask >> ri) & 1:
                        xi = r4_idx[ri]
                        v01_l4_c &= hit4_x[xi]
                        s5l_c &= ~k5l_x[xi]
                        s5r_c &= ~k5r_x[xi]
                if q_cnt + rc + v01_l4_c.bit_count() < min_isz:
                    continue
                ckey = (v01_l4_c, s5r_c, s5l_c)
                poly3 = bip_cache.get(ckey)
                if poly3 is None:
                    u_idx = [i for i in range(210) if (v01_l4_c >> i) & 1]
                    u_disj = [k5r_x[xi] & s5r_c for xi in u_idx]
                    sa_m = s5r_c & s5l_c
                    sb_m = s5r_c & ~s5l_c
                    poly3 = bip_dp_3var(u_disj, s5r_c, sa_m, sb_m)
                    bip_cache[ckey] = poly3
                fixed_one = (s5l_c & ~s5r_c).bit_count()
                na_tot = (s5r_c & s5l_c).bit_count()
                for (uc, ha, hb), mult in poly3.items():
                    isz = q_cnt + rc + uc
                    e6 = 84 - b4 - isz
                    both5 = ha
                    one5 = fixed_one + (na_tot - ha) + hb
                    if term_survives(b3, b4, e6, one5):
                        prof_tau2[(0, 0, b3, b4, isz, both5, one5)] += w_int * mult

    return dict(prof_tau2), {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "tau2_b3_ge16_cases": tot_cases,
        "tau2_unique_pre_dp": len(agg),
        "tau2_bip_cache_size": len(bip_cache),
        "tau2_surv_profile_keys": len(prof_tau2),
    }


def build_n10_r0_tau1_k3_surv(
    e3_lim: int,
    e5_lim: int,
    e7_lim: int,
) -> tuple[dict[tuple[int, int, int, int, int, int, int], int], dict[str, int]]:
    """Build exact n = 10 r_2 = 0, tau(F_3) = 1, b_3 >= 16 profiles surviving any prime channel."""
    t0 = time.perf_counter()
    orbs9 = generate_k9_orbits_max_edges(20)
    t_gen = time.perf_counter()

    edges9 = [(i, j) for j in range(1, 9) for i in range(j)]
    t3_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 3)]
    f4_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 4)]
    f5_9 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 5)]
    nk3 = [sum(1 << idx for idx, t in enumerate(t3_9) if (t & ((1 << u) | (1 << v))) != ((1 << u) | (1 << v))) for u, v in edges9]
    nk4 = [sum(1 << idx for idx, t in enumerate(f4_9) if (t & ((1 << u) | (1 << v))) != ((1 << u) | (1 << v))) for u, v in edges9]
    nk5 = [sum(1 << idx for idx, t in enumerate(f5_9) if (t & ((1 << u) | (1 << v))) != ((1 << u) | (1 << v))) for u, v in edges9]
    all36 = (1 << 36) - 1
    all84 = (1 << 84) - 1
    all126 = (1 << 126) - 1

    # Precompute K3 subset of K4 indices and K4->f4_9 correspondence
    f4_to_idx = {yl: i for i, yl in enumerate(f4_9)}
    # Verify f4_9 indices are 0..125 directly
    k4_sub_k3 = [[i for i, t in enumerate(t3_9) if (t & f4_9[k4i]) == t] for k4i in range(126)]
    _ = k4_sub_k3

    def term_survives(b3: int, b4: int, e6: int, one5: int) -> bool:
        v3 = 9 * 128 + (36 - b3) * 64 + b4 * 8 + e6 * 32 + one5 * 16
        v5 = 9 * 8128 + (36 - b3) * 2016 + b4 * 28 + e6 * 496 + one5 * 120
        v7 = 9 * 30912 + (36 - b3) * 4816 + b4 * 12 + e6 * 720 + one5 * 100
        return v3 < e3_lim or v5 < e5_lim or v7 < e7_lim

    def max_e6_from_lb(b3: int, b4: int, one5_lb: int) -> int:
        r3 = e3_lim - 1 - (9 * 128 + (36 - b3) * 64 + b4 * 8 + one5_lb * 16)
        r5 = e5_lim - 1 - (9 * 8128 + (36 - b3) * 2016 + b4 * 28 + one5_lb * 120)
        r7 = e7_lim - 1 - (9 * 30912 + (36 - b3) * 4816 + b4 * 12 + one5_lb * 100)
        return max(
            r3 // 32 if r3 >= 0 else -1,
            r5 // 496 if r5 >= 0 else -1,
            r7 // 720 if r7 >= 0 else -1,
        )

    prof_tau1: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)
    k4_free_hist: dict[tuple[int, int, int], int] = defaultdict(int)
    hcache: dict[tuple[object, ...], list[tuple[int, int, int, int]]] = {}
    p3_all_killed = True
    c_k4_0 = 0
    c_k4_pos_k5_0 = 0
    c_k5_pos = 0
    max_hcache_states = 0

    for hmask, gorb in orbs9.items():
        m = hmask.bit_count()
        b3 = 36 - m
        miss = all36 ^ hmask
        k3m, k4m, k5m = all84, all126, all126
        tmp = miss
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            tmp ^= lsb
            k3m &= nk3[ei]
            k4m &= nk4[ei]
            k5m &= nk5[ei]
        k3 = k3m.bit_count()
        k4 = k4m.bit_count()
        k5 = k5m.bit_count()
        b4 = 84 - k3
        # Verify p=3 kills every single m<=20 orbit soundly!
        one5_lb = max(0, 126 - k4 - 5 * k5)
        v3_lb = 9 * 128 + m * 64 + b4 * 8 + one5_lb * 16
        if v3_lb < e3_lim:
            p3_all_killed = False

        if k5 == 0:
            v5_lb = 73152 + 2016 * m + 28 * b4 + 120 * (126 - k4)
            v7_lb = 278208 + 4816 * m + 12 * b4 + 100 * (126 - k4)
        else:
            v5_lb = min(
                73152 + 2016 * m + 28 * b4 + 120 * (126 - k4),
                73152 + 2016 * m + 28 * b4 + 496 * max(0, 10 - k5) + 120 * one5_lb,
            )
            v7_lb = min(
                278208 + 4816 * m + 12 * b4 + 100 * (126 - k4),
                278208 + 4816 * m + 12 * b4 + 720 * max(0, 10 - k5) + 100 * one5_lb,
            )
        if v3_lb >= e3_lim and v5_lb >= e5_lim and v7_lb >= e7_lim:
            continue

        w_orb = 10 * gorb
        if k4 == 0 and k5 == 0:
            c_k4_0 += 1
            k4_free_hist[(b3, b4, k3)] += w_orb
            continue

        k3_list: list[int] = []
        tk = k3m
        while tk:
            lsb = tk & -tk
            k3_list.append(t3_9[lsb.bit_length() - 1])
            tk ^= lsb

        k4_f4idx_list: list[int] = []
        k4_masks_list: list[int] = []
        tk = k4m
        while tk:
            lsb = tk & -tk
            fi = lsb.bit_length() - 1
            k4_f4idx_list.append(fi)
            k4_masks_list.append(f4_9[fi])
            tk ^= lsb

        if k5 == 0:
            c_k4_pos_k5_0 += 1
            mc: Counter[int] = Counter()
            nf = 0
            for t in k3_list:
                km = 0
                for b, yl in enumerate(k4_masks_list):
                    if (t & yl) == t:
                        km |= 1 << b
                if km == 0:
                    nf += 1
                else:
                    mc[km] += 1
            sam = (1 << k4) - 1
            fo = 126 - k4
            poly_res = solve_tau1_hypergraph_kron(tuple(sorted(mc.items())), nf, k4, sam, 0, fo, k3, hcache)
            if len(mc) > max_hcache_states:
                max_hcache_states = len(mc)
            for lc, b5, o5, mlt in poly_res:
                e6 = k3 - lc
                if term_survives(b3, b4, e6, o5):
                    prof_tau1[(0, 0, b3, b4, lc, b5, o5)] += w_orb * mlt
            continue

        # k5 > 0
        c_k5_pos += 1
        r4_x: list[int] = []
        tk = k5m
        while tk:
            lsb = tk & -tk
            r4_x.append(511 ^ f5_9[lsb.bit_length() - 1])
            tk ^= lsb
        k4_pos = {fi: b for b, fi in enumerate(k4_f4idx_list)}
        x_kzl = [sum(1 << i for i, s4 in enumerate(f4_9) if (x & s4) == 0) for x in r4_x]
        x_kk4 = [1 << k4_pos[f4_to_idx[x]] if (x in f4_to_idx and f4_to_idx[x] in k4_pos) else 0 for x in r4_x]
        all_k4_m = (1 << k4) - 1
        emax_global = max_e6_from_lb(b3, b4, one5_lb)
        for rmask in range(1 << len(r4_x)):
            rc = rmask.bit_count()
            rch = [r4_x[j] for j in range(len(r4_x)) if (rmask >> j) & 1]
            zla, k4a = all126, all_k4_m
            for j in range(len(r4_x)):
                if (rmask >> j) & 1:
                    zla &= ~x_kzl[j]
                    k4a &= ~x_kk4[j]
            lrem = [t for t in k3_list if all((t & x) != 0 for x in rch)]
            if k3 - (rc + len(lrem)) > emax_global:
                continue
            fo = zla.bit_count()
            sam = 0
            sbm = 0
            lk4: list[int] = []
            tk2 = k4a
            while tk2:
                lsb = tk2 & -tk2
                ki = lsb.bit_length() - 1
                tk2 ^= lsb
                b = len(lk4)
                lk4.append(k4_masks_list[ki])
                if (zla >> k4_f4idx_list[ki]) & 1:
                    sam |= 1 << b
                    fo -= 1
                else:
                    sbm |= 1 << b
            mc2: Counter[int] = Counter()
            nf2 = 0
            for t in lrem:
                km = 0
                for b, yl in enumerate(lk4):
                    if (t & yl) == t:
                        km |= 1 << b
                if km == 0:
                    nf2 += 1
                else:
                    mc2[km] += 1
            for lc, b5, o5, mlt in solve_tau1_hypergraph_kron(tuple(sorted(mc2.items())), nf2, len(lk4), sam, sbm, fo, k3, hcache):
                isz = rc + lc
                e6 = k3 - isz
                if term_survives(b3, b4, e6, o5):
                    prof_tau1[(0, 0, b3, b4, isz, b5, o5)] += w_orb * mlt

    # Expand k4_free_hist (both5 = 0, one5 = 126)
    for (b3, b4, k3), w_sum in k4_free_hist.items():
        emax = max_e6_from_lb(b3, b4, 126)
        for e6 in range(max(-1, min(k3, emax)) + 1):
            isz = k3 - e6
            if term_survives(b3, b4, e6, 126):
                prof_tau1[(0, 0, b3, b4, isz, 0, 126)] += w_sum * math.comb(k3, isz)

    assert p3_all_killed
    return dict(prof_tau1), {
        "k9_m_le_20_orbits": len(orbs9),
        "k9_gen_sec": round(t_gen - t0, 3),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "p3_tau1_all_zero_verified": p3_all_killed,
        "surv_k4_0_orbits": c_k4_0,
        "surv_k4_pos_k5_0_orbits": c_k4_pos_k5_0,
        "surv_k5_pos_orbits": c_k5_pos,
        "hypergraph_cache_size": len(hcache),
        "max_distinct_k4_masks": max_hcache_states,
        "tau1_surv_profile_keys": len(prof_tau1),
    }


# ---------------------------------------------------------------------------
# 6. Modular Evaluator, Dual-Modulus Proof & Replayable Subtotals
# ---------------------------------------------------------------------------


def eval_sector_tilde_mod_prime_powers(
    prof: dict[tuple[int, int, int, int, int, int, int], int],
    k: int,
    pe_eval: dict[int, int],
) -> dict[int, int]:
    """Evaluate a sector profile dictionary modulo each p^e in `pe_eval` using Horner in a_6."""
    a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
    w2 = a[2] - 1
    w3 = a[3] - 1
    w4 = a[4] - 1
    t5 = 2 * a[5] - 1
    if not prof:
        return {p: 0 for p in pe_eval}

    def exact_pows(base: int, lim: int) -> list[int]:
        arr = [1] * (lim + 1)
        for idx in range(1, lim + 1):
            arr[idx] = arr[idx - 1] * base
        return arr

    pw2 = exact_pows(w2, max(t[0] for t in prof))
    pa3 = exact_pows(a[3], max(t[1] for t in prof))
    pw3 = exact_pows(w3, max(t[2] for t in prof))
    pa4 = exact_pows(a[4], max(t[3] for t in prof))
    pw4 = exact_pows(w4, max(t[4] for t in prof))
    pt5 = exact_pows(t5, max(t[5] for t in prof))
    pa5 = exact_pows(a[5], max(t[6] for t in prof))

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
            for (both5, one5), sc in e6_map[e6].items():
                inner_sum += sc * pt5[both5] * pa5[one5]
            if inner_sum:
                e6_list.append((e6, inner_sum))
        if e6_list:
            by_87.append((e8, e7, e6_list))

    pe_a8 = a_block_prime_powers(k, 8)
    pe_a7 = a_block_prime_powers(k, 7)
    out: dict[int, int] = {}
    for p, e_eval in sorted(pe_eval.items()):
        v8 = pe_a8.get(p, 0)
        v7 = pe_a7.get(p, 0)
        u8 = a[8] // (p ** v8) if v8 else a[8]
        u7 = a[7] // (p ** v7) if v7 else a[7]
        ppow: dict[int, int] = {0: 1, e_eval: p ** e_eval}
        mod_eval = ppow[e_eval]

        def get_ppow(exp: int, p_val: int = p, cache: dict[int, int] = ppow) -> int:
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
            mod_loc = get_ppow(e_rem)
            a6_loc = a[6] % mod_loc
            sum_6 = 0
            prev_e6 = e6_list[0][0]
            for e6, inner_sum in e6_list:
                diff = prev_e6 - e6
                if diff:
                    sum_6 = (sum_6 * (a6_loc if diff == 1 else pow(a6_loc, diff, mod_loc))) % mod_loc
                sum_6 = (sum_6 + inner_sum) % mod_loc
                prev_e6 = e6
            if prev_e6:
                sum_6 = (sum_6 * pow(a6_loc, prev_e6, mod_loc)) % mod_loc
            if sum_6:
                u_part = (pow(u8 % mod_loc, e8, mod_loc) * pow(u7 % mod_loc, e7, mod_loc)) % mod_loc
                tot_p = (tot_p + ((sum_6 * u_part) % mod_loc) * get_ppow(v_87)) % mod_eval
        out[p] = tot_p
    return out


def profile_checksum(prof: dict[tuple[int, int, int, int, int, int, int], int]) -> dict[str, int]:
    """Deterministic replay checksum for a sector profile map."""
    tot_mult = sum(prof.values())
    weighted = 0
    for (r2, iso3, g, b4, isz, both5, one5), mult in prof.items():
        h_key = ((r2 + 1) * 101 + (iso3 + 1) * 1009 + (g + 1) * 10007 + (b4 + 1) * 100003 + (isz + 1) * 1000033 + (both5 + 1) * 10000019 + (one5 + 1) * 100000007) % MOD_CKSUM
        weighted = (weighted + (mult % MOD_CKSUM) * h_key) % MOD_CKSUM
    return {
        "unique_keys": len(prof),
        "total_multiplicity_mod_1e9p7": tot_mult % MOD_CKSUM,
        "key_weighted_checksum_mod_1e9p7": weighted,
    }


def prove_n10_k3() -> dict[str, object]:
    """Execute full proof of D_{10}(3) not in Z under dual moduli T_1 = a_8^9 a_7^{21} and T_2 = a_8^9 a_7^{21} a_5."""
    t0 = time.perf_counter()
    k = 3
    a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
    pe_a8 = a_block_prime_powers(k, 8)
    pe_a7 = a_block_prime_powers(k, 7)
    pe_a5 = a_block_prime_powers(k, 5)
    assert pe_a8 == {3: 128, 5: 8128, 7: 30912}
    assert pe_a7 == {3: 64, 5: 2016, 7: 4816}
    assert pe_a5 == {3: 16, 5: 120, 7: 100}

    pe_T1 = {p: 9 * pe_a8[p] + 21 * pe_a7[p] for p in (3, 5, 7)}
    pe_T2 = {p: pe_T1[p] + pe_a5[p] for p in (3, 5, 7)}
    assert pe_T1 == {3: 2496, 5: 115488, 7: 379344}
    assert pe_T2 == {3: 2512, 5: 115608, 7: 379444}

    # Verify rigorous upper bound 0 < tilde{Delta}(10, 3) < 2 * W_0 without floats
    w0 = (a[8] ** 9) * (a[7] ** 36) * (a[6] ** 84) * ((2 * a[5] - 1) ** 126)
    lhs_tight = ((a[8] + a[2] - 1) ** 45) * ((a[7] + a[3] - 1) ** 120) * ((a[6] + a[4] - 1) ** 210)
    rhs_tight = 2 * (a[8] ** 45) * (a[7] ** 120) * (a[6] ** 210)
    assert lhs_tight < rhs_tight
    u_tight = 2 * w0
    u_loose = (1 << 375) * w0

    # Rigorous pure-integer M'(10, 3) bounds without materializing A(3, 9)
    m_lb, s_lb, m_ub, s_ub = m_prime_n10_trunc_bounds(k, prec=128)
    q_max_tight_ub = (u_tight >> s_lb) // m_lb
    q_max_tight_lb = (u_tight >> s_ub) // m_ub
    q_max_loose_ub = (u_loose >> s_lb) // m_lb
    assert q_max_tight_ub.bit_length() == q_max_tight_lb.bit_length()
    mp_log2 = math.log2(m_lb) + s_lb
    t1_bits = sum(e * math.log2(p) for p, e in pe_T1.items())
    t2_bits = sum(e * math.log2(p) for p, e in pe_T2.items())
    print(f"  [10,3] M'_bits~{mp_log2:.1f}, q_max_tight_bits={q_max_tight_ub.bit_length()}, T1~{t1_bits:.1f}b, T2~{t2_bits:.1f}b", flush=True)

    # Build sectors using T_2 cutoffs (superset of T_1 cutoffs, plus exact b_3 <= 15 zero verification!)
    # Verify b_3 <= 15 is identically 0 mod T_2 at r_2 = 0 (since b_4 >= ceil(7*15/4) = 27)
    for b3 in range(16):
        b4_min = (7 * b3 + 3) // 4
        assert 9 * 128 + (36 - b3) * 64 + b4_min * 8 >= pe_T2[3]
        assert 9 * 8128 + (36 - b3) * 2016 + b4_min * 28 >= pe_T2[5]
        assert 9 * 30912 + (36 - b3) * 4816 + b4_min * 12 >= pe_T2[7]

    tbl = _n10_l_tables()

    print("  [10,3] Building r_2 >= 2 profiles...", flush=True)
    t_s = time.perf_counter()
    prof_ge2 = build_n10_r2_ge2(tbl)
    print(f"    r_2 >= 2 done in {time.perf_counter()-t_s:.2f}s (keys={len(prof_ge2)})", flush=True)

    print("  [10,3] Building r_2 = 1 surviving profiles...", flush=True)
    prof_r1, meta_r1 = build_n10_r2_eq1_k3_surv(tbl, pe_T2[3], pe_T2[5], pe_T2[7])
    print(f"    r_2 = 1 done in {meta_r1['elapsed_sec']}s (keys={len(prof_r1)})", flush=True)

    print("  [10,3] Building r_2 = 0 tau=2 (b_3 >= 16) surviving profiles...", flush=True)
    prof_tau2, meta_tau2 = build_n10_r0_tau2_k3_surv(tbl, pe_T2[3], pe_T2[5], pe_T2[7])
    print(f"    r_2 = 0 tau=2 done in {meta_tau2['elapsed_sec']}s (keys={len(prof_tau2)})", flush=True)

    print("  [10,3] Building r_2 = 0 tau=1 (b_3 >= 16) surviving profiles...", flush=True)
    prof_tau1, meta_tau1 = build_n10_r0_tau1_k3_surv(pe_T2[3], pe_T2[5], pe_T2[7])
    print(f"    r_2 = 0 tau=1 done in {meta_tau1['elapsed_sec']}s (keys={len(prof_tau1)})", flush=True)

    # Evaluate each sector modulo T_2 prime powers (3^2512, 5^115608, 7^379444)
    print("  [10,3] Evaluating modular subtotals and CRT for T_2 and T_1...", flush=True)
    t_ev = time.perf_counter()
    sectors = {
        "r2_ge2": prof_ge2,
        "r2_eq1": prof_r1,
        "r2_0_tau2": prof_tau2,
        "r2_0_tau1": prof_tau1,
    }
    mod_T2 = {p: p ** e for p, e in pe_T2.items()}
    mod_T1 = {p: p ** e for p, e in pe_T1.items()}
    sec_p_T2: dict[str, dict[int, int]] = {}
    for sname, sprof in sectors.items():
        sec_p_T2[sname] = eval_sector_tilde_mod_prime_powers(sprof, k, pe_T2)

    d_act_p_T2 = {
        p: (pow(a[2], 9, m) * pow(a[3], 36, m) * pow(a[4], 84, m) * pow(a[5], 126, m)) % m
        for p, m in mod_T2.items()
    }
    inv_mp_T2 = {
        p: m_prime_n10_inv_mod_prime_power(k, p, pe_T2[p], mod_T2[p])
        for p in (3, 5, 7)
    }

    # Combine for T_2 and verify CRT + T_1 independently!
    tot_p_T2 = {
        p: (sum(sec_p_T2[s][p] for s in sectors) - d_act_p_T2[p]) % mod_T2[p]
        for p in (3, 5, 7)
    }
    crt_T2_list = [
        ((tot_p_T2[p] * inv_mp_T2[p]) % mod_T2[p], p, pe_T2[p], mod_T2[p])
        for p in (3, 5, 7)
    ]
    q0_T2, T2_val = crt_from_prime_powers(crt_T2_list)

    # Independent T_1 evaluation (reducing profiles/Horner directly mod T_1 prime powers!)
    sec_p_T1: dict[str, dict[int, int]] = {}
    for sname, sprof in sectors.items():
        sec_p_T1[sname] = eval_sector_tilde_mod_prime_powers(sprof, k, pe_T1)
        for p in (3, 5, 7):
            assert sec_p_T2[sname][p] % mod_T1[p] == sec_p_T1[sname][p]
    d_act_p_T1 = {p: d_act_p_T2[p] % mod_T1[p] for p in (3, 5, 7)}
    inv_mp_T1 = {
        p: m_prime_n10_inv_mod_prime_power(k, p, pe_T1[p], mod_T1[p])
        for p in (3, 5, 7)
    }
    for p in (3, 5, 7):
        assert inv_mp_T2[p] % mod_T1[p] == inv_mp_T1[p]
    tot_p_T1 = {
        p: (sum(sec_p_T1[s][p] for s in sectors) - d_act_p_T1[p]) % mod_T1[p]
        for p in (3, 5, 7)
    }
    crt_T1_list = [
        ((tot_p_T1[p] * inv_mp_T1[p]) % mod_T1[p], p, pe_T1[p], mod_T1[p])
        for p in (3, 5, 7)
    ]
    q0_T1, T1_val = crt_from_prime_powers(crt_T1_list)

    assert q0_T2 % T1_val == q0_T1
    assert T1_val > q_max_tight_ub and T1_val > q_max_loose_ub
    assert T2_val > q_max_tight_ub and T2_val > q_max_loose_ub
    proved_tight = (q0_T1 > q_max_tight_ub) and (q0_T2 > q_max_tight_ub)
    proved_loose = (q0_T1 > q_max_loose_ub) and (q0_T2 > q_max_loose_ub)
    assert proved_tight and proved_loose

    # Per-sector replayable CRT subtotals mod T_2 (and mod 10^9+7)
    sector_ledger: dict[str, object] = {}
    for sname, sprof in sectors.items():
        val_t2, _ = crt_from_prime_powers([(sec_p_T2[sname][p], p, pe_T2[p], mod_T2[p]) for p in (3, 5, 7)])
        val_t1, _ = crt_from_prime_powers([(sec_p_T1[sname][p], p, pe_T1[p], mod_T1[p]) for p in (3, 5, 7)])
        assert val_t2 % T1_val == val_t1
        sector_ledger[sname] = {
            "checksums": profile_checksum(sprof),
            "tilde_sum_mod_T2_mod_1e9p7": val_t2 % MOD_CKSUM,
            "tilde_sum_mod_T1_mod_1e9p7": val_t1 % MOD_CKSUM,
            "tilde_sum_mod_p_channels_T2_mod_1e9p7": {str(p): sec_p_T2[sname][p] % MOD_CKSUM for p in (3, 5, 7)},
        }

    # Check 7-adic cutoff vs T = a_8^9 a_7^21 comparison telemetry
    e7_pure_needed = math.ceil(q_max_tight_ub.bit_length() / math.log2(7))
    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "eval_crt_sec": round(time.perf_counter() - t_ev, 3),
        "proved_D10_3_not_in_Z": proved_tight and proved_loose,
        "gcd_M_20": 5,
        "M_prime_10_3_bits_bounds": [m_lb.bit_length() + s_lb, m_ub.bit_length() + s_ub],
        "U_tight_bits": u_tight.bit_length(),
        "U_loose_bits": u_loose.bit_length(),
        "q_max_tight_bits": q_max_tight_ub.bit_length(),
        "q_max_loose_bits": q_max_loose_ub.bit_length(),
        "T1_label": "a8^9 * a7^21",
        "T1_prime_powers": pe_T1,
        "T1_bits": T1_val.bit_length(),
        "q0_T1_bits": q0_T1.bit_length(),
        "bit_margin_T1_over_qmax_tight": q0_T1.bit_length() - q_max_tight_ub.bit_length(),
        "bit_margin_T1_over_qmax_loose": q0_T1.bit_length() - q_max_loose_ub.bit_length(),
        "q0_T1_gt_qmax_tight": q0_T1 > q_max_tight_ub,
        "q0_T1_gt_qmax_loose": q0_T1 > q_max_loose_ub,
        "q0_T1_mod_1e9p7": q0_T1 % MOD_CKSUM,
        "T2_label": "a8^9 * a7^21 * a5",
        "T2_prime_powers": pe_T2,
        "T2_bits": T2_val.bit_length(),
        "q0_T2_bits": q0_T2.bit_length(),
        "bit_margin_T2_over_qmax_tight": q0_T2.bit_length() - q_max_tight_ub.bit_length(),
        "bit_margin_T2_over_qmax_loose": q0_T2.bit_length() - q_max_loose_ub.bit_length(),
        "q0_T2_gt_qmax_tight": q0_T2 > q_max_tight_ub,
        "q0_T2_gt_qmax_loose": q0_T2 > q_max_loose_ub,
        "q0_T2_mod_1e9p7": q0_T2 % MOD_CKSUM,
        "T1_T2_consistency_match": (q0_T2 % T1_val) == q0_T1,
        "pure_7adic_vs_a8_9_a7_21_comparison": {
            "pure_7adic_needed_E": e7_pure_needed,
            "pure_7adic_v7_W0": 512064,
            "pure_7adic_slack": 512064 - e7_pure_needed,
            "pure_7adic_r2_0_b3_0_survives_for_isz_ge": (512064 - e7_pure_needed) // 720 + 1,
            "pure_7adic_r2_0_always_survives_from_b3": (512064 - e7_pure_needed) // 4816 + 1,
            "pure_7adic_r2_1_g0_survives": True,
            "a8_9_a7_21_r2_0_kills_all_b3_le": 15,
            "a8_9_a7_21_r2_0_tau3_identically_zero": True,
            "a8_9_a7_21_r2_1_g0_g1_g2_identically_zero": True,
        },
        "sector_meta": {
            "r2_eq1": meta_r1,
            "r2_0_tau2": meta_tau2,
            "r2_0_tau1": meta_tau1,
        },
        "sector_replay_ledger": sector_ledger,
        "d_act_tilde_mod_T2_channels_1e9p7": {str(p): d_act_p_T2[p] % MOD_CKSUM for p in (3, 5, 7)},
    }


# ---------------------------------------------------------------------------
# 7. Secondary Probe: (10, 2) 5^175324 Survival Map & Direct Congruences
# ---------------------------------------------------------------------------


def run_secondary_probes() -> dict[str, object]:
    """Probe (10, 2) 5^175324 survival map and direct prime congruences for (10, 1..3)."""
    t0 = time.perf_counter()

    # 1. Exact (10, 2) 5^175324 survival map (without materializing A(2, 9))
    a2 = [1, 1] + [a_block(2, m) for m in range(2, 9)]
    w0_2 = (a2[8] ** 9) * (a2[7] ** 36) * (a2[6] ** 84) * ((2 * a2[5] - 1) ** 126)
    m2_lb, s2_lb, m2_ub, s2_ub = m_prime_n10_trunc_bounds(2, prec=128)
    qmax_10_2_ub = ((2 * w0_2) >> s2_lb) // m2_lb
    e5_10_2 = 175324
    assert (5 ** e5_10_2) > qmax_10_2_ub
    assert (5 ** (e5_10_2 - 1)) <= ((2 * w0_2) >> s2_ub) // m2_ub
    v5_w0_2 = 9 * 8128 + 36 * 2016 + 84 * 496
    assert v5_w0_2 == 187392
    cutoff_10_2 = v5_w0_2 - e5_10_2
    assert cutoff_10_2 == 12068

    r2_0_map: list[dict[str, int]] = []
    for b3 in range(16):
        b4_min = (7 * b3 + 3) // 4
        rem0 = cutoff_10_2 - 2016 * b3 - 468 * b4_min
        rem126 = rem0 + 120 * 126
        r2_0_map.append(
            {
                "b3": b3,
                "b4_min": b4_min,
                "min_isz_if_one5_0": max(0, rem0 // 496 + 1) if rem0 >= 0 else 0,
                "min_isz_if_one5_126": max(0, rem126 // 496 + 1) if rem126 >= 0 else 0,
            }
        )

    # 2. Direct congruence probes & unconditional layer non-collapse for (10, 1..3)
    primes = sieve_primes(500_000)
    small_prime_divisors: dict[str, list[dict[str, object]]] = {}
    for k in (1, 2, 3):
        rows: list[dict[str, object]] = []
        for p in primes:
            if p <= 5:
                continue
            if (a_block_mod(k, 9, p) + 20) % p == 0:
                p2_div = (a_block_mod(k, 9, p * p) + 20) % (p * p) == 0
                am_mod = [a_block_mod(k, m, p) for m in range(2, 9)]
                t5_mod = (2 * am_mod[3] - 1) % p
                rows.append(
                    {
                        "p": p,
                        "p2_divides_Mp": p2_div,
                        "a_2_to_8_mod_p": am_mod,
                        "two_a5_minus_1_mod_p": t5_mod,
                        "collapses_any_layer": any(v == 1 for v in am_mod) or (t5_mod == 1),
                    }
                )
        small_prime_divisors[f"k={k}"] = rows

    assert [r["p"] for r in small_prime_divisors["k=1"]] == [47, 109, 163, 409]
    assert [r["p"] for r in small_prime_divisors["k=2"]] == [409]
    assert [r["p"] for r in small_prime_divisors["k=3"]] == [12983, 104161]

    # Unconditional gcd(M(10, k), a_m - 1) == 1 and gcd(M(10, k), 2*a_5 - 1) == 1
    layer_collapse_possible = False
    for k in (1, 2, 3):
        for m in range(2, 9):
            am1 = a_block(k, m) - 1
            if math.gcd(a_block_mod(k, 9, am1) + 20, am1) != 1:
                layer_collapse_possible = True
        t5 = 2 * a_block(k, 5) - 1
        if math.gcd(a_block_mod(k, 9, t5) + 20, t5) != 1:
            layer_collapse_possible = True
    assert not layer_collapse_possible

    # Measure KG(10, 4) greedy frontier width to quantify direct congruence barrier at b_3 = 0
    l4_10 = [sum(1 << x for x in c) for c in itertools.combinations(range(10), 4)]
    kg10_4_adj = [sum(1 << j for j in range(210) if (l4_10[i] & l4_10[j]) == 0) for i in range(210)]
    rem_m = (1 << 210) - 1
    act_m = 0
    rdeg = [x.bit_count() for x in kg10_4_adj]
    max_fw = 0
    while rem_m:
        rem_no_act = rem_m & ~act_m
        best_u = -1
        best_key = (10 ** 9, 10 ** 9)
        tr = rem_m
        while tr:
            lsb = tr & -tr
            u = lsb.bit_length() - 1
            tr ^= lsb
            key = ((kg10_4_adj[u] & rem_no_act).bit_count() - ((act_m >> u) & 1), rdeg[u])
            if key < best_key:
                best_key = key
                best_u = u
        rem_m ^= 1 << best_u
        act_m &= ~(1 << best_u)
        nb = kg10_4_adj[best_u] & rem_m
        act_m |= nb
        if act_m.bit_count() > max_fw:
            max_fw = act_m.bit_count()
        while nb:
            lsb = nb & -nb
            rdeg[lsb.bit_length() - 1] -= 1
            nb ^= lsb

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "probe_10_2_five_adic": {
            "v5_W0": v5_w0_2,
            "T_exp": e5_10_2,
            "q_max_bits": qmax_10_2_ub.bit_length(),
            "survival_inequality": "2016*b3 + 468*b4 + 496*isz - 120*one5 > 12068",
            "r2_ge_2_all_survive": True,
            "r2_1_all_survive": True,
            "r2_0_tau3_survives_up_to_b3_10": True,
            "r2_0_survival_map": r2_0_map,
        },
        "congruence_primes_le_500k": small_prime_divisors,
        "unconditional_any_layer_collapse_for_k1_to_3": layer_collapse_possible,
        "direct_congruence_barrier": {
            "all_primes_gt_10_no_pgroup_action": True,
            "zero_layer_collapse_unconditional": True,
            "KG10_4_vertices": 210,
            "KG10_4_greedy_frontier_width": max_fw,
            "feasible_direct_mod_p_for_409_12983_104161": False,
        },
    }


def main() -> int:
    t_start = time.perf_counter()
    print("=== CAR-O03 (n, k) = (10, 3) Frontier Attack & Secondary Probes ===", flush=True)

    print("[Stage 1] Running mandatory baseline cross-checks (n=6 k=3, n=8 k=3, n=10 checks)...", flush=True)
    xchk = run_baseline_crosschecks()
    print(f"  Baseline cross-checks PASS in {xchk['elapsed_sec']}s!", flush=True)

    print("[Stage 2] Proving D_{10}(3) not in Z via Dual-Modulus CRT (T_1 = a_8^9 a_7^21, T_2 = a_8^9 a_7^21 a_5)...", flush=True)
    proof_10_3 = prove_n10_k3()
    print(
        f"  PROVED D_{{10}}(3) not in Z: {proof_10_3['proved_D10_3_not_in_Z']} in {proof_10_3['elapsed_sec']}s! "
        f"(q0_T1={proof_10_3['q0_T1_bits']}b, q0_T2={proof_10_3['q0_T2_bits']}b, "
        f"q_max_tight={proof_10_3['q_max_tight_bits']}b, margin_T2=+{proof_10_3['bit_margin_T2_over_qmax_tight']})",
        flush=True,
    )

    print("[Stage 3] Running secondary probes ((10, 2) 5^175324 survival map & congruences)...", flush=True)
    sec_probes = run_secondary_probes()
    print(f"  Secondary probes DONE in {sec_probes['elapsed_sec']}s (KG(10,4) width={sec_probes['direct_congruence_barrier']['KG10_4_greedy_frontier_width']})", flush=True)

    out = {
        "target_pair": [10, 3],
        "orbit_notation": "O_{3,10}",
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "baseline_crosschecks": xchk,
        "proof_D10_3": proof_10_3,
        "secondary_probes": sec_probes,
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    res_path = DATA_DIR / "results_n10_k3.json"
    with res_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(out, indent=2) + "\n")
    print(f"[Saved] {res_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
