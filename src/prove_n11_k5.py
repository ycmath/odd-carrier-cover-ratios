#!/usr/bin/env python3
"""CAR-O03 Proof Engine for (n, k) = (11, 5) (O_{5,11}): D_{11}(5) not in Z.

Pure Python stdlib only (int / Fraction / exact trapped Decimal; zero floats in exact proof claims).
Strict adherence to the 28-item Homonym & Non-Materialization Firewall:
- Always write D_{11}(5) = fiber_{11}(5) / |L(11, 5)| with explicit (5) argument.
- Align (11, 5) <-> O_{5,11}, keeping |L(11, 5)|, fiber_{11}(5), and |O_{5,11}| distinct.
- Always distinguish M(11, 5) = A(5, 10) + 22 and M'(11, 5) = M(11, 5) / 11 = 2 + B (B = A(5, 10) / 11).
- NEVER materialize exact big-integer A(5, m) for m >= 9 (strictly guarded; every m >= 9 modular
  reduction uses p^{e_sub} strictly smaller than A(5, m), asserting mod.bit_length() < floor(log2 A(5, m))).

Packaged in src/ (reads/writes relative to ../data/).
"""

from __future__ import annotations

import decimal
import itertools
import json
import math
import random
import sys
import time
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

sys.set_int_max_str_digits(2_500_000)

DATA_DIR = Path(__file__).resolve().parents[1] / "data"
D_LOG = 100_000
MOD_CKSUM = 1_000_000_007

T1_EXPS = {3: 4708594, 5: 326400, 7: 1887741, 11: 1007328}
T2_EXPS = {3: 4709000, 5: 326400, 7: 1888400, 11: 1007328}
EXPECTED_GEO_DEGREES = {3: 1, 5: 2, 7: 1, 11: 0}
EXPECTED_4EDGE_MIN_VALS = {3: 4709050, 5: 354858, 7: 1888485, 11: 1034754}

DEC_PREC_MAX = 5_000_000
DEC_CTX_EX = decimal.Context(
    prec=DEC_PREC_MAX,
    Emax=999_999_999,
    Emin=-999_999_999,
    traps=[decimal.Inexact, decimal.Rounded, decimal.Overflow, decimal.InvalidOperation],
)
DEC_CTX_FL = decimal.Context(
    prec=DEC_PREC_MAX,
    Emax=999_999_999,
    Emin=-999_999_999,
    rounding=decimal.ROUND_FLOOR,
)
_DEC_POW2_CACHE: dict[int, decimal.Decimal] = {}


# ---------------------------------------------------------------------------
# 1. Combinatorial, Log2-Bound & Non-Materializing Modular Primitives
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def stirling2(n: int, b: int) -> int:
    """Exact Stirling number of the second kind S(n, b)."""
    if n == 0 and b == 0:
        return 1
    if n <= 0 or b <= 0 or b > n:
        return 0
    dp = [0] * (b + 1)
    dp[0] = 1
    for i in range(1, n + 1):
        for j in range(min(i, b), 0, -1):
            dp[j] = j * dp[j] + dp[j - 1]
        dp[0] = 0
    return dp[b]


def a_block(k: int, m: int) -> int:
    """Exact block weight A(k, m) strictly guarded to m <= 8."""
    assert 0 <= m <= 8, f"Refusing exact big-integer materialization of a_block(k, {m}) for m >= 9"
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans *= (2 * b + 1) ** exp
    return ans


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    """Exact prime-power factorization {p: v_p(A(k, m))}."""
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


def a_block_log2(k: int, m: int) -> int:
    """Pure-integer lower bound on floor(log2 A(k, m)) via pe_log2_bounds without floats."""
    return floor_log2_a_block_lb(k, m)


@lru_cache(maxsize=None)
def int_log2_bounds(base: int) -> tuple[int, int]:
    """Return (lo, hi) with 2^lo <= base^{D_LOG} < 2^hi and hi = lo + 1."""
    b_len = (base ** D_LOG).bit_length()
    return b_len - 1, b_len


def pe_log2_bounds(pe: dict[int, int]) -> tuple[int, int]:
    """Exact pure-integer bounds [lo, hi) for D_LOG * log2(prod p^e)."""
    lo = 0
    hi = 0
    for base, exp in pe.items():
        if exp:
            bl, bh = int_log2_bounds(base)
            lo += exp * bl
            hi += exp * bh
    return lo, hi


def floor_log2_a_block_lb(k: int, m: int) -> int:
    """Pure-integer rigorous lower bound on floor(log2(A(k, m))) via D_LOG."""
    lo, _hi = pe_log2_bounds(a_block_prime_powers(k, m))
    return lo // D_LOG


def a_block_mod_guarded(k: int, m: int, mod: int) -> int:
    """Exact A(k, m) mod mod, asserting mod.bit_length() < floor(log2 A(k, m)) for m >= 9."""
    if m >= 9:
        assert mod > 0
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG) - 1
    if mod == 1:
        return 0
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


def dec_pow2(bits: int) -> decimal.Decimal:
    """Exact 2^bits in trapped Decimal integer context."""
    res = _DEC_POW2_CACHE.get(bits)
    if res is None:
        res = DEC_CTX_EX.power(decimal.Decimal(2), bits)
        _DEC_POW2_CACHE[bits] = res
    return res


def int_to_dec(n_val: int, cutoff: int = 4096) -> decimal.Decimal:
    """Convert non-negative Python int to exact Decimal via O(N log N) splitting."""
    if n_val == 0:
        return decimal.Decimal(0)
    bl = n_val.bit_length()
    if bl <= cutoff:
        return decimal.Decimal(n_val)
    half = bl >> 1
    hi = int_to_dec(n_val >> half, cutoff)
    lo = int_to_dec(n_val & ((1 << half) - 1), cutoff)
    return DEC_CTX_EX.add(DEC_CTX_EX.multiply(hi, dec_pow2(half)), lo)


def dec_mod_small(x_dec: decimal.Decimal, d_int: int) -> int:
    """Exact x_dec mod d_int for small positive integer d_int <= 2^31."""
    s = str(x_dec)
    rem = 0
    for idx in range(0, len(s), 9):
        chunk = s[idx : idx + 9]
        rem = (rem * (10 ** len(chunk)) + int(chunk)) % d_int
    return rem


def dec_div_exact_small(x_dec: decimal.Decimal, d_int: int) -> decimal.Decimal:
    """Exact quotient x_dec // d_int (asserting zero remainder) via O(N) decimal chunking."""
    s = str(x_dec)
    rem = 0
    out: list[str] = []
    for idx in range(0, len(s), 9):
        chunk = s[idx : idx + 9]
        q_part, rem = divmod(rem * (10 ** len(chunk)) + int(chunk), d_int)
        out.append(f"{q_part:0{len(chunk)}d}")
    assert rem == 0
    return decimal.Decimal("".join(out).lstrip("0") or "0")


class DecMod:
    """Exact modular arithmetic modulo M = p^e using libmpdec NTT + verified Barrett."""

    def __init__(self, p: int, e: int) -> None:
        self.p = p
        self.e = e
        d_cls = decimal.Decimal
        self.M = DEC_CTX_EX.power(d_cls(p), e)
        self.K = self.M.adjusted() + 1
        assert 2 * self.K + 256 < DEC_PREC_MAX
        p2k = DEC_CTX_EX.power(d_cls(10), 2 * self.K)
        self.mu = DEC_CTX_FL.divmod(p2k, self.M)[0]
        chk = DEC_CTX_EX.multiply(self.mu, self.M)
        assert chk <= p2k < DEC_CTX_EX.add(chk, self.M)
        self.tenk_q, self.tenk_mod = self._barrett_divmod_lt2k(DEC_CTX_EX.power(d_cls(10), self.K))

    def _barrett_divmod_lt2k(self, x: decimal.Decimal) -> tuple[decimal.Decimal, decimal.Decimal]:
        d_cls = decimal.Decimal
        m_val = self.M
        k_digs = self.K
        if x < m_val:
            return d_cls(0), x
        q1 = DEC_CTX_FL.to_integral_value(DEC_CTX_FL.scaleb(x, -(k_digs - 1)))
        q2 = DEC_CTX_EX.multiply(q1, self.mu)
        q = DEC_CTX_FL.to_integral_value(DEC_CTX_FL.scaleb(q2, -(k_digs + 1)))
        r = DEC_CTX_EX.subtract(x, DEC_CTX_EX.multiply(q, m_val))
        while r >= m_val:
            r = DEC_CTX_EX.subtract(r, m_val)
            q = DEC_CTX_EX.add(q, d_cls(1))
        while r < 0:
            r = DEC_CTX_EX.add(r, m_val)
            q = DEC_CTX_EX.subtract(q, d_cls(1))
        return q, r

    def divmod(self, x: decimal.Decimal) -> tuple[decimal.Decimal, decimal.Decimal]:
        d_cls = decimal.Decimal
        if x < 0:
            raise ValueError("DecMod.divmod requires non-negative integer")
        if x < self.M:
            return d_cls(0), x
        if x.adjusted() + 1 <= 2 * self.K:
            return self._barrett_divmod_lt2k(x)
        hi = DEC_CTX_FL.to_integral_value(DEC_CTX_FL.scaleb(x, -self.K))
        lo = DEC_CTX_EX.subtract(x, DEC_CTX_EX.scaleb(hi, self.K))
        q_hi, r_hi = self.divmod(hi)
        q_lo, r_lo = self.divmod(DEC_CTX_EX.add(DEC_CTX_EX.multiply(r_hi, self.tenk_mod), lo))
        q_out = DEC_CTX_EX.add(
            DEC_CTX_EX.add(DEC_CTX_EX.scaleb(q_hi, self.K), DEC_CTX_EX.multiply(r_hi, self.tenk_q)),
            q_lo,
        )
        assert DEC_CTX_EX.add(DEC_CTX_EX.multiply(q_out, self.M), r_lo) == x
        return q_out, r_lo

    def mod(self, x: decimal.Decimal) -> decimal.Decimal:
        if x < 0:
            raise ValueError("DecMod.mod requires non-negative integer")
        if x < self.M:
            return x
        k_digs = self.K
        while x.adjusted() + 1 > 2 * k_digs:
            hi = DEC_CTX_FL.to_integral_value(DEC_CTX_FL.scaleb(x, -k_digs))
            lo = DEC_CTX_EX.subtract(x, DEC_CTX_EX.scaleb(hi, k_digs))
            r_hi = self.mod(hi)
            x = DEC_CTX_EX.add(DEC_CTX_EX.multiply(r_hi, self.tenk_mod), lo)
        return self._barrett_divmod_lt2k(x)[1]

    def mul(self, a: decimal.Decimal, b: decimal.Decimal) -> decimal.Decimal:
        return self.mod(DEC_CTX_EX.multiply(a, b))

    def _pow_core(self, base: decimal.Decimal, exp: int) -> decimal.Decimal:
        res = decimal.Decimal(1)
        e_rem = exp
        while e_rem:
            if e_rem & 1:
                res = self.mul(res, base)
            e_rem >>= 1
            if e_rem:
                base = self.mul(base, base)
        return res

    def pow(self, a: decimal.Decimal, exp: int) -> decimal.Decimal:
        d_cls = decimal.Decimal
        base = self.mod(a)
        if exp <= 0 or base == d_cls(1):
            return d_cls(1)
        if base == d_cls(0):
            return d_cls(0)
        if exp >= 2 and self.p >= 3 and dec_mod_small(base, 2) == 1:
            half_ma = dec_div_exact_small(DEC_CTX_EX.add(self.M, base), 2)
            return self.mul(self._pow_core(half_ma, exp), self._pow_core(d_cls(2), exp))
        return self._pow_core(base, exp)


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


def hensel_inv_dec(
    a_d: decimal.Decimal,
    dm: DecMod,
    a_mod_pe0: int,
    e0_val: int,
) -> decimal.Decimal:
    """Compute a_d^{-1} mod p^e using small Python-int Hensel base + <=4 DecMod steps."""
    p, e = dm.p, dm.e
    if e <= 50_000:
        return int_to_dec(hensel_inv_prime_power(int(str(a_d)), p, e))
    x = int_to_dec(hensel_inv_prime_power(a_mod_pe0, p, e0_val))
    d2 = decimal.Decimal(2)
    cur_e = e0_val
    while cur_e < e:
        ax = dm.mul(a_d, x)
        two_m_ax = DEC_CTX_EX.subtract(d2, ax)
        if two_m_ax < 0:
            two_m_ax = DEC_CTX_EX.add(two_m_ax, dm.M)
        x = dm.mul(x, two_m_ax)
        cur_e <<= 1
    assert dm.mul(a_d, x) == decimal.Decimal(1)
    return x


def build_garner_dec_plan(
    dm_list: list[DecMod],
    mod_check: int = MOD_CKSUM,
) -> dict[str, object]:
    """Precompute mixed-radix CRT inverses & cofactor inverses for a fixed modulus tuple."""
    dm_sorted = sorted(dm_list, key=lambda d: d.K)
    r = len(dm_sorted)
    inv_pp_list: list[decimal.Decimal] = []
    for i in range(r):
        dm_i = dm_sorted[i]
        pp = decimal.Decimal(1)
        for j in range(i):
            pp = dm_i.mul(pp, dm_i.mod(dm_sorted[j].M))
        e0 = (dm_i.e + 15) >> 4
        m0 = dm_i.p ** e0
        pp0 = 1
        for j in range(i):
            pp0 = (pp0 * pow(dm_sorted[j].p, dm_sorted[j].e, m0)) % m0
        inv_pp_list.append(hensel_inv_dec(pp, dm_i, pp0, e0))

    inv_cof_list: list[decimal.Decimal] = []
    for i in range(r):
        dm_i = dm_sorted[i]
        cof = decimal.Decimal(1)
        for j in range(r):
            if j != i:
                cof = dm_i.mul(cof, dm_i.mod(dm_sorted[j].M))
        e0 = (dm_i.e + 15) >> 4
        m0 = dm_i.p ** e0
        cof0 = 1
        for j in range(r):
            if j != i:
                cof0 = (cof0 * pow(dm_sorted[j].p, dm_sorted[j].e, m0)) % m0
        inv_cof_list.append(hensel_inv_dec(cof, dm_i, cof0, e0))

    mods_chk = [dec_mod_small(dm_i.M, mod_check) for dm_i in dm_sorted]
    return {
        "dm_sorted": dm_sorted,
        "inv_pp_list": inv_pp_list,
        "inv_cof_list": inv_cof_list,
        "mods_chk": mods_chk,
        "mod_check": mod_check,
    }


def garner_and_shifted_frac_dec(
    rem_by_p: dict[int, decimal.Decimal],
    plan: dict[str, object],
) -> tuple[int, int, int]:
    """Reconstruct q_0 mod mod_check and 1024-bit shifted-fraction bounds without forming T."""
    dm_sorted: list[DecMod] = plan["dm_sorted"]  # type: ignore[assignment]
    inv_pp_list: list[decimal.Decimal] = plan["inv_pp_list"]  # type: ignore[assignment]
    inv_cof_list: list[decimal.Decimal] = plan["inv_cof_list"]  # type: ignore[assignment]
    mods_chk: list[int] = plan["mods_chk"]  # type: ignore[assignment]
    mod_check: int = plan["mod_check"]  # type: ignore[assignment]
    r = len(dm_sorted)

    v_digits: list[decimal.Decimal] = []
    for i in range(r):
        dm_i = dm_sorted[i]
        rem_i = rem_by_p[dm_i.p]
        cur = decimal.Decimal(0)
        pp = decimal.Decimal(1)
        for j in range(i):
            cur = dm_i.mod(DEC_CTX_EX.add(cur, dm_i.mul(dm_i.mod(v_digits[j]), pp)))
            pp = dm_i.mul(pp, dm_i.mod(dm_sorted[j].M))
        diff = DEC_CTX_EX.subtract(rem_i, cur)
        if diff < 0:
            diff = DEC_CTX_EX.add(diff, dm_i.M)
        v_digits.append(dm_i.mul(diff, inv_pp_list[i]))

    x_mod = 0
    prod_mod = 1
    for i in range(r):
        vm = dec_mod_small(v_digits[i], mod_check)
        x_mod = (x_mod + vm * prod_mod) % mod_check
        prod_mod = (prod_mod * mods_chk[i]) % mod_check

    s_bits = 1024
    d_2s = dec_pow2(s_bits)
    sum_lo = 0
    for i in range(r):
        dm_i = dm_sorted[i]
        rem_i = rem_by_p[dm_i.p]
        c_i = dm_i.mul(rem_i, inv_cof_list[i])
        q_i, _ = dm_i.divmod(DEC_CTX_EX.multiply(c_i, d_2s))
        sum_lo += int(str(q_i))
    mask_s = (1 << s_bits) - 1
    frac_lo = sum_lo & mask_s
    frac_hi = frac_lo + r
    assert frac_lo > r and frac_hi < (1 << s_bits), (frac_lo, frac_hi)
    return x_mod, frac_lo, frac_hi


# ---------------------------------------------------------------------------
# 2. Graph Orbits & Bipartite 2D Kronecker DP (for 6,530-term n=11 profile)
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
        for _ in range(4):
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
            new_col = [mp[s] for s in sigs]
            if new_col == col:
                break
            col = new_col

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
                can, aut = canon_and_aut(n_cur, pm | (ext << base))
                if can not in nxt:
                    nxt[can] = fact_nc // aut
        cur_reps = nxt

    if max_edges is None:
        expected = {2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044}
        assert len(cur_reps) == expected[nv], (nv, len(cur_reps))
        assert sum(cur_reps.values()) == (1 << (nv * (nv - 1) // 2))
    return tuple(cur_reps.items())


def bip_dp_2var(u_disj: list[int], r_all_mask: int) -> dict[tuple[int, int], int]:
    """Exact bivariate polynomial sum_{U' subset U} x^{|U'|} y^{|free_R(U')|} via 2D bit-shift DP."""
    nu = len(u_disj)
    union_disj = 0
    for d in u_disj:
        union_disj |= d
    r_act_mask = r_all_mask & union_disj
    iso_r = (r_all_mask & ~r_act_mask).bit_count()

    if nu == 0 or r_act_mask == 0:
        return {(uc, iso_r): math.comb(nu, uc) for uc in range(nu + 1)}

    if nu <= 15:
        na_act = r_act_mask.bit_count()
        out: dict[tuple[int, int], int] = defaultdict(int)
        kill_dp = [0] * (1 << nu)
        for i in range(nu):
            bit = 1 << i
            dm = u_disj[i] & r_act_mask
            for m in range(bit):
                kill_dp[bit | m] = kill_dp[m] | dm
        for m in range(1 << nu):
            ha = iso_r + na_act - kill_dp[m].bit_count()
            out[(m.bit_count(), ha)] += 1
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

    na_act = r_act_mask.bit_count()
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
        out_full: dict[tuple[int, int], int] = defaultdict(int)
        for (uc, ha), c in raw_biv.items():
            for iu in range(iso_u + 1):
                out_full[(uc + iu, ha + iso_r)] += c * math.comb(iso_u, iu)
        return dict(out_full)
    return {(uc, ha + iso_r): c for (uc, ha), c in raw_biv.items()}


def build_n11_r2_ge2_profile() -> tuple[dict[tuple[int, int, int, int, int, int, int, int, int], int], dict[str, object]]:
    """Build exact 6,530-term n=11 profile for r_2 >= 3 (all b_3) and r_2 = 2 (b_3 >= 15)."""
    t0 = time.perf_counter()
    n = 11
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    l5 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 5)]
    prof: dict[tuple[int, int, int, int, int, int, int, int, int], int] = defaultdict(int)

    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    b5_tri = sum(1 for y in l5 if any((y & e) == e for e in p_tri))
    prof[(3, iso3_tri, 0, b4_tri, 0, b5_tri, 0, 210 - b5_tri, 0)] += math.comb(n, 3)

    orbs6 = generate_graph_orbits(6)
    orbs7 = generate_graph_orbits(7)
    orbs8_le13 = generate_graph_orbits(8, max_edges=13)
    assert len(orbs8_le13) == 5350
    all28 = (1 << 28) - 1

    for r2 in range(2, n):
        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        mult_p = n * math.comb(n - 1, r2)
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p = sum(1 for x in l4 if any((x & e) == e for e in p_es))
        b5_p = sum(1 for y in l5 if any((y & e) == e for e in p_es))
        r_sz = n - 1 - r2
        edges_r = [(i, j) for j in range(1, r_sz) for i in range(j)]
        edge_masks_r = [(1 << u) | (1 << v) for u, v in edges_r]
        r_subs = {s: [sum(1 << x for x in c) for c in itertools.combinations(range(r_sz), s)] for s in range(0, 5)}

        if r2 == 2:
            reps = tuple((all28 ^ gm, go) for gm, go in orbs8_le13)
        elif r_sz == 7:
            reps = orbs7
        elif r_sz == 6:
            reps = orbs6
        elif r_sz >= 1:
            reps = generate_graph_orbits(r_sz)
        else:
            reps = ((0, 1),)

        dp_cache: dict[tuple[tuple[int, ...], tuple[int, ...]], dict[tuple[int, int], int]] = {}

        def solve_a4_a5(a4_tup: tuple[int, ...], a5_tup: tuple[int, ...]) -> dict[tuple[int, int], int]:
            poly = dp_cache.get((a4_tup, a5_tup))
            if poly is not None:
                return poly
            na4, na5 = len(a4_tup), len(a5_tup)
            if na4 == 0:
                poly = {(0, na5): 1}
            elif na5 == 0:
                poly = {(uc, 0): math.comb(na4, uc) for uc in range(na4 + 1)}
            else:
                u_disj = [sum(1 << j for j, y in enumerate(a5_tup) if (x & y) == x) for x in a4_tup]
                poly = bip_dp_2var(u_disj, (1 << na5) - 1)
            dp_cache[(a4_tup, a5_tup)] = poly
            return poly

        for gmask, gorb in reps:
            g_cnt = gmask.bit_count()
            g_es = [edge_masks_r[i] for i in range(len(edges_r)) if (gmask >> i) & 1]
            ok_b3 = [bm for bm in r_subs[3 - r2] if all((bm & e) != 0 for e in g_es)] if (r2 <= 3 and r_sz >= 3 - r2) else []
            for b3_sub in range(1 << len(ok_b3)):
                b3_ms = [ok_b3[i] for i in range(len(ok_b3)) if (b3_sub >> i) & 1]
                b3_tot = g_cnt + len(b3_ms)
                if r2 == 2 and b3_tot < 15:
                    continue
                a4_all = r_subs[3] if r_sz >= 3 else []
                b4_all = r_subs[4 - r2] if (r2 <= 4 and r_sz >= 4 - r2) else []
                b4_3 = b4_p + sum(1 for x in a4_all if any((x & e) == e for e in g_es)) + sum(1 for x in b4_all if any((x & bm) == bm for bm in b3_ms))
                ra_a4 = [x for x in a4_all if not any((x & e) == e for e in g_es) and all((x & bm) != 0 for bm in b3_ms)]
                ra_b4 = [x for x in b4_all if not any((x & bm) == bm for bm in b3_ms) and all((x & e) != 0 for e in g_es)]

                a5_all = r_subs[4] if r_sz >= 4 else []
                b5_all = r_subs[5 - r2] if (r2 <= 5 and r_sz >= 5 - r2) else []
                b5_3 = b5_p + sum(1 for y in a5_all if any((y & e) == e for e in g_es)) + sum(1 for y in b5_all if any((y & bm) == bm for bm in b3_ms))
                ra_a5 = [y for y in a5_all if not any((y & e) == e for e in g_es) and all((y & bm) != 0 for bm in b3_ms)]
                ra_b5 = [y for y in b5_all if not any((y & bm) == bm for bm in b3_ms) and all((y & e) != 0 for e in g_es)]

                w_base = mult_p * gorb
                if r2 == 3 and b3_tot == 0:
                    for hmask, horb in orbs7:
                        h_es = [edge_masks_r[i] for i in range(21) if (hmask >> i) & 1]
                        a4_ok = tuple(x for x in ra_a4 if all((x & he) != 0 for he in h_es))
                        a5_ok = tuple(y for y in ra_a5 if all((y & he) != 0 for he in h_es))
                        poly = solve_a4_a5(a4_ok, a5_ok)
                        na5_ok = len(a5_ok)
                        fb5 = len(h_es)
                        e6_b = 210 - b5_3 - fb5 - na5_ok
                        assert e6_b >= 0
                        for (uc, ha), mc in poly.items():
                            prof[(r2, iso3_p, 0, b4_3, uc, b5_3 + (na5_ok - ha), fb5, e6_b, ha)] += w_base * horb * mc
                    v6 = 1 << 6
                    cov1 = 6
                    e6_masks = [(1 << u) | (1 << v) for v in range(1, 6) for u in range(v)]
                    for hmask, horb in orbs6:
                        h_es = [e6_masks[i] for i in range(15) if (hmask >> i) & 1]
                        a4_ok = tuple(x for x in ra_a4 if (x & v6) and all((x & he) != 0 for he in h_es))
                        a5_ok = tuple(y for y in ra_a5 if (y & v6) and all((y & he) != 0 for he in h_es))
                        poly = solve_a4_a5(a4_ok, a5_ok)
                        na5_ok = len(a5_ok)
                        fb5 = len(h_es)
                        e6_b = 210 - b5_3 - cov1 - fb5 - na5_ok
                        assert e6_b >= 0
                        for (uc, ha), mc in poly.items():
                            prof[(r2, iso3_p, 0, b4_3, 1 + uc, b5_3 + cov1 + (na5_ok - ha), fb5, e6_b, ha)] += w_base * 7 * horb * mc
                    for b4_m in range(1, 1 << 7):
                        if b4_m.bit_count() < 2:
                            continue
                        fb4_ms = [ra_b4[i] for i in range(7) if (b4_m >> i) & 1]
                        fb4 = len(fb4_ms)
                        cov_b5 = sum(1 for y in ra_b5 if any((y & x) == x for x in fb4_ms))
                        uncov_b5 = [y for y in ra_b5 if not any((y & x) == x for x in fb4_ms)]
                        a4_c = [x for x in ra_a4 if all((x & xb) != 0 for xb in fb4_ms)]
                        a5_c = [y for y in ra_a5 if all((y & xb) != 0 for xb in fb4_ms)]
                        sub_agg: dict[tuple[tuple[int, ...], tuple[int, ...], int], int] = defaultdict(int)
                        for b5_m in range(1 << len(uncov_b5)):
                            fb5_ms = [uncov_b5[i] for i in range(len(uncov_b5)) if (b5_m >> i) & 1]
                            a4_m = tuple(x for x in a4_c if all((x & yb) != 0 for yb in fb5_ms))
                            a5_m = tuple(y for y in a5_c if all((y & yb) != 0 for yb in fb5_ms))
                            sub_agg[(a4_m, a5_m, len(fb5_ms))] += 1
                        for (a4_m, a5_m, fb5), sm in sub_agg.items():
                            poly = solve_a4_a5(a4_m, a5_m)
                            na5_ok = len(a5_m)
                            e6_b = 210 - b5_3 - cov_b5 - fb5 - na5_ok
                            assert e6_b >= 0
                            for (uc, ha), mc in poly.items():
                                prof[(r2, iso3_p, 0, b4_3, fb4 + uc, b5_3 + cov_b5 + (na5_ok - ha), fb5, e6_b, ha)] += w_base * sm * mc
                    continue

                sub_agg2: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
                all_a4_m = (1 << len(ra_a4)) - 1
                all_a5_m = (1 << len(ra_a5)) - 1
                kill_a4_b4 = [sum(1 << i for i, x in enumerate(ra_a4) if (x & xb) == 0) for xb in ra_b4]
                kill_a5_b4 = [sum(1 << i for i, y in enumerate(ra_a5) if (y & xb) == 0) for xb in ra_b4]
                kill_a4_b5 = [sum(1 << i for i, x in enumerate(ra_a4) if (x & yb) == 0) for yb in ra_b5]
                kill_a5_b5 = [sum(1 << i for i, y in enumerate(ra_a5) if (y & yb) == 0) for yb in ra_b5]
                for b4_m in range(1 << len(ra_b4)):
                    fb4_ms = [ra_b4[i] for i in range(len(ra_b4)) if (b4_m >> i) & 1]
                    fb4 = len(fb4_ms)
                    ka4 = ka5 = 0
                    for i in range(len(ra_b4)):
                        if (b4_m >> i) & 1:
                            ka4 |= kill_a4_b4[i]
                            ka5 |= kill_a5_b4[i]
                    a4_cm = all_a4_m & ~ka4
                    a5_cm = all_a5_m & ~ka5
                    cov_b5 = sum(1 for y in ra_b5 if any((y & x) == x for x in fb4_ms))
                    uncov_idx = [i for i, y in enumerate(ra_b5) if not any((y & x) == x for x in fb4_ms)]
                    dp_b = {(a4_cm, a5_cm, 0): 1}
                    for ui in uncov_idx:
                        k4u, k5u = ~kill_a4_b5[ui], ~kill_a5_b5[ui]
                        nxt = dict(dp_b)
                        for (m4, m5, cnt), cval in dp_b.items():
                            nk = (m4 & k4u, m5 & k5u, cnt + 1)
                            nxt[nk] = nxt.get(nk, 0) + cval
                        dp_b = nxt
                    for (m4, m5, fb5), sm in dp_b.items():
                        sub_agg2[(fb4, cov_b5, fb5, m4, m5)] += sm

                for (fb4, cov_b5, fb5, m4, m5), sm in sub_agg2.items():
                    a4_ok = tuple(ra_a4[i] for i in range(len(ra_a4)) if (m4 >> i) & 1)
                    a5_ok = tuple(ra_a5[i] for i in range(len(ra_a5)) if (m5 >> i) & 1)
                    poly = solve_a4_a5(a4_ok, a5_ok)
                    na5_ok = m5.bit_count()
                    e6_b = 210 - b5_3 - cov_b5 - fb5 - na5_ok
                    assert e6_b >= 0
                    for (uc, ha), mc in poly.items():
                        prof[(r2, iso3_p, b3_tot, b4_3, fb4 + uc, b5_3 + cov_b5 + (na5_ok - ha), fb5, e6_b, ha)] += w_base * sm * mc

    assert len(prof) == 6530, f"Expected 6,530-term n=11 profile, got {len(prof)}"
    tot_mult = sum(prof.values()) % MOD_CKSUM
    meta = {
        "build_sec": round(time.perf_counter() - t0, 3),
        "unique_terms": len(prof),
        "total_multiplicity_mod_1e9p7": tot_mult,
        "r2_eq_2_min_b3_included": 15,
    }
    return dict(prof), meta


# ---------------------------------------------------------------------------
# 3. Structural Verification: r_2=1 Closed C, h>=4 Vanishing, Cross-Checks
# ---------------------------------------------------------------------------


def kk_clique_upper(m: int, j: int) -> int:
    """Kruskal-Katona upper bound K_j(m) on j-cliques in a graph with m edges."""
    x = 0
    while math.comb(x + 1, 2) <= m:
        x += 1
    y = m - math.comb(x, 2)
    return math.comb(x, j) + (math.comb(y, j - 1) if j >= 1 else 0)


def verify_structural_and_valuation_gates() -> dict[str, object]:
    """Verify K_9 cross-bound, h<=3 C across all 9 graph types, h>=4 valuations, and tight bound."""
    t0 = time.perf_counter()
    k = 5
    a = [1, 1] + [a_block(k, m) for m in range(2, 9)]

    # 1. Pure-integer tight bound justification: prod_{s=2}^5 (1 + w_s / a_{11-s})^{C(11,s)} < 2
    assert a[6] > a[5] ** 2
    assert (a[2] - 1) << 11 < a[8]
    assert (a[3] - 1) << 11 < a[8]
    assert (a[4] - 1) << 11 < a[7]
    assert (a[5] - 1) << 11 < a[6]
    assert ((1 << 11) + 1) ** 1012 < (1 << (11 * 1012 + 1))

    # 2. Exhaustive K_9 cross-intersecting max sum == 16 (< 36)
    edges_k9 = [(1 << u) | (1 << v) for u, v in itertools.combinations(range(9), 2)]
    hit01 = [e for e in edges_k9 if (e & 3) != 0]
    max_k9_cross = 0
    for sub in range(1, 1 << 15):
        g1 = [hit01[i] for i in range(15) if (sub >> i) & 1]
        g0 = [e for e in edges_k9 if all((e & e1) != 0 for e1 in g1)]
        if g0 and len(g0) + len(g1) > max_k9_cross:
            max_k9_cross = len(g0) + len(g1)
    assert max_k9_cross == 16

    # 3. Direct check of all 9 isomorphism classes of h<=3 missing-edge graphs on [11]
    n = 11
    full = (1 << n) - 1
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)]
    l5 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 5)]
    l6 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 6)]
    l7 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 7)]
    l8 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 8)]

    all_e = [(u, v) for u, v in itertools.combinations(range(2, 11), 2)]
    h_le3_types = [
        ("empty_h0", []),
        ("edge_h1", [(2, 3)]),
        ("2K2_h2", [(2, 3), (4, 5)]),
        ("P3_h2", [(2, 3), (2, 4)]),
        ("3K2_h3", [(2, 3), (4, 5), (6, 7)]),
        ("P3+K2_h3", [(2, 3), (2, 4), (5, 6)]),
        ("P4_h3", [(2, 3), (3, 4), (4, 5)]),
        ("K13_h3", [(2, 3), (2, 4), (2, 5)]),
        ("K3_h3", [(2, 3), (2, 4), (3, 4)]),
    ]
    for gname, miss in h_le3_types:
        miss_m = [(1 << u) | (1 << v) for u, v in miss]
        e0 = [(1 << u) | (1 << v) for u, v in all_e if ((1 << u) | (1 << v)) not in miss_m]
        f23 = [3] + [1 | em for em in e0]

        def check_layer(ls_lo: list[int], ls_hi: list[int]) -> tuple[int, int, int]:
            lo_ok = {s for s in ls_lo if s not in f23 and all((s & f) != 0 for f in f23)}
            hi_ok = {s for s in ls_hi if all((s & f) != 0 for f in f23)}
            forced_lo = sum(1 for s in lo_ok if (full ^ s) not in hi_ok)
            forced_hi = sum(1 for s in hi_ok if (full ^ s) not in lo_ok and (full ^ s) not in f23)
            opt_pairs = sum(1 for s in lo_ok if (full ^ s) in hi_ok)
            return forced_lo, forced_hi, opt_pairs

        r8 = check_layer(l3, l8)
        r7 = check_layer(l4, l7)
        r6 = check_layer(l5, l6)
        assert r8 == (9, 120, len(miss)), (gname, r8)
        assert r6 == (210, 252, 0), (gname, r6)
        if gname == "K3_h3":
            assert r7 == (119, 210, 1), (gname, r7)
        else:
            assert r7 == (120, 210, 0), (gname, r7)

    # 4. Direct brute-force cross-check of n=11 R-formula on small/dense (r2, F_3) configs
    rng = random.Random(77)
    a_t = [1, 1] + [rng.randrange(2, 20) for _ in range(8)]
    g11 = (a_t[9] ** 45) * (a_t[8] ** 120) * (a_t[7] ** 210) * (a_t[6] ** 252)
    l9 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 9)]
    for r2, g_r, b3_r in [
        (6, [3], []),
        (5, [3, 5, 6, 9, 12], []),
        (5, [], []),
        (3, [], [0]),
    ]:
        f2 = [1 | (1 << u) for u in range(1, r2 + 1)]
        r_sz = n - 1 - r2

        def map_r(m: int, rsz: int = r_sz, r2v: int = r2) -> int:
            out = 0
            for i in range(rsz):
                if (m >> i) & 1:
                    out |= 1 << (r2v + 1 + i)
            return out

        l_m = sum(1 << u for u in range(1, r2 + 1))
        f3 = [1 | map_r(e) for e in g_r] + [l_m | map_r(b) for b in b3_r]
        f23 = f2 + f3
        free9 = [s for s in l9 if all((s & t) != 0 for t in f23)]
        free8 = [s for s in l8 if all((s & t) != 0 for t in f23)]
        b3_s = [s for s in l3 if any((s & t) == t for t in f2)]
        b4_s = [s for s in l4 if any((s & t) == t for t in f23)]
        ra4_s = [s for s in l4 if s not in b4_s and all((s & t) != 0 for t in f23)]
        b5_s = [s for s in l5 if any((s & t) == t for t in f23)]
        ra5_s = [s for s in l5 if s not in b5_s and all((s & t) != 0 for t in f23)]
        c6_s = [s for s in l6 if all((s & t) != 0 for t in f23)]
        c7_s = [s for s in l7 if all((s & t) != 0 for t in f23)]
        all_c6 = (1 << len(c6_s)) - 1
        k6_4 = [sum(1 << j for j, z in enumerate(c6_s) if (z & x) == 0) for x in ra4_s]
        k6_5 = {y: sum(1 << j for j, z in enumerate(c6_s) if (z & y) == 0) for y in ra5_s}
        v_brute = 0
        for m4 in range(1 << len(ra4_s)):
            f4 = [ra4_s[i] for i in range(len(ra4_s)) if (m4 >> i) & 1]
            if not all(f4[i] & f4[j] for i in range(len(f4)) for j in range(i + 1, len(f4))):
                continue
            f4_set = set(f4)
            ok7 = sum(1 for s in c7_s if (full ^ s) not in f4_set)
            m6_4 = 0
            for i in range(len(ra4_s)):
                if (m4 >> i) & 1:
                    m6_4 |= k6_4[i]
            ra5_ok = [y for y in ra5_s if all((y & x) != 0 for x in f4)]
            for m5 in range(1 << len(ra5_ok)):
                f5 = [ra5_ok[i] for i in range(len(ra5_ok)) if (m5 >> i) & 1]
                if not all(f5[i] & f5[j] for i in range(len(f5)) for j in range(i + 1, len(f5))):
                    continue
                m6 = m6_4
                for y in f5:
                    m6 |= k6_5[y]
                ok6 = (all_c6 & ~m6).bit_count()
                w = ((a_t[2] - 1) ** len(f2)) * (a_t[3] ** len(b3_s)) * ((a_t[3] - 1) ** len(f3))
                w *= (a_t[4] ** len(b4_s)) * ((a_t[4] - 1) ** len(f4)) * (a_t[5] ** len(b5_s)) * ((a_t[5] - 1) ** len(f5))
                w *= (a_t[6] ** ok6) * (a_t[7] ** ok7) * (a_t[8] ** len(free8)) * (a_t[9] ** len(free9))
                v_brute += w

        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p = sum(1 for x in l4 if any((x & e) == e for e in p_es))
        b5_p = sum(1 for y in l5 if any((y & e) == e for e in p_es))
        r_subs = {s: [sum(1 << x for x in c) for c in itertools.combinations(range(r_sz), s)] for s in range(0, 5)}
        a4_all = r_subs[3] if r_sz >= 3 else []
        b4_all = r_subs[4 - r2] if (r2 <= 4 and r_sz >= 4 - r2) else []
        b4_3 = b4_p + sum(1 for x in a4_all if any((x & e) == e for e in g_r)) + sum(1 for x in b4_all if any((x & bm) == bm for bm in b3_r))
        ra_a4 = [x for x in a4_all if not any((x & e) == e for e in g_r) and all((x & bm) != 0 for bm in b3_r)]
        ra_b4 = [x for x in b4_all if not any((x & bm) == bm for bm in b3_r) and all((x & e) != 0 for e in g_r)]
        a5_all = r_subs[4] if r_sz >= 4 else []
        b5_all = r_subs[5 - r2] if (r2 <= 5 and r_sz >= 5 - r2) else []
        b5_3 = b5_p + sum(1 for y in a5_all if any((y & e) == e for e in g_r)) + sum(1 for y in b5_all if any((y & bm) == bm for bm in b3_r))
        ra_a5 = [y for y in a5_all if not any((y & e) == e for e in g_r) and all((y & bm) != 0 for bm in b3_r)]
        ra_b5 = [y for y in b5_all if not any((y & bm) == bm for bm in b3_r) and all((y & e) != 0 for e in g_r)]
        v_fast = 0
        for b4_m in range(1 << len(ra_b4)):
            fb4_ms = [ra_b4[i] for i in range(len(ra_b4)) if (b4_m >> i) & 1]
            fb4 = len(fb4_ms)
            cov_b5 = sum(1 for y in ra_b5 if any((y & x) == x for x in fb4_ms))
            uncov_b5 = [y for y in ra_b5 if not any((y & x) == x for x in fb4_ms)]
            a4_c = [x for x in ra_a4 if all((x & xb) != 0 for xb in fb4_ms)]
            a5_c = [y for y in ra_a5 if all((y & xb) != 0 for xb in fb4_ms)]
            for b5_m in range(1 << len(uncov_b5)):
                fb5_ms = [uncov_b5[i] for i in range(len(uncov_b5)) if (b5_m >> i) & 1]
                fb5 = len(fb5_ms)
                a4_ok = [x for x in a4_c if all((x & yb) != 0 for yb in fb5_ms)]
                a5_ok = [y for y in a5_c if all((y & yb) != 0 for yb in fb5_ms)]
                na5_ok = len(a5_ok)
                u_disj = [sum(1 << j for j, y in enumerate(a5_ok) if (x & y) == x) for x in a4_ok]
                poly = bip_dp_2var(u_disj, (1 << na5_ok) - 1) if a4_ok else {(0, na5_ok): 1}
                e6_b = 210 - b5_3 - cov_b5 - fb5 - na5_ok
                for (uc, ha), mc in poly.items():
                    b3_tot = len(g_r) + len(b3_r)
                    term = mc * ((a_t[2] - 1) ** r2) * (a_t[9] ** (10 - r2)) * (a_t[3] ** iso3_p) * ((a_t[3] - 1) ** b3_tot) * (a_t[8] ** (45 - iso3_p - b3_tot))
                    term *= (a_t[4] ** b4_3) * ((a_t[4] - 1) ** (fb4 + uc)) * (a_t[7] ** (120 - b4_3 - fb4 - uc))
                    term *= (a_t[5] ** (b5_3 + cov_b5 + (na5_ok - ha))) * ((a_t[5] - 1) ** fb5) * (a_t[6] ** e6_b) * ((a_t[6] + a_t[5] - 1) ** ha)
                    v_fast += term * g11
        assert v_brute == v_fast

    # 5. Rigorous valuation checks for omitted sectors mod T_2 (and hence T_1)
    v = {m: a_block_prime_powers(k, m) for m in range(3, 11)}
    h4_min: dict[int, int] = {}
    for p, ep in T2_EXPS.items():
        assert 10 * v[9][p] >= ep
        assert 8 * v[9][p] + 14 * v[8][p] >= ep
        assert 9 * v[9][p] + 20 * v[8][p] >= ep  # two-sided r_2=1 (|E_0|+|E_1|<=16 => e_8>=20)
        assert 9 * v[9][p] + 10 * v[8][p] >= ep  # one-sided r_2=1 with h >= 10 missing edges
        min_h4_9 = min(
            9 * v[9][p] + h * v[8][p] + 9 * v[3].get(p, 0) + (120 - kk_clique_upper(h, 3)) * v[4].get(p, 0) + (210 - kk_clique_upper(h, 4)) * v[5].get(p, 0)
            for h in range(4, 10)
        )
        val_h4 = 9 * v[9][p] + 4 * v[8][p] + 9 * v[3].get(p, 0) + 119 * v[4].get(p, 0) + 210 * v[5].get(p, 0)
        assert min_h4_9 == val_h4 == EXPECTED_4EDGE_MIN_VALS[p]
        assert min_h4_9 >= ep
        h4_min[p] = val_h4

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "tight_bound_2W0_verified": True,
        "k9_max_nonempty_cross_sum": max_k9_cross,
        "r2_eq1_h_le3_all_9_graph_types_verified": True,
        "n11_r_formula_bruteforce_4_configs_match": True,
        "r2_eq1_h_ge4_min_valuations": h4_min,
        "all_omitted_sectors_vanish_mod_T2": True,
    }


# ---------------------------------------------------------------------------
# 4. Dual-Modulus Proof Engine for D_{11}(5) not in Z
# ---------------------------------------------------------------------------


def prove_d11_5(prof: dict[tuple[int, int, int, int, int, int, int, int, int], int]) -> dict[str, object]:
    """Prove D_{11}(5) not in Z via independent evaluation at T_1 and T_2 without materializing m >= 9."""
    t0 = time.perf_counter()
    k = 5
    d_cls = decimal.Decimal
    a = [1, 1] + [a_block(k, m) for m in range(2, 9)]  # m <= 8 strictly
    w2, w3, w4, w5 = a[2] - 1, a[3] - 1, a[4] - 1, a[5] - 1
    t6 = a[6] + w5

    pe10 = a_block_prime_powers(k, 10)
    pe9 = a_block_prime_powers(k, 9)
    pe8 = a_block_prime_powers(k, 8)
    pe7 = a_block_prime_powers(k, 7)
    pe6 = a_block_prime_powers(k, 6)

    # Verify gcd(M(11, 5), 22) == 11 without materializing A(5, 10)
    assert pe10[11] > 0 and a_block_mod_guarded(k, 10, 22) == 11
    pe_b = dict(pe10)
    pe_b[11] -= 1  # B = A(5, 10) / 11

    # Pure-integer bit bounds for M'(11, 5), q_max_loose (1012), q_max_tight (2*W0), T_1, T_2
    a10_lo, a10_hi = pe_log2_bounds(pe10)
    a9_lo, a9_hi = pe_log2_bounds(pe9)
    a8_lo, a8_hi = pe_log2_bounds(pe8)
    a7_lo, a7_hi = pe_log2_bounds(pe7)
    a6_lo, a6_hi = pe_log2_bounds(pe6)
    gl, gh = int_log2_bounds(11)
    mp_lo = a10_lo - gh
    mp_hi = a10_hi - gl + 1  # absorbs +22/11 = +2 << 2^{-1,000,000} * A(5,10)
    u_loose_hi = 1012 * D_LOG + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi
    u_tight_hi = 1 * D_LOG + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi
    qmax_loose_bits = (u_loose_hi - mp_lo) // D_LOG + 1
    qmax_tight_bits = (u_tight_hi - mp_lo) // D_LOG + 1

    floor_log2_a9_lb = floor_log2_a_block_lb(k, 9)
    floor_log2_a10_lb = floor_log2_a_block_lb(k, 10)
    assert floor_log2_a9_lb == a_block_log2(k, 9)
    assert floor_log2_a10_lb == a_block_log2(k, 10)

    def exact_pows(base: int, lim: int) -> list[int]:
        arr = [1] * (lim + 1)
        for i in range(1, lim + 1):
            arr[i] = arr[i - 1] * base
        return arr

    # Collapse 6,530-term profile into (e9, e8, e7, e6_b, ha) once for k = 5
    t_prof = time.perf_counter()
    pw2 = exact_pows(w2, 10)
    pa3 = exact_pows(a[3], 45)
    pw3 = exact_pows(w3, 28)
    pa4 = exact_pows(a[4], 120)
    pw4 = exact_pows(w4, 35)
    pa5 = exact_pows(a[5], 210)
    pw5 = exact_pows(w5, 21)

    grp5: dict[tuple[int, int, int, int, int, int, int], int] = defaultdict(int)
    for (r2, iso3, b3, b4_3, f4, e_a5, fb5_u, e6_b, ha), mult in prof.items():
        sm = mult * pw2[r2] * pa3[iso3] * pw3[b3] * pa4[b4_3] * pw4[f4]
        grp5[(10 - r2, 45 - iso3 - b3, 120 - b4_3 - f4, e6_b, ha, e_a5, fb5_u)] += sm

    p5_cache: dict[tuple[int, int], int] = {}
    collapsed: dict[tuple[int, int, int, int, int], int] = defaultdict(int)
    for (e9, e8, e7, e6_b, ha, e_a5, fb5_u), sm in grp5.items():
        k5 = (e_a5, fb5_u)
        p5_val = p5_cache.get(k5)
        if p5_val is None:
            p5_val = pa5[e_a5] * pw5[fb5_u]
            p5_cache[k5] = p5_val
        collapsed[(e9, e8, e7, e6_b, ha)] += sm * p5_val

    temp_98: dict[tuple[int, int], dict[int, dict[int, list[tuple[int, int]]]]] = defaultdict(
        lambda: defaultdict(lambda: defaultdict(list))
    )
    for (e9, e8, e7, e6_b, ha), sv in collapsed.items():
        if sv:
            temp_98[(e9, e8)][e7][e6_b].append((ha, sv))
    by_98_e6 = {k98: {e7_v: dict(e6_m) for e7_v, e6_m in ne7.items()} for k98, ne7 in temp_98.items()}

    pt6_i = exact_pows(t6, 35)
    pa6_i = exact_pows(a[6], 210)
    pa7_i = exact_pows(a[7], 120)

    def eval_sum7_horner(e6_map: dict[int, list[tuple[int, int]]], e6_max_inc: int = 999) -> int:
        es = sorted(e6 for e6 in e6_map if e6 <= e6_max_inc)
        if not es:
            return 0
        acc = 0
        prev_e = es[-1]
        for idx in range(len(es) - 1, -1, -1):
            ce = es[idx]
            if idx < len(es) - 1:
                acc *= pa6_i[prev_e - ce]
                prev_e = ce
            ha_list = sorted(e6_map[ce])
            acc_h = 0
            ph = ha_list[-1][0]
            for j in range(len(ha_list) - 1, -1, -1):
                hj, svj = ha_list[j]
                if j < len(ha_list) - 1:
                    acc_h *= pt6_i[ph - hj]
                    ph = hj
                acc_h += svj
            acc += acc_h * pt6_i[ha_list[0][0]]
        return acc * pa6_i[es[0]]

    full_sum7 = {
        k98: {e7_v: eval_sum7_horner(m6) for e7_v, m6 in ne7.items()}
        for k98, ne7 in by_98_e6.items()
    }
    full_sum8: dict[tuple[int, int], int] = {}
    for k98, s7map in full_sum7.items():
        e7s = sorted(s7map)
        acc8 = 0
        pe7_prev = e7s[-1]
        for j in range(len(e7s) - 1, -1, -1):
            ce = e7s[j]
            if j < len(e7s) - 1:
                acc8 *= pa7_i[pe7_prev - ce]
                pe7_prev = ce
            acc8 += s7map[ce]
        full_sum8[k98] = acc8 * pa7_i[e7s[0]]

    full_sum8_dec: dict[tuple[int, int], decimal.Decimal] = {}

    def get_full_s8_dec(k98: tuple[int, int], val_i: int) -> decimal.Decimal:
        res_d = full_sum8_dec.get(k98)
        if res_d is None:
            res_d = int_to_dec(val_i)
            full_sum8_dec[k98] = res_d
        return res_d

    a8_d_full = int_to_dec(a[8])
    dact_d_full = int_to_dec((a[2] ** 10) * (a[3] ** 45) * pa4[120] * pa5[210])

    # Closed h <= 3 r_2 = 1 polynomial C = a_9^9 * C_small (m <= 8 strictly for C_small!)
    sum_c_poly = (
        pa4[120]
        * sum(math.comb(36, h) * (w3 ** (36 - h)) * (a[8] ** h) for h in range(4))
        + 84 * (w3 ** 33) * (a[8] ** 3) * pa4[119] * (a[7] - 1)
    )
    c_small_full = 110 * w2 * (a[3] ** 9) * pa5[210] * sum_c_poly
    c_small_d_full = int_to_dec(c_small_full)
    collapse_sec = round(time.perf_counter() - t_prof, 3)

    dm_cache: dict[tuple[int, int], DecMod] = {}

    def get_dm(p: int, e_exp: int) -> DecMod:
        key = (p, e_exp)
        dm_obj = dm_cache.get(key)
        if dm_obj is None:
            dm_obj = DecMod(p, e_exp)
            dm_cache[key] = dm_obj
        return dm_obj

    def assert_strict_non_mat(m: int, p: int, e_sub: int) -> None:
        """Strictly assert mod.bit_length() < floor(log2 A(5, m)) for every m >= 9 modular reduction."""
        assert m >= 9
        _, mod_hi = pe_log2_bounds({p: e_sub})
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        lb_m = a_lb // D_LOG
        assert mod_hi // D_LOG + 1 < lb_m
        mod_int = p ** e_sub
        assert mod_int.bit_length() <= lb_m - 1

    def unit_pow_mod_sub_dec(pe_unit: dict[int, int], m: int, p: int, e_sub: int, power: int) -> decimal.Decimal:
        """Compute ((prod_{q!=p} q^{pe_unit[q]})^power) mod p^{e_sub}, asserting p^{e_sub} < A(5, m)."""
        assert_strict_non_mat(m, p, e_sub)
        dm_sub = get_dm(p, e_sub)
        u_d = d_cls(1)
        for q, vq in sorted(pe_unit.items()):
            if q != p and vq:
                u_d = dm_sub.mul(u_d, dm_sub.pow(d_cls(q), vq))
        return dm_sub.pow(u_d, power) if power != 1 else u_d

    # Cache individual single-prime power Decimals q^{v_q(a_9)} (< 789K bits << 1.79M bits)
    q9_dec_cache = {q: DEC_CTX_EX.power(d_cls(q), vq) for q, vq in pe9.items() if vq}

    def eval_channels_and_crt(pe_target: dict[int, int], label: str) -> dict[str, object]:
        t_ev = time.perf_counter()
        primes_ch = (3, 5, 7, 11)
        res_by_p: dict[int, decimal.Decimal] = {}
        r2_ge2_by_p: dict[int, int] = {}
        r2_eq1_by_p: dict[int, int] = {}
        net_by_p: dict[int, int] = {}
        q_by_p: dict[int, int] = {}
        geo_degs: dict[int, int] = {}

        for p in primes_ch:
            e_ev = pe_target[p]
            v9 = pe9[p]
            v8 = pe8[p]
            v7 = pe7[p]
            v6 = pe6[p]
            assert 10 * v9 >= e_ev
            assert 8 * v9 + 14 * v8 >= e_ev
            assert 9 * v9 < e_ev

            dm = get_dm(p, e_ev)
            log2_p = math.log2(p)

            by_e9: dict[int, list[tuple[int, decimal.Decimal]]] = defaultdict(list)
            for (e9, e8), ne7 in by_98_e6.items():
                v98 = e9 * v9 + e8 * v8
                if v98 >= e_ev:
                    continue
                e_rem98 = e_ev - v98
                any_trunc = False
                for e7_v, m6 in ne7.items():
                    v987 = v98 + e7_v * v7
                    if v987 >= e_ev or (v6 > 0 and v987 + max(m6) * v6 >= e_ev):
                        any_trunc = True
                        break
                if not any_trunc:
                    s8_i = full_sum8[(e9, e8)]
                    if e_rem98 * log2_p <= 250_000:
                        s8_r = s8_i % (p ** e_rem98)
                        s8_d = int_to_dec(s8_r) if s8_r else d_cls(0)
                    else:
                        s8_d = get_full_s8_dec((e9, e8), s8_i)
                else:
                    sum_8 = 0
                    for e7_v, m6 in ne7.items():
                        v987 = v98 + e7_v * v7
                        if v987 >= e_ev:
                            continue
                        max_e6_ok = (e_ev - v987 - 1) // v6 if v6 else 999
                        if max_e6_ok >= max(m6):
                            s7 = full_sum7[(e9, e8)][e7_v]
                        else:
                            s7 = eval_sum7_horner(m6, max_e6_ok)
                        if s7:
                            sum_8 += s7 * pa7_i[e7_v]
                    if e_rem98 * log2_p <= 250_000:
                        sum_8 %= p ** e_rem98
                    s8_d = int_to_dec(sum_8) if sum_8 else d_cls(0)
                if s8_d:
                    by_e9[e9].append((e8, s8_d))

            # Evaluate e9 == 8 (r_2 = 2) strictly inside reduced modulus p^{e_ev - 8*v9} (< A(5, 9))
            def eval_e8_horner(d_loc: DecMod, e8_list: list[tuple[int, decimal.Decimal]]) -> decimal.Decimal:
                a8_l = d_loc.mod(a8_d_full)
                e8_sums = {e8: d_loc.mod(s8d) for e8, s8d in e8_list}
                cur_e = max(e8_sums)
                acc_e = e8_sums[cur_e]
                thresh = 2 * d_loc.K - 75_000
                for nxt_e in range(cur_e - 1, -1, -1):
                    acc_e = DEC_CTX_EX.multiply(acc_e, a8_l)
                    if acc_e.adjusted() + 1 > thresh:
                        acc_e = d_loc.mod(acc_e)
                    if nxt_e in e8_sums:
                        acc_e = DEC_CTX_EX.add(acc_e, e8_sums[nxt_e])
                return d_loc.mod(acc_e)

            tot_ge2 = d_cls(0)
            if 8 in by_e9:
                e_sub8 = e_ev - 8 * v9
                dm8 = get_dm(p, e_sub8)
                s_e8 = eval_e8_horner(dm8, by_e9[8])
                if s_e8:
                    u9_8 = unit_pow_mod_sub_dec(pe9, 9, p, e_sub8, 8)
                    s_e8 = dm8.mul(s_e8, u9_8)
                    tot_ge2 = DEC_CTX_EX.multiply(s_e8, DEC_CTX_EX.power(d_cls(p), 8 * v9))

            # Evaluate e9 <= 7 via Horner multiplying the weighted accumulator by each prime factor q^{v_q}
            # (never assembling isolated u_9 or a_9 modulo p^{e_ev} >= A(5, 9))
            e9_lo_sums: dict[int, decimal.Decimal] = {}
            for e9, e8_list in sorted(by_e9.items()):
                if e9 <= 7:
                    s_e9 = eval_e8_horner(dm, e8_list)
                    if s_e9:
                        e9_lo_sums[e9] = s_e9

            if e9_lo_sums:
                max_lo = max(e9_lo_sums)
                acc_lo = e9_lo_sums[max_lo]
                p_v9_d = dm.mod(DEC_CTX_EX.power(d_cls(p), v9))
                q_factors = [dm.mod(q9_dec_cache[q]) for q in sorted(pe9) if q != p and pe9[q] > 0]
                for nxt_9 in range(max_lo - 1, -1, -1):
                    acc_lo = dm.mul(acc_lo, p_v9_d)
                    for qf in q_factors:
                        acc_lo = dm.mul(acc_lo, qf)
                    if nxt_9 in e9_lo_sums:
                        acc_lo = DEC_CTX_EX.add(acc_lo, e9_lo_sums[nxt_9])
                        if acc_lo >= dm.M:
                            acc_lo = DEC_CTX_EX.subtract(acc_lo, dm.M)
                tot_ge2 = dm.mod(DEC_CTX_EX.add(tot_ge2, acc_lo))

            # Evaluate closed r_2 = 1 term C = a_9^9 * C_small strictly mod p^{e_ev - 9*v9} (< A(5, 9))
            e_sub9 = e_ev - 9 * v9
            dm9 = get_dm(p, e_sub9)
            c_sub = dm9.mod(c_small_d_full)
            u9_9 = unit_pow_mod_sub_dec(pe9, 9, p, e_sub9, 9)
            c_sub = dm9.mul(c_sub, u9_9)
            c_term_p = DEC_CTX_EX.multiply(c_sub, DEC_CTX_EX.power(d_cls(p), 9 * v9))
            assert c_term_p < dm.M

            tot = dm.mod(DEC_CTX_EX.add(tot_ge2, c_term_p))
            d_act_p = dm.mod(dact_d_full)
            net_p = DEC_CTX_EX.subtract(tot, d_act_p)
            if net_p < 0:
                net_p = DEC_CTX_EX.add(net_p, dm.M)

            # Invert M'(11, 5) = 2 + B via finite geometric series in -B/2 without materializing A(5, 10)
            v_b = pe_b[p]
            deg = (e_ev - 1) // v_b
            assert (deg + 1) * v_b >= e_ev and deg == EXPECTED_GEO_DEGREES[p]
            geo_degs[p] = deg

            inv2_dm = dec_div_exact_small(DEC_CTX_EX.add(dm.M, d_cls(1)), 2)
            assert dm.mul(d_cls(2), inv2_dm) == d_cls(1)
            q_p = dm.mul(net_p, inv2_dm)

            for j_deg in range(1, deg + 1):
                e_sub_b = e_ev - j_deg * v_b
                assert e_sub_b > 0
                dm_b = get_dm(p, e_sub_b)
                inv2_sub = dec_div_exact_small(DEC_CTX_EX.add(dm_b.M, d_cls(1)), 2)
                ub_j = unit_pow_mod_sub_dec(pe_b, 10, p, e_sub_b, j_deg)
                term_b = dm_b.mul(dm_b.mod(net_p), ub_j)
                term_b = dm_b.mul(term_b, dm_b.pow(inv2_sub, j_deg + 1))
                term_full = DEC_CTX_EX.multiply(term_b, DEC_CTX_EX.power(d_cls(p), j_deg * v_b))
                assert term_full < dm.M
                if j_deg % 2 == 1:
                    q_p = DEC_CTX_EX.subtract(q_p, term_full)
                    if q_p < 0:
                        q_p = DEC_CTX_EX.add(q_p, dm.M)
                else:
                    q_p = DEC_CTX_EX.add(q_p, term_full)
                    if q_p >= dm.M:
                        q_p = DEC_CTX_EX.subtract(q_p, dm.M)

            # Full-precision check (2 + B) * q_p == net_p (mod p^{e_ev}) without materializing A(5, 10)
            lhs_chk = dm.mod(DEC_CTX_EX.multiply(d_cls(2), q_p))
            if deg >= 1:
                dm_b1 = get_dm(p, e_ev - v_b)
                ub_1 = unit_pow_mod_sub_dec(pe_b, 10, p, e_ev - v_b, 1)
                bq_sub = dm_b1.mul(dm_b1.mod(q_p), ub_1)
                bq_full = DEC_CTX_EX.multiply(bq_sub, DEC_CTX_EX.power(d_cls(p), v_b))
                lhs_chk = dm.mod(DEC_CTX_EX.add(lhs_chk, bq_full))
            assert lhs_chk == net_p, f"Geometric-series inversion self-check failed at p={p}"

            res_by_p[p] = q_p
            r2_ge2_by_p[p] = dec_mod_small(tot_ge2, MOD_CKSUM)
            r2_eq1_by_p[p] = dec_mod_small(c_term_p, MOD_CKSUM)
            net_by_p[p] = dec_mod_small(net_p, MOD_CKSUM)
            q_by_p[p] = dec_mod_small(q_p, MOD_CKSUM)

        plan = build_garner_dec_plan([get_dm(p, pe_target[p]) for p in primes_ch])
        q_mod, flo, fhi = garner_and_shifted_frac_dec(res_by_p, plan)
        t_lo, _ = pe_log2_bounds(pe_target)
        t_bits_lo = t_lo // D_LOG
        q_bits_lo = t_bits_lo + (flo.bit_length() - 1) - 1024
        return {
            "label": label,
            "elapsed_sec": round(time.perf_counter() - t_ev, 3),
            "prime_powers": pe_target,
            "geometric_series_degrees": geo_degs,
            "modulus_bits_lower": t_bits_lo,
            "q0_bits_lower": q_bits_lo,
            "margin_over_qmax_loose_bits": q_bits_lo - qmax_loose_bits,
            "margin_over_qmax_tight_bits": q_bits_lo - qmax_tight_bits,
            "q0_gt_qmax_loose": q_bits_lo > qmax_loose_bits,
            "q0_gt_qmax_tight": q_bits_lo > qmax_tight_bits,
            "q0_mod_1e9p7": q_mod,
            "shifted_frac_1024_bounds": [flo, fhi],
            "channel_r2_ge2_mod_1e9p7": r2_ge2_by_p,
            "channel_r2_eq1_C_mod_1e9p7": r2_eq1_by_p,
            "channel_net_mod_1e9p7": net_by_p,
            "channel_q0_mod_1e9p7": q_by_p,
            "res_by_p": res_by_p,
        }

    print("  [11,5] Evaluating T_2 = 3^4709000 * 5^326400 * 7^1888400 * 11^1007328...", flush=True)
    res_t2 = eval_channels_and_crt(T2_EXPS, "T_2")
    print(f"    T_2 done in {res_t2['elapsed_sec']}s: q0_mod={res_t2['q0_mod_1e9p7']}, margin_loose=+{res_t2['margin_over_qmax_loose_bits']}b", flush=True)

    print("  [11,5] Evaluating T_1 = 3^4708594 * 5^326400 * 7^1887741 * 11^1007328...", flush=True)
    res_t1 = eval_channels_and_crt(T1_EXPS, "T_1")
    print(f"    T_1 done in {res_t1['elapsed_sec']}s: q0_mod={res_t1['q0_mod_1e9p7']}, margin_loose=+{res_t1['margin_over_qmax_loose_bits']}b", flush=True)

    # Dual-modulus consistency: q_0(T_2) mod p^{E1_p} == q_0(T_1) mod p^{E1_p} across every prime p
    t2_raw: dict[int, decimal.Decimal] = res_t2.pop("res_by_p")  # type: ignore[assignment]
    t1_raw: dict[int, decimal.Decimal] = res_t1.pop("res_by_p")  # type: ignore[assignment]
    channel_consistency = {}
    for p in (3, 5, 7, 11):
        dm1 = get_dm(p, T1_EXPS[p])
        match_p = dm1.mod(t2_raw[p]) == t1_raw[p]
        assert match_p, f"T1/T2 mismatch at p={p}"
        channel_consistency[str(p)] = match_p
    consistency_ok = all(channel_consistency.values())

    proved = bool(res_t1["q0_gt_qmax_loose"] and res_t2["q0_gt_qmax_loose"] and consistency_ok)
    assert proved

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "collapse_sec": collapse_sec,
        "proved_D11_5_not_in_Z": proved,
        "gcd_M_22": 11,
        "M_prime_11_5_bits_range": [mp_lo // D_LOG, mp_hi // D_LOG + 1],
        "floor_log2_a9_lb": floor_log2_a9_lb,
        "floor_log2_a10_lb": floor_log2_a10_lb,
        "q_max_loose_upper_bits": qmax_loose_bits,
        "q_max_tight_upper_bits": qmax_tight_bits,
        "T1": res_t1,
        "T2": res_t2,
        "q0_T1_mod_1e9p7": res_t1["q0_mod_1e9p7"],
        "q0_T2_mod_1e9p7": res_t2["q0_mod_1e9p7"],
        "T1_T2_channel_consistency": channel_consistency,
        "T1_T2_consistency_match": consistency_ok,
    }


def main() -> int:
    t_start = time.perf_counter()
    print("=== CAR-O03 Proof of D_{11}(5) not in Z (O_{5,11}) ===", flush=True)

    print("1. Running structural & valuation gates (tight 2*W0, K_9 cross, h<=3 9-graph check, h>=4 valuations)...", flush=True)
    gates = verify_structural_and_valuation_gates()
    print(f"   Gates PASS in {gates['elapsed_sec']}s (h>=4 min vals={gates['r2_eq1_h_ge4_min_valuations']})", flush=True)

    print("2. Building 6,530-term n=11 (r_2 >= 2) profile...", flush=True)
    prof11, prof11_meta = build_n11_r2_ge2_profile()
    print(f"   Built {prof11_meta['unique_terms']}-term profile in {prof11_meta['build_sec']}s", flush=True)

    print("3. Executing dual-modulus proof (T_1 and T_2)...", flush=True)
    proof = prove_d11_5(prof11)
    print(
        f"   DONE in {proof['elapsed_sec']}s: proved_D11_5_not_in_Z={proof['proved_D11_5_not_in_Z']}, "
        f"q0_T1_mod_1e9p7={proof['q0_T1_mod_1e9p7']}, q0_T2_mod_1e9p7={proof['q0_T2_mod_1e9p7']}, "
        f"T1_T2_consistency_match={proof['T1_T2_consistency_match']}",
        flush=True,
    )

    payload = {
        "schema_version": "1.0",
        "target_pair": [11, 5],
        "orbit_notation": "O_{5,11}",
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "structural_and_valuation_gates": gates,
        "n11_r2_ge2_profile_meta": prof11_meta,
        "proof_D11_5": proof,
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    out_path = DATA_DIR / "results_n11_k5.json"
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
