#!/usr/bin/env python3
"""CAR-O03 Next-Frontier Engine: Finite-Phase Scalar Criterion (k=1..64) & n=11 (D_{11}(k) not in Z).

Pure Python stdlib only (zero external dependencies; zero floats in exact proofs).
Strict adherence to the 28-item Homonym Firewall:
- Always write D_n(k) = fiber_n(k) / |L(n, k)| with explicit (k) argument.
- Align (n, k) <-> O_{k,n}, keeping |L(n, k)|, fiber_n(k), and |O_{k,n}| distinct.
- Always distinguish M(n, k) = A(k, n - 1) + 2n and M'(n, k) = M(n, k) / gcd(M(n, k), 2n).
- NEVER materialize exact big-integer a_block(k, m) for m >= 9 (strictly guarded).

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
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.set_int_max_str_digits(500_000)

DATA_DIR = Path(__file__).resolve().parents[1] / "data"
D_LOG = 100_000

# Baseline 38 fixed-k lines certified by car_o03_general (Theorems A1, A2, Cor 4B)
BASELINE_38_K = (
    list(range(1, 13))
    + [33, 34, 35]
    + list(range(65, 72))
    + [129, 257, 258, 259, 1025, 2049, 2050, 4097, 8193, 8194]
    + list(range(16385, 16391))
)


def now_ms() -> int:
    """Integer millisecond monotonic clock."""
    return time.perf_counter_ns() // 1_000_000


# ---------------------------------------------------------------------------
# 1. Exact Combinatorial & Modular Primitives (a_block guarded for m <= 8)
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


def a_block_prime_powers_fast(k: int, m: int) -> dict[int, int]:
    """Exact prime-power factorization {p: exponent} of A(k, m) without materializing A(k, m)."""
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
    a_lb, _ = pe_log2_bounds(a_block_prime_powers_fast(k, m))
    return a_lb // D_LOG


def a_block_mod(k: int, m: int, mod: int) -> int:
    """Exact A(k, m) mod mod for arbitrary m without materializing A(k, m)."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers_fast(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG) - 1, (
            f"Refusing a_block_mod(k={k}, m={m}) when mod_bits={mod.bit_length()}"
        )
    if mod == 1:
        return 0
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


def a_block_coprime_unit_mod(k: int, m: int, p: int, mod: int) -> int:
    """Exact (A(k, m) / p^{v_p(A(k, m))}) mod mod for prime p dividing mod."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers_fast(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG) - 1, (
            f"Refusing a_block_coprime_unit_mod(k={k}, m={m}) when mod_bits={mod.bit_length()}"
        )
    if mod == 1:
        return 0
    ans = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        val = 2 * b + 1
        while val % p == 0:
            val //= p
        if val > 1:
            ans = (ans * pow(val, exp, mod)) % mod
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


def d_act_formula(k: int, n: int) -> int:
    """Exact active product d_act(n, k) for small n <= 9."""
    assert n <= 9, "d_act_formula guarded to small n <= 9"
    ans = 1
    for m in range(2, n - 1):
        ans *= a_block(k, m) ** math.comb(n - 1, m - 1)
    return ans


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


def comb_mod_2pow(n_val: int, j_max: int, bits: int) -> list[int]:
    """Exact [comb(n_val, j) mod 2^bits for j = 0..j_max] via odd-part + v_2 tracking."""
    mod2 = 1 << bits
    mask = mod2 - 1
    res = [1]
    num_odd = 1
    den_odd = 1
    net_v2 = 0
    for j in range(1, j_max + 1):
        factor_num = n_val - j + 1
        if factor_num == 0:
            res.extend([0] * (j_max - j + 1))
            break
        va = (factor_num & -factor_num).bit_length() - 1
        vb = (j & -j).bit_length() - 1
        num_odd = (num_odd * ((factor_num >> va) & mask)) & mask
        den_odd = (den_odd * ((j >> vb) & mask)) & mask
        net_v2 += va - vb
        if net_v2 >= bits:
            res.append(0)
        else:
            inv_den = pow(den_odd, -1, mod2)
            res.append(((num_odd * inv_den) << net_v2) & mask)
    return res


def sylow2_dlog(p: int, x: int) -> tuple[int, int]:
    """Return (g_2, dlog_{g_2}(x)) in the 2-Sylow subgroup of F_p^*."""
    pm1 = p - 1
    a_exp = (pm1 & -pm1).bit_length() - 1
    u_odd = pm1 >> a_exp
    qnr = 2
    while pow(qnr, pm1 >> 1, p) == 1:
        qnr += 1
    g2 = pow(qnr, u_odd, p)
    inv_g2 = pow(g2, -1, p)
    gamma = pow(g2, 1 << (a_exp - 1), p)
    assert gamma == p - 1
    ans = 0
    cur_x = x % p
    for bit in range(a_exp):
        if pow(cur_x, 1 << (a_exp - 1 - bit), p) == gamma:
            ans |= 1 << bit
            cur_x = (cur_x * pow(inv_g2, 1 << bit, p)) % p
    assert cur_x == 1 and pow(g2, ans, p) == x % p
    return g2, ans


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start : limit + 1 : step] = b"\x00" * ((limit - start) // step + 1)
    return [i for i, flag in enumerate(is_p) if flag]


def is_prime_mr(n: int) -> bool:
    """Deterministic Miller-Rabin for 64-bit, strong probable-prime above."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for bp in bases:
        if n == bp:
            return True
        if n % bp == 0:
            return False
    d_part = n - 1
    s_pow = 0
    while (d_part & 1) == 0:
        d_part >>= 1
        s_pow += 1
    for bp in bases:
        if bp >= n:
            continue
        cur = pow(bp, d_part, n)
        if cur == 1 or cur == n - 1:
            continue
        for _ in range(s_pow - 1):
            cur = (cur * cur) % n
            if cur == n - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# 2. Pure-Integer Log2 Bounds & Garner + Shifted-Fraction CRT Evaluator
# ---------------------------------------------------------------------------


@lru_cache(maxsize=None)
def int_log2_bounds(base: int) -> tuple[int, int]:
    """Return (lo, hi) with 2^lo <= base^{D_LOG} < 2^hi and hi = lo + 1."""
    b_len = (base ** D_LOG).bit_length()
    return b_len - 1, b_len


def pe_log2_bounds(pe: dict[int, int]) -> tuple[int, int]:
    """Exact integer bounds [lo, hi) for D_LOG * log2(prod p^e)."""
    lo = 0
    hi = 0
    for base, exp in pe.items():
        if exp:
            bl, bh = int_log2_bounds(base)
            lo += exp * bl
            hi += exp * bh
    return lo, hi


def garner_and_shifted_frac(
    residues: list[tuple[int, int, int, int]],
    mod_check: int = 1_000_000_007,
) -> tuple[int, int, int, list[int]]:
    """Garner mixed-radix reconstruction + 1024-bit shifted-fraction bounds on q_0 / T.

    Takes residues = [(rem_i, p_i, e_i, mod_i = p_i^{e_i}), ...] without ever
    forming T = prod mod_i as a big integer.
    Returns (q_0 mod mod_check, frac_lo, frac_hi, garner_digits) where
    frac_lo / 2^1024 <= q_0 / T <= frac_hi / 2^1024 (provided frac_hi < 2^1024).
    """
    r = len(residues)
    mods = [m for _, _, _, m in residues]
    v_digits: list[int] = []
    for i in range(r):
        rem_i, p_i, e_i, mod_i = residues[i]
        cur_mod_i = 0
        prod_prev = 1
        for j in range(i):
            cur_mod_i = (cur_mod_i + v_digits[j] * prod_prev) % mod_i
            prod_prev = (prod_prev * (mods[j] % mod_i)) % mod_i
        inv_pp = hensel_inv_prime_power(prod_prev, p_i, e_i)
        v_i = ((rem_i - cur_mod_i) * inv_pp) % mod_i
        v_digits.append(v_i)

    x_mod = 0
    prod_mod = 1
    for i in range(r):
        x_mod = (x_mod + (v_digits[i] % mod_check) * prod_mod) % mod_check
        prod_mod = (prod_mod * (mods[i] % mod_check)) % mod_check

    s_bits = 1024
    mask_s = (1 << s_bits) - 1
    sum_lo = 0
    for i in range(r):
        rem_i, p_i, e_i, mod_i = residues[i]
        cof_mod_i = 1
        for j in range(r):
            if j != i:
                cof_mod_i = (cof_mod_i * (mods[j] % mod_i)) % mod_i
        inv_cof = hensel_inv_prime_power(cof_mod_i, p_i, e_i)
        c_i = (rem_i * inv_cof) % mod_i
        sum_lo += (c_i << s_bits) // mod_i

    frac_lo = sum_lo & mask_s
    frac_hi = frac_lo + r
    assert frac_lo > r and frac_hi < (1 << s_bits), (frac_lo, frac_hi)
    return x_mod, frac_lo, frac_hi, v_digits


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


def hensel_inv_dec(
    a_d: decimal.Decimal,
    dm: DecMod,
    a_mod_pe0: int | None = None,
    e0_val: int | None = None,
) -> decimal.Decimal:
    """Compute a_d^{-1} mod p^e using small Python-int Hensel base + <=4 DecMod steps."""
    p, e = dm.p, dm.e
    if e <= 50_000:
        return int_to_dec(hensel_inv_prime_power(int(str(a_d)), p, e))
    assert a_mod_pe0 is not None and e0_val is not None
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
    mod_check: int = 1_000_000_007,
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
    orig_to_sorted = {dm_sorted[i].p: i for i in range(r)}
    return {
        "dm_sorted": dm_sorted,
        "inv_pp_list": inv_pp_list,
        "inv_cof_list": inv_cof_list,
        "mods_chk": mods_chk,
        "mod_check": mod_check,
        "orig_to_sorted": orig_to_sorted,
    }


def garner_and_shifted_frac_dec(
    rem_by_p: dict[int, decimal.Decimal],
    plan: dict[str, object],
) -> tuple[int, int, int]:
    """Reconstruct q_0 mod mod_check and 1024-bit shifted-fraction bounds using cached DecMod plan."""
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
# 3. Graph Orbits (nv <= 8 with WL-1) & Bipartite 2D Kronecker DP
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


# ---------------------------------------------------------------------------
# 4. Target A — Finite-Phase Scalar Criterion, Brute-Force c=4,5,8 & Scans
# ---------------------------------------------------------------------------


def build_cover8_diffuse_poly() -> dict[tuple[int, int, int, int, int, int], int]:
    """Exact 224-term Cover_8[diffuse] polynomial for Z_{2..6} on c = 8."""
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
    kill_l3 = {t: sum(1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if (t & tl) == 0) for t in l3}
    kill_r3 = {t: sum(1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if (t & tr) == 0) for t in l3}
    orbits6 = generate_graph_orbits(6)
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    orbits7 = generate_graph_orbits(7)
    edges7 = [(i, j) for j in range(1, 7) for i in range(j)]
    global_terms: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)

    for name, orb_cnt, f2_edges in f2_orbits:
        r2 = len(f2_edges)
        surv4_l = sum(1 << pi for pi, (tl, _tr) in enumerate(l4_pairs) if all((tl & e) != 0 for e in f2_edges))
        surv4_r = sum(1 << pi for pi, (_tl, tr) in enumerate(l4_pairs) if all((tr & e) != 0 for e in f2_edges))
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
            e7_kl = [kill_l3[t] for t in e7_tris]
            e7_kr = [kill_r3[t] for t in e7_tris]
            for gmask, g_orb in orbits7:
                if gmask == 0:
                    continue
                common = (1 << 7) - 1
                kl = kr = 0
                tmp = gmask
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    u, v = edges7[idx]
                    common &= (1 << u) | (1 << v)
                    kl |= e7_kl[idx]
                    kr |= e7_kr[idx]
                    tmp ^= lsb
                sl = surv4_l & ~kl
                sr = surv4_r & ~kr
                inner_hist[(gmask.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                    g_orb * 8, 1 + common.bit_count()
                )

            e6_masks = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
            c_tris = [(1 << 0) | (1 << 1) | (1 << (u + 2)) for u in range(6)]
            c_kl = [kill_l3[t] for t in c_tris]
            c_kr = [kill_r3[t] for t in c_tris]
            for g0_mask, g0_orb in orbits6:
                if g0_mask == 0:
                    continue
                g0_es = [e6_masks[i] for i in range(15) if (g0_mask >> i) & 1]
                g0_ts = [(1 << 0) | e for e in g0_es]
                r0 = len(g0_es)
                cg0 = full
                kl0 = kr0 = 0
                for t in g0_ts:
                    cg0 &= t
                    kl0 |= kill_l3[t]
                    kr0 |= kill_r3[t]
                allowed_g1 = [e for e in e6_masks if all((e & e0) != 0 for e0 in g0_es)]
                g1_pool = [(1 << 1) | e for e in allowed_g1]
                g1_kl = [kill_l3[t] for t in g1_pool]
                g1_kr = [kill_r3[t] for t in g1_pool]
                cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0_ts)]
                for g1_sub in range(1, 1 << len(allowed_g1)):
                    r1 = g1_sub.bit_count()
                    kl01, kr01, c01 = kl0, kr0, cg0
                    g1_ts: list[int] = []
                    tmp = g1_sub
                    while tmp:
                        lsb = tmp & -tmp
                        idx = lsb.bit_length() - 1
                        kl01 |= g1_kl[idx]
                        kr01 |= g1_kr[idx]
                        c01 &= g1_pool[idx]
                        g1_ts.append(g1_pool[idx])
                        tmp ^= lsb
                    cand_p01 = [p for p in cand_p0 if all((p & t) != 0 for t in g1_ts)]
                    p_miss = [sum(1 << ci for ci in range(6) if (p & c_tris[ci]) == 0) for p in cand_p01]
                    for c_sub in range(1 << 6):
                        if c01 != 0:
                            cm = c01
                            tc = c_sub
                            while tc:
                                lsb = tc & -tc
                                cm &= c_tris[lsb.bit_length() - 1]
                                tc ^= lsb
                            if cm != 0:
                                continue
                        h2 = sum(1 for pm in p_miss if (pm & c_sub) == 0)
                        kla, kra = kl01, kr01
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
            cand_kl = [kill_l3[t] for t in cands]
            cand_kr = [kill_r3[t] for t in cands]
            pair_wits = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_pairs]
            cand_misses = [sum(1 << pi for pi, p in enumerate(ab_pairs) if (p & t) == 0) for t in cands]
            c_int1 = [sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1) for i in range(nc)]
            ab_int1 = [(1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0) for t in cands]
            all_ab = (1 << len(ab_pairs)) - 1

            def dfs_tau3(avail: int, cov: int, ch_m: int, r3: int, kl: int, kr: int, m1h: int) -> None:
                if cov != all_ab:
                    rem_p = all_ab ^ cov
                    bw, bc = 0, 100
                    tmp = rem_p
                    while tmp:
                        lsb = tmp & -tmp
                        pi = lsb.bit_length() - 1
                        wits = pair_wits[pi] & avail
                        cnt = wits.bit_count()
                        if cnt == 0:
                            return
                        if cnt < bc:
                            bc, bw = cnt, wits
                            if cnt == 1:
                                break
                        tmp ^= lsb
                    cur_a, wt = avail, bw
                    while wt:
                        lsb = wt & -wt
                        v = lsb.bit_length() - 1
                        cur_a ^= lsb
                        dfs_tau3(
                            cur_a & ~c_adj[v],
                            cov | cand_misses[v],
                            ch_m | lsb,
                            r3 + 1,
                            kl | cand_kl[v],
                            kr | cand_kr[v],
                            m1h + ab_int1[v] + (c_int1[v] & ch_m).bit_count(),
                        )
                        wt ^= lsb
                    return
                if avail == 0:
                    sl, sr = surv4_l & ~kl, surv4_r & ~kr
                    inner_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(1680, 2 * m1h)
                    return
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                dfs_tau3(avail ^ lsb, cov, ch_m, r3, kl, kr, m1h)
                dfs_tau3(
                    (avail ^ lsb) & ~c_adj[v],
                    cov,
                    ch_m | lsb,
                    r3 + 1,
                    kl | cand_kl[v],
                    kr | cand_kr[v],
                    m1h + ab_int1[v] + (c_int1[v] & ch_m).bit_count(),
                )

            dfs_tau3((1 << nc) - 1, 0, 0, 2, kill_l3[a0] | kill_l3[b0], kill_r3[a0] | kill_r3[b0], 1)

        elif name == "star1":
            e6_masks = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
            for g0_mask, g0_orb in orbits6:
                g0_es = [e6_masks[i] for i in range(15) if (g0_mask >> i) & 1]
                g0_ts = [(1 << 0) | e for e in g0_es]
                kl0 = kr0 = 0
                for t in g0_ts:
                    kl0 |= kill_l3[t]
                    kr0 |= kill_r3[t]
                if g0_mask == 0:
                    for g1_mask, g1_orb in orbits6:
                        kl1 = kr1 = 0
                        tmp = g1_mask
                        while tmp:
                            lsb = tmp & -tmp
                            t_s = (1 << 1) | e6_masks[lsb.bit_length() - 1]
                            kl1 |= kill_l3[t_s]
                            kr1 |= kill_r3[t_s]
                            tmp ^= lsb
                        sl, sr = surv4_l & ~kl1, surv4_r & ~kr1
                        inner_hist[(g1_mask.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g1_orb
                else:
                    ag1 = [e for e in e6_masks if all((e & e0) != 0 for e0 in g0_es)]
                    g1_kl = [kill_l3[(1 << 1) | e] for e in ag1]
                    g1_kr = [kill_r3[(1 << 1) | e] for e in ag1]
                    r0 = len(g0_es)
                    for g1_sub in range(1 << len(ag1)):
                        kl, kr = kl0, kr0
                        tmp = g1_sub
                        while tmp:
                            lsb = tmp & -tmp
                            idx = lsb.bit_length() - 1
                            kl |= g1_kl[idx]
                            kr |= g1_kr[idx]
                            tmp ^= lsb
                        sl, sr = surv4_l & ~kl, surv4_r & ~kr
                        inner_hist[(r0 + g1_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g0_orb
        else:
            na = len(active_3)
            a_adj = [sum(1 << j for j in range(na) if (active_3[i] & active_3[j]) == 0) for i in range(na)]
            a_kl = [kill_l3[t] for t in active_3]
            a_kr = [kill_r3[t] for t in active_3]

            def dfs_small(idx: int, forb: int, r3: int, kl: int, kr: int) -> None:
                if idx == na:
                    sl, sr = surv4_l & ~kl, surv4_r & ~kr
                    inner_hist[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
                    return
                dfs_small(idx + 1, forb, r3, kl, kr)
                if not (forb & (1 << idx)):
                    dfs_small(idx + 1, forb | a_adj[idx], r3 + 1, kl | a_kl[idx], kr | a_kr[idx])

            dfs_small(0, 0, 0, 0, 0)

        for (r3, nb, no), val in inner_hist.items():
            assert val.denominator == 1
            global_terms[(r2, n_iso3, r3, n5_base - r3, nb, no)] += orb_cnt * int(val)

    assert len(global_terms) == 224
    return dict(global_terms)


def verify_delta_core_identities() -> dict[str, object]:
    """Cross-check Astra Max's Delta(t) identity and s <= 2 formula against brute-force c=4, 5 & c=8."""
    t0 = now_ms()
    rng = random.Random(20261210)
    c45_summary: list[dict[str, object]] = []

    for c in (4, 5):
        full = (1 << c) - 1
        subs = [s for s in range(1, full) if 1 <= s.bit_count() <= c - 1]
        m = len(subs)
        adj_disj = [sum(1 << j for j in range(m) if (subs[i] & subs[j]) == 0) for i in range(m)]
        hist_all: dict[tuple[int, ...], int] = defaultdict(int)
        hist_ge2: dict[tuple[int, ...], int] = defaultdict(int)

        def dfs(idx: int, forb: int, counts: list[int], has1: bool) -> None:
            if idx == m:
                key = tuple(counts)
                hist_all[key] += 1
                if not has1:
                    hist_ge2[key] += 1
                return
            dfs(idx + 1, forb, counts, has1)
            if not ((forb >> idx) & 1):
                sz = subs[idx].bit_count()
                counts[sz - 1] += 1
                dfs(idx + 1, forb | adj_disj[idx], counts, has1 or (sz == 1))
                counts[sz - 1] -= 1

        dfs(0, 0, [0] * (c - 1), False)
        for _trial in range(5):
            a_vec = [0] + [rng.randrange(2, 257) for _ in range(c)]
            d_in = 0
            for key, mult in hist_all.items():
                term = mult * a_vec[c]
                for sz_m1, cnt in enumerate(key):
                    if cnt:
                        term *= (a_vec[sz_m1 + 1] - 1) ** cnt
                d_in += term
            z_ge2 = 0
            for key, mult in hist_ge2.items():
                term = mult * a_vec[c]
                for sz_m1, cnt in enumerate(key):
                    if cnt:
                        term *= (a_vec[sz_m1 + 1] - 1) ** cnt
                z_ge2 += term
            p_prod = 1
            for s in range(2, c + 1):
                p_prod *= a_vec[s] ** math.comb(c - 1, s - 1)
            assert d_in - a_vec[1] * p_prod == z_ge2 + ((c - 1) * a_vec[1] - c) * p_prod

            # Check exact s <= 2 specialization (A_3 = ... = A_c = 1)
            d_in_s2 = 0
            for key, mult in hist_all.items():
                if any(key[idx] > 0 for idx in range(2, c - 1)):
                    continue
                term = mult
                for idx in range(2):
                    if key[idx]:
                        term *= (a_vec[idx + 1] - 1) ** key[idx]
                d_in_s2 += term
            p_s2 = a_vec[2] ** (c - 1)
            w2 = a_vec[2] - 1
            z_s2 = 1 - c + c * (a_vec[2] ** (c - 1)) - math.comb(c, 2) * w2 + math.comb(c, 3) * (w2 ** 3)
            assert d_in_s2 - a_vec[1] * p_s2 == z_s2 + ((c - 1) * a_vec[1] - c) * p_s2

        c45_summary.append(
            {
                "c": c,
                "intersecting_families_1_to_c_minus_1": sum(hist_all.values()),
                "no_singleton_families": sum(hist_ge2.values()),
                "delta_identity_and_s_le_2_verified": True,
            }
        )

    # Exact c = 8 Cover_8[diffuse] polynomial & n=8 exact t=0 match + p=17 (r=1,2,3) scan!
    c8_terms = build_cover8_diffuse_poly()
    p = 17
    c = 8
    a_exp = 4
    p17_results: list[dict[str, object]] = []
    for k in range(1, 8):
        a_mod = [1, 1] + [a_block_mod(k, m, p) for m in range(2, 12)]
        hm = 10
        while hm >= 2 and a_mod[hm] == 1:
            hm -= 1
        # Exact n=8 Cover_8[diffuse] baseline (at n=8 exact, layers 7,8 are absent; Delta_c(0) includes A_8 * A_7^7)
        a_ex = [0, 1] + [a_block(k, m) for m in range(2, 8)] + [a_block(k, 8)]
        z_t0 = 0
        w2_e, w3_e, t4_e = a_ex[2] - 1, a_ex[3] - 1, 2 * a_ex[4] - 1
        for (r2, e3a, e3w, e5a, e4t, e4a), coeff in c8_terms.items():
            z_t0 += (
                coeff
                * (w2_e ** r2)
                * (a_ex[6] ** (28 - r2))
                * (a_ex[3] ** e3a)
                * (w3_e ** e3w)
                * (a_ex[5] ** e5a)
                * (t4_e ** e4t)
                * (a_ex[4] ** e4a)
            )
        delta_8_ex = z_t0 - d_act_formula(k, 8)
        delta_c8_t0 = a_ex[8] * (a_ex[7] ** 7) * (a_ex[7] * z_t0 - d_act_formula(k, 8))
        if k == 1:
            assert delta_8_ex % p == 10 and a_ex[7] % p == 1 and a_ex[8] % p == 1
        true_periods_p17 = {1: 4, 2: 4, 3: 32, 4: 32, 5: 64, 6: 64, 7: 64}
        per = true_periods_p17[k]
        for r_val in (1, 2, 3):
            if r_val == 1 and hm * (hm - 1) >= p - 1:
                continue
            nz_ts: list[int] = []
            vec0: tuple[int, ...] | None = None
            vec_half: tuple[int, ...] | None = None
            for t in range(per):
                cb = comb_mod_2pow((p ** r_val) * t, hm, a_exp)
                a_vec = [0] + [1] * c
                for s in range(1, min(c, hm) + 1):
                    val = 1
                    for j in range(max(0, 2 - s), hm - s + 1):
                        if cb[j]:
                            val = (val * pow(a_mod[s + j], cb[j], p)) % p
                    a_vec[s] = val
                if t == 0:
                    vec0 = tuple(a_vec[1 : hm + 1])
                elif t == per // 2:
                    vec_half = tuple(a_vec[1 : hm + 1])
                w2_m, w3_m, t4_m = (a_vec[2] - 1) % p, (a_vec[3] - 1) % p, (2 * a_vec[4] - 1) % p
                z_mid = 0
                for (r2, e3a, e3w, e5a, e4t, e4a), coeff in c8_terms.items():
                    z_mid = (
                        z_mid
                        + (coeff % p)
                        * pow(w2_m, r2, p)
                        * pow(a_vec[6], 28 - r2, p)
                        * pow(a_vec[3], e3a, p)
                        * pow(w3_m, e3w, p)
                        * pow(a_vec[5], e5a, p)
                        * pow(t4_m, e4t, p)
                        * pow(a_vec[4], e4a, p)
                    ) % p
                z_ge2 = (a_vec[8] * pow(a_vec[7], 8, p) * z_mid) % p
                p_prod = 1
                for s in range(2, 9):
                    p_prod = (p_prod * pow(a_vec[s], math.comb(7, s - 1), p)) % p
                delta_t = (z_ge2 + ((c - 1) * a_vec[1] - c) * p_prod) % p
                if t == 0:
                    assert delta_t == delta_c8_t0 % p
                    if k == 1:
                        assert delta_t == delta_8_ex % p
                if delta_t != 0:
                    nz_ts.append(t)
            # Confirm `per` is the exact minimal vector period (returns at per, not at per // 2)
            cb_end = comb_mod_2pow((p ** r_val) * per, hm, a_exp)
            vec_end = []
            for s in range(1, min(c, hm) + 1):
                val = 1
                for j in range(max(0, 2 - s), hm - s + 1):
                    if cb_end[j]:
                        val = (val * pow(a_mod[s + j], cb_end[j], p)) % p
                vec_end.append(val)
            assert tuple(vec_end) == vec0 and vec_half != vec0
            if k == 1 and r_val == 1:
                assert nz_ts == [0, 1, 3]
            p17_results.append(
                {
                    "k": k,
                    "h_min": hm,
                    "r": r_val,
                    "period": per,
                    "nonzero_phases_count": len(nz_ts),
                    "nonzero_phases_sample": nz_ts[:16],
                    "density_den_exact": (p ** r_val) * per // math.gcd((p ** r_val) * per, len(nz_ts)),
                    "density_num_exact": len(nz_ts) // math.gcd((p ** r_val) * per, len(nz_ts)),
                }
            )

    return {
        "elapsed_ms": now_ms() - t0,
        "c4_c5_bruteforce_checks": c45_summary,
        "c8_cover8_terms": len(c8_terms),
        "p17_c8_exact_finite_phase_certifications": p17_results,
    }


def run_target_a_finite_phase_scans() -> dict[str, object]:
    """Full Target A investigation across p=257, p=17, p=65537, p<=200k, and Proth primes."""
    t0 = now_ms()
    core_checks = verify_delta_core_identities()

    # 1. Exact universal lower bound h_min(p, k) >= 4 for all k >= 2, p > 2k + 1:
    # A(k, 4) stabilizes at k >= 4 and A(k, 5) stabilizes at k >= 5!
    gcd_checks: list[dict[str, object]] = []
    for k in range(1, 6):
        a3, a4, a5 = a_block(k, 3), a_block(k, 4), a_block(k, 5)
        g34 = math.gcd(a3 - 1, a4 - 1)
        g45 = math.gcd(a4 - 1, a5 - 1)
        if k >= 2:
            assert all(g45 % q != 0 for q in range(3, 100, 2)) and (g45 & (g45 - 1)) == 0
        gcd_checks.append(
            {
                "k": k,
                "stabilized_for_ge_5": k == 5,
                "gcd_a3_m1_a4_m1": g34,
                "gcd_a4_m1_a5_m1": g45,
            }
        )

    # 2. p = 257 (r = 1 for h_min <= 16, r = 2 for k = 1..64) exhaustive finite-phase & shift scan
    p257 = 257
    a8 = 8
    mask8 = 255
    dlogs_257 = [0] + [sylow2_dlog(p257, 2 * b + 1)[1] for b in range(1, 65)]
    dp_st = [1]
    rows_257: list[list[tuple[int, int]]] = [[]]
    for m in range(1, 75):
        old = dp_st
        md = min(m - 1, a8 - 1)
        ndp = [0] * (md + 1)
        rt: list[tuple[int, int]] = []
        for d in range(md + 1):
            bv = m - d
            vl = old[d] if d < len(old) else 0
            vr = (bv * old[d - 1]) & mask8 if (d >= 1 and d - 1 < len(old)) else 0
            sm = (vl + vr) & mask8
            ndp[d] = sm
            if bv <= 64:
                rt.append((bv, ((sm << d) * dlogs_257[bv]) & mask8))
        dp_st = ndp
        rows_257.append(rt)

    log_a_257_list: list[tuple[int, int, list[int]]] = []
    cur_la = [0] * 75
    for k in range(1, 65):
        for m in range(k, 75):
            for bv, tm in rows_257[m]:
                if bv == k and m >= 2:
                    cur_la[m] = (cur_la[m] + tm) & mask8
        hm = 74
        while hm >= 2 and cur_la[hm] == 0:
            hm -= 1
        log_a_257_list.append((k, hm, list(cur_la[: hm + 1])))

    # Precompute nonzero (j, C(n_mod, j) mod 256) for n_mod in 0..16383
    cb_nz_table: list[list[tuple[int, int]]] = []
    for n_mod in range(16384):
        cb = comb_mod_2pow(n_mod, 66, 8)
        cb_nz_table.append([(j, cb[j]) for j in range(1, 67) if cb[j]])

    p257_scan_rows: list[dict[str, object]] = []
    for k, hm, la in log_a_257_list:
        per = 4096 if hm - 1 <= 31 else (8192 if hm - 1 <= 63 else 16384)
        # Constant top layer: A_{h_min}(t) == A(k, h_min) != 1 (mod 257) for ALL t!
        assert la[hm] != 0
        min_nz_w = hm
        best_n_mod = 0
        s_le_2_shift_ts: list[int] = []
        s1_only_hits: list[int] = []
        s2_sign_flip_hits: list[int] = []
        nz_s_indices = [s for s in range(2, hm + 1)]
        # Precompute pairs (j, la[s+j]) for each s in 2..hm:
        # Actually group by s: we need sum_{j>=1} cb[j] * la[s+j] + la[s] mod 256
        # Fast inner sum using la[s+j] != 0 filter:
        la_pairs_by_s = [
            [(j, la[s + j]) for j in range(1, hm - s + 1) if la[s + j]]
            for s in range(hm + 1)
        ]
        # Track nonzero shift s_top <= 2 (where tilde_a_s(N) == 1 for s >= 3)
        for n_mod in range(per):
            cb_nz = cb_nz_table[n_mod]
            # Fast count of nonzero w_s(t) for s = 2..hm
            nz_cnt = 1  # s = hm is ALWAYS nonzero!
            cb_dict_flag = False
            # Direct loop over s = 2..hm - 1 using cb_nz
            # Even faster: build small array cb_arr only up to hm - 2?
            # Actually cb_nz has length <= 33; iterate la_pairs_by_s or cb_nz!
            cb_map = None
            for s in nz_s_indices[:-1]:
                sh = la[s]
                for j, la_sj in la_pairs_by_s[s]:
                    if cb_map is None:
                        cb_map = [0] * (hm + 1)
                        for jj, cv in cb_nz:
                            if jj <= hm:
                                cb_map[jj] = cv
                        cb_dict_flag = True
                    _ = cb_dict_flag
                    sh = (sh + cb_map[j] * la_sj) & mask8
                if sh:
                    nz_cnt += 1
                    if nz_cnt >= min_nz_w and n_mod > 0:
                        # Still check s<=2 shift only if needed
                        break
            if nz_cnt < min_nz_w:
                min_nz_w = nz_cnt
                best_n_mod = n_mod
            if n_mod > 0:
                if cb_map is None:
                    cb_map = [0] * (hm + 1)
                    for jj, cv in cb_nz:
                        if jj <= hm:
                            cb_map[jj] = cv
                ok_sh = True
                for s in range(3, hm):
                    sh = 0
                    for j, la_sj in la_pairs_by_s[s]:
                        sh = (sh + cb_map[j] * la_sj) & mask8
                    if sh:
                        ok_sh = False
                        break
                if ok_sh:
                    sh2 = sum(cb_map[j] * la_sj for j, la_sj in la_pairs_by_s[2]) & mask8
                    sh1 = sum(cb_map[j] * la_sj for j, la_sj in la_pairs_by_s[1]) & mask8
                    if sh2 != 0 or sh1 != 0:
                        if len(s_le_2_shift_ts) < 5:
                            s_le_2_shift_ts.append(n_mod)
                        if sh2 == 0 and sh1 != 0:
                            s1_only_hits.append(n_mod)
                        elif sh2 == 128:
                            # Because B^t(128 e_2) = 128 e_2 + 128 t e_1 (mod 256),
                            # A_2(t+T) == -A_2(t) (mod 257) and A_1(t+T) == (-1)^t A_1(t) (mod 257)!
                            s2_sign_flip_hits.append(n_mod)

        # Verify exact A_1(t+T) == (-1)^t A_1(t) (mod 257) and A_2(t+T) == -A_2(t) (mod 257) for k=18, 34
        if k in (18, 34):
            t_shift = 2048 if k == 18 else 4096
            assert t_shift in s2_sign_flip_hits
            for t_test in range(4):
                cb0 = comb_mod_2pow((p257 ** 2) * t_test, hm, 8)
                cb1 = comb_mod_2pow((p257 ** 2) * (t_test + t_shift), hm, 8)
                d_s1 = (sum(cb1[j] * la[1 + j] for j in range(1, hm)) - sum(cb0[j] * la[1 + j] for j in range(1, hm))) & mask8
                d_s2 = (sum(cb1[j] * la[2 + j] for j in range(1, hm - 1)) - sum(cb0[j] * la[2 + j] for j in range(1, hm - 1))) & mask8
                assert d_s2 == 128
                assert d_s1 == (128 if (t_test & 1) else 0)

        p257_scan_rows.append(
            {
                "k": k,
                "h_min": hm,
                "period": per,
                "s_le_3_phase_collapse_exists": False,
                "min_nonzero_w_s_count": min_nz_w,
                "min_nonzero_sample_n_mod": best_n_mod,
                "has_shift_s_le_2_hit": len(s_le_2_shift_ts) > 0,
                "has_pure_s1_shift_hit": len(s1_only_hits) > 0,
                "has_s2_sign_flip_hit": len(s2_sign_flip_hits) > 0,
                "a1_shift_law_on_s2_flip": (
                    "A_1(t+T) == (-1)^t A_1(t) (mod 257) [even-t invariant, odd-t flip]"
                    if s2_sign_flip_hits
                    else None
                ),
            }
        )

    # 3. p = 65537 (r = 1, 2; k = 1..64) check for s <= 3 phase collapse and s <= 2 shift hits (k = 13..64)
    p65 = 65537
    mask16 = 65535
    dlogs_65 = [0] + [sylow2_dlog(p65, 2 * b + 1)[1] for b in range(1, 65)]
    dp_st = [1]
    rows_65: list[list[tuple[int, int]]] = [[]]
    for m in range(1, 85):
        old = dp_st
        md = min(m - 1, 15)
        ndp = [0] * (md + 1)
        rt = []
        for d in range(md + 1):
            bv = m - d
            vl = old[d] if d < len(old) else 0
            vr = (bv * old[d - 1]) & mask16 if (d >= 1 and d - 1 < len(old)) else 0
            sm = (vl + vr) & mask16
            ndp[d] = sm
            if bv <= 64:
                rt.append((bv, ((sm << d) * dlogs_65[bv]) & mask16))
        dp_st = ndp
        rows_65.append(rt)

    la65 = [0] * 85
    p65_k13_64_s2_shift_hits: list[int] = []
    p65_k13_64_pure_s2_shift_hits: list[int] = []
    p65_hmin_range = [999, 0]
    for k in range(1, 65):
        for m in range(k, 85):
            for bv, tm in rows_65[m]:
                if bv == k and m >= 2:
                    la65[m] = (la65[m] + tm) & mask16
        hm = 84
        while hm >= 2 and la65[hm] == 0:
            hm -= 1
        assert hm >= 16
        p65_hmin_range[0] = min(p65_hmin_range[0], hm)
        p65_hmin_range[1] = max(p65_hmin_range[1], hm)
        if k >= 13:
            for r_val in (1, 2):
                if hm * (hm - 1) >= (p65 ** r_val - 1):
                    continue
                for j_exp in range(23):
                    cb = comb_mod_2pow((p65 ** r_val) << j_exp, hm - 1, 16)
                    if all((sum(cb[j] * la65[s + j] for j in range(1, hm - s + 1)) & mask16) == 0 for s in range(3, hm)):
                        sh2 = sum(cb[j] * la65[2 + j] for j in range(1, hm - 1)) & mask16
                        sh1 = sum(cb[j] * la65[1 + j] for j in range(1, hm)) & mask16
                        if sh2 != 0 or sh1 != 0:
                            p65_k13_64_s2_shift_hits.append(k)
                            if sh2 != 0:
                                p65_k13_64_pure_s2_shift_hits.append(k)
    assert sorted(set(p65_k13_64_s2_shift_hits)) == [33, 34, 35]
    assert set(p65_k13_64_s2_shift_hits).issubset(BASELINE_38_K)
    assert p65_k13_64_pure_s2_shift_hits == []

    # 4. Fitting + Cayley-Hamilton scan of ALL 17,984 primes 5 <= p <= 200,000 for k = 1..64
    primes_200k = [p for p in sieve_primes(200_000) if p >= 5]
    cur_v = [0] * 65
    cur_v[1] = 1
    v_rows: dict[int, list[int]] = {}
    for m in range(2, 1153):
        nxt_v = [0] * 65
        for b in range(1, min(m, 64) + 1):
            nxt_v[b] = 2 * b * cur_v[b] + cur_v[b - 1]
        cur_v = nxt_v
        if m >= 1089:
            v_rows[m] = cur_v[1:]

    v1089 = v_rows[1089]
    qual_primes_200k: list[dict[str, object]] = []
    for p in primes_200k:
        pm1 = p - 1
        max_b = min(64, (p - 3) // 2)
        prod = 1
        cands: list[int] = []
        for b in range(1, max_b + 1):
            prod = (prod * pow(2 * b + 1, v1089[b - 1] % pm1, p)) % p
            if prod == 1:
                cands.append(b)
        if not cands:
            continue
        still = set(cands)
        for m in range(1090, 1153):
            vm = v_rows[m]
            prod = 1
            ns: set[int] = set()
            mk = max(still)
            for b in range(1, mk + 1):
                prod = (prod * pow(2 * b + 1, vm[b - 1] % pm1, p)) % p
                if b in still and prod == 1:
                    ns.add(b)
            still = ns
            if not still:
                break
        if still:
            ks = sorted(still)
            qual_primes_200k.append({"p": p, "count": len(ks), "k_min": ks[0], "k_max": ks[-1]})
    assert [row["p"] for row in qual_primes_200k] == [5, 17, 41, 193, 257, 12289, 59393, 65537]

    # 5. Extended Proth prime scan for k_avail >= 5 (u < 5000, a = 4..60; u < 20000, a = 4..30)
    small_ps = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    proth_k5_hits: list[dict[str, int]] = []
    for u_max, a_lo, a_hi in ((5000, 4, 60), (20000, 4, 30)):
        for a in range(a_lo, a_hi + 1):
            rem_sp = [(sp, pow(2, a, sp)) for sp in small_ps]
            for u in range(1, u_max, 2):
                if any((u * r2 + 1) % sp == 0 for sp, r2 in rem_sp):
                    continue
                p = (u << a) + 1
                if p <= 11 or not is_prime_mr(p):
                    continue
                ok = True
                for b in range(1, 6):
                    x = (2 * b + 1) % p
                    for _ in range(a):
                        x = (x * x) % p
                    if x != 1:
                        ok = False
                        break
                if ok and not any(row["p"] == p for row in proth_k5_hits):
                    proth_k5_hits.append({"p": p, "u": u, "a": a})
    assert [r["p"] for r in proth_k5_hits] == [257, 65537]

    return {
        "elapsed_ms": now_ms() - t0,
        "core_identity_and_p17_checks": core_checks,
        "gcd_a4_a5_universal_hmin_ge_4_proof": gcd_checks,
        "p257_k1_to_64_scan": p257_scan_rows,
        "p257_k13_to_32_min_nz_w_s_range": [
            min(r["min_nonzero_w_s_count"] for r in p257_scan_rows[12:32]),
            max(r["min_nonzero_w_s_count"] for r in p257_scan_rows[12:32]),
        ],
        "p65537_k1_to_64_hmin_range": p65_hmin_range,
        "p65537_k13_to_64_s_le_2_shift_hits": sorted(set(p65_k13_64_s2_shift_hits)),
        "p65537_k13_to_64_pure_s2_shift_hits": p65_k13_64_pure_s2_shift_hits,
        "all_primes_le_200k_scanned": len(primes_200k),
        "all_primes_le_200k_eventual_product_1_k1_to_64": qual_primes_200k,
        "extended_proth_k_avail_ge_5_hits": proth_k5_hits,
        "baseline_certified_k_count": len(BASELINE_38_K),
        "newly_certified_k_count": 0,
        "total_certified_k_count": len(BASELINE_38_K),
        "certified_k_values": BASELINE_38_K,
    }


# ---------------------------------------------------------------------------
# 5. Target B — n = 11..24 Bit Lengths, Odd-n Cross-Checks & D_{11}(k) Proof
# ---------------------------------------------------------------------------


def map_n11_to_24_bit_lengths() -> dict[str, object]:
    """Map math.log2 bit lengths for n=11..24 (stabilized k=n-1) and n=11 (k=1..10)."""

    def log2_a(k: int, m: int) -> float:
        s = 0.0
        for b in range(1, min(k, m) + 1):
            exp = stirling2(m, b) << (m - b)
            s += exp * math.log2(2 * b + 1)
        return s

    n11_k1_to_10: list[dict[str, object]] = []
    for k in range(1, 11):
        l2_w0 = sum(math.comb(10, 10 - m) * log2_a(k, m) for m in range(6, 10))
        l2_pref = sum(math.comb(11, j) for j in range(2, 6))
        l2_u = l2_pref + l2_w0
        g_11 = 11 if k >= 5 else 1
        l2_mp = log2_a(k, 10) - math.log2(g_11)
        l2_qmax = l2_u - l2_mp
        l2_a9 = log2_a(k, 9)
        t_nm2 = 9.0 * l2_a9
        t_nm1 = 10.0 * l2_a9
        n11_k1_to_10.append(
            {
                "k": k,
                "stabilized_for_ge_10": k == 10,
                "gcd_M_22": g_11,
                "log2_M_prime": round(l2_mp, 2),
                "log2_q_max_loose": round(l2_qmax, 2),
                "log2_T_a9_9": round(t_nm2, 2),
                "margin_a9_9_bits": round(t_nm2 - l2_qmax, 2),
                "a9_9_beats_qmax": t_nm2 > l2_qmax,
                "log2_T_a9_10": round(t_nm1, 2),
                "margin_a9_10_bits": round(t_nm1 - l2_qmax, 2),
                "a9_10_beats_qmax": t_nm1 > l2_qmax,
            }
        )

    n11_to_24: list[dict[str, object]] = []
    for n in range(11, 25):
        k = n - 1
        if n % 2 == 1:
            h = (n - 1) // 2
            l2_w0 = sum(math.comb(n - 1, n - 1 - m) * log2_a(k, m) for m in range(h + 1, n - 1))
            l2_pref = sum(math.comb(n, j) for j in range(2, h + 1))
        else:
            h = n // 2
            l2_w0 = sum(math.comb(n - 1, n - 1 - m) * log2_a(k, m) for m in range(h + 1, n - 1))
            l2_w0 += math.comb(n - 1, n - 1 - h) * (1.0 + log2_a(k, h))
            l2_pref = sum(math.comb(n, j) for j in range(2, h))
        l2_u = l2_pref + l2_w0
        odd_n = n
        while (odd_n & 1) == 0:
            odd_n >>= 1
        l2_mp = log2_a(k, n - 1) - math.log2(odd_n)
        l2_qmax = l2_u - l2_mp
        l2_an2 = log2_a(k, n - 2)
        t_nm2 = (n - 2) * l2_an2
        t_nm1 = (n - 1) * l2_an2
        n11_to_24.append(
            {
                "n": n,
                "k_stabilized": k,
                "log2_q_max_loose": round(l2_qmax, 2),
                "log2_T_an2_nm2": round(t_nm2, 2),
                "margin_nm2_bits": round(t_nm2 - l2_qmax, 2),
                "an2_nm2_beats_qmax": t_nm2 > l2_qmax,
                "log2_T_an2_nm1": round(t_nm1, 2),
                "margin_nm1_bits": round(t_nm1 - l2_qmax, 2),
                "an2_nm1_beats_qmax": t_nm1 > l2_qmax,
            }
        )

    return {"n11_k1_to_10": n11_k1_to_10, "n11_to_24_stabilized": n11_to_24}


def build_odd_n_r2_ge2_small(n: int) -> dict[tuple[int, int, int, int, int], int]:
    """Build exact odd-n r_2 >= 2 profile for n in (7, 9) for cross-checking."""
    assert n in (7, 9)
    h = (n - 1) // 2
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 4)] if h >= 4 else []
    prof: dict[tuple[int, int, int, int, int], int] = defaultdict(int)

    p_tri = [3, 5, 6]
    iso3_tri = sum(1 for t in l3 if any((t & e) == e for e in p_tri))
    b4_tri = sum(1 for x in l4 if any((x & e) == e for e in p_tri))
    prof[(3, iso3_tri, 0, b4_tri, 0)] += math.comb(n, 3)

    for r2 in range(2, n):
        p_es = [1 | (1 << u) for u in range(1, r2 + 1)]
        mult_p = n * math.comb(n - 1, r2)
        iso3_p = sum(1 for t in l3 if any((t & e) == e for e in p_es))
        b4_p = sum(1 for x in l4 if any((x & e) == e for e in p_es))
        r_sz = n - 1 - r2
        edges_r = [(1 << i) | (1 << j) for j in range(1, r_sz) for i in range(j)]
        reps = generate_graph_orbits(r_sz) if r_sz >= 1 else ((0, 1),)
        r_subs = {s: [sum(1 << x for x in c) for c in itertools.combinations(range(r_sz), s)] for s in range(0, 4)}
        for gmask, gorb in reps:
            g_es = [edges_r[i] for i in range(len(edges_r)) if (gmask >> i) & 1]
            ok_b3 = [bm for bm in r_subs[3 - r2] if all((bm & e) != 0 for e in g_es)] if (r2 <= 3 and r_sz >= 3 - r2) else []
            for b3_sub in range(1 << len(ok_b3)):
                b3_ms = [ok_b3[i] for i in range(len(ok_b3)) if (b3_sub >> i) & 1]
                b3_tot = len(g_es) + len(b3_ms)
                if h == 3:
                    prof[(r2, iso3_p, b3_tot, 0, 0)] += mult_p * gorb
                    continue
                a4_all = r_subs[3] if r_sz >= 3 else []
                b4_all = r_subs[4 - r2] if (r2 <= 4 and r_sz >= 4 - r2) else []
                b4_3 = (
                    b4_p
                    + sum(1 for x in a4_all if any((x & e) == e for e in g_es))
                    + sum(1 for x in b4_all if any((x & bm) == bm for bm in b3_ms))
                )
                ra_a4 = [x for x in a4_all if not any((x & e) == e for e in g_es) and all((x & bm) != 0 for bm in b3_ms)]
                ra_b4 = [x for x in b4_all if not any((x & bm) == bm for bm in b3_ms) and all((x & e) != 0 for e in g_es)]
                u_s, r_s = (ra_a4, ra_b4) if len(ra_a4) <= len(ra_b4) else (ra_b4, ra_a4)
                u_disj = [sum(1 << j for j, rv in enumerate(r_s) if (uv & rv) == 0) for uv in u_s]
                poly = bip_dp_2var(u_disj, (1 << len(r_s)) - 1)
                for (uc, ha), m_cnt in poly.items():
                    for j in range(ha + 1):
                        prof[(r2, iso3_p, b3_tot, b4_3, uc + j)] += mult_p * gorb * m_cnt * math.comb(ha, j)
    return dict(prof)


def cross_check_n7_n9_and_n11_bruteforce() -> dict[str, object]:
    """Cross-check odd-n evaluator on exact n=7 (with a5^5*a4), n=9 (with a7^7*a6), and small n=11 brute-force."""
    t0 = now_ms()
    # 1. Exact n = 7 (k = 1..6) via brute-force full intersecting-family check mod a_5^5 and a_5^5 * a_4
    full7 = (1 << 7) - 1
    l5_7 = [s for s in range(1, full7) if s.bit_count() == 5]
    l4_7 = [s for s in range(1, full7) if s.bit_count() == 4]
    l3_7 = [s for s in range(1, full7) if s.bit_count() == 3]
    l5_adj = [sum(1 << j for j in range(21) if (l5_7[i] | l5_7[j]) == full7) for i in range(21)]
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
    orb_reps7: dict[str, tuple[int, int]] = {}
    for m in ind5:
        rc = m.bit_count()
        if rc == 3:
            es = [l5_comp[i] for i in range(21) if (m >> i) & 1]
            key = "star3" if (es[0] & es[1] & es[2]) else "tri3"
        else:
            key = f"star{rc}"
        orb_reps7[key] = (m, orb_reps7[key][1] + 1) if key in orb_reps7 else (m, 1)

    orb7_data = []
    for _k, (m5, oc) in sorted(orb_reps7.items()):
        aes = [l5_comp[i] for i in range(21) if (m5 >> i) & 1]
        sl4 = [v for v in l4_7 if all((p & v) != p for p in aes)]
        sl4_set = set(sl4)
        sl3 = [c for c in l3_7 if all((p & c) != p for p in aes)]
        sl3_set = set(sl3)
        hw = [(full7 ^ v) in sl3_set for v in sl4]
        iso3 = sum(1 for c in sl3 if (full7 ^ c) not in sl4_set)
        # Bivariate IS on Cover_7(sl4)
        m4 = len(sl4)
        adj4 = [sum(1 << j for j in range(m4) if (sl4[i] | sl4[j]) == full7) for i in range(m4)]
        # Quick component memoization for n=7
        vis = [False] * m4
        poly_tot: dict[tuple[int, int], int] = {(0, 0): 1}
        for st in range(m4):
            if vis[st]:
                continue
            comp: list[int] = []
            stk = [st]
            vis[st] = True
            while stk:
                u = stk.pop()
                comp.append(u)
                nb = adj4[u]
                while nb:
                    lsb = nb & -nb
                    w = lsb.bit_length() - 1
                    if not vis[w]:
                        vis[w] = True
                        stk.append(w)
                    nb ^= lsb
            c_idx = {v: i for i, v in enumerate(comp)}
            c_adj = [sum(1 << c_idx[w] for w in comp if (adj4[v] >> w) & 1) for v in comp]
            c_t = [hw[v] for v in comp]
            memo: dict[int, dict[tuple[int, int], int]] = {}

            def solve7(rem: int, c_adj_l: list[int] = c_adj, c_t_l: list[bool] = c_t, memo_l: dict[int, dict[tuple[int, int], int]] = memo) -> dict[tuple[int, int], int]:
                if rem == 0:
                    return {(0, 0): 1}
                c_val = memo_l.get(rem)
                if c_val is not None:
                    return c_val
                lsb = rem & -rem
                bv = lsb.bit_length() - 1
                p0 = solve7(rem ^ lsb)
                p1 = solve7(rem & ~(c_adj_l[bv] | lsb))
                out = dict(p0)
                da = 1 if c_t_l[bv] else 0
                db = 0 if c_t_l[bv] else 1
                for (ia, ib), cf in p1.items():
                    out[(ia + da, ib + db)] = out.get((ia + da, ib + db), 0) + cf
                memo_l[rem] = out
                return out

            cp = solve7((1 << len(comp)) - 1)
            nxt_p: dict[tuple[int, int], int] = defaultdict(int)
            for (a1, b1), v1 in poly_tot.items():
                for (a2, b2), v2 in cp.items():
                    nxt_p[(a1 + a2, b1 + b2)] += v1 * v2
            poly_tot = dict(nxt_p)
        orb7_data.append((oc, m5.bit_count(), sum(hw), iso3, poly_tot))

    prof7 = build_odd_n_r2_ge2_small(7)
    for k in range(1, 7):
        a = [1, 1] + [a_block(k, m) for m in range(2, 6)]
        w2, w3 = a[2] - 1, a[3] - 1
        d_in = sum(
            oc * (w2 ** r5) * (a[5] ** (21 - r5)) * (a[4] ** iso3) * sum(cf * (w3 ** (ia + ib)) * (a[4] ** (na - ia)) for (ia, ib), cf in poly.items())
            for oc, r5, na, iso3, poly in orb7_data
        )
        g7 = (a[5] ** 15) * (a[4] ** 20)
        tilde_ex = (d_in - d_act_formula(k, 7)) // g7
        t1_7 = a[5] ** 5
        t2_7 = t1_7 * a[4]
        val_prof = sum(
            mult * (w2 ** r2) * (a[5] ** (6 - r2)) * (a[3] ** iso3) * (w3 ** b3) * (a[4] ** (15 - iso3 - b3))
            for (r2, iso3, b3, _, _), mult in prof7.items()
        )
        d_act_t7 = (a[2] ** 6) * (a[3] ** 15)
        assert tilde_ex % t1_7 == (val_prof - d_act_t7) % t1_7
        # Also verify odd-n extra_t2 star formula at n = 7: 2 * C(7, 2) * w2 * a5^5 * a3^5 * w3^10!
        extra_7 = 42 * w2 * (a[5] ** 5) * (a[3] ** 5) * (w3 ** 10)
        assert tilde_ex % t2_7 == (val_prof + extra_7 - d_act_t7) % t2_7

    # 2. Exact n = 9 cross-check (against known q0 mod 1e9+7 for k=4..8 + Garner shifted-frac check!)
    prof9 = build_odd_n_r2_ge2_small(9)
    assert len(prof9) == 387
    expected_n9_q0 = {4: 892394464, 5: 597569492, 6: 79862846, 7: 610974914, 8: 200515198}
    for k in range(4, 9):
        a = [1, 1] + [a_block(k, m) for m in range(2, 9)]
        mp9 = (a[8] + 18) // math.gcd(a[8], 18)
        pe7 = a_block_prime_powers(k, 7)
        exp7 = 7 if k == 4 else 6
        res_list = []
        for p, v7 in sorted(pe7.items()):
            ev = exp7 * v7
            mod_p = p ** ev
            tot_p = 0
            for (r2, iso3, b3, b4, f4), mult in prof9.items():
                term = (
                    (mult % mod_p)
                    * pow(a[2] - 1, r2, mod_p)
                    * pow(a[7], 8 - r2, mod_p)
                    * pow(a[3], iso3, mod_p)
                    * pow(a[3] - 1, b3, mod_p)
                    * pow(a[6], 28 - iso3 - b3, mod_p)
                    * pow(a[4], b4, mod_p)
                    * pow(a[4] - 1, f4, mod_p)
                    * pow(a[5], 56 - b4 - f4, mod_p)
                ) % mod_p
                tot_p = (tot_p + term) % mod_p
            d_act_p = (pow(a[2], 8, mod_p) * pow(a[3], 28, mod_p) * pow(a[4], 56, mod_p)) % mod_p
            q0_p = ((tot_p - d_act_p) * hensel_inv_prime_power(mp9, p, ev)) % mod_p
            res_list.append((q0_p, p, ev, mod_p))
        q0_mod, flo, fhi, _ = garner_and_shifted_frac(res_list)
        assert q0_mod == expected_n9_q0[k] and flo > 0 and fhi < (1 << 1024)
        if k == 8:
            dm_n9 = [DecMod(p_i, ev_i) for (_, p_i, ev_i, _) in res_list]
            plan_n9 = build_garner_dec_plan(dm_n9)
            rem_map_n9 = {p_i: int_to_dec(q0_i) for (q0_i, p_i, _, _) in res_list}
            m_dec, flo_d, fhi_d = garner_and_shifted_frac_dec(rem_map_n9, plan_n9)
            assert m_dec == q0_mod and flo_d == flo and fhi_d == fhi

    # 3. Verify K_9 max nonempty cross-intersecting sum == 16 (< 36)
    edges_k9 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(9), 2)]
    hit01_k9 = [e for e in edges_k9 if (e & 3) != 0]
    max_k9_cross = 0
    for sub in range(1, 1 << 15):
        g1 = [hit01_k9[i] for i in range(15) if (sub >> i) & 1]
        g0 = [e for e in edges_k9 if all((e & e1) != 0 for e1 in g1)]
        if g0 and len(g0) + len(g1) > max_k9_cross:
            max_k9_cross = len(g0) + len(g1)
    assert max_k9_cross == 16

    # 4. Direct brute-force cross-check of n=11 R-formula on small/dense (r2, F_3) configs (len(ra4), len(ra5) <= 14)
    n11 = 11
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 3)]
    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 4)]
    l5 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 5)]
    l6 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 6)]
    l7 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 7)]
    l8 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 8)]
    l9 = [sum(1 << x for x in c) for c in itertools.combinations(range(n11), 9)]
    rng = random.Random(77)
    a_t = [1, 1] + [rng.randrange(2, 20) for _ in range(8)]
    g11 = (a_t[9] ** 45) * (a_t[8] ** 120) * (a_t[7] ** 210) * (a_t[6] ** 252)

    bf_cases = [
        (6, [3], []),
        (5, [3, 5, 6, 9, 12], []),
        (5, [], []),
        (4, [(1 << u) | (1 << v) for u, v in itertools.combinations(range(6), 2)][6:], []),
        (3, [(1 << u) | (1 << v) for u, v in itertools.combinations(range(7), 2)][12:], []),
        (3, [], [0]),
        (2, [(1 << u) | (1 << v) for u, v in itertools.combinations(range(8), 2)][10:25], []),
    ]
    for r2, g_r, b3_r in bf_cases:
        f2 = [1 | (1 << u) for u in range(1, r2 + 1)]
        r_sz = n11 - 1 - r2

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
        assert len(ra4_s) <= 14 and len(ra5_s) <= 14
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
            ok7 = sum(1 for s in c7_s if (2047 ^ s) not in f4_set)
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

        # Fast R-formula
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

    return {
        "elapsed_ms": now_ms() - t0,
        "n7_k1_to_6_exact_t1_and_t2_match": True,
        "n9_k4_to_8_r2_ge2_and_garner_match": True,
        "k9_max_nonempty_cross_sum": max_k9_cross,
        "n11_bruteforce_7_configs_match": True,
    }


def build_n11_r2_ge2_profile() -> tuple[dict[tuple[int, int, int, int, int, int, int, int, int], int], dict[str, object]]:
    """Build exact n=11 profile for r_2 >= 3 (all b_3) and r_2 = 2 (b_3 >= 15)."""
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

    meta = {
        "build_sec": round(time.perf_counter() - t0, 3),
        "unique_terms": len(prof),
        "r2_eq_2_min_b3_included": 15,
    }
    return dict(prof), meta


def prove_n11_k6_to_10(prof: dict[tuple[int, int, int, int, int, int, int, int, int], int]) -> dict[str, object]:
    """Prove D_{11}(k) not in Z for all k = 6..10 (stabilized k >= 10) via triple-modulus DecMod CRT."""
    t0 = time.perf_counter()
    d_cls = decimal.Decimal

    def exact_pows(base: int, lim: int) -> list[int]:
        arr = [1] * (lim + 1)
        for i in range(1, lim + 1):
            arr[i] = arr[i - 1] * base
        return arr

    dm_cache: dict[tuple[int, int], DecMod] = {}

    def get_dm(p: int, e_exp: int) -> DecMod:
        key = (p, e_exp)
        dm_obj = dm_cache.get(key)
        if dm_obj is None:
            dm_obj = DecMod(p, e_exp)
            dm_cache[key] = dm_obj
        return dm_obj

    garner_plan_cache: dict[tuple[tuple[int, int], ...], dict[str, object]] = {}

    def get_garner_plan(pe_tgt: dict[int, int]) -> dict[str, object]:
        key = tuple(sorted(pe_tgt.items()))
        plan = garner_plan_cache.get(key)
        if plan is None:
            plan = build_garner_dec_plan([get_dm(p, e_exp) for p, e_exp in key])
            garner_plan_cache[key] = plan
        return plan

    certs: list[dict[str, object]] = []
    for k in range(6, 11):
        tk0 = time.perf_counter()
        a = [1, 1] + [a_block(k, m) for m in range(2, 9)]  # m <= 8 strictly!
        w2, w3, w4, w5 = a[2] - 1, a[3] - 1, a[4] - 1, a[5] - 1
        t6 = a[6] + w5

        g_11 = 11 if k >= 5 else 1
        assert (a_block_mod(k, 10, 22) + 22) % 22 == (11 if k >= 5 else 0)

        # Pure-integer q_max(11, k) upper bound without materializing m >= 9 or 14M-bit products:
        # Rigorous proof of 2^385 slack (vs 1012 unrestricted sum; 627-bit slack):
        # prod_{s=2}^5 (1 + w_s / a_{11-s})^{C(11, s)} <= (1 + 2^{-11})^{1012} < 2.
        assert sum(math.comb(11, j) for j in range(2, 6)) == 1012
        assert 1012 - 385 == 627
        assert all((a[s] - 1) * 2048 < a[11 - s] for s in range(3, 6))
        assert (a[2] - 1) * 2048 < a[8]
        assert (Fraction(2049, 2048) ** 1012) < 2
        pe10 = a_block_prime_powers(k, 10)
        pe9 = a_block_prime_powers(k, 9)
        pe8 = a_block_prime_powers(k, 8)
        pe7 = a_block_prime_powers(k, 7)
        pe6 = a_block_prime_powers(k, 6)

        # Verify r_2 = 1 full-star add[5] = 28615 > v_5(a_8) (vanishes in 5-adic channel; survives in 3, 7 only)
        def vp_int_small(val_i: int, p_v: int) -> int:
            c_v = 0
            while val_i % p_v == 0:
                val_i //= p_v
                c_v += 1
            return c_v

        pe_3 = a_block_prime_powers(k, 3)
        pe_4 = a_block_prime_powers(k, 4)
        pe_5 = a_block_prime_powers(k, 5)
        add_r2_1 = {
            p_ch: (
                vp_int_small(110, p_ch)
                + vp_int_small(w2, p_ch)
                + 9 * pe_3.get(p_ch, 0)
                + 36 * vp_int_small(w3, p_ch)
                + 120 * pe_4.get(p_ch, 0)
                + 210 * pe_5.get(p_ch, 0)
            )
            for p_ch in (3, 5, 7)
        }
        assert add_r2_1[5] == 28615 and add_r2_1[5] > pe8[5]
        assert add_r2_1[3] == 12996 < pe8[3] and add_r2_1[7] == 22449 < pe8[7]

        a9_lo, a9_hi = pe_log2_bounds(pe9)
        a8_lo, a8_hi = pe_log2_bounds(pe8)
        assert a9_lo > a8_hi  # proves (a[2] - 1) * 2048 < a[8] < A(k, 9) without materializing A(k, 9)
        a7_lo, a7_hi = pe_log2_bounds(pe7)
        a6_lo, a6_hi = pe_log2_bounds(pe6)
        a10_lo, a10_hi = pe_log2_bounds(pe10)
        gl, gh = int_log2_bounds(g_11) if g_11 > 1 else (0, 0)
        mp_lo = a10_lo - gh
        mp_hi = a10_hi - gl + 1  # +1 strictly absorbs +22/g_11 << 3^{-512}
        u_hi = 385 * D_LOG + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi
        qmax_hi = u_hi - mp_lo
        qmax_hi_bits = qmax_hi // D_LOG + 1
        u_hi_1012 = 1012 * D_LOG + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi
        qmax_1012_hi_bits = (u_hi_1012 - mp_lo) // D_LOG + 1

        # Group prof terms via small_4 -> grp5 -> collapsed in Python int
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

        by_98_e6: dict[tuple[int, int], dict[int, dict[int, list[tuple[int, int]]]]] = defaultdict(
            lambda: defaultdict(dict)
        )
        temp_98: dict[tuple[int, int], dict[int, dict[int, list[tuple[int, int]]]]] = defaultdict(
            lambda: defaultdict(lambda: defaultdict(list))
        )
        for (e9, e8, e7, e6_b, ha), sv in collapsed.items():
            if sv:
                temp_98[(e9, e8)][e7][e6_b].append((ha, sv))
        for k98, e7_m in temp_98.items():
            for e7_v, e6_m in e7_m.items():
                by_98_e6[k98][e7_v] = dict(e6_m)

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
        ex3_small_d_full = int_to_dec(110 * w2 * (a[3] ** 9) * (w3 ** 36) * pa4[120] * pa5[210])

        # Define T1, T2 (both | a_9^9) and T3 (| a_9^9 * a_8)
        primes_ch = (3, 5, 7, 11, 13)
        pe_t1 = {3: 9 * pe9[3], 5: 8 * pe9[5], 7: 9 * pe9[7], 11: 9 * pe9[11], 13: 8 * pe9[13]}
        pe_t2 = {3: 9 * pe9[3], 5: 9 * pe9[5], 7: 9 * pe9[7], 11: 9 * pe9[11], 13: 8 * pe9[13]}
        pe_t3 = {
            3: 9 * pe9[3] + pe8[3],
            5: 9 * pe9[5] + pe8[5],
            7: 9 * pe9[7] + pe8[7],
            11: 9 * pe9[11],
            13: 8 * pe9[13],
        }

        def eval_n11_channels(pe_target: dict[int, int]) -> dict[int, decimal.Decimal]:
            res_map: dict[int, decimal.Decimal] = {}
            for p in primes_ch:
                e_ev = pe_target[p]
                v9 = pe9[p]
                v8 = pe8[p]
                v7 = pe7[p]
                v6 = pe6[p]
                # Rigorously verify that omitted r2=0 (e9=10) and r2=2, b3<=14 (e8>=14) vanish mod p^{e_ev}
                assert 10 * v9 >= e_ev, f"r2=0 non-vanishing at p={p}, k={k}"
                assert 8 * v9 + 14 * v8 >= e_ev, f"r2=2,b3<=14 non-vanishing at p={p}, k={k}"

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

                a9_l2_floor = a_block_log2(k, 9)

                def build_u9_mod(dm_target: DecMod, p_val: int = p) -> decimal.Decimal:
                    mod_bits = (pe_log2_bounds({p_val: dm_target.e})[1] // D_LOG) + 1
                    assert mod_bits < a9_l2_floor, (
                        f"Refusing u9 mod {p_val}^{dm_target.e} ({mod_bits}b >= {a9_l2_floor}b)"
                    )
                    pe9_u: dict[int, int] = {}
                    for b in range(1, min(k, 9) + 1):
                        exp_b = stirling2(9, b) << (9 - b)
                        val = 2 * b + 1
                        while val % p_val == 0:
                            val //= p_val
                        d_f = 3
                        while d_f * d_f <= val:
                            if val % d_f == 0:
                                cnt_f = 0
                                while val % d_f == 0:
                                    val //= d_f
                                    cnt_f += 1
                                pe9_u[d_f] = pe9_u.get(d_f, 0) + cnt_f * exp_b
                            d_f += 2
                        if val > 1:
                            pe9_u[val] = pe9_u.get(val, 0) + exp_b
                    u9_val = d_cls(1)
                    for q_u, e_u in sorted(pe9_u.items(), reverse=True):
                        u9_val = dm_target.mul(u9_val, dm_target.pow(d_cls(q_u), e_u))
                    return dm_target.mod(u9_val)

                dm_e9 = {e9: get_dm(p, e_ev - e9 * v9) for e9 in (7, 8) if e9 * v9 < e_ev}
                e9_sums: dict[int, decimal.Decimal] = {}
                for e9, e8_list in sorted(by_e9.items()):
                    d_loc = dm_e9.get(e9, dm)
                    a8_l = d_loc.mod(a8_d_full)
                    e8_sums = {e8: d_loc.mod(s8d) for e8, s8d in e8_list}
                    cur_e = max(e8_sums)
                    sum_e9 = e8_sums[cur_e]
                    thresh = 2 * d_loc.K - 75_000
                    for nxt_e in range(cur_e - 1, -1, -1):
                        sum_e9 = DEC_CTX_EX.multiply(sum_e9, a8_l)
                        if sum_e9.adjusted() + 1 > thresh:
                            sum_e9 = d_loc.mod(sum_e9)
                        if nxt_e in e8_sums:
                            sum_e9 = DEC_CTX_EX.add(sum_e9, e8_sums[nxt_e])
                    sum_e9 = d_loc.mod(sum_e9)
                    if sum_e9:
                        e9_sums[e9] = sum_e9

                tot = d_cls(0)
                if e9_sums:
                    # Factor a_9^{e9} = p^{e9*v9} u_9^{e9} without ever materializing a_9 or u_9 >= A(k, 9):
                    # - For e9 = 7, 8 (and all e9 when p^{e_ev} < A(k,9)), compute u_9 mod p^{e_ev - e9*v9} (< A(k,9)).
                    # - For 1 <= e9 <= 6 with p^{e_ev - e9*v9} >= A(k,9), fold prime powers p_q^{e9} directly into e9_sums[e9].
                    dm_full_lt_a9 = ((pe_log2_bounds({p: e_ev})[1] // D_LOG) + 1) < a9_l2_floor
                    u9_full_lt: decimal.Decimal | None = None
                    small_e9s = [e9 for e9 in sorted(e9_sums) if 1 <= e9 <= 6 and not dm_full_lt_a9]
                    p_q_pows: dict[int, dict[int, decimal.Decimal]] = {}
                    p_p_pows: dict[int, decimal.Decimal] = {}
                    if small_e9s:
                        max_se9 = max(small_e9s)
                        p1_p = dm.pow(d_cls(p), v9)
                        cur_pp = d_cls(1)
                        for idx_e in range(1, max_se9 + 1):
                            cur_pp = dm.mul(cur_pp, p1_p)
                            p_p_pows[idx_e] = cur_pp
                        for q_val, q_exp in sorted(pe9.items()):
                            if q_val == p:
                                continue
                            q1_p = dm.pow(d_cls(q_val), q_exp)
                            p_q_pows[q_val] = {}
                            cur_qq = d_cls(1)
                            for idx_e in range(1, max_se9 + 1):
                                cur_qq = dm.mul(cur_qq, q1_p)
                                p_q_pows[q_val][idx_e] = cur_qq

                    for e9, s_e9 in sorted(e9_sums.items()):
                        if e9 == 0:
                            term = dm.mod(s_e9)
                        elif e9 in dm_e9:
                            dm_loc = dm_e9[e9]
                            u9_loc = build_u9_mod(dm_loc)
                            acc_loc = dm_loc.mul(dm_loc.mod(s_e9), dm_loc.pow(u9_loc, e9))
                            term = dm.mod(DEC_CTX_EX.multiply(acc_loc, DEC_CTX_EX.power(d_cls(p), e9 * v9)))
                        elif dm_full_lt_a9:
                            if u9_full_lt is None:
                                u9_full_lt = build_u9_mod(dm)
                            p_pow = dm.pow(d_cls(p), e9 * v9)
                            term = dm.mul(dm.mul(dm.mod(s_e9), dm.pow(u9_full_lt, e9)), p_pow)
                        else:
                            # Weighted accumulator: multiply by p^{e9*v9} first, then fold each q^{e9*exp_q} individually
                            assert 1 <= e9 <= 6
                            term = dm.mul(dm.mod(s_e9), p_p_pows[e9])
                            for q_val, q_map in p_q_pows.items():
                                term = dm.mul(term, q_map[e9])
                        tot = DEC_CTX_EX.add(tot, term)
                        if tot >= dm.M:
                            tot = DEC_CTX_EX.subtract(tot, dm.M)

                # Unique surviving r_2 = 1 full-star term (survives mod T3 at p in {3, 7}; vanishes at p = 5 since add[5] = 28615 > v_5(a_8))!
                if e_ev > 9 * v9:
                    dm_9 = get_dm(p, e_ev - 9 * v9)
                    u9_9 = build_u9_mod(dm_9)
                    ex_loc = dm_9.mul(dm_9.mod(ex3_small_d_full), dm_9.pow(u9_9, 9))
                    if p == 5:
                        assert ex_loc == d_cls(0)
                    else:
                        extra_t3 = DEC_CTX_EX.multiply(ex_loc, DEC_CTX_EX.power(d_cls(p), 9 * v9))
                        tot = dm.mod(DEC_CTX_EX.add(tot, extra_t3))

                d_act_p = dm.mod(dact_d_full)
                net_p = DEC_CTX_EX.subtract(tot, d_act_p)
                if net_p < 0:
                    net_p = DEC_CTX_EX.add(net_p, dm.M)

                if p == 11 and g_11 == 11:
                    dm_p1 = get_dm(11, e_ev + 1)
                    a10 = d_cls(1)
                    for b in range(1, min(k, 10) + 1):
                        fac10 = dm_p1.pow(d_cls(2 * b + 1), stirling2(10, b) << (10 - b))
                        a10 = dm_p1.mul(a10, fac10)
                    a10 = dm_p1.mod(DEC_CTX_EX.add(a10, d_cls(22)))
                    mp_d = dm.mod(dec_div_exact_small(a10, 11))
                    e0 = (e_ev + 15) >> 4
                    m0 = 11 ** e0
                    mp0 = ((a_block_mod(k, 10, m0 * 11) + 22) // 11) % m0
                else:
                    a10 = d_cls(1)
                    for b in range(1, min(k, 10) + 1):
                        fac10 = dm.pow(d_cls(2 * b + 1), stirling2(10, b) << (10 - b))
                        a10 = dm.mul(a10, fac10)
                    m_num = dm.mod(DEC_CTX_EX.add(a10, d_cls(22)))
                    if g_11 == 1:
                        mp_d = m_num
                    else:
                        m11 = dec_mod_small(dm.M, 11)
                        n11 = dec_mod_small(m_num, 11)
                        c11 = ((-n11) * pow(m11, -1, 11)) % 11
                        mp_d = dec_div_exact_small(DEC_CTX_EX.add(m_num, DEC_CTX_EX.multiply(d_cls(c11), dm.M)), 11)
                    e0 = (e_ev + 15) >> 4
                    m0 = p ** e0
                    mp0 = ((a_block_mod(k, 10, m0) + 22) * pow(g_11, -1, m0)) % m0

                inv_mp = hensel_inv_dec(mp_d, dm, mp0, e0)
                res_map[p] = dm.mul(net_p, inv_mp)
            return res_map

        res_t3 = eval_n11_channels(pe_t3)
        res_t1 = {p: get_dm(p, pe_t1[p]).mod(res_t3[p]) for p in primes_ch}
        res_t2 = {p: get_dm(p, pe_t2[p]).mod(res_t3[p]) for p in primes_ch}

        # Independent direct precision cross-check at T1 for k=6 and k=10 (verifies channel truncations match!)
        if k in (6, 10):
            res_t1_direct = eval_n11_channels(pe_t1)
            assert all(res_t1_direct[p] == res_t1[p] for p in primes_ch)
        assert all(pe_t1[p] <= pe_t2[p] <= pe_t3[p] for p in primes_ch)

        mod1, flo1, _fhi1 = garner_and_shifted_frac_dec(res_t1, get_garner_plan(pe_t1))
        mod2, flo2, _fhi2 = garner_and_shifted_frac_dec(res_t2, get_garner_plan(pe_t2))
        mod3, flo3, _fhi3 = garner_and_shifted_frac_dec(res_t3, get_garner_plan(pe_t3))

        t1_lo, _ = pe_log2_bounds(pe_t1)
        t2_lo, _ = pe_log2_bounds(pe_t2)
        t3_lo, _ = pe_log2_bounds(pe_t3)

        # Rigorous integer bit lower bound for q_0(T_i):
        # q_0 >= (flo / 2^1024) * T => log2(q_0) >= log2(T) + (flo.bit_length() - 1 - 1024)
        q1_lo_bits = (t1_lo // D_LOG) + (flo1.bit_length() - 1) - 1024
        q2_lo_bits = (t2_lo // D_LOG) + (flo2.bit_length() - 1) - 1024
        q3_lo_bits = (t3_lo // D_LOG) + (flo3.bit_length() - 1) - 1024

        assert q1_lo_bits > qmax_hi_bits and q2_lo_bits > qmax_hi_bits and q3_lo_bits > qmax_hi_bits
        assert q1_lo_bits > qmax_1012_hi_bits
        certs.append(
            {
                "k": k,
                "stabilized_for_ge_10": k == 10,
                "proved_D11_k_not_in_Z": True,
                "gcd_M_22": g_11,
                "M_prime_bits_range": [mp_lo // D_LOG, mp_hi // D_LOG + 1],
                "q_max_loose_upper_bits": qmax_hi_bits,
                "q_max_loose_1012_upper_bits": qmax_1012_hi_bits,
                "exponent_sum_slack_385_vs_1012_bits": 627,
                "r2_eq_1_add_5_valuation": add_r2_1[5],
                "r2_eq_1_vanishes_in_p5": True,
                "T1_label": "3^{9v3}*5^{8v5}*7^{9v7}*11^{9v11}*13^{8v13}",
                "T1_bits_lower": t1_lo // D_LOG,
                "q0_T1_bits_lower": q1_lo_bits,
                "q0_T1_margin_over_qmax_bits": q1_lo_bits - qmax_hi_bits,
                "q0_T1_mod_1e9p7": mod1,
                "T2_label": "3^{9v3}*5^{9v5}*7^{9v7}*11^{9v11}*13^{8v13}",
                "T2_bits_lower": t2_lo // D_LOG,
                "q0_T2_bits_lower": q2_lo_bits,
                "q0_T2_margin_over_qmax_bits": q2_lo_bits - qmax_hi_bits,
                "q0_T2_mod_1e9p7": mod2,
                "T3_label": "3^{9v3+v8}*5^{9v5+v8}*7^{9v7+v8}*11^{9v11}*13^{8v13}",
                "T3_bits_lower": t3_lo // D_LOG,
                "q0_T3_bits_lower": q3_lo_bits,
                "q0_T3_margin_over_qmax_bits": q3_lo_bits - qmax_hi_bits,
                "q0_T3_mod_1e9p7": mod3,
                "triple_modulus_consistency": True,
                "elapsed_sec": round(time.perf_counter() - tk0, 3),
            }
        )
        print(
            f"    [n=11 k={k:2d}] T1(+{q1_lo_bits - qmax_hi_bits}), T2(+{q2_lo_bits - qmax_hi_bits}), "
            f"T3(+{q3_lo_bits - qmax_hi_bits}), mod_T1={mod1}, mod_T2={mod2}, mod_T3={mod3} in {certs[-1]['elapsed_sec']}s",
            flush=True,
        )

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "proved_n11_all_k_ge_6": all(c["proved_D11_k_not_in_Z"] for c in certs),
        "k6_to_10_certificates": certs,
    }


def main() -> int:
    t_start = now_ms()
    print("=== CAR-O03 Next-Frontier Engine: Finite-Phase Criterion & n = 11 ===", flush=True)

    print("1. Running Target A (Delta(t) c=4,5,8 cross-checks, p=17 exact, p=257/65537/Proth scans)...", flush=True)
    target_a = run_target_a_finite_phase_scans()
    print(
        f"   Target A DONE in {target_a['elapsed_ms']} ms: certified_k={target_a['total_certified_k_count']} "
        f"(+{target_a['newly_certified_k_count']}), p17 r=2 nonzero fractions: "
        "k=2,4 -> 1; k=3,5 -> 15/16; k=6 -> 31/32; k=7 -> 57/64",
        flush=True,
    )

    print("2. Mapping n = 11..24 bit lengths & n = 11 (k = 1..10) barriers...", flush=True)
    bit_map = map_n11_to_24_bit_lengths()
    print("   Bit-length map DONE (n=11 k>=6 a_9^9 > qmax; n=12 a_10^10 fails, a_10^11 passes; n>=13 fails)", flush=True)

    print("3. Running odd-n cross-checks (n=7, n=9 Garner, K_9 cross-sum, n=11 brute-force)...", flush=True)
    cc = cross_check_n7_n9_and_n11_bruteforce()
    print(f"   Cross-checks PASS in {cc['elapsed_ms']} ms!", flush=True)

    print("4. Building n = 11 r_2 >= 2 profile (r_2>=3 full + r_2=2 b_3>=15)...", flush=True)
    prof11, prof11_meta = build_n11_r2_ge2_profile()
    print(f"   Built n=11 profile in {prof11_meta['build_sec']}s ({prof11_meta['unique_terms']} terms)", flush=True)

    print("5. Proving D_{11}(k) not in Z for all k >= 6 (k=6..10, triple-modulus Garner CRT)...", flush=True)
    n11_proofs = prove_n11_k6_to_10(prof11)
    print(f"   n=11 k>=6 proofs DONE in {n11_proofs['elapsed_sec']}s! Proved all k>=6: {n11_proofs['proved_n11_all_k_ge_6']}", flush=True)

    payload = {
        "schema_version": "1.0",
        "total_elapsed_ms": now_ms() - t_start,
        "target_a_finite_phase_criterion": target_a,
        "target_b_n11_to_24_bit_lengths": bit_map,
        "target_b_odd_n_crosschecks": cc,
        "target_b_n11_profile_meta": prof11_meta,
        "target_b_n11_k6_to_10_proofs": n11_proofs,
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    out_path = DATA_DIR / "results_k13_32_n11.json"
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
