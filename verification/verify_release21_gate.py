#!/usr/bin/env python3
"""Standalone pure-stdlib verification engine for CAR-O03 Release 21.

ZERO imports from src/. Pure Python stdlib only (int / Fraction / trapped Decimal / math).
Enforces the Homonym Firewall (explicit D_n(k), aligned (n, k) <-> O_{k,n}, and distinct counting layers) and strict m <= 8 non-materialization:
- Always write D_n(k) with explicit (k), align (n, k) <-> O_{k,n}, and keep
  |L(n, k)|, fiber_n(k), |O_{k,n}|, M(n, k), and M'(n, k) strictly distinct.
- NEVER materialize big-integer A(k, m) for m >= 9.
- Enforce LF-only (0 CR), zero caches/binaries inside workspace, Rust binaries strictly in %TEMP%.
"""

from __future__ import annotations

import ast
import copy
import decimal
import hashlib
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = ROOT / "src"
DATA_DIR = ROOT / "data"
VERIF_DIR = ROOT / "verification"

MOD_CKSUM = 1_000_000_007
D_LOG_PRIMARY = 100_000
D_LOG_ALT = 150_000

ARENA_TOK = "Arena" + "Scheduling"
QUARANTINED_TOK = "cbs_vfr" + "_s2_tradeoff"
EXCLUDED_TOKENS = tuple(
    a + b
    for a, b in (
        ("crib", "_git"),
        ("factory", "2"),
        ("post_rsa", "_expedition"),
        ("anti" + "gravity", "workspaces"),
        ("inkpool_aliquot", "_crypto"),
        ("analytic_special", "_functions_notes"),
        ("quadratic_class", "_complexity_notes"),
        ("ksa_calc", "_kr_edition"),
        ("ksa_la", "_kr_edition"),
        ("etc\\", chr(36) + "out"),
        ("as" + "traworkloop", "runs"),
        ("gp" + "t_mis", "align"),
        ("fuse_k", "_twin"),
        ("sqx", "_platform"),
    )
)
PATENT_TOKENS = tuple(
    a + b
    for a, b in (
        ("clt0_conflict", "_layer"),
        ("external", "-patent_"),
        ("165453", ".101"),
    )
)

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

EXPECTED_SRC_FILES = (
    "general_car_o03_shifts.py",
    "attack_car_o03_n9_n10.py",
    "attack_n10_k3.py",
    "attack_n9_k1.py",
    "attack_k13_32_and_n11.py",
    "prove_n11_k5.py",
    "attack_k18_p257.py",
    "solve_n9_k1_4plus5.py",
    "kg94_4plus5.rs",
    "prove_n12_k11.py",
    "n12_k11_ntt.rs",
)

EXPECTED_DATA_FILES = (
    "results_l1b_general.json",
    "results_l1b_n9.json",
    "results_n10_k3.json",
    "results_n9_k1.json",
    "results_k13_32_n11.json",
    "results_n11_k5.json",
    "results_k18_p257.json",
    "results_n9_k1_4plus5.json",
    "results_n12_k11.json",
)

EXPECTED_ROOT_FILES = (
    "README.md",
    "ERRATUM_v1_0_1.md",
    "LICENSE",
    "LICENSE-text",
    "CITATION.cff",
    ".zenodo.json",
    ".gitignore",
)


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Number-Theoretic, Trapped-Decimal, & Log2 Primitives
# ---------------------------------------------------------------------------


def strict_json_loads(path: Path) -> Any:
    """Parse JSON strictly, rejecting NaN/Infinity constants."""

    def _bad_const(val: str) -> Any:
        raise AssertionError(f"Non-finite JSON constant {val!r} in {path.name}")

    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_bad_const)


@lru_cache(maxsize=None)
def stirling2_ie(m: int, b: int) -> int:
    """Exact Stirling number S(m, b) via inclusion-exclusion."""
    if m == 0 and b == 0:
        return 1
    if m <= 0 or b <= 0 or b > m:
        return 0
    total = 0
    for j in range(b + 1):
        term = math.comb(b, j) * (j**m)
        total += -term if (b - j) % 2 else term
    fact_b = math.factorial(b)
    assert total % fact_b == 0
    return total // fact_b


def a_block_small(k: int, m: int) -> int:
    """Exact A(k, m) strictly guarded to m <= 8 (never materializes m >= 9)."""
    assert 0 <= m <= 8, f"Refusing exact big-int a_block for m={m} >= 9"
    if m <= 1:
        return 3 if (m == 1 and k >= 1) else 1
    out = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2_ie(m, b) << (m - b)
        out *= (2 * b + 1) ** exp
    return out


def a_block_prime_powers(k: int, m: int) -> dict[int, int]:
    """Exact prime-power factorization {p: v_p(A(k, m))} without materializing A(k, m)."""
    if m <= 1:
        return {3: 1} if (m == 1 and k >= 1) else {}
    pe: dict[int, int] = {}
    for b in range(1, min(k, m) + 1):
        exp = stirling2_ie(m, b) << (m - b)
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
def int_log2_bounds(base: int, d_log: int = D_LOG_PRIMARY) -> tuple[int, int]:
    """Return (lo, hi) with 2^lo <= base^d_log < 2^hi and hi = lo + 1."""
    bl = (base**d_log).bit_length()
    return bl - 1, bl


def pe_log2_bounds(pe: dict[int, int], d_log: int = D_LOG_PRIMARY) -> tuple[int, int]:
    """Pure-integer outward bounds [lo, hi) for d_log * log2(prod p^e)."""
    lo = 0
    hi = 0
    for base, exp in pe.items():
        if exp:
            bl, bh = int_log2_bounds(base, d_log)
            lo += exp * bl
            hi += exp * bh
    return lo, hi


@lru_cache(maxsize=None)
def floor_log2_a_block_lb(k: int, m: int, d_log: int = D_LOG_PRIMARY) -> int:
    """Pure-integer lower bound on floor(log2(A(k, m))) without materializing A(k, m)."""
    lo, _ = pe_log2_bounds(a_block_prime_powers(k, m), d_log)
    return lo // d_log


def a_block_mod(k: int, m: int, mod: int) -> int:
    """Exact A(k, m) mod mod, enforcing non-materialization mod_bits < floor(log2 A(k, m)) for m >= 9."""
    if m >= 9:
        assert mod > 0
        if m <= 100:
            assert mod.bit_length() < floor_log2_a_block_lb(k, m)
        else:
            assert mod.bit_length() < (1 << (m - 1))
    if mod == 1:
        return 0
    if m <= 1:
        return (3 if (m == 1 and k >= 1) else 1) % mod
    out = 1
    for b in range(1, min(k, m) + 1):
        exp = stirling2_ie(m, b) << (m - b)
        out = (out * pow(2 * b + 1, exp, mod)) % mod
    return out


def a_block_log2(k: int, m: int) -> int:
    """Pure-integer lower bound on floor(log2 A(k, m)) without floats or materializing A(k, m)."""
    return floor_log2_a_block_lb(k, m)


def m_prime_small(n: int, k: int) -> int:
    """Exact reduced modulus M'(n, k) = (A(k, n-1) + 2n) / gcd(A(k, n-1), n) for n <= 9."""
    assert n <= 9
    ek = a_block_small(k, n - 1)
    return (ek + 2 * n) // math.gcd(ek, n)


def d_act_small(n: int, k: int) -> int:
    """Exact d_act(n, k) = prod_{m=2}^{n-2} A(k, m)^{comb(n-1, m-1)} for n <= 10."""
    assert n <= 10
    out = 1
    for m in range(2, n - 1):
        out *= a_block_small(k, m) ** math.comb(n - 1, m - 1)
    return out


def d_act_mod(n: int, k: int, mod: int) -> int:
    """Exact d_act(n, k) mod mod without constructing unreduced high powers."""
    assert n <= 10
    out = 1 % mod
    for m in range(2, n - 1):
        out = (out * pow(a_block_small(k, m), math.comb(n - 1, m - 1), mod)) % mod
    return out


def vp(n_val: int, p: int) -> int:
    """Exact p-adic valuation v_p(n_val) for positive integer n_val."""
    assert n_val > 0
    c = 0
    while n_val % p == 0:
        n_val //= p
        c += 1
    return c


def is_prime_det_64(n: int) -> bool:
    """Deterministic Miller-Rabin primality test valid for all n < 2^{64}."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_prime_mr(n: int) -> bool:
    """Deterministic 64-bit Miller-Rabin and strong probable-prime test above 2^{64}."""
    if n < (1 << 64):
        return is_prime_det_64(n)
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for bp in bases:
        if n % bp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for bp in bases:
        x = pow(bp, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sieve_primes_up_to(limit: int) -> list[int]:
    """Sieve of Eratosthenes returning all primes <= limit."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if is_p[p]:
            start = p * p
            is_p[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [i for i, fl in enumerate(is_p) if fl]


def kk_clique_upper(m: int, j: int) -> int:
    """Kruskal-Katona upper bound on j-cliques in an m-edge graph."""
    x = 0
    while math.comb(x + 1, 2) <= m:
        x += 1
    y = m - math.comb(x, 2)
    return math.comb(x, j) + (math.comb(y, j - 1) if j >= 1 else 0)


def int_to_dec(n_val: int, cutoff: int = 4096) -> decimal.Decimal:
    """Convert non-negative Python int to exact Decimal via binary splitting."""
    if n_val == 0:
        return decimal.Decimal(0)
    bl = n_val.bit_length()
    if bl <= cutoff:
        return decimal.Decimal(n_val)
    half = bl >> 1
    hi = int_to_dec(n_val >> half, cutoff)
    lo = int_to_dec(n_val & ((1 << half) - 1), cutoff)
    p2 = DEC_CTX_EX.power(decimal.Decimal(2), half)
    return DEC_CTX_EX.add(DEC_CTX_EX.multiply(hi, p2), lo)


def dec_mod_small(x_dec: decimal.Decimal, d_int: int) -> int:
    """Exact x_dec mod d_int via chunked decimal base reduction."""
    s = str(x_dec)
    rem = 0
    for idx in range(0, len(s), 9):
        chunk = s[idx : idx + 9]
        rem = (rem * (10 ** len(chunk)) + int(chunk)) % d_int
    return rem


def dec_div_exact_small(x_dec: decimal.Decimal, d_int: int) -> decimal.Decimal:
    """Exact quotient x_dec // d_int asserting zero remainder."""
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
    """Independent trapped-Decimal Barrett modular arithmetic mod p^e."""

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
        _, self.tenk_mod = self._barrett_lt2k(DEC_CTX_EX.power(d_cls(10), self.K))

    def _barrett_lt2k(self, x: decimal.Decimal) -> tuple[decimal.Decimal, decimal.Decimal]:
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

    def mod(self, x: decimal.Decimal) -> decimal.Decimal:
        assert x >= 0
        if x < self.M:
            return x
        k_digs = self.K
        while x.adjusted() + 1 > 2 * k_digs:
            hi = DEC_CTX_FL.to_integral_value(DEC_CTX_FL.scaleb(x, -k_digs))
            lo = DEC_CTX_EX.subtract(x, DEC_CTX_EX.scaleb(hi, k_digs))
            r_hi = self.mod(hi)
            x = DEC_CTX_EX.add(DEC_CTX_EX.multiply(r_hi, self.tenk_mod), lo)
        return self._barrett_lt2k(x)[1]

    def mul(self, a: decimal.Decimal, b: decimal.Decimal) -> decimal.Decimal:
        return self.mod(DEC_CTX_EX.multiply(a, b))

    def _pow_core(self, base: decimal.Decimal, exp: int) -> decimal.Decimal:
        res = decimal.Decimal(1)
        rem = exp
        while rem:
            if rem & 1:
                res = self.mul(res, base)
            rem >>= 1
            if rem:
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
    """Pure-int outward bounds on M'(10, k) without materializing A(k, 9)."""
    pe9 = a_block_prime_powers(k, 9)
    g_10 = 5 if k >= 2 else 1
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


def _ensure_temp_rust_binary(rs_name: str, exe_name: str, opt_flags: list[str]) -> Path:
    """Compile a zero-crate Rust solver strictly into %TEMP% keyed by source SHA-256 + flags."""
    rs_path = SRC_DIR / rs_name
    assert rs_path.is_file(), f"Missing Rust source: {rs_path}"
    temp_dir = Path(os.environ.get("TEMP") or tempfile.gettempdir())
    key_hash = hashlib.sha256(rs_path.read_bytes() + repr(opt_flags).encode("utf-8")).hexdigest()[:12]
    exe_path = temp_dir / f"{Path(exe_name).stem}_{key_hash}.exe"
    if not exe_path.is_file():
        subprocess.run(
            ["rustc", *opt_flags, str(rs_path), "-o", str(exe_path)],
            check=True,
            capture_output=True,
            text=True,
        )
    assert exe_path.is_file(), f"Failed to build {exe_path}"
    return exe_path


# ---------------------------------------------------------------------------
# 2. Data Manifest, Hygiene, Homonym Firewall & AST m <= 8 Non-Mat Gate
# ---------------------------------------------------------------------------


def check_python_hygiene_and_non_mat(py_path: Path, forbid_src_imports: bool = False) -> None:
    """Audit stdlib-only imports, LF-only, tokens, Homonym Firewall, and AST m <= 8 non-mat."""
    raw = py_path.read_bytes()
    assert b"\r" not in raw, f"CR byte(s) in {py_path}"
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=str(py_path))
    stdlib_names = getattr(sys, "stdlib_module_names", set())

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if forbid_src_imports:
                    assert top != "src", f"Forbidden src import in {py_path.name}"
                    if py_path.name == "test_release21_gate.py" and top == "verify_release21_gate":
                        continue
                assert top in stdlib_names, f"Non-stdlib import {top!r} in {py_path.name}"
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module:
                top = node.module.split(".")[0]
                if forbid_src_imports:
                    assert top != "src", f"Forbidden src import in {py_path.name}"
                    if py_path.name == "test_release21_gate.py" and top == "verify_release21_gate":
                        continue
                assert top in stdlib_names, f"Non-stdlib import {top!r} in {py_path.name}"

    low_norm = src.lower().replace("/", "\\")
    assert QUARANTINED_TOK not in low_norm, f"Quarantined token in {py_path.name}"
    assert [t for t in EXCLUDED_TOKENS if t in low_norm] == [], f"Excluded token in {py_path.name}"
    assert [t for t in PATENT_TOKENS if t in low_norm] == [], f"Patent token in {py_path.name}"
    assert ARENA_TOK not in src, f"Forbidden token in {py_path.name}"

    # Homonym Firewall: reject bare sub-indexed D symbols missing explicit (k)
    bare_dn = re.findall(r"\bD_(?:\{[0-9n]+\}|(?:n|[4-9]|10|11|12))\b(?!\s*\()", src)
    assert bare_dn == [], f"Homonym violation in {py_path.name}: {bare_dn}"

    # AST audit of DecMod, a_block*, m_prime_n10_* & reduced_modulus definitions and calls
    for cls_node in ast.walk(tree):
        if isinstance(cls_node, ast.ClassDef) and cls_node.name == "DecMod":
            c_src = ast.get_source_segment(src, cls_node) or ""
            assert "_pow_core" in c_src and "dec_div_exact_small" in c_src, (
                f"DecMod in {py_path.name} missing odd-base half_ma split in pow"
            )

    for fnode in ast.walk(tree):
        if not isinstance(fnode, ast.FunctionDef):
            continue
        fname = fnode.name
        if fname in ("a_block", "a_block_exact"):
            f_src = ast.get_source_segment(src, fnode) or ""
            assert "<= 8" in f_src or "< 9" in f_src, f"{fname} in {py_path.name} missing m <= 8 guard"
        if fname == "a_block_small":
            f_src = ast.get_source_segment(src, fnode) or ""
            assert ("<= 8" in f_src or "< 9" in f_src) or (
                "max_m: int = 8" in f_src and "m <= max_m" in f_src
            ), f"{fname} in {py_path.name} missing m <= 8 guard"
        if fname.startswith("reduced_modulus"):
            f_src = ast.get_source_segment(src, fnode) or ""
            assert "<= 9" in f_src or "< 10" in f_src, f"{fname} in {py_path.name} missing n <= 9 guard"
        if fname.startswith("a_block_mod"):
            f_src = ast.get_source_segment(src, fnode) or ""
            assert "bit_length()" in f_src and (
                "pe_log2_bounds" in f_src or "floor_log2_a_block_lb" in f_src or "a_block_log2" in f_src
            ), f"{fname} in {py_path.name} missing mod.bit_length() < floor(log2 A) guard"
        if (
            fname in ("a_block_log2", "assert_strict_non_mat", "build_u9_mod")
            or fname.startswith("a_block_mod")
            or fname.startswith("m_prime_n10_")
        ):
            for sub in ast.walk(fnode):
                if isinstance(sub, ast.Attribute) and sub.attr in ("log2", "floor"):
                    raise AssertionError(f"Float math.{sub.attr} in non-mat guard {fname} ({py_path.name})")
        if fname in ("pow_trunc_bounds", "m_prime_n10_trunc_bounds"):
            f_src = ast.get_source_segment(src, fnode) or ""
            if fname == "pow_trunc_bounds":
                assert "<= 128" in f_src, f"pow_trunc_bounds in {py_path.name} missing prec <= 128 guard"
            if fnode.args.defaults:
                dflt = fnode.args.defaults[-1]
                assert isinstance(dflt, ast.Constant) and isinstance(dflt.value, int) and dflt.value <= 128, (
                    f"{fname} default prec > 128 in {py_path.name}"
                )

    def _audit_ast(node: ast.AST, loop_hi: dict[str, int]) -> None:
        if isinstance(node, ast.For) and isinstance(node.target, ast.Name) and isinstance(node.iter, ast.Call):
            ic = node.iter
            if isinstance(ic.func, ast.Name) and ic.func.id == "range" and ic.args:
                hi_arg = ic.args[1] if len(ic.args) >= 2 else ic.args[0]
                if isinstance(hi_arg, ast.Constant) and isinstance(hi_arg.value, int):
                    next_hi = dict(loop_hi)
                    next_hi[node.target.id] = hi_arg.value
                    for ch in ast.iter_child_nodes(node):
                        _audit_ast(ch, next_hi)
                    return
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            cname = node.func.id
            if cname in ("a_block", "a_block_exact", "a_block_small") and len(node.args) >= 2:
                m_arg = node.args[1]
                if isinstance(m_arg, ast.Constant) and isinstance(m_arg.value, int):
                    assert m_arg.value <= 8, f"Literal m={m_arg.value} >= 9 passed to {cname} in {py_path.name}"
            if cname.startswith("reduced_modulus") and len(node.args) >= 1:
                n_arg = node.args[0]
                if isinstance(n_arg, ast.Constant) and isinstance(n_arg.value, int):
                    assert n_arg.value <= 9, f"Literal n={n_arg.value} >= 10 passed to {cname} in {py_path.name}"
            if cname in ("pow_trunc_bounds", "m_prime_n10_trunc_bounds"):
                idx_p = 2 if cname == "pow_trunc_bounds" else 1
                if len(node.args) > idx_p and isinstance(node.args[idx_p], ast.Constant) and isinstance(node.args[idx_p].value, int):
                    assert node.args[idx_p].value <= 128, f"{cname} prec > 128 in {py_path.name}"
                for kw in node.keywords:
                    if kw.arg == "prec" and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, int):
                        assert kw.value.value <= 128, f"{cname} prec > 128 in {py_path.name}"
            if cname == "pow" and len(node.args) == 2 and not any(kw.arg == "mod" for kw in node.keywords):
                b_arg, e_arg = node.args
                if isinstance(b_arg, ast.Constant) and isinstance(b_arg.value, int) and b_arg.value >= 3:
                    if isinstance(e_arg, ast.Constant) and isinstance(e_arg.value, int):
                        assert e_arg.value < 256, f"Unreduced pow({b_arg.value}, {e_arg.value}) in {py_path.name}"
                    elif (
                        isinstance(e_arg, ast.BinOp)
                        and isinstance(e_arg.op, ast.LShift)
                        and isinstance(e_arg.left, ast.Constant)
                        and e_arg.left.value == 1
                    ):
                        sh_r = e_arg.right
                        if isinstance(sh_r, ast.Constant) and isinstance(sh_r.value, int):
                            assert sh_r.value < 8, f"Unreduced pow({b_arg.value}, 1<<{sh_r.value}) in {py_path.name}"
                        elif isinstance(sh_r, ast.Name) and sh_r.id in loop_hi:
                            assert loop_hi[sh_r.id] <= 8, (
                                f"Unreduced loop pow({b_arg.value}, 1<<{sh_r.id}) up to {loop_hi[sh_r.id]} in {py_path.name}"
                            )
        for ch in ast.iter_child_nodes(node):
            _audit_ast(ch, loop_hi)

    _audit_ast(tree, {})


def verify_data_manifest_and_hygiene() -> dict[str, Any]:
    """Verify data SHA-256 manifest, root metadata, LF-only, zero binaries/caches, and AST firewall."""
    for fn in EXPECTED_SRC_FILES:
        assert (SRC_DIR / fn).is_file(), f"Missing src/{fn}"
    for fn in EXPECTED_DATA_FILES:
        assert (DATA_DIR / fn).is_file(), f"Missing data/{fn}"
    for fn in EXPECTED_ROOT_FILES:
        assert (ROOT / fn).is_file(), f"Missing root {fn}"

    manifest_p = DATA_DIR / "data_manifest_sha256.json"
    assert manifest_p.is_file(), "Missing data/data_manifest_sha256.json"
    manifest = strict_json_loads(manifest_p)
    assert manifest.get("version") == "1.0.1", f"Expected manifest version 1.0.1, got {manifest.get('version')!r}"
    assert manifest["certificate_count"] == len(EXPECTED_DATA_FILES) == 9
    entries = manifest["certificates"]
    assert [e["filename"] for e in entries] == list(EXPECTED_DATA_FILES)
    total_bytes = 0
    for entry in entries:
        fp = DATA_DIR / entry["filename"]
        raw = fp.read_bytes()
        assert b"\r" not in raw, f"CR byte in data/{entry['filename']}"
        assert len(raw) == entry["bytes"], f"Byte size mismatch for {entry['filename']}"
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"], f"SHA-256 mismatch for {entry['filename']}"
        strict_json_loads(fp)
        total_bytes += len(raw)
    assert total_bytes == manifest["total_certificate_bytes"]

    bad_dirs: list[str] = []
    bad_bins: list[str] = []
    cr_files: list[str] = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        for d in dirnames:
            if d in ("__pycache__", ".pytest_cache", ".ruff_cache", "target"):
                bad_dirs.append(str(Path(dirpath) / d))
        dirnames[:] = sorted(d for d in dirnames if d not in (".git", "paper"))
        dp = Path(dirpath)
        for fn in sorted(filenames):
            fp = dp / fn
            assert ARENA_TOK not in fn, f"Forbidden filename: {fp}"
            ext = fp.suffix.lower()
            if ext in (".pyc", ".pyo", ".exe", ".pdb", ".obj", ".dll", ".so", ".dylib"):
                bad_bins.append(str(fp))
            rel = fp.relative_to(ROOT).as_posix()
            if "/" not in rel or rel.startswith(("src/", "data/", "verification/")):
                if ext in (".py", ".rs", ".json", ".md", ".txt", ".cff", ".gitignore", "") or fn in (
                    "LICENSE",
                    "LICENSE-text",
                    ".zenodo.json",
                    ".gitignore",
                ):
                    raw = fp.read_bytes()
                    if b"\r" in raw:
                        cr_files.append(rel)
                    txt = raw.decode("utf-8")
                    low_norm = txt.lower().replace("/", "\\")
                    assert QUARANTINED_TOK not in low_norm, f"Quarantined token in {rel}"
                    assert [t for t in EXCLUDED_TOKENS if t in low_norm] == [], f"Excluded token in {rel}"
                    assert [t for t in PATENT_TOKENS if t in low_norm] == [], f"Patent token in {rel}"
                    assert ARENA_TOK not in txt, f"Forbidden token in {rel}"

    assert bad_dirs == [], f"Forbidden cache/target dirs in workspace: {bad_dirs}"
    assert bad_bins == [], f"Forbidden binary files in workspace: {bad_bins}"
    assert cr_files == [], f"CR bytes found in files: {cr_files}"

    for fn in EXPECTED_SRC_FILES:
        fp = SRC_DIR / fn
        if fn.endswith(".py"):
            check_python_hygiene_and_non_mat(fp, forbid_src_imports=False)
            src_txt = fp.read_text(encoding="utf-8")
            assert 'parents[1] / "data"' in src_txt or 'parent / "data"' in src_txt, (
                f"{fn} does not resolve data directory cleanly"
            )
            assert "l1_frontiers_20261210" not in src_txt, f"Stale external path in {fn}"
        else:
            rs_txt = fp.read_text(encoding="utf-8")
            assert "extern crate" not in rs_txt, f"External crate dependency in {fn}"

    for vfn in ("verify_release21_gate.py", "test_release21_gate.py"):
        check_python_hygiene_and_non_mat(VERIF_DIR / vfn, forbid_src_imports=True)

    readme_txt = (ROOT / "README.md").read_text(encoding="utf-8")
    erratum_txt = (ROOT / "ERRATUM_v1_0_1.md").read_text(encoding="utf-8")
    cff_txt = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    zenodo = strict_json_loads(ROOT / ".zenodo.json")
    lic_txt = (ROOT / "LICENSE").read_text(encoding="utf-8")
    lic_cc_txt = (ROOT / "LICENSE-text").read_text(encoding="utf-8")
    assert "Apache License" in lic_txt and "Version 2.0" in lic_txt
    assert "Attribution 4.0 International" in lic_cc_txt
    for doc_name, doc_txt in (
        ("README.md", readme_txt),
        ("ERRATUM_v1_0_1.md", erratum_txt),
        ("CITATION.cff", cff_txt),
        (".zenodo.json", zenodo["description"]),
    ):
        bare = re.findall(r"\bD_(?:\{[0-9n]+\}|(?:n|[4-9]|10|11|12))\b(?!\s*\()", doc_txt)
        assert bare == [], f"Homonym violation in {doc_name}: {bare}"
    assert "Won Chul Yang" in readme_txt and "0009-0004-6447-2688" in readme_txt and "wcy0969@gmail.com" in readme_txt
    assert "`1.0.1`" in readme_txt and "2026-12-16" in readme_txt
    assert "10.5281/zenodo.25221840" in readme_txt and "10.5281/zenodo.25221839" in readme_txt
    assert "ERRATUM_v1_0_1.md" in readme_txt
    assert "odd-carrier-all-strata-assembly" in readme_txt and "pending Zenodo mint" in readme_txt
    assert "0bea9a9" in readme_txt and "car_o03_release21_20261214" not in readme_txt
    assert "103` $S_{10}$-orbits, `31,730` $S_9$-orbits, and `794` $S_8$-orbits" in readme_txt
    assert "1,254" in readme_txt and "342914800" in readme_txt and "960231448" in readme_txt
    assert "Proposition 2.7(b)" in readme_txt and "Theorem 1" not in readme_txt
    assert "10.5281/zenodo.25179277" in readme_txt and "10.5281/zenodo.25179276" in readme_txt
    assert "10.5281/zenodo.25221840" in erratum_txt and "10.5281/zenodo.25221839" in erratum_txt
    assert "1,254" in erratum_txt and "1,059" in erratum_txt and "2,350,602" in erratum_txt
    assert "342914800" in erratum_txt and "960231448" in erratum_txt
    assert "Proposition 2.7(b)" in erratum_txt and "Theorem 1" not in erratum_txt
    assert "43,086,099" in erratum_txt and "43,086,014" not in erratum_txt
    assert "[12] \\setminus \\{0\\}" in erratum_txt
    assert "class-indexed" in erratum_txt and "1,674" in erratum_txt
    assert "version: 1.0.1" in cff_txt and "date-released: 2026-12-16" in cff_txt
    assert "10.5281/zenodo.25221839" in cff_txt and "10.5281/zenodo.25221840" in cff_txt
    assert "1.0.0-expanded-doi-pending" in cff_txt and "0bea9a993589979a2d8fcb80ef0ff3d8a49c5bbd" in cff_txt
    assert "10.5281/zenodo.25179277" in cff_txt
    cff_first_ref = cff_txt.split("references:", 1)[1].split("- type:", 2)[1]
    assert "doi:" not in cff_first_ref and "odd-carrier-all-strata-assembly" in cff_first_ref
    assert "Apache-2.0" in cff_txt and "CC-BY-4.0" in cff_txt
    assert zenodo["version"] == "1.0.1" and zenodo["publication_date"] == "2026-12-16"
    assert zenodo["creators"][0]["orcid"] == "0009-0004-6447-2688" and zenodo["license"] == "apache-2.0"
    assert "Proposition 2.7(b)" in zenodo["notes"] and "Theorem 1" not in zenodo["notes"]
    assert "0bea9a9" in zenodo["notes"]
    assert any(
        r["identifier"] == "10.5281/zenodo.25221840" and r["relation"] == "isNewVersionOf"
        for r in zenodo["related_identifiers"]
    )
    assert any(
        r["identifier"] == "10.5281/zenodo.25221839" and r["relation"] == "isVersionOf"
        for r in zenodo["related_identifiers"]
    )
    assert any(
        r["identifier"] == "https://github.com/ycmath/odd-carrier-all-strata-assembly/tree/0bea9a9"
        and r["relation"] == "continues"
        for r in zenodo["related_identifiers"]
    )
    assert any(
        r["identifier"] == "10.5281/zenodo.25179277" and r["relation"] == "references"
        for r in zenodo["related_identifiers"]
    )
    assert any(
        r["identifier"] == "10.5281/zenodo.25179276" and r["relation"] == "references"
        for r in zenodo["related_identifiers"]
    )
    vendor_toks = tuple(
        a + b
        for a, b in (
            ("as", "tra"),
            ("clau", "de"),
            ("open", "ai"),
            ("anthro", "pic"),
            ("deep", "seek"),
            ("gem", "ini"),
            ("co", "dex"),
            ("gp", "t-"),
        )
    )
    for fp_chk in (
        [SRC_DIR / fn for fn in EXPECTED_SRC_FILES]
        + [VERIF_DIR / "verify_release21_gate.py", VERIF_DIR / "test_release21_gate.py"]
        + [ROOT / fn for fn in ("README.md", "ERRATUM_v1_0_1.md", "CITATION.cff", ".zenodo.json")]
    ):
        low = fp_chk.read_text(encoding="utf-8").lower()
        for tok in vendor_toks:
            assert tok not in low, f"Vendor/model token {tok!r} found in {fp_chk.relative_to(ROOT).as_posix()}"

    return {
        "src_files_audited": len(EXPECTED_SRC_FILES),
        "data_certificates_verified": len(entries),
        "total_certificate_bytes": total_bytes,
        "cr_files": 0,
        "binaries_and_caches": 0,
    }


# ---------------------------------------------------------------------------
# 3. Shared Independent Combinatorial Engines (K6/K7 Orbits & Cover_8[diffuse])
# ---------------------------------------------------------------------------


@lru_cache(maxsize=1)
def _get_graph_orbits_2_to_7() -> dict[int, dict[int, int]]:
    """Independently compute S_2..S_7 unlabeled graph orbits via orderly IR generation."""
    res: dict[int, dict[int, int]] = {}
    orbs: dict[int, int] = {0: 1}
    for k in range(2, 8):
        fact_k = math.factorial(k)
        edges = [(i, j) for j in range(1, k) for i in range(j)]
        edge_idx = {(i, j): idx for idx, (i, j) in enumerate(edges)}
        m_e = len(edges)
        max_e_keep = 10 if k == 7 else m_e
        nxt: dict[int, int] = {}

        for prev_mask in orbs:
            prev_e = prev_mask.bit_count()
            if k == 7 and prev_e > max_e_keep:
                continue
            for add in range(1 << (k - 1)):
                if k == 7 and prev_e + add.bit_count() > max_e_keep:
                    continue
                mask = prev_mask
                for i in range(k - 1):
                    if (add >> i) & 1:
                        mask |= 1 << edge_idx[(i, k - 1)]
                adj = [0] * k
                for idx, (u, v) in enumerate(edges):
                    if (mask >> idx) & 1:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u

                def refine(col: list[int], adj_loc: list[int] = adj, kk: int = k) -> tuple[list[int], int]:
                    for _ in range(kk):
                        sigs = [
                            (col[u], tuple(sorted(col[w] for w in range(kk) if (adj_loc[u] >> w) & 1)))
                            for u in range(kk)
                        ]
                        uniq = sorted(set(sigs))
                        mp = {s: i for i, s in enumerate(uniq)}
                        ncol = [mp[s] for s in sigs]
                        if ncol == col:
                            return ncol, len(uniq)
                        col = ncol
                    return col, len(set(col))

                col0, nu0 = refine([adj[u].bit_count() for u in range(k)])
                if nu0 == k:
                    order = sorted(range(k), key=lambda u: col0[u])
                    pos = [0] * k
                    for idx, v in enumerate(order):
                        pos[v] = idx
                    best = 0
                    for idx, (u, v) in enumerate(edges):
                        if (mask >> idx) & 1:
                            a, b = pos[u], pos[v]
                            if a > b:
                                a, b = b, a
                            best |= 1 << edge_idx[(a, b)]
                    if best not in nxt:
                        nxt[best] = fact_k
                    continue

                best_opt: int | None = None
                aut = 0

                def ir(
                    col: list[int],
                    used: int,
                    order: list[int],
                    kk: int = k,
                    mask_loc: int = mask,
                    edges_loc: list[tuple[int, int]] = edges,
                    eidx_loc: dict[tuple[int, int], int] = edge_idx,
                    ref_fn: Any = refine,
                ) -> None:
                    nonlocal best_opt, aut
                    if len(order) == kk:
                        pos = [0] * kk
                        for idx, v in enumerate(order):
                            pos[v] = idx
                        nm = 0
                        for idx, (u, v) in enumerate(edges_loc):
                            if (mask_loc >> idx) & 1:
                                a, b = pos[u], pos[v]
                                if a > b:
                                    a, b = b, a
                                nm |= 1 << eidx_loc[(a, b)]
                        if best_opt is None or nm < best_opt:
                            best_opt = nm
                            aut = 1
                        elif nm == best_opt:
                            aut += 1
                        return
                    groups: dict[int, list[int]] = defaultdict(list)
                    for u in range(kk):
                        if not ((used >> u) & 1):
                            groups[col[u]].append(u)
                    c_pick = min(groups, key=lambda c: (len(groups[c]) == 1, len(groups[c]), c))
                    cand_vs = groups[c_pick]
                    if len(cand_vs) == 1:
                        v = cand_vs[0]
                        ir(col, used | (1 << v), [*order, v])
                    else:
                        mx = max(col) + 1
                        for v in cand_vs:
                            ncol = list(col)
                            ncol[v] = mx
                            rcol, _ = ref_fn(ncol)
                            ir(rcol, used | (1 << v), [*order, v])

                ir(col0, 0, [])
                assert best_opt is not None
                if best_opt not in nxt:
                    nxt[best_opt] = fact_k // aut

        if k == 7:
            all_m = (1 << m_e) - 1
            for m_key, orb_sz in list(nxt.items()):
                nxt[all_m ^ m_key] = orb_sz
        orbs = nxt
        res[k] = orbs

    assert [len(res[v]) for v in range(2, 8)] == [2, 4, 11, 34, 156, 1044]
    for v in range(2, 8):
        assert sum(res[v].values()) == (1 << (v * (v - 1) // 2))
    return res


@lru_cache(maxsize=1)
def get_k6_k7_graph_orbits() -> tuple[dict[int, int], dict[int, int]]:
    """Return independently computed S_6 (156) and S_7 (1044) graph orbits."""
    res = _get_graph_orbits_2_to_7()
    return res[6], res[7]


@lru_cache(maxsize=1)
def get_cover8_diffuse_poly() -> tuple[dict[tuple[int, int, int, int, int, int], int], dict[str, int]]:
    """Independently compute the 224-term Cover_8[diffuse] polynomial & exact sector family counts."""
    o6, o7 = get_k6_k7_graph_orbits()
    n = 8
    full = (1 << n) - 1
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 4 and (s & 1)]
    kill_l3 = {t: sum(1 << pi for pi, (tl, _) in enumerate(l4_pairs) if (t & tl) == 0) for t in l3}
    kill_r3 = {t: sum(1 << pi for pi, (_, tr) in enumerate(l4_pairs) if (t & tr) == 0) for t in l3}
    edges6 = [(i, j) for j in range(1, 6) for i in range(j)]
    edges7 = [(i, j) for j in range(1, 7) for i in range(j)]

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
    terms: dict[tuple[int, int, int, int, int, int], int] = defaultdict(int)
    sector_counts: dict[str, int] = {"r2_1": 0, "r2_0_tau1": 0, "r2_0_tau2": 0, "r2_0_tau3": 0}

    for name, orb_cnt, f2_es in f2_orbits:
        r2 = len(f2_es)
        s4l = sum(1 << pi for pi, (tl, _) in enumerate(l4_pairs) if all((tl & e) != 0 for e in f2_es))
        s4r = sum(1 << pi for pi, (_, tr) in enumerate(l4_pairs) if all((tr & e) != 0 for e in f2_es))
        n_iso3 = 0
        n5_base = 0
        act3: list[int] = []
        for t in l3:
            if any((t & e) == e for e in f2_es):
                n_iso3 += 1
            else:
                n5_base += 1
                if all((t & e) != 0 for e in f2_es):
                    act3.append(t)

        hist: dict[tuple[int, int, int], Fraction] = defaultdict(Fraction)
        if name == "empty":
            hist[(0, 35, 0)] += 1
            e7_t = [(1 << 0) | (1 << (u + 1)) | (1 << (v + 1)) for u, v in edges7]
            e7_kl = [kill_l3[t] for t in e7_t]
            e7_kr = [kill_r3[t] for t in e7_t]
            for gm, gorb in o7.items():
                if gm == 0:
                    continue
                common = (1 << 7) - 1
                kl = kr = 0
                tmp = gm
                while tmp:
                    lsb = tmp & -tmp
                    idx = lsb.bit_length() - 1
                    u, v = edges7[idx]
                    common &= (1 << u) | (1 << v)
                    kl |= e7_kl[idx]
                    kr |= e7_kr[idx]
                    tmp ^= lsb
                sl, sr = s4l & ~kl, s4r & ~kr
                hist[(gm.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += Fraction(
                    8 * gorb, 1 + common.bit_count()
                )

            e6_m = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
            c_tris = [(1 << 0) | (1 << 1) | (1 << (u + 2)) for u in range(6)]
            c_kl = [kill_l3[t] for t in c_tris]
            c_kr = [kill_r3[t] for t in c_tris]
            t2_tot = Fraction(0)
            for g0m, g0o in o6.items():
                if g0m == 0:
                    continue
                g0_es = [e6_m[i] for i in range(15) if (g0m >> i) & 1]
                g0_ts = [1 | e for e in g0_es]
                r0 = len(g0_es)
                cg0 = full
                kl0 = kr0 = 0
                for t in g0_ts:
                    cg0 &= t
                    kl0 |= kill_l3[t]
                    kr0 |= kill_r3[t]
                ag1 = [e for e in e6_m if all((e & e0) != 0 for e0 in g0_es)]
                g1_pool = [2 | e for e in ag1]
                g1_kl = [kill_l3[t] for t in g1_pool]
                g1_kr = [kill_r3[t] for t in g1_pool]
                cand_p0 = [p for p in l2 if all((p & t) != 0 for t in g0_ts)]
                for g1_sub in range(1, 1 << len(ag1)):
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
                        sl, sr = s4l & ~kla, s4r & ~kra
                        wt = Fraction(28 * g0o, h2)
                        hist[(r0 + r1 + c_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += wt
                        t2_tot += wt

            a0, b0 = 7, 28
            cands = [t for t in l3 if t != a0 and t != b0 and (t & a0) and (t & b0)]
            ab_p = [p for p in l2 if (p & a0) and (p & b0)]
            nc = len(cands)
            cadj = [sum(1 << j for j in range(nc) if (cands[i] & cands[j]) == 0) for i in range(nc)]
            ckl = [kill_l3[t] for t in cands]
            ckr = [kill_r3[t] for t in cands]
            pw = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_p]
            cm_ab = [sum(1 << pi for pi, p in enumerate(ab_p) if (p & t) == 0) for t in cands]
            ci = [sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1) for i in range(nc)]
            ai = [(1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0) for t in cands]
            all_ab = (1 << len(ab_p)) - 1
            t3_tot = Fraction(0)

            def dfs_t3(
                av: int,
                cov: int,
                ch_m: int,
                r3: int,
                kl: int,
                kr: int,
                m1h: int,
                all_ab_loc: int = all_ab,
                pw_loc: list[int] = pw,
                cadj_loc: list[int] = cadj,
                cm_loc: list[int] = cm_ab,
                ckl_loc: list[int] = ckl,
                ckr_loc: list[int] = ckr,
                ai_loc: list[int] = ai,
                ci_loc: list[int] = ci,
                s4l_loc: int = s4l,
                s4r_loc: int = s4r,
                hist_loc: dict[tuple[int, int, int], Fraction] = hist,
            ) -> None:
                nonlocal t3_tot
                if cov != all_ab_loc:
                    rem_p = all_ab_loc ^ cov
                    bw, bc = 0, 100
                    tmp = rem_p
                    while tmp:
                        lsb = tmp & -tmp
                        w = pw_loc[lsb.bit_length() - 1] & av
                        c = w.bit_count()
                        if c == 0:
                            return
                        if c < bc:
                            bc, bw = c, w
                            if c == 1:
                                break
                        tmp ^= lsb
                    cur_a, wt_m = av, bw
                    while wt_m:
                        lsb = wt_m & -wt_m
                        v = lsb.bit_length() - 1
                        cur_a ^= lsb
                        dfs_t3(
                            cur_a & ~cadj_loc[v],
                            cov | cm_loc[v],
                            ch_m | lsb,
                            r3 + 1,
                            kl | ckl_loc[v],
                            kr | ckr_loc[v],
                            m1h + ai_loc[v] + (ci_loc[v] & ch_m).bit_count(),
                        )
                        wt_m ^= lsb
                    return
                if av == 0:
                    sl, sr = s4l_loc & ~kl, s4r_loc & ~kr
                    wt_f = Fraction(840, m1h)
                    hist_loc[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += wt_f
                    t3_tot += wt_f
                    return
                lsb = av & -av
                v = lsb.bit_length() - 1
                dfs_t3(av ^ lsb, cov, ch_m, r3, kl, kr, m1h)
                dfs_t3(
                    (av ^ lsb) & ~cadj_loc[v],
                    cov,
                    ch_m | lsb,
                    r3 + 1,
                    kl | ckl_loc[v],
                    kr | ckr_loc[v],
                    m1h + ai_loc[v] + (ci_loc[v] & ch_m).bit_count(),
                )

            dfs_t3((1 << nc) - 1, 0, 0, 2, kill_l3[a0] | kill_l3[b0], kill_r3[a0] | kill_r3[b0], 1)
            assert t2_tot.denominator == 1 and t3_tot.denominator == 1
            sector_counts["r2_0_tau2"] = int(t2_tot)
            sector_counts["r2_0_tau3"] = int(t3_tot)
            tot_empty = sum(hist.values())
            assert tot_empty.denominator == 1
            sector_counts["r2_0_tau1"] = int(tot_empty) - 1 - int(t2_tot) - int(t3_tot)

        elif name == "star1":
            e6_m = [(1 << (u + 2)) | (1 << (v + 2)) for u, v in edges6]
            r1_tot = 0
            for g0m, g0o in o6.items():
                g0_es = [e6_m[i] for i in range(15) if (g0m >> i) & 1]
                kl0 = kr0 = 0
                for e in g0_es:
                    t = 1 | e
                    kl0 |= kill_l3[t]
                    kr0 |= kill_r3[t]
                if g0m == 0:
                    for g1m, g1o in o6.items():
                        kl1 = kr1 = 0
                        tmp = g1m
                        while tmp:
                            lsb = tmp & -tmp
                            t = 2 | e6_m[lsb.bit_length() - 1]
                            kl1 |= kill_l3[t]
                            kr1 |= kill_r3[t]
                            tmp ^= lsb
                        sl, sr = s4l & ~kl1, s4r & ~kr1
                        hist[(g1m.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g1o
                        r1_tot += g1o
                else:
                    ag1 = [e for e in e6_m if all((e & e0) != 0 for e0 in g0_es)]
                    g1_kl = [kill_l3[2 | e] for e in ag1]
                    g1_kr = [kill_r3[2 | e] for e in ag1]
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
                        sl, sr = s4l & ~kl, s4r & ~kr
                        hist[(r0 + g1_sub.bit_count(), (sl & sr).bit_count(), (sl ^ sr).bit_count())] += g0o
                        r1_tot += g0o
            sector_counts["r2_1"] = 28 * r1_tot
        else:
            na = len(act3)
            a_adj = [sum(1 << j for j in range(na) if (act3[i] & act3[j]) == 0) for i in range(na)]
            a_kl = [kill_l3[t] for t in act3]
            a_kr = [kill_r3[t] for t in act3]

            def dfs_sm(
                idx: int,
                forb: int,
                r3: int,
                kl: int,
                kr: int,
                na_loc: int = na,
                a_adj_loc: list[int] = a_adj,
                a_kl_loc: list[int] = a_kl,
                a_kr_loc: list[int] = a_kr,
                s4l_loc: int = s4l,
                s4r_loc: int = s4r,
                hist_loc: dict[tuple[int, int, int], Fraction] = hist,
            ) -> None:
                if idx == na_loc:
                    sl, sr = s4l_loc & ~kl, s4r_loc & ~kr
                    hist_loc[(r3, (sl & sr).bit_count(), (sl ^ sr).bit_count())] += 1
                    return
                dfs_sm(idx + 1, forb, r3, kl, kr)
                if not ((forb >> idx) & 1):
                    dfs_sm(idx + 1, forb | a_adj_loc[idx], r3 + 1, kl | a_kl_loc[idx], kr | a_kr_loc[idx])

            dfs_sm(0, 0, 0, 0, 0)

        for (r3, nb, no), val in hist.items():
            assert val.denominator == 1
            terms[(r2, n_iso3, r3, n5_base - r3, nb, no)] += orb_cnt * int(val)

    assert len(terms) == 224
    return dict(terms), sector_counts


# ---------------------------------------------------------------------------
# 4. Exact n = 4..8 Baselines (25/25) & Dyadic Laws
# ---------------------------------------------------------------------------


def _d_inact_bruteforce_n4_n5(n: int, k: int) -> int:
    assert n in (4, 5)
    subsets = [m for m in range(1, 1 << n) if 2 <= m.bit_count() <= n - 2]
    m_len = len(subsets)
    weights = [a_block_small(k, s.bit_count()) - 1 for s in subsets]
    disjoint_after = [
        sum(1 << j for j in range(i + 1, m_len) if (subsets[i] & subsets[j]) == 0)
        for i in range(m_len)
    ]

    def dfs(idx: int, forb: int, prod: int) -> int:
        if idx == m_len:
            return prod
        total = dfs(idx + 1, forb, prod)
        if not ((forb >> idx) & 1):
            total += dfs(idx + 1, forb | disjoint_after[idx], prod * weights[idx])
        return total

    return dfs(0, 0, 1)


def _d_inact_exact_n6(k: int) -> int:
    n = 6
    full = (1 << n) - 1
    l2 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(n), 2)]
    l4 = [full ^ e for e in l2]
    l3_pairs = [(s, full ^ s) for s in range(1, 1 << n) if s.bit_count() == 3 and (s & 1)]
    disj2 = [sum(1 << j for j in range(i + 1, 15) if (l2[i] & l2[j]) == 0) for i in range(15)]
    l4_hit = [sum(1 << pi for pi, q in enumerate(l4) if (e & q) != 0) for e in l2]
    l3l_hit = [sum(1 << pi for pi, (sl, _) in enumerate(l3_pairs) if (e & sl) != 0) for e in l2]
    l3r_hit = [sum(1 << pi for pi, (_, sr) in enumerate(l3_pairs) if (e & sr) != 0) for e in l2]
    a2, a3, a4 = a_block_small(k, 2), a_block_small(k, 3), a_block_small(k, 4)
    w2, t3 = a2 - 1, 2 * a3 - 1
    total = 0

    def dfs(idx: int, forb: int, r2: int, h4: int, h3l: int, h3r: int) -> None:
        nonlocal total
        if idx == 15:
            total += (
                (w2**r2)
                * (a4 ** h4.bit_count())
                * (t3 ** (h3l & h3r).bit_count())
                * (a3 ** (h3l ^ h3r).bit_count())
            )
            return
        dfs(idx + 1, forb, r2, h4, h3l, h3r)
        if not ((forb >> idx) & 1):
            dfs(idx + 1, forb | disj2[idx], r2 + 1, h4 & l4_hit[idx], h3l & l3l_hit[idx], h3r & l3r_hit[idx])

    dfs(0, 0, 0, (1 << 15) - 1, (1 << 10) - 1, (1 << 10) - 1)
    return total


@lru_cache(maxsize=1)
def _n7_orbit_data() -> list[tuple[int, int, int, int, dict[tuple[int, int], int]]]:
    n = 7
    full = (1 << n) - 1
    l2 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    l4 = [full ^ t for t in l3]
    l5_orbits = [
        (1, []),
        (21, [l2[0]]),
        (105, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2)]),
        (140, [(1 << 0) | (1 << 1), (1 << 0) | (1 << 2), (1 << 0) | (1 << 3)]),
        (35, [(1 << 0) | (1 << 1), (1 << 1) | (1 << 2), (1 << 0) | (1 << 2)]),
        (105, [(1 << 0) | (1 << i) for i in range(1, 5)]),
        (42, [(1 << 0) | (1 << i) for i in range(1, 6)]),
        (7, [(1 << 0) | (1 << i) for i in range(1, 7)]),
    ]
    out_orbs: list[tuple[int, int, int, int, dict[tuple[int, int], int]]] = []
    for mult, f2 in l5_orbits:
        r2 = len(f2)
        b3 = 0
        surv3: list[int] = []
        for i, t in enumerate(l3):
            if any((t & e) == e for e in f2):
                b3 += 1
            elif all((t & e) != 0 for e in f2):
                surv3.append(i)
        ns = len(surv3)
        disj3 = [
            sum(1 << j for j in range(u + 1, ns) if (l3[surv3[u]] & l3[surv3[j]]) == 0)
            for u in range(ns)
        ]
        surv4_orig = {i for i in range(35) if all((l4[i] & e) != 0 for e in f2)}
        in_surv4 = [i in surv4_orig for i in surv3]
        surv4_cnt = len(surv4_orig)
        memo: dict[tuple[int, int], dict[tuple[int, int], int]] = {}

        def solve_poly(
            pos: int,
            forb: int,
            ns_loc: int = ns,
            disj3_loc: list[int] = disj3,
            in_s4_loc: list[bool] = in_surv4,
            memo_loc: dict[tuple[int, int], dict[tuple[int, int], int]] = memo,
        ) -> dict[tuple[int, int], int]:
            if pos == ns_loc:
                return {(0, 0): 1}
            key = (pos, forb)
            cached = memo_loc.get(key)
            if cached is not None:
                return cached
            tail_mask = ~((1 << (pos + 1)) - 1)
            out = dict(solve_poly(pos + 1, forb & tail_mask))
            if not ((forb >> pos) & 1):
                p_inc = solve_poly(pos + 1, (forb | disj3_loc[pos]) & tail_mask)
                da = 1 if in_s4_loc[pos] else 0
                db = 0 if in_s4_loc[pos] else 1
                for (ca, cb), cnt in p_inc.items():
                    nk = (ca + da, cb + db)
                    out[nk] = out.get(nk, 0) + cnt
            memo_loc[key] = out
            return out

        out_orbs.append((mult, r2, b3, surv4_cnt, solve_poly(0, 0)))
    return out_orbs


def _d_inact_exact_n7_mod(k: int, mod: int) -> int:
    """Modular exact d_inact(7, k) mod mod (never materializes unreduced a5**(21-r2) = 3^256)."""
    a2, a3, a4, a5 = (a_block_small(k, m) for m in (2, 3, 4, 5))
    w2, w3 = (a2 - 1) % mod, (a3 - 1) % mod
    a3_m, a4_m, a5_m = a3 % mod, a4 % mod, a5 % mod
    total = 0
    for mult, r2, b3, surv4_cnt, poly in _n7_orbit_data():
        s34 = (
            sum(
                (cnt % mod) * pow(w3, ca + cb, mod) * pow(a4_m, surv4_cnt - ca, mod)
                for (ca, cb), cnt in poly.items()
            )
            % mod
        )
        term = (mult % mod) * pow(w2, r2, mod) % mod
        term = term * pow(a5_m, 21 - r2, mod) % mod
        term = term * pow(a3_m, b3, mod) % mod
        term = term * s34 % mod
        total = (total + term) % mod
    return total


def _d_inact_n7_div_a5_15(k: int) -> int:
    """Exact d_inact(7, k) / a_5^{15} with exponent 6 - r2 <= 6 (never constructs a_5^{16})."""
    a2, a3, a4, a5 = (a_block_small(k, m) for m in (2, 3, 4, 5))
    w2, w3 = a2 - 1, a3 - 1
    total = 0
    for mult, r2, b3, surv4_cnt, poly in _n7_orbit_data():
        assert 0 <= r2 <= 6
        s34 = sum(cnt * (w3 ** (ca + cb)) * (a4 ** (surv4_cnt - ca)) for (ca, cb), cnt in poly.items())
        total += mult * (w2**r2) * (a5 ** (6 - r2)) * (a3**b3) * s34
    return total


def verify_n4_to_8_baselines() -> dict[str, Any]:
    """Verify all 25/25 exact (n, k) pairs for n = 4..8, mod-4/mod-16 dyadic laws, and n = 6..8 hashes."""
    gen_data = strict_json_loads(DATA_DIR / "results_l1b_general.json")
    n9_data = strict_json_loads(DATA_DIR / "results_l1b_n9.json")
    assert gen_data["exact_n4_to_8_verified_pairs"] == 25

    diffs: dict[tuple[int, int], int] = {}
    for n in (4, 5):
        for k in range(1, n):
            di = _d_inact_bruteforce_n4_n5(n, k)
            da = d_act_small(n, k)
            diff = di - da
            mp = m_prime_small(n, k)
            assert diff % mp != 0 and math.gcd(diff, mp) == 1
            diffs[(n, k)] = diff

    n6_last6: list[str] = []
    for k in range(1, 6):
        di = _d_inact_exact_n6(k)
        da = d_act_small(6, k)
        diff = di - da
        mp = m_prime_small(6, k)
        assert diff % mp != 0 and math.gcd(diff, mp) == 1
        rem6 = (12 * diff) % (a_block_small(k, 5) + 12)
        n6_last6.append(f"{rem6 % 10**6:06d}")
        diffs[(6, k)] = diff
    assert n6_last6 == ["677028", "404823", "594331", "503744", "311820"]

    n7_last6: list[str] = []
    for k in range(1, 7):
        m_full7 = a_block_small(k, 6) + 14
        m_16_7 = 16 * m_full7
        mp = m_prime_small(7, k)
        di_16m = _d_inact_exact_n7_mod(k, m_16_7)
        da_16m = d_act_mod(7, k, m_16_7)
        diff_m = (di_16m - da_16m) % m_full7
        assert diff_m % mp != 0 and math.gcd(diff_m, mp) == 1
        rem7 = (14 * diff_m) % m_full7
        n7_last6.append(f"{rem7 % 10**6:06d}")
        diffs[(7, k)] = (di_16m - da_16m) % 16
    assert n7_last6 == ["165918", "062918", "073468", "354003", "047176", "056652"]

    # Also verify (7, 2) 5-adic truncation via factored d_inact(7, 2) / a_5^{15}
    a72 = [1, 1] + [a_block_small(2, m) for m in range(2, 7)]
    da72_div = (a72[2] ** 6) * (a72[3] ** 15) * (a72[4] ** 20)
    a4_20 = a72[4] ** 20
    diff72_div = _d_inact_n7_div_a5_15(2) - da72_div
    assert diff72_div % a4_20 == 0
    tilde72 = diff72_div // a4_20
    u_tight72 = (a72[5] ** 6) * (a72[4] ** 15) + (1 << 56) * (a72[5] ** 6) * (a72[4] ** 14) * a72[3]
    assert 0 < tilde72 <= u_tight72

    c8_terms, c8_counts = get_cover8_diffuse_poly()
    assert c8_counts == {"r2_1": 2495528, "r2_0_tau1": 16775500, "r2_0_tau2": 15176014, "r2_0_tau3": 143992}
    n8_rows = n9_data["n8_crosscheck"]["k1_to_7_checks"]
    for k in range(1, 8):
        a = [1, 1] + [a_block_small(k, m) for m in range(2, 8)]
        m_full = a[7] + 16
        m_16 = 16 * m_full
        mp8 = m_prime_small(8, k)
        w2, w3, t4 = a[2] - 1, a[3] - 1, 2 * a[4] - 1
        di_16m = sum(
            (coeff % m_16)
            * pow(w2, r2, m_16)
            * pow(a[6], 28 - r2, m_16)
            * pow(a[3], e3a, m_16)
            * pow(w3, e3w, m_16)
            * pow(a[5], e5a, m_16)
            * pow(t4, nb, m_16)
            * pow(a[4], no, m_16)
            for (r2, e3a, e3w, e5a, nb, no), coeff in c8_terms.items()
        ) % m_16
        da_16m = d_act_mod(8, k, m_16)
        diff_m = (di_16m - da_16m) % m_full
        assert diff_m % mp8 != 0 and math.gcd(diff_m, mp8) == 1
        rem16 = (16 * diff_m) % m_full
        assert f"{rem16 % 10**12:012d}" == n8_rows[k - 1]["rem_16diff_last12"]
        diffs[(8, k)] = (di_16m - da_16m) % 16

    assert len(diffs) == 25
    for (n, k), diff_val in diffs.items():
        pred4 = (2 * sum(math.comb(n - 1, m) for m in range(3, min(k, n - 2) + 1, 2))) % 4
        assert diff_val % 4 == pred4
        if k == 1:
            assert diff_val % 16 == (8 * math.comb(n - 1, 2)) % 16

    return {"exact_n4_to_8_pairs": 25, "n6_last6": n6_last6, "n7_last6": n7_last6}


# ---------------------------------------------------------------------------
# 5. n = 9 (k = 2..8) and n = 10 (k >= 4) + n = 10 (k = 3)
# ---------------------------------------------------------------------------


def _verify_n9_b3_3_k6_nonstar_and_k8_cross() -> tuple[int, int, int, int]:
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 3)]
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 2)]
    tau_cnt: Counter[int] = Counter()
    for i in range(84):
        ti = l3[i]
        for j in range(i + 1, 84):
            tj = l3[j]
            if (ti & tj) == 0:
                continue
            for k_idx in range(j + 1, 84):
                tk = l3[k_idx]
                if (ti & tk) == 0 or (tj & tk) == 0:
                    continue
                if ti & tj & tk:
                    tau_cnt[1] += 1
                elif any((p & ti) and (p & tj) and (p & tk) for p in l2):
                    tau_cnt[2] += 1
                else:
                    tau_cnt[3] += 1
    assert tau_cnt[1] == 28224 and tau_cnt[2] == 13860 and tau_cnt[3] == 0

    edges6 = list(itertools.combinations(range(6), 2))
    tris6 = list(itertools.combinations(range(6), 3))
    hit_e6 = [sum(1 << j for j, e in enumerate(edges6) if set(e) & set(t)) for t in tris6]
    fd6 = [(1 << 15) - 1] * (1 << 20)
    for ti in range(20):
        bit = 1 << ti
        hm = hit_e6[ti]
        for m in range(bit):
            fd6[bit | m] = fd6[m] & hm
    c1 = [m for m in range(1, 1 << 20) if fd6[m] and m.bit_count() + fd6[m].bit_count() >= 17]
    assert len(c1) == 15

    edges8 = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]
    hit01 = [e for e in edges8 if (e & 3) != 0]
    best_k8 = 0
    for sub in range(1, 1 << len(hit01)):
        g0 = [hit01[i] for i in range(len(hit01)) if (sub >> i) & 1]
        g1 = [e for e in edges8 if all((e & e0) != 0 for e0 in g0)]
        if g1:
            best_k8 = max(best_k8, len(g0) + len(g1))
    assert best_k8 == 14
    return tau_cnt[1], tau_cnt[2], 3 * len(c1) + 120, best_k8


def verify_n9_k2_to_8_and_n10_ge4() -> dict[str, Any]:
    """Independently verify results_l1b_n9.json: D_9(2), k=3..8, and n=10 (k>=4) without m>=9 mat."""
    data = strict_json_loads(DATA_DIR / "results_l1b_n9.json")

    mp92 = m_prime_small(9, 2)
    assert mp92 == (3**126) * (5**8128) + 2 and mp92.bit_length() == 19073
    for p_small in sieve_primes_up_to(50_000):
        if p_small > 5 and (pow(3, 126, p_small) * pow(5, 8128, p_small) + 2) % p_small == 0:
            assert p_small in (1931, 6451)
    for pf in (1931, 6451):
        assert mp92 % pf == 0 and mp92 % (pf * pf) != 0
    for kv in range(2, 9):
        mpk = m_prime_small(9, kv)
        for m_val in range(5, 8):
            assert math.gcd(mpk, a_block_small(kv, m_val)) == 1
        if kv == 2:
            for m_val in range(2, 8):
                assert math.gcd(mpk, a_block_small(2, m_val) - 1) == 1

    a2 = [1, 1] + [a_block_small(2, m) for m in range(2, 8)]
    w0_2 = (a2[7] ** 8) * (a2[6] ** 28) * (a2[5] ** 56)
    v5_tup = tuple(vp(a2[m], 5) for m in (7, 6, 5, 4, 3))
    assert v5_tup == (2016, 496, 120, 28, 6)
    assert 8 * v5_tup[0] + 28 * v5_tup[1] + 56 * v5_tup[2] == 36736
    u_tight_2 = (
        w0_2
        + sum(math.comb(126, j) * ((a2[4] - 1) ** j) * (a2[5] ** (56 - j)) for j in range(1, 57))
        * (a2[7] ** 8)
        * (a2[6] ** 28)
        + (1 << 246) * (a2[7] ** 8) * (a2[6] ** 27) * a2[3] * (a2[5] ** 56)
    )
    assert u_tight_2.bit_length() == 88951
    assert (mp92 << 69877) <= u_tight_2 < (mp92 << 69878)
    assert (5**30100) * mp92 > u_tight_2 and (5**30110) * mp92 > u_tight_2
    t92 = data["target_a_n9_k2"]
    assert t92["proved_D9_2_not_in_Z"] is True
    assert t92["q0_T1_bits"] > 69878 and t92["q0_T2_bits"] > 69878
    assert t92["q0_mod_1e9p7"] == 905402134 and t92["T1_T2_consistency_match"] is True

    k4_8 = {r["k"]: r["q0_mod_1e9p7"] for r in data["target_a_n9_k1"]["n9_k4_to_8_r2_ge2_match"]}
    assert k4_8 == {4: 892394464, 5: 597569492, 6: 79862846, 7: 610974914, 8: 200515198}
    assert _verify_n9_b3_3_k6_nonstar_and_k8_cross() == (28224, 13860, 165, 14)
    assert t92["crosschecks"]["b3_1_K6_nonstar_exact_count"] == 165
    assert t92["crosschecks"]["b3_3_tau1_exact_count"] == 28224
    assert t92["crosschecks"]["b3_3_tau2_exact_count"] == 13860
    assert data["target_b_n10"]["profile_meta"]["k8_max_nonempty_cross_sum"] == 14

    assert (a_block_small(4, 7) ** 10) % a_block_small(4, 8) == 0
    assert (a_block_small(4, 7) ** 9) % a_block_small(4, 8) != 0
    tb10 = data["target_b_n10"]
    assert tb10["proved_n10_all_k_ge_4"] is True
    for idx, row in enumerate(tb10["k4_to_9_certificates"]):
        kv = 4 + idx
        assert row["k"] == kv and row["stabilized_for_ge_9"] == (kv == 9)
        a10 = [1, 1] + [a_block_small(kv, m) for m in range(2, 9)]
        assert a10[8] % (a10[7] ** 2) == 0
        g_10, mlb, slb, mub, sub = m_prime_n10_trunc_bounds(kv)
        assert g_10 == row["gcd_M_20"] == 5
        assert mlb.bit_length() + slb == mub.bit_length() + sub == row["M_prime_bits"]
        u_loose = (1 << 375) * (a10[8] ** 9) * (a10[7] ** 36) * (a10[6] ** 84) * ((2 * a10[5] - 1) ** 126)
        qb_u = ((u_loose >> slb) // mlb).bit_length()
        qb_l = ((u_loose >> sub) // mub).bit_length()
        assert qb_u == qb_l == row["q_max_bits"]
        t_exp = 9 if kv == 4 else 8
        assert (a10[8] ** t_exp).bit_length() == row["T_bits"] and row["q0_gt_qmax_proved"] is True
        assert row["q0_bits"] > qb_u

    for m_val in range(2, 10):
        assert a_block_prime_powers(9, m_val) == a_block_prime_powers(10, m_val) == a_block_prime_powers(14, m_val)

    for idx, bar in enumerate(tb10["k1_to_3_barriers"]):
        kv = 1 + idx
        a10 = [1, 1] + [a_block_small(kv, m) for m in range(2, 9)]
        _, mlb, slb, mub, sub = m_prime_n10_trunc_bounds(kv)
        assert mlb.bit_length() + slb == mub.bit_length() + sub == bar["M_prime_bits"]
        u_t_base = (a10[8] ** 9) * (a10[7] ** 36) * (a10[6] ** 84) * ((2 * a10[5] - 1) ** 126)
        qu = ((2 * u_t_base) >> slb) // mlb
        ql = ((2 * u_t_base) >> sub) // mub
        assert qu.bit_length() == ql.bit_length() == bar["q_max_tight_bits"]
        t_c = a10[8] ** 9
        e7 = 0
        while t_c <= qu:
            t_c *= a10[7]
            e7 += 1
        assert e7 == bar["needed_T_a8_9_times_a7_E"]

    return {
        "n9_k2_q0_mod_1e9p7": t92["q0_mod_1e9p7"],
        "n10_k4_to_9_margins": [r["bit_margin_q0_over_qmax"] for r in tb10["k4_to_9_certificates"]],
    }


def _enum_tau3_exact(n: int) -> dict[int, int]:
    l2 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 2)]
    l3 = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
    a0 = (1 << 0) | (1 << 1) | (1 << 2)
    b0 = (1 << 2) | (1 << 3) | (1 << 4)
    cands = [t for t in l3 if t != a0 and t != b0 and (t & a0) and (t & b0)]
    ab_pairs = [p for p in l2 if (p & a0) and (p & b0)]
    nc = len(cands)
    cadj = [sum(1 << j for j in range(nc) if (cands[i] & cands[j]) == 0) for i in range(nc)]
    pw = [sum(1 << i for i, t in enumerate(cands) if (p & t) == 0) for p in ab_pairs]
    cm = [sum(1 << pi for pi, p in enumerate(ab_pairs) if (p & t) == 0) for t in cands]
    ci = [sum(1 << j for j in range(nc) if j != i and (cands[i] & cands[j]).bit_count() == 1) for i in range(nc)]
    ai = [(1 if (t & a0).bit_count() == 1 else 0) + (1 if (t & b0).bit_count() == 1 else 0) for t in cands]
    all_ab = (1 << len(ab_pairs)) - 1
    pair_mult = n * math.comb(n - 1, 2) * math.comb(n - 3, 2) // 2
    hist: dict[int, Fraction] = defaultdict(Fraction)

    def dfs(av: int, cov: int, ch: int, b3: int, m1h: int) -> None:
        if cov != all_ab:
            rem = all_ab ^ cov
            bw = 0
            bc = 100
            tmp = rem
            while tmp:
                lsb = tmp & -tmp
                w = pw[lsb.bit_length() - 1] & av
                c = w.bit_count()
                if c == 0:
                    return
                if c < bc:
                    bc, bw = c, w
                    if c == 1:
                        break
                tmp ^= lsb
            cur, wt = av, bw
            while wt:
                lsb = wt & -wt
                v = lsb.bit_length() - 1
                cur ^= lsb
                dfs(cur & ~cadj[v], cov | cm[v], ch | lsb, b3 + 1, m1h + ai[v] + (ci[v] & ch).bit_count())
                wt ^= lsb
            return
        if av == 0:
            hist[b3] += Fraction(pair_mult, m1h)
            return
        lsb = av & -av
        v = lsb.bit_length() - 1
        dfs(av ^ lsb, cov, ch, b3, m1h)
        dfs((av ^ lsb) & ~cadj[v], cov, ch | lsb, b3 + 1, m1h + ai[v] + (ci[v] & ch).bit_count())

    dfs((1 << nc) - 1, 0, 0, 2, 1)
    assert all(v.denominator == 1 for v in hist.values())
    return {b: int(v) for b, v in sorted(hist.items())}


def _k8_three_edge_orbits_colex() -> list[tuple[int, int]]:
    edges_c = [(i, j) for j in range(1, 8) for i in range(j)]
    edge_idx = {e: idx for idx, e in enumerate(edges_c)}
    seeds = [
        ((0, 1), (2, 3), (4, 5)),
        ((0, 1), (0, 2), (3, 4)),
        ((0, 1), (1, 2), (2, 3)),
        ((0, 1), (0, 2), (0, 3)),
        ((4, 5), (4, 6), (5, 6)),
    ]
    out: list[tuple[int, int]] = []
    for ed_list in seeds:
        mask = sum(1 << edge_idx[e] for e in ed_list)
        adj = [0] * 8
        for u, v in ed_list:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        by_deg: dict[int, list[int]] = defaultdict(list)
        for u in range(8):
            by_deg[adj[u].bit_count()].append(u)
        groups = [by_deg[d] for d in sorted(by_deg)]
        orig_order = [v for g in groups for v in g]
        g_perms = [list(itertools.permutations(g)) for g in groups]
        aut = 0
        for ch in itertools.product(*g_perms):
            perm = [v for tup in ch for v in tup]
            mp = {orig_order[i]: perm[i] for i in range(8)}
            if all((adj[mp[u]] >> mp[v]) & 1 for u, v in ed_list):
                aut += 1
        out.append((mask, math.factorial(8) // aut))
    assert len(out) == 5 and sum(o for _, o in out) == math.comb(28, 3)
    return out


def verify_n10_k3() -> dict[str, Any]:
    """Independently verify repaired D_{10}(3) not in Z certificate, COLEX order, and CRT margins."""
    data = strict_json_loads(DATA_DIR / "results_n10_k3.json")
    assert data["target_pair"] == [10, 3] and data["orbit_notation"] == "O_{3,10}"

    p3 = data["proof_D10_3"]
    a3 = [1, 1] + [a_block_small(3, m) for m in range(2, 9)]
    pe9 = a_block_prime_powers(3, 9)
    pe8 = a_block_prime_powers(3, 8)
    pe7 = a_block_prime_powers(3, 7)
    pe5 = a_block_prime_powers(3, 5)
    assert math.gcd((a_block_mod(3, 9, 20) + 20) % 20, 20) == 5 == p3["gcd_M_20"]

    _, mlb, slb, mub, sub = m_prime_n10_trunc_bounds(3, prec=128)
    assert mlb.bit_length() + slb == mub.bit_length() + sub == 619696
    assert p3["M_prime_10_3_bits_bounds"] == [619696, 619696]

    assert ((a3[8] + a3[2] - 1) ** 45) * ((a3[7] + a3[3] - 1) ** 120) * ((a3[6] + a3[4] - 1) ** 210) < (
        2 * (a3[8] ** 45) * (a3[7] ** 120) * (a3[6] ** 210)
    )
    w0 = (a3[8] ** 9) * (a3[7] ** 36) * (a3[6] ** 84) * ((2 * a3[5] - 1) ** 126)
    assert (2 * w0).bit_length() == p3["U_tight_bits"] == 1956197
    assert ((1 << 375) * w0).bit_length() == p3["U_loose_bits"] == 1956571
    q_t_ub = ((2 * w0) >> slb) // mlb
    q_l_ub = (((1 << 375) * w0) >> slb) // mlb
    assert q_t_ub.bit_length() == p3["q_max_tight_bits"] == 1336502
    assert q_l_ub.bit_length() == p3["q_max_loose_bits"] == 1336876

    pe_t1 = {p: 9 * pe8[p] + 21 * pe7[p] for p in (3, 5, 7)}
    pe_t2 = {p: pe_t1[p] + pe5[p] for p in (3, 5, 7)}
    assert pe_t1 == {3: 2496, 5: 115488, 7: 379344}
    assert pe_t2 == {3: 2512, 5: 115608, 7: 379444}
    assert p3["T1_bits"] == 1337065 and p3["q0_T1_bits"] == 1337064
    assert p3["T2_bits"] == 1337649 and p3["q0_T2_bits"] == 1337647
    assert (
        p3["bit_margin_T1_over_qmax_tight"],
        p3["bit_margin_T1_over_qmax_loose"],
        p3["bit_margin_T2_over_qmax_tight"],
        p3["bit_margin_T2_over_qmax_loose"],
    ) == (562, 188, 1145, 771)
    assert p3["q0_T1_mod_1e9p7"] == 277836500
    assert p3["q0_T2_mod_1e9p7"] == 475963253
    assert p3["proved_D10_3_not_in_Z"] is True and p3["T1_T2_consistency_match"] is True
    assert p3["sector_replay_ledger"]["r2_eq1"]["checksums"]["unique_keys"] == 8944

    a9_lb = floor_log2_a_block_lb(3, 9)
    for p, e_ev in pe_t2.items():
        mod_ev = p**e_ev
        if mod_ev.bit_length() < a9_lb:
            if p != 5:
                mp_m = ((a_block_mod(3, 9, mod_ev) + 20) * pow(5, -1, mod_ev)) % mod_ev
            else:
                v5 = pe9[5]
                e_rem = e_ev - (v5 - 1)
                mod_rem = 5**e_rem
                assert mod_rem.bit_length() < a9_lb
                u_m = 1
                for q, exp in pe9.items():
                    if q != 5:
                        u_m = (u_m * pow(q, exp, mod_rem)) % mod_rem
                mp_m = (u_m * (5 ** (v5 - 1)) + 4) % mod_ev
            assert (mp_m * pow(mp_m, -1, mod_ev)) % mod_ev == 1
        else:
            v_b = pe9[p] - (1 if p == 5 else 0)
            assert 2 * v_b >= e_ev
            e_rem = e_ev - v_b
            mod_rem = p**e_rem
            assert mod_rem.bit_length() < a9_lb
            u_b = 1
            for q, exp in pe9.items():
                use_exp = exp - 1 if q == 5 else exp
                if q != p and use_exp > 0:
                    u_b = (u_b * pow(q, use_exp, mod_rem)) % mod_rem
            inv4 = pow(4, -1, mod_ev)
            coeff = ((inv4 % mod_rem) * (inv4 % mod_rem) * u_b) % mod_rem
            inv_mp = (inv4 - coeff * (p**v_b)) % mod_ev
            assert (4 * inv_mp + ((u_b * (inv_mp % mod_rem)) % mod_rem) * (p**v_b)) % mod_ev == 1

    orbs_3 = _k8_three_edge_orbits_colex()
    edges_colex = [(1 << a) | (1 << b) for b in range(1, 8) for a in range(b)]
    edges_lex = [(1 << a) | (1 << b) for a, b in itertools.combinations(range(8), 2)]

    def deg_seq(gm: int, elist: list[int]) -> tuple[int, ...]:
        degs = [0] * 8
        for idx in range(28):
            if (gm >> idx) & 1:
                for v in range(8):
                    if (elist[idx] >> v) & 1:
                        degs[v] += 1
        return tuple(sorted(degs))

    assert [(gm, o) for gm, o in orbs_3 if deg_seq(gm, edges_colex) == (0, 0, 0, 0, 0, 2, 2, 2)] == [(1589248, 56)]
    assert [(gm, o) for gm, o in orbs_3 if deg_seq(gm, edges_lex) == (0, 0, 0, 0, 0, 2, 2, 2)] == []
    src_n10 = (SRC_DIR / "attack_n10_k3.py").read_text(encoding="utf-8")
    assert "edges8 = [(1 << a) | (1 << b) for b in range(1, 8) for a in range(b)]" in src_n10
    assert "max(ac_hist)" in src_n10

    t3_8 = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 3)]
    for g_star in (5, 6, 7):
        star_es = [(1 << 0) | (1 << u) for u in range(1, g_star + 1)]
        assert sum(1 for t in t3_8 if all((t & e) != 0 for e in star_es)) == 21

    for b3 in range(16):
        b4_min = (7 * b3 + 3) // 4
        assert 9 * pe8[3] + (36 - b3) * pe7[3] + b4_min * 8 >= pe_t2[3]
        assert 9 * pe8[5] + (36 - b3) * pe7[5] + b4_min * 28 >= pe_t2[5]
        assert 9 * pe8[7] + (36 - b3) * pe7[7] + b4_min * 12 >= pe_t2[7]

    dact_mod = (pow(a3[2], 9, MOD_CKSUM) * pow(a3[3], 36, MOD_CKSUM) * pow(a3[4], 84, MOD_CKSUM) * pow(a3[5], 126, MOD_CKSUM)) % MOD_CKSUM
    assert p3["d_act_tilde_mod_T2_channels_1e9p7"] == {"3": 0, "5": dact_mod, "7": dact_mod}
    tau3_10 = _enum_tau3_exact(10)
    assert tau3_10 == {6: 31500, 7: 255600, 8: 491400, 9: 390600, 10: 114072}
    assert data["baseline_crosschecks"]["n10_tau3_exact_counts"] == {str(k): v for k, v in tau3_10.items()}
    assert [p for p in sieve_primes_up_to(110_000) if p > 5 and (a_block_mod(3, 9, p) + 20) % p == 0] == [12983, 104161]
    return {"unique_keys_r2_eq1": 8944, "q0_T1_mod_1e9p7": 277836500, "q0_T2_mod_1e9p7": 475963253}


# ---------------------------------------------------------------------------
# 6. n = 9 (k = 1) 4+5 Pocklington + Live %TEMP%\kg94_4plus5.exe
# ---------------------------------------------------------------------------


def _burnside_s5_x_sk_independent(k_labels: int) -> int:
    k5_edges = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    eidx = {e: i for i, e in enumerate(k5_edges)}
    parts = {(1, 1, 1, 1, 1): 1, (2, 1, 1, 1): 10, (2, 2, 1): 15, (3, 1, 1): 20, (3, 2): 20, (4, 1): 30, (5,): 24}
    p_by_cyc: dict[tuple[int, ...], list[int]] = {}
    for pm in itertools.permutations(range(5)):
        vis = [False] * 5
        lens = []
        for x in range(5):
            if not vis[x]:
                cur = x
                ln = 0
                while not vis[cur]:
                    vis[cur] = True
                    cur = pm[cur]
                    ln += 1
                lens.append(ln)
        ct = tuple(sorted(lens, reverse=True))
        if ct not in p_by_cyc:
            ep = [eidx[(min(pm[a], pm[b]), max(pm[a], pm[b]))] for a, b in k5_edges]
            p_by_cyc[ct] = [sum(1 << ep[i] for i in range(10) if (m >> i) & 1) for m in range(1024)]
    tot = Fraction(0)
    for ct5, mult5 in parts.items():
        pt = p_by_cyc[ct5]
        fix_l = {}
        cur_m = list(range(1024))
        for cl in range(1, k_labels + 1):
            cur_m = [pt[cur_m[x]] for x in range(1024)]
            fix_l[cl] = sum(1 for x in range(1024) if cur_m[x] == x)
        for h_pm in itertools.permutations(range(k_labels)):
            vis = [False] * k_labels
            pf = 1
            for x in range(k_labels):
                if not vis[x]:
                    cur = x
                    ln = 0
                    while not vis[cur]:
                        vis[cur] = True
                        cur = h_pm[cur]
                        ln += 1
                    pf *= fix_l[ln]
            tot += Fraction(mult5 * pf, 120 * math.factorial(k_labels))
    assert tot.denominator == 1
    return tot.numerator


def _c0_to_c4_adj(adj: list[int]) -> list[int]:
    n = len(adj)
    all_v = (1 << n) - 1
    non = [(all_v ^ adj[u]) & ~((1 << (u + 1)) - 1) for u in range(n)]
    c2 = sum(m.bit_count() for m in non)
    c3 = c4 = 0
    for u in range(n):
        nu = non[u]
        m = nu
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            nuv = nu & non[v]
            c3 += nuv.bit_count()
            mm = nuv
            while mm:
                lb2 = mm & -mm
                w = lb2.bit_length() - 1
                mm ^= lb2
                c4 += (nuv & non[w]).bit_count()
    return [1, n, c2, c3, c4]


def verify_n9_k1_and_4plus5_rust() -> dict[str, Any]:
    """Verify (9, 1) Pocklington P = 3^{126}+2, Q = 2^{61}-1, results_n9_k1.json, and live Rust replay."""
    data = strict_json_loads(DATA_DIR / "results_n9_k1_4plus5.json")
    r9 = strict_json_loads(DATA_DIR / "results_n9_k1.json")
    assert data["pair"] == "(9, 1)" and data["orbit_notation"] == "O_{1,9}"

    exe_path = _ensure_temp_rust_binary("kg94_4plus5.rs", "kg94_4plus5.exe", ["-C", "opt-level=3", "-C", "target-cpu=native"])

    p_mod = m_prime_small(9, 1)
    assert p_mod == (3**126) + 2
    q_mod = (1 << 61) - 1
    f_primes = [2, 5, 29, 73, 2857, 16493, 530713, 1180369, 109688713]
    f_part = 1
    for q in f_primes:
        assert is_prime_det_64(q)
        f_part *= q
    assert (p_mod - 1) % f_part == 0 and f_part * f_part > p_mod
    assert math.gcd(f_part, (p_mod - 1) // f_part) == 1
    assert pow(14, p_mod - 1, p_mod) == 1
    assert all(math.gcd(pow(14, (p_mod - 1) // q, p_mod) - 1, p_mod) == 1 for q in f_primes)
    assert is_prime_det_64(q_mod)

    z_p = (6560 * pow(pow(3, 16, p_mod), -1, p_mod)) % p_mod
    z_q = (6560 * pow(pow(3, 16, q_mod), -1, q_mod)) % q_mod
    assert data["z_convention"]["z_mod_P"] == str(z_p) and data["z_convention"]["z_mod_Q"] == str(z_q)

    bh1 = _burnside_s5_x_sk_independent(3)
    bkg = _burnside_s5_x_sk_independent(4)
    assert bh1 == 1_540_146 and bkg == 385_546_051
    assert data["burnside_checks"]["S5_x_S3_H1_orbits"] == bh1
    assert data["burnside_checks"]["S5_x_S4_KG94_orbits"] == bkg

    l4 = [sum(1 << x for x in c) for c in itertools.combinations(range(9), 4)]
    adj94 = [sum(1 << j for j in range(126) if (l4[i] & l4[j]) == 0) for i in range(126)]
    h1_sets = [x for x in l4 if 1 <= (x & 7).bit_count() <= 2]
    adj_h1 = [sum(1 << j for j in range(105) if (h1_sets[i] & h1_sets[j]) == 0) for i in range(105)]
    re_out = data["rust_engine_output"]
    assert re_out["KG_c0_to_c12"][:5] == _c0_to_c4_adj(adj94)
    assert re_out["KG_c0_to_c12"][:11] == r9["extended_ck_and_tau1_kg94"]["kg94_c0_to_c10"]
    assert _c0_to_c4_adj(adj_h1) == r9["extended_ck_and_tau1_kg94"]["h1_b3_1_c0_to_c9"][:5]
    assert r9["r2_zero_closed_sectors_mod_P"]["tau3"]["total_families"] == 472614
    assert r9["updated_target_and_mixed_crt"]["needed_pure_3_adic_T_exp"] == 2123

    k5_em = [(1 << a) | (1 << b) for a in range(5) for b in range(a + 1, 5)]
    edisj = [sum(1 << j for j in range(10) if (k5_em[i] & k5_em[j]) == 0) for i in range(10)]
    dj = [0] * 1024
    for i in range(10):
        b = 1 << i
        di = edisj[i]
        for m in range(b):
            dj[m | b] = dj[m] | di
    pop10 = [m.bit_count() for m in range(1024)]
    pzp = [pow(z_p, i, p_mod) for i in range(11)]
    p1pzp = [pow((1 + z_p) % p_mod, i, p_mod) for i in range(21)]
    pzq = [pow(z_q, i, q_mod) for i in range(11)]
    p1pzq = [pow((1 + z_q) % q_mod, i, q_mod) for i in range(21)]
    bp_chk = bq_chk = 0
    for c_m in range(1024):
        ap = [(pzp[pop10[j_m]] * p1pzp[pop10[c_m & ~dj[j_m]]]) % p_mod for j_m in range(1024)]
        aq = [(pzq[pop10[j_m]] * p1pzq[pop10[c_m & ~dj[j_m]]]) % q_mod for j_m in range(1024)]
        for bit in range(10):
            step = 1 << bit
            for base in range(0, 1024, step << 1):
                for m in range(base + step, base + (step << 1)):
                    ap[m] += ap[m ^ step]
                    aq[m] += aq[m ^ step]
        off = c_m * 1024
        for j_m in range(1024):
            idx1 = off + j_m + 1
            bp_chk = (bp_chk + idx1 * (ap[j_m] % p_mod)) % p_mod
            bq_chk = (bq_chk + idx1 * (aq[j_m] % q_mod)) % q_mod
    oxp = [(p1pzp[mv] + z_p) % p_mod for mv in range(5)]
    oxq = [(p1pzq[mv] + z_q) % q_mod for mv in range(5)]
    op_chk = oq_chk = 0
    for m0 in range(5):
        for m1 in range(5):
            for m2 in range(5):
                for m3 in range(5):
                    for m4 in range(5):
                        sm = m0 + m1 + m2 + m3 + m4
                        vp_v = (oxp[m0] * oxp[m1] * oxp[m2] * oxp[m3] * oxp[m4] + z_p * p1pzp[sm]) % p_mod
                        vq_v = (oxq[m0] * oxq[m1] * oxq[m2] * oxq[m3] * oxq[m4] + z_q * p1pzq[sm]) % q_mod
                        idx1 = 1 + m0 + (m1 << 3) + (m2 << 6) + (m3 << 9) + (m4 << 12)
                        op_chk = (op_chk + idx1 * vp_v) % p_mod
                        oq_chk = (oq_chk + idx1 * vq_v) % q_mod
    assert str(bp_chk) == re_out["B_checksum_mod_P"] and str(bq_chk) == re_out["B_checksum_mod_Q"]
    assert str(op_chk) == re_out["OUTER_checksum_mod_P"] and str(oq_chk) == re_out["OUTER_checksum_mod_Q"]

    b3_ge2_sum = (
        int(r9["r2_ge1_and_v3"]["tilde_r2_ge1_net_mod_P"])
        + int(r9["r2_zero_closed_sectors_mod_P"]["tau3"]["mod_P"])
        + int(r9["r2_zero_closed_sectors_mod_P"]["tau2"]["mod_P"])
        + int(r9["r2_zero_closed_sectors_mod_P"]["tau1"]["mod_P"])
        + int(r9["r2_zero_closed_sectors_mod_P"]["b3_2"]["mod_P"])
    ) % p_mod
    rem_b3_0_1 = (-b3_ge2_sum) % p_mod
    ih1_p = int(re_out["I_H1_mod_P"])
    b3_1_full = (84 * 80 * pow(3, 2224, p_mod) * ih1_p) % p_mod
    forb_p = ((rem_b3_0_1 - b3_1_full) * pow(pow(3, 2304, p_mod), -1, p_mod)) % p_mod
    ikg_p = int(re_out["I_KG94_mod_P"])
    b3_0_full = (pow(3, 2304, p_mod) * ikg_p) % p_mod
    tilde_delta = (b3_ge2_sum + b3_1_full + b3_0_full) % p_mod
    delta_p = (pow(3, 4704, p_mod) * tilde_delta) % p_mod

    dv = data["delta_and_verdict"]
    assert dv["forbidden_residue_mod_P"] == str(forb_p) == re_out["forbidden_residue_mod_P"]
    assert dv["tilde_Delta_9_1_mod_P"] == str(tilde_delta) and tilde_delta != 0
    assert dv["Delta_9_1_mod_P"] == str(delta_p) and delta_p != 0
    assert ikg_p != forb_p and dv["matches_forbidden_residue"] is False and dv["D_9_1_not_in_Z"] is True

    for mode in ("selftest", "gate1", "gate2"):
        proc = subprocess.run([str(exe_path), "--mode", mode], capture_output=True, text=True, check=True)
        out_m = json.loads(proc.stdout)
        assert out_m["z_mod_P"] == str(z_p) and out_m["z_mod_Q"] == str(z_q)
        assert out_m["B_checksum_mod_P"] == str(bp_chk) and out_m["B_checksum_mod_Q"] == str(bq_chk)
        assert out_m["OUTER_checksum_mod_P"] == str(op_chk) and out_m["OUTER_checksum_mod_Q"] == str(oq_chk)
        if mode == "selftest":
            assert out_m["selftest_passed"] is True
        elif mode == "gate1":
            assert out_m["gate1_passed"] is True and out_m["H1_orbits"] == bh1
            assert out_m["I_H1_mod_P"] == re_out["I_H1_mod_P"] and out_m["I_H1_mod_Q"] == re_out["I_H1_mod_Q"]
        elif mode == "gate2":
            assert out_m["gate2_passed"] is True and out_m["KG_c0_to_c12"] == re_out["KG_c0_to_c12"]

    return {"D_9_1_not_in_Z": True, "rust_gates_replayed": ["selftest", "gate1", "gate2"]}


# ---------------------------------------------------------------------------
# 7. n = 11 (k = 5 & k = 6..10) + n = 12 (k >= 11) + Live %TEMP%\n12_k11_ntt.exe
# ---------------------------------------------------------------------------


def verify_n11_k5_and_k6_to_10() -> dict[str, Any]:
    """Verify D_{11}(5) DecMod CRT and D_{11}(k=6..10) non-materializing triple-modulus proofs."""
    d5 = strict_json_loads(DATA_DIR / "results_n11_k5.json")
    d11 = strict_json_loads(DATA_DIR / "results_k13_32_n11.json")

    k = 5
    a = [1, 1] + [a_block_small(k, m) for m in range(2, 9)]
    pe10 = a_block_prime_powers(k, 10)
    pe9 = a_block_prime_powers(k, 9)
    pe8 = a_block_prime_powers(k, 8)
    pe7 = a_block_prime_powers(k, 7)
    pe6 = a_block_prime_powers(k, 6)
    pe5 = a_block_prime_powers(k, 5)
    pe4 = a_block_prime_powers(k, 4)
    pe3 = a_block_prime_powers(k, 3)

    assert a[6] > a[5] ** 2 and ((1 << 11) + 1) ** 1012 < (1 << (11 * 1012 + 1))
    assert pe10[11] > 0 and a_block_mod(k, 10, 22) == 11
    a10_lo, a10_hi = pe_log2_bounds(pe10, D_LOG_PRIMARY)
    a9_lo, a9_hi = pe_log2_bounds(pe9, D_LOG_PRIMARY)
    a8_lo, a8_hi = pe_log2_bounds(pe8, D_LOG_PRIMARY)
    a7_lo, a7_hi = pe_log2_bounds(pe7, D_LOG_PRIMARY)
    a6_lo, a6_hi = pe_log2_bounds(pe6, D_LOG_PRIMARY)
    gl, gh = int_log2_bounds(11, D_LOG_PRIMARY)
    mp_lo = a10_lo - gh
    mp_hi = a10_hi - gl + 1
    qmax_loose_ub = (1012 * D_LOG_PRIMARY + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi - mp_lo) // D_LOG_PRIMARY + 1
    qmax_tight_ub = (1 * D_LOG_PRIMARY + 10 * a9_hi + 45 * a8_hi + 120 * a7_hi + 210 * a6_hi - mp_lo) // D_LOG_PRIMARY + 1

    pf = d5["proof_D11_5"]
    assert pf["proved_D11_5_not_in_Z"] is True and pf["gcd_M_22"] == 11
    assert pf["M_prime_11_5_bits_range"] == [mp_lo // D_LOG_PRIMARY, mp_hi // D_LOG_PRIMARY + 1] == [15283842, 15283913]
    assert pf["q_max_loose_upper_bits"] == qmax_loose_ub == 16962597
    assert pf["q_max_tight_upper_bits"] == qmax_tight_ub == 16961586

    t1_exps = {3: 4708594, 5: 326400, 7: 1887741, 11: 1007328}
    t2_exps = {3: 4709000, 5: 326400, 7: 1888400, 11: 1007328}
    for key, exps in (("T1", t1_exps), ("T2", t2_exps)):
        rec = pf[key]
        t_lo, _ = pe_log2_bounds(exps, D_LOG_PRIMARY)
        flo, fhi = rec["shifted_frac_1024_bounds"]
        assert fhi == flo + 4 and flo > 4 and fhi < (1 << 1024)
        q0_lo = (t_lo // D_LOG_PRIMARY) + (flo.bit_length() - 1) - 1024
        assert rec["q0_bits_lower"] == q0_lo
        assert rec["margin_over_qmax_loose_bits"] == q0_lo - qmax_loose_ub > 0
        assert rec["q0_gt_qmax_loose"] is True and rec["q0_gt_qmax_tight"] is True
    assert pf["T1"]["margin_over_qmax_loose_bits"] == 42539
    assert pf["T2"]["margin_over_qmax_loose_bits"] == 45032
    assert pf["T1_T2_consistency_match"] is True and all(pf["T1_T2_channel_consistency"].values())

    sg = d5["structural_and_valuation_gates"]
    expected_h4 = {3: 4709050, 5: 354858, 7: 1888485, 11: 1034754}
    assert sg["r2_eq1_h_ge4_min_valuations"] == {str(p): v for p, v in expected_h4.items()}
    for p, ep in t2_exps.items():
        assert 10 * pe9[p] >= ep and 8 * pe9[p] + 14 * pe8[p] >= ep and 9 * pe9[p] + 10 * pe8[p] >= ep
        v_h4 = 9 * pe9[p] + 4 * pe8[p] + 9 * pe3.get(p, 0) + 119 * pe4.get(p, 0) + 210 * pe5.get(p, 0)
        assert v_h4 == expected_h4[p] >= ep

    # Exhaustive K_9 cross-sum = 16 & 9 graph types for h <= 3
    edges_k9 = [(1 << u) | (1 << v) for u, v in itertools.combinations(range(9), 2)]
    hit01 = [e for e in edges_k9 if (e & 3) != 0]
    max_k9_cross = 0
    for sub in range(1, 1 << 15):
        g1 = [hit01[i] for i in range(15) if (sub >> i) & 1]
        g0 = [e for e in edges_k9 if all((e & e1) != 0 for e1 in g1)]
        if g0:
            max_k9_cross = max(max_k9_cross, len(g0) + len(g1))
    assert max_k9_cross == sg["k9_max_nonempty_cross_sum"] == 16

    full11 = (1 << 11) - 1
    layers11 = {s: [sum(1 << x for x in c) for c in itertools.combinations(range(11), s)] for s in range(3, 9)}
    all_e9 = [(u, v) for u, v in itertools.combinations(range(2, 11), 2)]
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
        e0 = [(1 << u) | (1 << v) for u, v in all_e9 if ((1 << u) | (1 << v)) not in miss_m]
        f23 = [3] + [1 | em for em in e0]

        def chk_layer(ls_lo: list[int], ls_hi: list[int], f23_loc: list[int] = f23) -> tuple[int, int, int]:
            lo_ok = {s for s in ls_lo if s not in f23_loc and all((s & f) != 0 for f in f23_loc)}
            hi_ok = {s for s in ls_hi if all((s & f) != 0 for f in f23_loc)}
            return (
                sum(1 for s in lo_ok if (full11 ^ s) not in hi_ok),
                sum(1 for s in hi_ok if (full11 ^ s) not in lo_ok and (full11 ^ s) not in f23_loc),
                sum(1 for s in lo_ok if (full11 ^ s) in hi_ok),
            )

        assert chk_layer(layers11[3], layers11[8]) == (9, 120, len(miss))
        assert chk_layer(layers11[5], layers11[6]) == (210, 252, 0)
        assert chk_layer(layers11[4], layers11[7]) == ((119, 210, 1) if gname == "K3_h3" else (120, 210, 0))

    w2, w3 = a[2] - 1, a[3] - 1
    sum_c_poly = (
        (a[4] ** 120) * sum(math.comb(36, h) * (w3 ** (36 - h)) * (a[8] ** h) for h in range(4))
        + 84 * (w3**33) * (a[8] ** 3) * (a[4] ** 119) * (a[7] - 1)
    )
    c_small_dec = int_to_dec(110 * w2 * (a[3] ** 9) * (a[5] ** 210) * sum_c_poly)
    d_cls = decimal.Decimal
    pe_b = dict(pe10)
    pe_b[11] -= 1
    a9_lb = floor_log2_a_block_lb(k, 9)
    a10_lb = floor_log2_a_block_lb(k, 10)
    dm_cache: dict[tuple[int, int], DecMod] = {}

    def get_dm(p_val: int, e_val: int) -> DecMod:
        obj = dm_cache.get((p_val, e_val))
        if obj is None:
            obj = DecMod(p_val, e_val)
            dm_cache[(p_val, e_val)] = obj
        return obj

    orig_dec_mul = DecMod.mul
    a18_dec = int_to_dec(a_block_small(1, 8))
    p3_256_m1 = pow(3, 256, 1_000_000_007)
    p3_256_m2 = pow(3, 256, 998_244_353)
    p3_256_m3 = pow(3, 256, (1 << 61) - 1)

    def _guarded_dec_mul(self_dm: DecMod, x_op: decimal.Decimal, y_op: decimal.Decimal) -> decimal.Decimal:
        assert x_op != a18_dec and y_op != a18_dec, "DecMod.mul operand 3^{128} risks 3^{256} squaring"
        unred = DEC_CTX_EX.multiply(x_op, y_op)
        if unred.adjusted() + 1 == 123:
            assert not (
                dec_mod_small(unred, 1_000_000_007) == p3_256_m1
                and dec_mod_small(unred, 998_244_353) == p3_256_m2
                and dec_mod_small(unred, (1 << 61) - 1) == p3_256_m3
            ), "DecMod.mul built unreduced 3^{256} = A(1, 9)"
        return self_dm.mod(unred)

    setattr(DecMod, "mul", _guarded_dec_mul)
    try:
        for key, exps in (("T1", t1_exps), ("T2", t2_exps)):
            rec = pf[key]
            for p, e_ev in exps.items():
                v9 = pe9[p]
                e_sub9 = e_ev - 9 * v9
                assert (pe_log2_bounds({p: e_sub9})[1] // D_LOG_PRIMARY) + 1 < a9_lb
                dm9 = get_dm(p, e_sub9)
                u9_d = d_cls(1)
                for q, vq in sorted(pe9.items()):
                    if q != p and vq:
                        u9_d = dm9.mul(u9_d, dm9.pow(d_cls(q), vq))
                c_sub = dm9.mul(dm9.mod(c_small_dec), dm9.pow(u9_d, 9))
                c_mod_ck = (dec_mod_small(c_sub, MOD_CKSUM) * pow(p, 9 * v9, MOD_CKSUM)) % MOD_CKSUM
                assert c_mod_ck == rec["channel_r2_eq1_C_mod_1e9p7"][str(p)]

                v_b = pe_b[p]
                deg = (e_ev - 1) // v_b
                assert deg == {3: 1, 5: 2, 7: 1, 11: 0}[p]
                m_full = DEC_CTX_EX.power(d_cls(p), e_ev)
                inv2_full = dec_div_exact_small(DEC_CTX_EX.add(m_full, d_cls(1)), 2)
                if deg == 1:
                    e_sub_b = e_ev - v_b
                    assert (pe_log2_bounds({p: e_sub_b})[1] // D_LOG_PRIMARY) + 1 < a10_lb
                    dm_b = get_dm(p, e_sub_b)
                    ub_d = d_cls(1)
                    for q, vq in sorted(pe_b.items()):
                        if q != p and vq:
                            ub_d = dm_b.mul(ub_d, dm_b.pow(d_cls(q), vq))
                    inv2_sub = dm_b.mod(inv2_full)
                    c1 = dm_b.mul(ub_d, dm_b.mul(inv2_sub, inv2_sub))
                    rem_c = DEC_CTX_EX.subtract(dm_b.mul(ub_d, inv2_sub), dm_b.mul(d_cls(2), c1))
                    assert dm_b.mod(DEC_CTX_EX.add(rem_c, dm_b.M)) == d_cls(0)
                elif deg == 2:
                    dm = get_dm(p, e_ev)
                    inv_2pb = inv2_full
                    for j_deg in range(1, 3):
                        e_sub_b = e_ev - j_deg * v_b
                        assert (pe_log2_bounds({p: e_sub_b})[1] // D_LOG_PRIMARY) + 1 < a10_lb
                        dm_b = get_dm(p, e_sub_b)
                        ub_d = d_cls(1)
                        for q, vq in sorted(pe_b.items()):
                            if q != p and vq:
                                ub_d = dm_b.mul(ub_d, dm_b.pow(d_cls(q), vq))
                        inv2_sub = dec_div_exact_small(DEC_CTX_EX.add(dm_b.M, d_cls(1)), 2)
                        term_b = dm_b.mul(dm_b.pow(ub_d, j_deg), dm_b.pow(inv2_sub, j_deg + 1))
                        term_full = DEC_CTX_EX.multiply(term_b, DEC_CTX_EX.power(d_cls(p), j_deg * v_b))
                        inv_2pb = (
                            DEC_CTX_EX.subtract(inv_2pb, term_full)
                            if j_deg % 2
                            else DEC_CTX_EX.add(inv_2pb, term_full)
                        )
                        if inv_2pb < 0:
                            inv_2pb = DEC_CTX_EX.add(inv_2pb, dm.M)
                        elif inv_2pb >= dm.M:
                            inv_2pb = DEC_CTX_EX.subtract(inv_2pb, dm.M)
                    dm_b1 = get_dm(p, e_ev - v_b)
                    ub_1 = d_cls(1)
                    for q, vq in sorted(pe_b.items()):
                        if q != p and vq:
                            ub_1 = dm_b1.mul(ub_1, dm_b1.pow(d_cls(q), vq))
                    bq_full = DEC_CTX_EX.multiply(dm_b1.mul(dm_b1.mod(inv_2pb), ub_1), DEC_CTX_EX.power(d_cls(p), v_b))
                    assert dm.mod(DEC_CTX_EX.add(DEC_CTX_EX.multiply(d_cls(2), inv_2pb), bq_full)) == d_cls(1)
    finally:
        setattr(DecMod, "mul", orig_dec_mul)

    # Part B: n = 11, k = 6..10 (stabilized k >= 10)
    n11_p = d11["target_b_n11_k6_to_10_proofs"]
    assert n11_p["proved_n11_all_k_ge_6"] is True
    assert sum(math.comb(11, j) for j in range(2, 6)) == 1012 and (Fraction(2049, 2048) ** 1012) < 2
    certs = n11_p["k6_to_10_certificates"]
    assert len(certs) == 5
    for idx, cert in enumerate(certs):
        kv = 6 + idx
        assert cert["k"] == kv and cert["stabilized_for_ge_10"] == (kv == 10)
        assert cert["proved_D11_k_not_in_Z"] is True and cert["triple_modulus_consistency"] is True
        assert cert["exponent_sum_slack_385_vs_1012_bits"] == 627
        pe10_k = a_block_prime_powers(kv, 10)
        pe9_k = a_block_prime_powers(kv, 9)
        pe8_k = a_block_prime_powers(kv, 8)
        pe7_k = a_block_prime_powers(kv, 7)
        pe6_k = a_block_prime_powers(kv, 6)
        pe5_k = a_block_prime_powers(kv, 5)
        pe4_k = a_block_prime_powers(kv, 4)
        pe3_k = a_block_prime_powers(kv, 3)
        add5 = (
            vp(110, 5)
            + vp(a_block_small(kv, 2) - 1, 5)
            + 9 * pe3_k.get(5, 0)
            + 36 * vp(a_block_small(kv, 3) - 1, 5)
            + 120 * pe4_k.get(5, 0)
            + 210 * pe5_k.get(5, 0)
        )
        assert add5 == cert["r2_eq_1_add_5_valuation"] == 28615 > pe8_k[5]
        assert cert["r2_eq_1_vanishes_in_p5"] is True

        pe_t3 = {3: 9 * pe9_k[3] + pe8_k[3], 5: 9 * pe9_k[5] + pe8_k[5], 7: 9 * pe9_k[7] + pe8_k[7], 11: 9 * pe9_k[11], 13: 8 * pe9_k[13]}
        a9_lb_k = floor_log2_a_block_lb(kv, 9, D_LOG_ALT)
        a10_lb_k = floor_log2_a_block_lb(kv, 10, D_LOG_ALT)
        for p_ch in (3, 5, 7, 11, 13):
            assert 10 * pe9_k[p_ch] >= pe_t3[p_ch] and 8 * pe9_k[p_ch] + 14 * pe8_k[p_ch] >= pe_t3[p_ch]
            for e9 in (7, 8, 9):
                rem_e = pe_t3[p_ch] - e9 * pe9_k[p_ch]
                if rem_e > 0:
                    _, u9_hi = pe_log2_bounds({p_ch: rem_e}, D_LOG_ALT)
                    assert u9_hi // D_LOG_ALT + 1 < a9_lb_k
            _, a10_hi_k = pe_log2_bounds({p_ch: pe_t3[p_ch] + (1 if p_ch == 11 else 0)}, D_LOG_ALT)
            assert a10_hi_k // D_LOG_ALT + 1 < a10_lb_k
            mod_sp = p_ch**25
            folded = 1
            for q_p, q_e in pe9_k.items():
                folded = (folded * pow(q_p, q_e, mod_sp)) % mod_sp
            assert folded == a_block_mod(kv, 9, mod_sp)
        a9_l, a9_h = pe_log2_bounds(pe9_k, D_LOG_PRIMARY)
        a8_l, a8_h = pe_log2_bounds(pe8_k, D_LOG_PRIMARY)
        a7_l, a7_h = pe_log2_bounds(pe7_k, D_LOG_PRIMARY)
        a6_l, a6_h = pe_log2_bounds(pe6_k, D_LOG_PRIMARY)
        a10_l, a10_h = pe_log2_bounds(pe10_k, D_LOG_PRIMARY)
        gl_k, gh_k = int_log2_bounds(11, D_LOG_PRIMARY)
        assert cert["M_prime_bits_range"] == [(a10_l - gh_k) // D_LOG_PRIMARY, (a10_h - gl_k) // D_LOG_PRIMARY + 1]
        qmax_d = (385 * D_LOG_PRIMARY + 10 * a9_h + 45 * a8_h + 120 * a7_h + 210 * a6_h - (a10_l - gh_k)) // D_LOG_PRIMARY + 1
        assert cert["q_max_loose_upper_bits"] == qmax_d
        assert cert["q0_T1_bits_lower"] > cert["q_max_loose_1012_upper_bits"]

    for m in range(2, 11):
        assert a_block_prime_powers(10, m) == a_block_prime_powers(11, m) == a_block_prime_powers(25, m)

    return {
        "n11_k5_q0_T1_mod_1e9p7": pf["q0_T1_mod_1e9p7"],
        "n11_k5_q0_T2_mod_1e9p7": pf["q0_T2_mod_1e9p7"],
        "n11_k6_to_10_T1_margins": [c["q0_T1_margin_over_qmax_bits"] for c in certs],
        "decmod_no_a19_prod": True,
    }


def _burnside_edge_orbits_range(nv: int, m_min: int, m_max: int) -> tuple[int, dict[int, int]]:
    def _parts(rem: int, max_p: int) -> list[list[int]]:
        if rem == 0:
            return [[]]
        out: list[list[int]] = []
        for p in range(min(rem, max_p), 0, -1):
            for tail in _parts(rem - p, p):
                out.append([p] + tail)
        return out

    fact_n = math.factorial(nv)
    acc = [0] * (m_max + 1)
    for part in _parts(nv, nv):
        mult_cnt: Counter[int] = Counter(part)
        z_cyc = 1
        for c_len, cnt in mult_cnt.items():
            z_cyc *= (c_len**cnt) * math.factorial(cnt)
        w_cyc = fact_n // z_cyc
        edge_cycles: list[tuple[int, int]] = []
        for i, ci in enumerate(part):
            if ci % 2 == 0:
                edge_cycles.append((ci // 2, 1))
                if ci > 2:
                    edge_cycles.append((ci, (ci - 2) // 2))
            elif ci > 1:
                edge_cycles.append((ci, (ci - 1) // 2))
            for j in range(i + 1, len(part)):
                cj = part[j]
                g = math.gcd(ci, cj)
                edge_cycles.append(((ci * cj) // g, g))
        poly = [0] * (m_max + 1)
        poly[0] = 1
        for cyc_len, cyc_mult in edge_cycles:
            if cyc_len > m_max:
                continue
            for _ in range(cyc_mult):
                for d in range(m_max, cyc_len - 1, -1):
                    poly[d] += poly[d - cyc_len]
        for d in range(m_min, m_max + 1):
            acc[d] += w_cyc * poly[d]
    by_m = {d: acc[d] // fact_n for d in range(m_min, m_max + 1)}
    return sum(by_m.values()), by_m


def _bip_dp_2var_k7(u_disj: list[int], r_all_mask: int, max_bx: int | None = None) -> list[tuple[tuple[int, int], int]]:
    """Pure-stdlib exact bipartite evaluator for K_7 erratum cross-checks."""
    nu = len(u_disj)
    union_disj = 0
    for dm in u_disj:
        union_disj |= dm
    r_act_mask = r_all_mask & union_disj
    iso_r = (r_all_mask & ~r_act_mask).bit_count()
    r_total = r_all_mask.bit_count()
    if nu == 0 or r_act_mask == 0:
        return [((uc, iso_r), math.comb(nu, uc)) for uc in range(nu + 1)]
    na_act = r_act_mask.bit_count()
    if max_bx is not None and max_bx < na_act and nu > 15:
        u_act = [dm & r_act_mask for dm in u_disj if (dm & r_act_mask) != 0]
        iso_u = nu - len(u_act)
        na = len(u_act)
        out_m: dict[tuple[int, int], int] = defaultdict(int)

        def dfs_b(pos: int, uc: int, killed: int) -> None:
            if pos == na:
                out_m[(uc, r_total - killed.bit_count())] += 1
                return
            dfs_b(pos + 1, uc, killed)
            nk = killed | u_act[pos]
            if nk.bit_count() <= max_bx:
                dfs_b(pos + 1, uc + 1, nk)

        dfs_b(0, 0, 0)
        if iso_u:
            full_m: dict[tuple[int, int], int] = defaultdict(int)
            for (uc, ha), mult in out_m.items():
                for iu in range(iso_u + 1):
                    full_m[(uc + iu, ha)] += mult * math.comb(iso_u, iu)
            return sorted(full_m.items())
        return sorted(out_m.items())
    if nu <= 15 and (max_bx is not None or nu <= na_act):
        kdp = [0] * (1 << nu)
        for i, dm in enumerate(u_disj):
            bit = 1 << i
            dma = dm & r_act_mask
            for m in range(bit):
                kdp[bit | m] = kdp[m] | dma
        mp: dict[tuple[int, int], int] = defaultdict(int)
        for m in range(1 << nu):
            bx = kdp[m].bit_count()
            if max_bx is not None and bx > max_bx:
                continue
            mp[(m.bit_count(), iso_r + na_act - bx)] += 1
        return sorted(mp.items())
    assert na_act <= 16 and (max_bx is None or max_bx >= na_act)
    r_bits = [b for b in range(r_act_mask.bit_length()) if (r_act_mask >> b) & 1]
    hit_u = [sum(1 << i for i, dm in enumerate(u_disj) if (dm >> b) & 1) for b in r_bits]
    kdp = [0] * (1 << na_act)
    for i, hu in enumerate(hit_u):
        bit = 1 << i
        for m in range(bit):
            kdp[bit | m] = kdp[m] | hu
    by_rsz_fu: dict[tuple[int, int], int] = defaultdict(int)
    for m in range(1 << na_act):
        by_rsz_fu[(m.bit_count(), nu - kdp[m].bit_count())] += 1
    out_dual: dict[tuple[int, int], int] = defaultdict(int)
    for (rsz, fu), cnt in by_rsz_fu.items():
        for uc in range(fu + 1):
            wu = cnt * math.comb(fu, uc)
            for ha_act in range(rsz + 1):
                sign = -1 if ((rsz - ha_act) & 1) else 1
                out_dual[(uc, iso_r + ha_act)] += sign * wu * math.comb(rsz, ha_act)
    return sorted((k, v) for k, v in out_dual.items() if v != 0)


def _compute_k7_shared_poly_check(
    inverted: bool = False,
    s_vals: tuple[int, ...] = tuple(range(8)),
    include_y7: bool = True,
    max_e8: int | None = None,
) -> tuple[dict[tuple[int, ...], int], int]:
    """Independent Python evaluator for repaired (a_mask) vs v1.0.0 inverted (v_mask) K_7 polynomial."""
    orbs_2_7 = _get_graph_orbits_2_to_7()
    out_map: dict[tuple[int, ...], int] = {}
    subcases = 0
    if include_y7:
        if max_e8 is None or 34 <= max_e8:
            out_map[(130, 1, 302, 0, 0, 0, 28, 34)] = 1
        subcases += 1
    k3 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 3)]
    k4 = [sum(1 << x for x in c) for c in itertools.combinations(range(7), 4)]
    k3_of_k4 = [sum(1 << i for i, c3 in enumerate(k3) if (c3 & c4) == c3) for c4 in k4]
    all_k3 = (1 << 35) - 1
    full7 = 127
    for s in s_vals:
        v = 7 - s
        y6_mult = math.comb(7, s)
        v_mask = (1 << v) - 1
        a_mask = full7 ^ v_mask
        base_d3 = base_d4 = 0
        for i, c3 in enumerate(k3):
            if ((c3 & v_mask) != c3) if inverted else ((c3 & a_mask) != a_mask):
                base_d3 |= 1 << i
        for i, c4 in enumerate(k4):
            if ((c4 & v_mask) != c4) if inverted else ((c4 & a_mask) != a_mask):
                base_d4 |= 1 << i
        z_orbits: list[tuple[list[int], int]] = []
        if inverted:
            if v == 7:
                edges7 = [(1 << i) | (1 << j) for j in range(1, 7) for i in range(j)]
                for gm, om in orbs_2_7[7].items():
                    z_orbits.append(([full7 ^ edges7[ei] for ei in range(21) if (gm >> ei) & 1], om))
            elif v == 6:
                for sz in range(7):
                    z_orbits.append(([63 ^ (1 << x) for x in range(sz)], math.comb(6, sz)))
            elif v == 5:
                z_orbits.append(([], 1))
                z_orbits.append(([31], 1))
            else:
                z_orbits.append(([], 1))
        else:
            if v <= 1:
                z_orbits.append(([], 1))
            else:
                edges_v = [(1 << i) | (1 << j) for j in range(1, v) for i in range(j)]
                for gm, om in orbs_2_7[v].items():
                    z_orbits.append(([full7 ^ edges_v[ei] for ei in range(len(edges_v)) if (gm >> ei) & 1], om))
        for z_vec, z_mult in z_orbits:
            subcases += 1
            d3_m, d4_m = base_d3, base_d4
            for c5 in z_vec:
                for i, c3 in enumerate(k3):
                    if (c3 & c5) == c3:
                        d3_m |= 1 << i
                for i, c4 in enumerate(k4):
                    if (c4 & c5) == c4:
                        d4_m |= 1 << i
            d3_c = d3_m.bit_count()
            d4_c = d4_m.bit_count()
            if max_e8 is not None and d3_c > max_e8:
                continue
            max_bx = None if max_e8 is None else (max_e8 - d3_c)
            rem_k3_mask = all_k3 & ~d3_m
            rem_k3_cnt = 35 - d3_c
            u_disj = [c4_k3 & rem_k3_mask for i, c4_k3 in enumerate(k3_of_k4) if not ((d4_m >> i) & 1)]
            poly = _bip_dp_2var_k7(u_disj, rem_k3_mask, max_bx)
            mult_base = y6_mult * z_mult
            e_7 = d4_c - s
            for (uc, ha), mc in poly:
                bx = rem_k3_cnt - ha
                base_e8 = d3_c + bx
                if max_e8 is not None and base_e8 > max_e8:
                    continue
                e_a5 = 330 - d4_c - uc
                j_min = 0 if max_e8 is None else max(0, base_e8 + ha - max_e8)
                for j in range(j_min, ha + 1):
                    key = (130, j, e_a5, s, len(z_vec), uc, e_7, base_e8 + ha - j)
                    out_map[key] = out_map.get(key, 0) + mult_base * mc * math.comb(ha, j)
    return out_map, subcases


def _eval_k7_monomap_mod(mp: dict[tuple[int, ...], int], a: list[int], mod_p: int) -> int:
    """Evaluate normalized (n=12, r=3, m=21) K_7 MonoKey map at vector a[2..10] mod mod_p."""
    w = [0, 0] + [(a[i] - 1) % mod_p for i in range(2, 11)]
    base = (
        pow(w[2], 3, mod_p)
        * pow(w[3], 7, mod_p) % mod_p
        * pow(a[3], 27, mod_p) % mod_p
        * pow(a[10], 8, mod_p) % mod_p
        * pow(a[9], 21, mod_p) % mod_p
    )
    acc = 0
    for (e_a4, e_w4, e_a5, e_w5, z_cnt, e_w7, e_7, e_8), mult in mp.items():
        term = mult % mod_p
        term = term * pow(a[4], e_a4, mod_p) % mod_p
        term = term * pow(w[4], e_w4, mod_p) % mod_p
        term = term * pow(a[5], e_a5, mod_p) % mod_p
        term = term * pow(w[5], e_w5, mod_p) % mod_p
        term = term * pow(a[6], 462 - z_cnt, mod_p) % mod_p
        term = term * pow(w[6], z_cnt, mod_p) % mod_p
        term = term * pow(w[7], e_w7, mod_p) % mod_p
        term = term * pow(a[7], e_7, mod_p) % mod_p
        term = term * pow(a[8], e_8, mod_p) % mod_p
        acc = (acc + term) % mod_p
    return acc * base % mod_p


def _ground_set_eval_n12_k7(
    a_vecs: list[list[int]],
    mod_p: int,
    cap_e8: int | None,
    fixed_s: int | None = None,
) -> list[int]:
    """Literal [12] ground-set evaluator for n=12, r=3, H=K_7 (zero clique formulas or a_mask)."""
    f2 = [(1 << 0) | (1 << i) for i in (1, 2, 3)]
    f3_in = [(1 << 0) | (1 << 11) | (1 << x) for x in range(4, 11)]
    fixed = f2 + f3_in
    sh_sz: dict[int, int] = defaultdict(int)
    opt: dict[str, list[int]] = defaultdict(list)
    for mask in range(1 << 12):
        sz = mask.bit_count()
        if sz < 2 or sz > 10:
            continue
        if mask in fixed or not all((mask & fx) != 0 for fx in fixed):
            continue
        if any((mask & fx) == fx for fx in fixed):
            sh_sz[sz] += 1
            continue
        has0 = (mask & 1) != 0
        if not has0 and sz <= 6:
            opt[f"outer_{sz}"].append(mask)
        elif has0 and sz <= 5:
            opt[f"inner_{sz}"].append(mask)
        elif not has0 and sz == 7:
            opt["outer_7"].append(mask)
        else:
            opt[f"upper_{sz}"].append(mask)
    o4, o5, o6, o7 = opt["outer_4"], opt["outer_5"], opt["outer_6"], opt["outer_7"]
    i4, i5 = opt["inner_4"], opt["inner_5"]
    up6, up7, up8, up9, up10 = opt["upper_6"], opt["upper_7"], opt["upper_8"], opt["upper_9"], opt["upper_10"]
    assert (len(o4), len(o5), len(o6), len(o7), len(i4), len(i5)) == (1, 7, 21, 35, 35, 35)
    assert sh_sz[8] + len(up8) - len(i4) - 330 == 0

    o_all = o4 + o5 + o6
    o_sz = [x.bit_count() for x in o_all]
    k_i4 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o_all]
    k_i5 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o_all]
    k_up6 = [sum(1 << j for j, y in enumerate(up6) if (x & y) == 0) for x in o_all]
    k_up7 = [sum(1 << j for j, y in enumerate(up7) if (x & y) == 0) for x in o_all]
    k_up8 = [sum(1 << j for j, y in enumerate(up8) if (x & y) == 0) for x in o_all]
    sup_o = [sum(1 << j for j, z in enumerate(o_all) if j != i and (z & x) == x) for i, x in enumerate(o_all)]
    o7_k_i4 = [sum(1 << j for j, y in enumerate(i4) if (x & y) == 0) for x in o7]
    o7_k_i5 = [sum(1 << j for j, y in enumerate(i5) if (x & y) == 0) for x in o7]
    assert all(m.bit_count() == 1 for m in o7_k_i5)

    outer_states: dict[tuple[int, ...], int] = defaultdict(int)
    no = len(o_all)
    if fixed_s is not None:
        # Fix Y_7 = empty, Y_6 = o5[:fixed_s] (indices 1..fixed_s in o_all);
        # iterate exhaustively over all 2^{C(7 - fixed_s, 2)} unforced o6 subsets.
        assert 1 <= fixed_s <= 5
        base_frc = base_ki4 = base_ki5 = base_ku6 = base_ku7 = base_ku8 = 0
        for y_idx in range(1, 1 + fixed_s):
            base_frc |= sup_o[y_idx]
            base_ki4 |= k_i4[y_idx]
            base_ki5 |= k_i5[y_idx]
            base_ku6 |= k_up6[y_idx]
            base_ku7 |= k_up7[y_idx]
            base_ku8 |= k_up8[y_idx]
        forced_o6 = [j for j in range(8, no) if (base_frc >> j) & 1]
        free_o6 = [j for j in range(8, no) if not ((base_frc >> j) & 1)]
        v_rem = 7 - fixed_s
        n_free = math.comb(v_rem, 2)
        assert len(free_o6) == n_free and len(forced_o6) == 21 - n_free
        for sub in range(1 << n_free):
            ki4, ki5 = base_ki4, base_ki5
            ku6, ku7, ku8 = base_ku6, base_ku7, base_ku8
            tmp = sub
            while tmp:
                lb = tmp & -tmp
                j = free_o6[lb.bit_length() - 1]
                ki4 |= k_i4[j]
                ki5 |= k_i5[j]
                ku6 |= k_up6[j]
                ku7 |= k_up7[j]
                ku8 |= k_up8[j]
                tmp ^= lb
            outer_states[
                (ki4, ki5, ku6.bit_count(), ku7.bit_count(), ku8.bit_count(), 0, fixed_s, sub.bit_count(), 0, len(forced_o6))
            ] += 1
    else:
        assert cap_e8 is not None

        def dfs_o(
            pos: int, frc: int, ki4: int, ki5: int, ku6: int, ku7: int, ku8: int,
            c4: int, c5: int, c6: int, f5: int, f6: int,
        ) -> None:
            if pos == no:
                outer_states[
                    (ki4, ki5, ku6.bit_count(), ku7.bit_count(), ku8.bit_count(), c4, c5, c6, f5, f6)
                ] += 1
                return
            sz = o_sz[pos]
            if (frc >> pos) & 1:
                dfs_o(pos + 1, frc, ki4, ki5, ku6, ku7, ku8, c4, c5, c6, f5 + (sz == 5), f6 + (sz == 6))
                return
            dfs_o(pos + 1, frc, ki4, ki5, ku6, ku7, ku8, c4, c5, c6, f5, f6)
            nki4 = ki4 | k_i4[pos]
            nku8 = ku8 | k_up8[pos]
            if nki4.bit_count() - nku8.bit_count() <= cap_e8:
                dfs_o(
                    pos + 1, frc | sup_o[pos], nki4, ki5 | k_i5[pos],
                    ku6 | k_up6[pos], ku7 | k_up7[pos], nku8,
                    c4 + (sz == 4), c5 + (sz == 5), c6 + (sz == 6), f5, f6,
                )

        dfs_o(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

    all_i4 = (1 << 35) - 1
    inner_cache: dict[tuple[int, int, int], list[int]] = {}
    e3a, e4a, e5a = sh_sz[3], sh_sz[4], sh_sz[5]
    e6_base = sh_sz[6] + len(up6)
    e7_base = sh_sz[7] + len(up7) - 462
    e9 = sh_sz[9] + len(up9) - 165
    e10 = sh_sz[10] + len(up10) - 55
    w_vecs = [[0, 0] + [(a[i] - 1) % mod_p for i in range(2, 11)] for a in a_vecs]
    totals = [0] * len(a_vecs)

    for (ki4, ki5, ku6_c, ku7_c, ku8_c, c4, c5, c6, f5, f6), mult in outer_states.items():
        ck = (ki4, ki5, ku8_c)
        if ck not in inner_cache:
            rem_o7 = [j for j in range(35) if not (ki5 & o7_k_i5[j])]
            forced_o7 = 35 - len(rem_o7)
            rem_i4_m = all_i4 & ~ki4
            rem_i4_cnt = rem_i4_m.bit_count()
            e8_min = ki4.bit_count() - ku8_c
            max_bx = None if cap_e8 is None else (cap_e8 - e8_min)
            o7_masks = [o7_k_i4[j] & rem_i4_m for j in rem_o7]
            poly_o7 = _bip_dp_2var_k7(o7_masks, rem_i4_m, max_bx)
            in_vals = []
            for a, w in zip(a_vecs, w_vecs):
                acc_i = 0
                for (uc, ha), mc in poly_o7:
                    bx = rem_i4_cnt - ha
                    be8 = e8_min + bx
                    j_min = 0 if cap_e8 is None else max(0, be8 + ha - cap_e8)
                    sub_sum = 0
                    for j in range(j_min, ha + 1):
                        sub_sum = (sub_sum + math.comb(ha, j) * pow(w[4], j, mod_p) * pow(a[8], be8 + ha - j, mod_p)) % mod_p
                    term = mc % mod_p * pow(w[7], uc, mod_p) % mod_p * pow(a[5], len(rem_o7) - uc, mod_p) % mod_p * sub_sum % mod_p
                    acc_i = (acc_i + term) % mod_p
                in_vals.append(acc_i * pow(a[7], forced_o7, mod_p) % mod_p)
            inner_cache[ck] = in_vals
        in_vals = inner_cache[ck]
        for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
            ow = (
                mult % mod_p
                * pow(w[4], c4, mod_p) % mod_p
                * pow(w[5], c5, mod_p) % mod_p
                * pow(w[6], c6, mod_p) % mod_p
                * pow(a[5], f5, mod_p) % mod_p
                * pow(a[6], e6_base + f6 - ku6_c, mod_p) % mod_p
                * pow(a[7], e7_base - ku7_c, mod_p) % mod_p
            )
            totals[idx] = (totals[idx] + ow * in_vals[idx]) % mod_p

    out_vals = []
    for idx, (a, w) in enumerate(zip(a_vecs, w_vecs)):
        pref = (
            pow(w[2], 3, mod_p)
            * pow(w[3], 7, mod_p) % mod_p
            * pow(a[3], e3a, mod_p) % mod_p
            * pow(a[4], e4a, mod_p) % mod_p
            * pow(a[5], e5a, mod_p) % mod_p
            * pow(a[9], e9, mod_p) % mod_p
            * pow(a[10], e10, mod_p) % mod_p
        )
        out_vals.append(totals[idx] * pref % mod_p)
    return out_vals


def verify_v101_k7_erratum_and_clearance() -> dict[str, Any]:
    """Independently verify the v1.0.1 K_7 erratum fix, non-cancellation proof, and D_{11}(k>=5) clearance."""
    # 1. Exact s = 0..7 orbit counts (1044, 156, 34, 11, 4, 2, 1, 1) and labelled mass 2,350,602 + 1 on [12]
    orbs_by_s = [
        _burnside_edge_orbits_range(7 - s, 0, (7 - s) * (6 - s) // 2)[0] if (7 - s) >= 2 else 1
        for s in range(8)
    ]
    assert orbs_by_s == [1044, 156, 34, 11, 4, 2, 1, 1]
    assert 1 + sum(orbs_by_s) == 1_254

    f2 = [(1 << 0) | (1 << i) for i in (1, 2, 3)]
    f3 = [(1 << 0) | (1 << 11) | (1 << x) for x in range(4, 11)]
    fixed = f2 + f3
    outer5, outer6, inner4, inner5 = [], [], [], []
    for mask in range(1 << 12):
        sz = mask.bit_count()
        if sz < 2 or sz > 10 or mask in fixed or not all((mask & fx) != 0 for fx in fixed):
            continue
        if any((mask & fx) == fx for fx in fixed):
            continue
        if (mask & 1) == 0:
            if sz == 5:
                outer5.append(mask)
            elif sz == 6:
                outer6.append(mask)
        else:
            if sz == 4:
                inner4.append(mask)
            elif sz == 5:
                inner5.append(mask)
    outer5.sort()
    assert (len(outer5), len(outer6), len(inner4), len(inner5)) == (7, 21, 35, 35)
    labelled_corr = labelled_inv = 0
    affected_s: list[int] = []
    for s in range(8):
        v = 7 - s
        y6 = outer5[:s]
        d3_c = sum(1 for x in inner4 if any((x & y) == 0 for y in y6))
        d4_c = sum(1 for x in inner5 if any((x & y) == 0 for y in y6))
        rem_k5 = sum(1 for x in outer6 if not any((x & y) == y for y in y6))
        assert d3_c == 35 - math.comb(v, 4) and d4_c == 35 - math.comb(v, 3) and rem_k5 == math.comb(v, 2)
        inv_d3, inv_d4, inv_rem = 35 - math.comb(v, 3), 35 - math.comb(v, 4), math.comb(v, 5)
        if (d3_c, d4_c, rem_k5) != (inv_d3, inv_d4, inv_rem):
            affected_s.append(s)
        labelled_corr += math.comb(7, s) * (1 << rem_k5)
        labelled_inv += math.comb(7, s) * (1 << inv_rem)
    assert affected_s == [1, 2, 3, 4, 5]
    assert labelled_corr == 2_350_602 and labelled_inv == 2_097_741

    # 2. Full [12] ground-set mod (2^61 - 1) agreement of repaired K_7 rule
    #    (bounded cap=15 across all s=0..7 + unpruned fixed-s for ALL affected s in {1, 2, 3, 4, 5})
    p61 = (1 << 61) - 1
    rng = random.Random(20261216)
    a_vecs = [[0, 1] + [rng.randrange(5, p61 - 5) for _ in range(9)] for _ in range(5)]
    gs_c15 = _ground_set_eval_n12_k7(a_vecs, p61, cap_e8=15, fixed_s=None)
    mp_ok_c15, sub_ok = _compute_k7_shared_poly_check(inverted=False, max_e8=15)
    mp_bad_c15, sub_bad = _compute_k7_shared_poly_check(inverted=True, max_e8=15)
    assert sub_ok == 1_254 and sub_bad == 1_059
    eng_ok_c15 = [_eval_k7_monomap_mod(mp_ok_c15, a, p61) for a in a_vecs]
    eng_bad_c15 = [_eval_k7_monomap_mod(mp_bad_c15, a, p61) for a in a_vecs]
    assert gs_c15 == eng_ok_c15, "Repaired K_7 rule disagreed with literal [12] ground set at cap=15"
    assert gs_c15 != eng_bad_c15, "Inverted v1.0.0 K_7 rule unexpectedly matched literal [12] ground set"

    for s_val in (1, 2, 3, 4, 5):
        gs_s_unpruned = _ground_set_eval_n12_k7(a_vecs, p61, cap_e8=None, fixed_s=s_val)
        mp_ok_s, sub_ok_s = _compute_k7_shared_poly_check(
            inverted=False, s_vals=(s_val,), include_y7=False, max_e8=None
        )
        mp_bad_s, _ = _compute_k7_shared_poly_check(
            inverted=True, s_vals=(s_val,), include_y7=False, max_e8=None
        )
        assert sub_ok_s == orbs_by_s[s_val]
        inv_cs = pow(math.comb(7, s_val), -1, p61)
        eng_ok_s = [(_eval_k7_monomap_mod(mp_ok_s, a, p61) * inv_cs) % p61 for a in a_vecs]
        eng_bad_s = [(_eval_k7_monomap_mod(mp_bad_s, a, p61) * inv_cs) % p61 for a in a_vecs]
        assert gs_s_unpruned == eng_ok_s, f"Repaired unpruned s={s_val} K_7 polynomial disagreed with literal [12]"
        assert gs_s_unpruned != eng_bad_s, f"Inverted v1.0.0 unpruned s={s_val} K_7 unexpectedly matched literal [12]"

    # 3. Exact non-cancellation at p in {3, 11, 13} and vanishing at p in {5, 7} across ALL differing monomials
    mp67_ok, _ = _compute_k7_shared_poly_check(inverted=False, s_vals=(6, 7), include_y7=True)
    mp67_bad, _ = _compute_k7_shared_poly_check(inverted=True, s_vals=(6, 7), include_y7=True)
    assert mp67_ok == mp67_bad
    mp15_ok, sub15_ok = _compute_k7_shared_poly_check(inverted=False, s_vals=(1, 2, 3, 4, 5), include_y7=False)
    mp15_bad, sub15_bad = _compute_k7_shared_poly_check(inverted=True, s_vals=(1, 2, 3, 4, 5), include_y7=False)
    assert sub15_ok == 207 and sub15_bad == 12
    diff_mp = {k: mp15_ok.get(k, 0) - mp15_bad.get(k, 0) for k in set(mp15_ok) | set(mp15_bad)}
    diff_mp = {k: v for k, v in diff_mp.items() if v != 0}
    lead_key = (130, 20, 310, 1, 0, 0, 19, 15)
    assert len(diff_mp) == 922 and diff_mp[lead_key] == -7

    vp_tbl = {m: a_block_prime_powers(11, m) for m in range(2, 12)}
    t_star = {3: 47_000_000, 5: 2_229_000, 7: 13_504_000, 11: 13_450_000, 13: 3_409_000}
    t_prime = {3: 46_998_000, 5: 2_228_500, 7: 13_503_000, 11: 13_449_000, 13: 3_408_500}
    vw: dict[int, dict[int, int]] = {}
    for m in range(2, 9):
        vw[m] = {}
        for p_v in (3, 5, 7, 11, 13):
            if vp_tbl[m].get(p_v, 0) > 0:
                vw[m][p_v] = 0
            else:
                mod_p4 = p_v**4
                w_m = (a_block_mod(11, m, mod_p4) - 1) % mod_p4
                assert w_m != 0
                vw[m][p_v] = vp(w_m, p_v)
    assert vw[2][11] == 1 and all(
        vw[m][p_v] == 0 for m in range(2, 9) for p_v in (3, 5, 7, 11, 13) if not (m == 2 and p_v == 11)
    )
    min_vps: dict[tuple[int, int], int] = {}
    for m_cls, h_m in ((21, 8), (22, 56)):
        outer_mult = h_m * 12 * math.comb(11, 3)
        for p_v in (3, 5, 7, 11, 13):
            base_vp = (
                3 * vw[2][p_v]
                + (28 - m_cls) * vw[3][p_v]
                + 27 * vp_tbl[3].get(p_v, 0)
                + 8 * vp_tbl[10].get(p_v, 0)
                + m_cls * vp_tbl[9].get(p_v, 0)
            )
            best_vp = 10**18
            best_keys: list[tuple[int, ...]] = []
            for mk, dc in diff_mp.items():
                ea4, ew4, ea5, ew5, zc, ew7, e7, e8 = mk
                tvp = (
                    base_vp
                    + vp(abs(outer_mult * dc), p_v)
                    + ea4 * vp_tbl[4].get(p_v, 0)
                    + ew4 * vw[4][p_v]
                    + ea5 * vp_tbl[5].get(p_v, 0)
                    + ew5 * vw[5][p_v]
                    + (462 - zc) * vp_tbl[6].get(p_v, 0)
                    + zc * vw[6][p_v]
                    + ew7 * vw[7][p_v]
                    + e7 * vp_tbl[7].get(p_v, 0)
                    + e8 * vp_tbl[8].get(p_v, 0)
                )
                if tvp < best_vp:
                    best_vp = tvp
                    best_keys = [mk]
                elif tvp == best_vp:
                    best_keys.append(mk)
            assert best_keys == [lead_key], f"Non-unique leader at (3,{m_cls}) p={p_v}"
            min_vps[(m_cls, p_v)] = best_vp
    assert (min_vps[(21, 3)], min_vps[(21, 11)], min_vps[(21, 13)]) == (46_991_677, 13_372_750, 3_383_604)
    assert (min_vps[(22, 3)], min_vps[(22, 11)], min_vps[(22, 13)]) == (47_491_061, 13_483_966, 3_404_772)
    for p_aff in (3, 11, 13):
        assert min_vps[(21, p_aff)] < t_prime[p_aff] < t_star[p_aff]
    assert min_vps[(22, 13)] < t_prime[13] < t_star[13]
    for m_cls in (21, 22):
        for p_inv in (5, 7):
            assert min_vps[(m_cls, p_inv)] >= t_star[p_inv]

    # 4. Source-level containment audit: n12_k11_ntt.rs repaired, prove_n12_k11.py tightened,
    #    and BOTH n = 11 implementations (prove_n11_k5.py & attack_k13_32_and_n11.py) cleared
    n12_rs = (SRC_DIR / "n12_k11_ntt.rs").read_text(encoding="utf-8")
    assert "v_mask" not in n12_rs, "Residual inverted v_mask found in src/n12_k11_ntt.rs"
    assert "(c3 & a_mask) != a_mask" in n12_rs and "(c4 & a_mask) != a_mask" in n12_rs
    assert "*cache_stats == 1_254" in n12_rs and "labelled_mass_case2 == 2_350_602" in n12_rs
    assert "(10 - r)" not in n12_rs and "comb_u64(11 - r, 2) as usize" in n12_rs

    n12_py = (SRC_DIR / "prove_n12_k11.py").read_text(encoding="utf-8")
    assert 'orb_data["k7_subcases"] == 1_254' in n12_py
    assert 'orb_data["k7_subcases"] <= 1_254' not in n12_py
    assert "k7_labelled_mass_case2 == 2_350_602" in n12_py
    assert "- 15_000" not in n12_py
    assert "def a_block_small(k: int, m: int) -> int:" in n12_py
    assert "assert 0 <= m <= 8" in n12_py
    assert '"--out"' in n12_py and '"rust_source_sha256"' in n12_py and '"erratum_v1_0_1"' in n12_py
    assert "Proposition 2.7(b)" in n12_py and "Theorem 1" not in n12_py

    n11_py = (SRC_DIR / "prove_n11_k5.py").read_text(encoding="utf-8")
    self_neg_pat = re.compile(r"\(\s*([A-Za-z0-9_]+)\s*&\s*([A-Za-z0-9_]+)\s*\)\s*!=\s*([A-Za-z0-9_]+)")
    n11_inv_hits = [
        line.strip()
        for line in n11_py.splitlines()
        for m in self_neg_pat.finditer(line)
        if m.group(1) == m.group(3)
    ]
    assert n11_inv_hits == [], f"Unexpected self-negated mask check in src/prove_n11_k5.py: {n11_inv_hits}"
    for marker in (
        "orbs8_le13 = generate_graph_orbits(8, max_edges=13)",
        "if r2 == 2 and b3_tot < 15:",
        "8 * v[9][p] + 14 * v[8][p] >= ep",
        "8 * v9 + 14 * v8 >= e_ev",
        "cov1 = 6",
        "(x & v6)",
    ):
        assert marker in n11_py, f"Missing D_{{11}}(k>=5) clearance marker in src/prove_n11_k5.py: {marker}"

    n11_k6_path = SRC_DIR / "attack_k13_32_and_n11.py"
    n11_k6_py = n11_k6_path.read_text(encoding="utf-8")
    n11_k6_tree = ast.parse(n11_k6_py, filename=str(n11_k6_path))
    prof_fn = next(
        (n for n in ast.walk(n11_k6_tree) if isinstance(n, ast.FunctionDef) and n.name == "build_n11_r2_ge2_profile"),
        None,
    )
    assert prof_fn is not None and prof_fn.end_lineno is not None
    prof_src_lines = n11_k6_py.splitlines()[prof_fn.lineno - 1 : prof_fn.end_lineno]
    prof_src = "\n".join(prof_src_lines)
    n11_k6_inv_hits = [
        line.strip()
        for line in prof_src_lines
        for m in self_neg_pat.finditer(line)
        if m.group(1) == m.group(3)
    ]
    assert n11_k6_inv_hits == [], (
        f"Unexpected self-negated mask check in build_n11_r2_ge2_profile: {n11_k6_inv_hits}"
    )
    for marker in (
        "orbs8_le13 = generate_graph_orbits(8, max_edges=13)",
        "if r2 == 2 and b3_tot < 15:",
        "cov1 = 6",
        "(x & v6)",
    ):
        assert marker in prof_src, f"Missing D_{{11}}(k>=6) clearance marker in build_n11_r2_ge2_profile: {marker}"
    assert "8 * v9 + 14 * v8 >= e_ev" in n11_k6_py

    return {
        "k7_orbits_by_s": orbs_by_s,
        "k7_subcases": 1_254,
        "k7_labelled_mass": [labelled_corr, 1],
        "affected_s_range": affected_s,
        "ground_set_k7_mod_p61_match": True,
        "ground_set_s1_to_5_unpruned_match": True,
        "differing_monomials": len(diff_mp),
        "noncancellation_affected_primes": [3, 11, 13],
        "noncancellation_invariant_primes": [5, 7],
        "n11_k5_containment_clearance": True,
        "n11_both_impls_containment_clearance": True,
    }


def _verify_n12_gate3_summary(
    sm: dict[str, Any],
    exp_dict: dict[int, int],
    t_bits_lo: int,
    q_max_bits: int,
    s_small_upper_bits: int,
) -> tuple[int, int, int, int]:
    """Strictly verify one Gate 3 dual-modulus summary (exact 5 channels, tight widths, 1024-bit k_T binding)."""
    ck_mods = (1_000_000_007, (1 << 61) - 1, 998_244_353)
    ck_keys = ("mod_1e9p7", "mod_2p61m1", "mod_998")
    scale = 1 << 1024
    guard = 1 << 24

    expected_primes = [3, 5, 7, 11, 13]
    assert sorted(exp_dict) == expected_primes
    channels = sm["channels"]
    assert [ch["p"] for ch in channels] == expected_primes, (
        f"Expected exact 5 prime channels {expected_primes}, got {[ch['p'] for ch in channels]}"
    )

    for ch in channels:
        p_c, e_c = ch["p"], ch["e"]
        assert e_c == exp_dict[p_c]
        if p_c in (11, 13):
            assert ch["e_s_red_ck"] == [0, 0, 0]
        wraps, ks = [], []
        for idx_m, m_ck in enumerate(ck_mods):
            inv_pe = pow(pow(p_c, e_c, m_ck), -1, m_ck)
            dr = ((ch["s_big_ck"][idx_m] - ch["e_s_red_ck"][idx_m] - ch["r_ck"][idx_m]) * inv_pe) % m_ck
            dq = ((64 * ch["q0_trunc_ck"][idx_m] - ch["r_ck"][idx_m]) * inv_pe) % m_ck
            wraps.append(dr if dr == 0 else dr - m_ck)
            ks.append(dq)
        assert len(set(wraps)) == 1 and wraps[0] in (0, -1)
        assert len(set(ks)) == 1 and 0 <= ks[0] < 64

    kt_list = []
    for m_ck, kf in zip(ck_mods, ck_keys):
        t_ck = 1
        for p_c, e_c in exp_dict.items():
            t_ck = (t_ck * pow(p_c, e_c, m_ck)) % m_ck
        kt_list.append(((64 * sm["q0_trunc_" + kf] - sm["r_" + kf]) * pow(t_ck, -1, m_ck)) % m_ck)
    assert len(set(kt_list)) == 1 and 0 <= kt_list[0] < 64
    k_t = kt_list[0]

    lo_r, hi_r = int(sm["frac_r_lo_hex"], 16), int(sm["frac_r_hi_hex"], 16)
    lo_q, hi_q = int(sm["frac_q0_lo_hex"], 16), int(sm["frac_q0_hi_hex"], 16)
    assert guard < lo_r <= hi_r < scale - guard and 0 < lo_q <= hi_q < scale
    # 5 prime channels => exact CRT floor-bracket width is <= 5 grid units (reject wide/forged brackets)
    assert 0 <= hi_r - lo_r <= 5, f"frac_r bracket width {hi_r - lo_r} exceeds 5 grid units"
    assert 0 <= hi_q - lo_q <= 5, f"frac_q0 bracket width {hi_q - lo_q} exceeds 5 grid units"
    # Bind 1024-bit endpoints directly to exact algebraic identity 64 * frac(q0/T) = k_T + frac(R/T)
    assert 64 * lo_q <= k_t * scale + hi_r and k_t * scale + lo_r <= 64 * hi_q, (
        "1024-bit frac_r / frac_q0 endpoints inconsistent with 64 * q0_trunc = k_T * T + R_trunc"
    )

    excl = sm["exclusion"]
    assert excl["r_outside_2_neg1000_nbhd_mod_1"] is True
    assert excl["frac_r_lo_top64_hex"] == f"{lo_r >> (1024 - 64):016x}"
    assert excl["frac_q0_lo_top64_hex"] == f"{lo_q >> (1024 - 64):016x}"
    assert excl["frac_r_lo_bits_above_neg1000"] == lo_r.bit_length() - 1 - 24
    assert excl["frac_r_hi_bits_below_one_minus_neg1000"] == (scale - 1 - hi_r).bit_length() - 1 - 24

    # Proposition 2.7(b) signed-sum tail guard: 64*q_max + 8*|S_small| < 2^{-1000}*T,
    # implied strictly (odd T) by <= 2^{-1001}*T per term (integer margins >= 1,001 bits).
    tq_margin = t_bits_lo - (q_max_bits + 6)
    tt_margin = t_bits_lo - s_small_upper_bits
    assert tq_margin >= 1_001 and tt_margin >= 1_001
    assert tq_margin == excl["true_q_margin_bits"]
    assert tt_margin == excl["true_tail_margin_bits"]
    q0_bits_lo = t_bits_lo - 1024 + (lo_q.bit_length() - 1)
    assert q0_bits_lo == excl["q0_trunc_bits_lower"]
    margin = q0_bits_lo - q_max_bits
    assert margin == excl["q0_trunc_margin_over_q_max_loose_bits"] > 600_000
    return margin, tq_margin, tt_margin, k_t


def _verify_n12_gate3_negative_mutations(
    sm_orig: dict[str, Any],
    exp_dict: dict[int, int],
    t_bits_lo: int,
    q_max_bits: int,
    s_small_upper_bits: int,
) -> int:
    """Verify Gate 3 assertions reject channel deletion and wide/shifted/inconsistent fraction brackets."""
    muts: list[tuple[str, dict[str, Any]]] = []

    # 1. Delete p = 13 channel
    m1 = copy.deepcopy(sm_orig)
    m1["channels"] = [ch for ch in m1["channels"] if ch["p"] != 13]
    muts.append(("delete_p13_channel", m1))

    # 2. Replace T_* fraction bracket by one near 1/2 with width 123,456 grid units
    m2 = copy.deepcopy(sm_orig)
    half_lo = (1 << 1023) - 61_728
    half_hi = half_lo + 123_456
    m2["frac_r_lo_hex"] = f"{half_lo:x}"
    m2["frac_r_hi_hex"] = f"{half_hi:x}"
    muts.append(("wide_half_bracket_123456", m2))

    # 3. Replace T_* fraction bracket by a tight width-5 bracket near 1/2 (breaks 64*frac_q0 - k_T)
    m3 = copy.deepcopy(sm_orig)
    m3["frac_r_lo_hex"] = f"{1 << 1023:x}"
    m3["frac_r_hi_hex"] = f"{(1 << 1023) + 5:x}"
    muts.append(("tight_half_bracket_kT_mismatch", m3))

    # 4. Mutate frac_r_lo_top64_hex independently
    m4 = copy.deepcopy(sm_orig)
    m4["exclusion"]["frac_r_lo_top64_hex"] = "8000000000000000"
    muts.append(("top64_hex_mismatch", m4))

    for name, mutated in muts:
        rejected = False
        try:
            _verify_n12_gate3_summary(mutated, exp_dict, t_bits_lo, q_max_bits, s_small_upper_bits)
        except AssertionError:
            rejected = True
        assert rejected, f"Gate 3 negative mutation {name!r} was unexpectedly accepted"
    return len(muts)


def verify_n12_k11_and_ntt_rust() -> dict[str, Any]:
    """Verify v1.0.1 D_{12}(k>=11) proof, dual-modulus T_*/T_*' consistency, and live %TEMP%\\n12_k11_ntt.exe."""
    erratum_res = verify_v101_k7_erratum_and_clearance()
    data = strict_json_loads(DATA_DIR / "results_n12_k11.json")
    assert data["proven"] is True and data["homonym_firewall_aligned"] is True
    assert data["non_materialization_compliant"] is True
    assert data.get("version") == "1.0.1"
    rust_sha = hashlib.sha256((SRC_DIR / "n12_k11_ntt.rs").read_bytes()).hexdigest()
    assert data["rust_source_sha256"] == rust_sha
    err = data["erratum_v1_0_1"]
    assert err["v1_0_0_buggy_k7_subcases"] == 1_059 and err["v1_0_1_exact_k7_subcases"] == 1_254
    assert err["v1_0_1_k7_orbits_by_s"] == [1044, 156, 34, 11, 4, 2, 1, 1]
    assert err["v1_0_1_exact_labelled_mass"] == [2_350_602, 1]
    assert err["affected_channels_noncancelling"] == [3, 11, 13]
    assert err["invariant_channels_bit_for_bit"] == [5, 7]
    assert err["other_release21_theorems_affected"] is False
    assert "recertification_source_engine_sha256" not in err
    raw_n12_txt = (DATA_DIR / "results_n12_k11.json").read_text(encoding="utf-8")
    assert "multi-k" not in raw_n12_txt and "k = 7..11" not in raw_n12_txt
    assert "timings_note" not in data["gate3_dual_modulus_proof"]

    exe_path = _ensure_temp_rust_binary(
        "n12_k11_ntt.rs",
        "n12_k11_ntt.exe",
        ["-O", "-C", "target-cpu=native", "-C", "lto=fat", "-C", "codegen-units=1"],
    )

    a11_72 = a_block_mod(11, 11, 72)
    assert a11_72 == 63 and (a11_72 // 3) % 24 == 21
    for m in range(2, 12):
        assert a_block_prime_powers(11, m) == a_block_prime_powers(12, m) == a_block_prime_powers(30, m)

    r1_tot, _ = _burnside_edge_orbits_range(10, 4, 6)
    r2_tot, _ = _burnside_edge_orbits_range(9, 12, 14)
    r3_tot, _ = _burnside_edge_orbits_range(8, 6, 9)
    assert r1_tot + r2_tot + r3_tot == 32_627
    g1a = data["gate1a_combinatorics_and_bounds"]
    assert g1a["total_orbits"] == 32_627 and g1a["total_cand_tuples"] == 71_881 and g1a["surv_cand_tuples"] == 58_270
    assert g1a["k7_subcases"] == 1_254 and g1a["k7_subcases"] != 1_059
    assert g1a["k7_orbits_by_s"] == [1044, 156, 34, 11, 4, 2, 1, 1]
    assert g1a["k7_labelled_mass"] == [2_350_602, 1]
    assert data["gate2b_rust_orbits_check"]["k7_subcases"] == 1_254
    assert data["gate2b_rust_orbits_check"]["measured_nonzero_e87z"] == 1_674

    t_star = {int(p): int(e) for p, e in data["t_star_exponents"].items()}
    t_prime = {int(p): int(e) for p, e in data["t_prime_exponents"].items()}
    vp_tbl = {m: a_block_prime_powers(11, m) for m in range(2, 12)}
    pe_e = dict(vp_tbl[11])
    pe_e[3] -= 1
    for p_ch, ep in t_star.items():
        assert t_prime[p_ch] <= ep <= 2 * pe_e[p_ch]
    assert g1a["max_e_red_bits"] < floor_log2_a_block_lb(11, 11, D_LOG_ALT)
    assert g1a["max_big_e_rem_bits"] < floor_log2_a_block_lb(11, 10, D_LOG_ALT)

    big_classes = [(1, m) for m in range(4, 7)] + [(2, m) for m in range(12, 15)] + [(3, m) for m in range(19, 23)]
    red_set = set([(7, m) for m in range(6)] + [(8, m) for m in range(4)] + [(9, m) for m in range(2)] + [(10, 0), (11, 0)])
    big_set = set(big_classes)
    tot_cand = surv_cand = 0
    for r_v, m_v in big_classes:
        t_v = 11 - r_v
        mr = t_v * (t_v - 1) // 2
        k3, k4, k5 = kk_clique_upper(m_v, 3), kk_clique_upper(m_v, 4), kk_clique_upper(m_v, 5)
        for e8 in range(k3 + 1):
            for e7 in range(k4 + 1):
                for z in range(k5 + 1):
                    tot_cand += 1
                    if any(
                        t_v * vp_tbl[10].get(p, 0)
                        + m_v * vp_tbl[9].get(p, 0)
                        + e8 * vp_tbl[8].get(p, 0)
                        + e7 * vp_tbl[7].get(p, 0)
                        + (462 - z) * vp_tbl[6].get(p, 0)
                        + (55 - mr) * vp_tbl[3].get(p, 0)
                        + (165 - k3) * vp_tbl[4].get(p, 0)
                        + (330 - k4) * vp_tbl[5].get(p, 0)
                        < ep
                        for p, ep in t_star.items()
                    ):
                        surv_cand += 1
    assert tot_cand == 71_881 and surv_cand == 58_270
    assert data["gate1b_n8_and_n12_checks"]["n8_k7_rem_16diff_last12"] == "356284777427"

    # Explicit BIG-complement tail maximization across all 176 (r, m) star classes (no bit-length proxy!)
    def min_vp_rm(r_v: int, m_v: int, p_v: int) -> int:
        t_v = 11 - r_v
        mr = t_v * (t_v - 1) // 2
        k3 = min(math.comb(t_v, 3), kk_clique_upper(m_v, 3))
        k4 = min(math.comb(t_v, 4), kk_clique_upper(m_v, 4))
        k5 = min(math.comb(t_v, 5), kk_clique_upper(m_v, 5))
        return (
            t_v * vp_tbl[10].get(p_v, 0)
            + m_v * vp_tbl[9].get(p_v, 0)
            + (55 - mr) * vp_tbl[3].get(p_v, 0)
            + (165 - k3) * vp_tbl[4].get(p_v, 0)
            + (330 - k4) * vp_tbl[5].get(p_v, 0)
            + (462 - k5) * vp_tbl[6].get(p_v, 0)
        )

    def class_ub_bits(r_v: int, m_v: int) -> int:
        t_v = 11 - r_v
        mr = t_v * (t_v - 1) // 2
        g_v = mr - m_v
        k3 = min(math.comb(t_v, 3), kk_clique_upper(m_v, 3))
        k4 = min(math.comb(t_v, 4), kk_clique_upper(m_v, 4))
        k5 = min(math.comb(t_v, 5), kk_clique_upper(m_v, 5))
        pe_c: dict[int, int] = {}
        for src_pe, mult_pe in (
            (vp_tbl[10], t_v),
            (vp_tbl[9], m_v),
            (vp_tbl[2], r_v),
            (vp_tbl[3], g_v + 55 - mr),
            (vp_tbl[8], k3),
            (vp_tbl[4], 165 - k3),
            (vp_tbl[7], k4),
            (vp_tbl[5], 330 - k4),
            (vp_tbl[6], 462),
        ):
            for p_k, e_k in src_pe.items():
                pe_c[p_k] = pe_c.get(p_k, 0) + mult_pe * e_k
        _, hi_c = pe_log2_bounds(pe_c, D_LOG_PRIMARY)
        c_b = 12 * math.comb(11, r_v) * math.comb(mr, m_v)
        return (hi_c + D_LOG_PRIMARY - 1) // D_LOG_PRIMARY + c_b.bit_length() + k3 + k4 + k5 + math.comb(t_v, 6) + 2

    full_div_cnt = 0
    small_ubs: list[tuple[int, int, int]] = []
    for r_v in range(1, 12):
        t_v = 11 - r_v
        mr = t_v * (t_v - 1) // 2
        for m_v in range(mr + 1):
            if (r_v, m_v) not in red_set:
                assert all(pe_e[p_v] + min_vp_rm(r_v, m_v, p_v) >= ep for p_v, ep in t_star.items())
            div_t = all(min_vp_rm(r_v, m_v, p_v) >= ep for p_v, ep in t_star.items())
            if (r_v, m_v) in big_set:
                assert not div_t
            elif div_t:
                full_div_cnt += 1
            else:
                small_ubs.append((r_v, m_v, class_ub_bits(r_v, m_v)))
    assert full_div_cnt == g1a["full_div_classes"] == 67
    assert len(small_ubs) == g1a["non_div_small_count"] == 99
    max_r, max_m, max_b211 = max(small_ubs, key=lambda x: x[2])
    assert [max_r, max_m] == g1a["max_small_class"] == [2, 11]
    assert max_b211 == g1a["max_small_b_upper_bits"] == 176_700_253
    assert max_b211 + 11 == g1a["s_small_upper_bits"] == 176_700_264

    g3 = data["gate3_dual_modulus_proof"]
    assert g3["dual_modulus_channel_consistency"] is True
    assert g3["T_star_summary"]["r_mod_1e9p7"] == 355_472_420
    assert g3["T_star_summary"]["q0_trunc_mod_1e9p7"] == 342_914_800
    assert g3["T_prime_summary"]["r_mod_1e9p7"] == 520_756_593
    assert g3["T_prime_summary"]["q0_trunc_mod_1e9p7"] == 960_231_448
    # Verify p=5,7 s_big_ck invariance vs v1.0.0
    t_star_ch = {ch["p"]: ch for ch in g3["T_star_summary"]["channels"]}
    t_prime_ch = {ch["p"]: ch for ch in g3["T_prime_summary"]["channels"]}
    assert t_star_ch[5]["s_big_ck"][0] == 365_284_352 and t_star_ch[7]["s_big_ck"][0] == 391_057_905
    assert t_prime_ch[5]["s_big_ck"][0] == 61_239_841 and t_prime_ch[7]["s_big_ck"][0] == 920_962_666

    q_max_bits = g1a["q_max_loose_upper_bits"]
    margins: dict[str, int] = {}
    true_q_margins: dict[str, int] = {}
    true_tail_margins: dict[str, int] = {}
    k_ts: dict[str, int] = {}
    for s_key, exp_dict, t_bits_lo in (
        ("T_star_summary", t_star, g1a["t_star_bits_interval"][0]),
        ("T_prime_summary", t_prime, g1a["t_prime_bits_interval"][0]),
    ):
        margin, tq_margin, tt_margin, k_t = _verify_n12_gate3_summary(
            g3[s_key], exp_dict, t_bits_lo, q_max_bits, g1a["s_small_upper_bits"]
        )
        margins[s_key] = margin
        true_q_margins[s_key] = tq_margin
        true_tail_margins[s_key] = tt_margin
        k_ts[s_key] = k_t

    assert k_ts == {"T_star_summary": 35, "T_prime_summary": 20}
    assert g3["T_star_summary"]["exclusion"]["frac_r_lo_top64_hex"] == "e830d6d8b9269d96"
    assert g3["T_star_summary"]["exclusion"]["frac_q0_lo_top64_hex"] == "8fa0c35b62e49a76"
    assert g3["T_prime_summary"]["exclusion"]["frac_r_lo_top64_hex"] == "7cf232ae30c1053a"
    assert g3["T_prime_summary"]["exclusion"]["frac_q0_lo_top64_hex"] == "51f3c8cab8c30414"
    assert true_q_margins["T_star_summary"] == 619_803 and true_q_margins["T_prime_summary"] == 607_355
    assert true_tail_margins["T_star_summary"] == 22_969 and true_tail_margins["T_prime_summary"] == 10_521
    gate3_muts_rejected = _verify_n12_gate3_negative_mutations(
        g3["T_star_summary"], t_star, g1a["t_star_bits_interval"][0], q_max_bits, g1a["s_small_upper_bits"]
    )

    rng = random.Random(20261214)
    na = int.from_bytes(rng.randbytes(105_000 * 8), "little") | (1 << (105_000 * 64 - 1))
    nb = int.from_bytes(rng.randbytes(105_000 * 8), "little") | (1 << (105_000 * 64 - 1))
    proc_mul = subprocess.run([str(exe_path), "mul"], input=f"{na:x}\n{nb:x}\n", text=True, capture_output=True, check=True)
    assert int(json.loads(proc_mul.stdout)["prod_hex"], 16) == na * nb

    for p_b, e_b in ((3, 25_000), (7, 15_000)):
        mod_b = p_b**e_b
        base_b = (rng.getrandbits(min(mod_b.bit_length() - 1, 20_000)) * 3 + 1) % mod_b
        if base_b % p_b == 0:
            base_b += 1
        proc_bar = subprocess.run(
            [str(exe_path), "barrett_check"],
            input=f"{base_b:x}\n123456789\n{p_b}\n{e_b}\n",
            text=True,
            capture_output=True,
            check=True,
        )
        out_bar = json.loads(proc_bar.stdout)
        assert int(out_bar["pow_hex"], 16) == pow(base_b, 123_456_789, mod_b)
        assert int(out_bar["inv_hex"], 16) == pow(base_b, -1, mod_b)

    out_orb = json.loads(subprocess.run([str(exe_path), "orbits_check"], text=True, capture_output=True, check=True).stdout)
    assert out_orb["total_orbits"] == 32_627 and out_orb["k7_orbits"] == 2
    assert out_orb["k7_subcases"] == 1_254, f"Expected 1254 K_7 subcases, got {out_orb['k7_subcases']}"
    assert out_orb["measured_nonzero_e87z"] == 1_674
    assert out_orb["total_cand_tuples"] == 71_881 and out_orb["surv_cand_tuples"] == 58_270

    return {
        "proven": True,
        "k7_subcases": 1_254,
        "k7_labelled_mass": erratum_res["k7_labelled_mass"],
        "T_star_q0_mod_1e9p7": g3["T_star_summary"]["q0_trunc_mod_1e9p7"],
        "T_prime_q0_mod_1e9p7": g3["T_prime_summary"]["q0_trunc_mod_1e9p7"],
        "T_star_margin": margins["T_star_summary"],
        "T_prime_margin": margins["T_prime_summary"],
        "T_star_true_q_margin": true_q_margins["T_star_summary"],
        "T_prime_true_q_margin": true_q_margins["T_prime_summary"],
        "T_star_tail_margin": true_tail_margins["T_star_summary"],
        "T_prime_tail_margin": true_tail_margins["T_prime_summary"],
        "ground_set_k7_mod_p61_match": erratum_res["ground_set_k7_mod_p61_match"],
        "ground_set_s1_to_5_unpruned_match": erratum_res["ground_set_s1_to_5_unpruned_match"],
        "noncancellation_affected_primes": erratum_res["noncancellation_affected_primes"],
        "noncancellation_invariant_primes": erratum_res["noncancellation_invariant_primes"],
        "n11_k5_containment_clearance": erratum_res["n11_k5_containment_clearance"],
        "n11_both_impls_containment_clearance": erratum_res["n11_both_impls_containment_clearance"],
        "gate3_mutations_rejected": gate3_muts_rejected,
        "rust_replayed": ["mul_105k_limbs", "barrett_check", "orbits_check"],
    }


# ---------------------------------------------------------------------------
# 8. 38 Fixed-k Lines, p=17 Periods, p=257 A_1 Flip, k=18 Honest Status & B1
# ---------------------------------------------------------------------------


def _comb_prefix_mod2pow(n_val: int, j_max: int, bits: int) -> list[int]:
    mod2 = 1 << bits
    mask = mod2 - 1
    out = [1]
    num_odd = den_odd = 1
    v2 = 0
    for j in range(1, j_max + 1):
        a = n_val - j + 1
        if a == 0:
            out.extend([0] * (j_max - j + 1))
            break
        b = j
        while (a & 1) == 0:
            a >>= 1
            v2 += 1
        while (b & 1) == 0:
            b >>= 1
            v2 -= 1
        num_odd = (num_odd * (a & mask)) & mask
        den_odd = (den_odd * (b & mask)) & mask
        out.append(0 if v2 >= bits else ((num_odd * pow(den_odd, -1, mod2)) << v2) & mask)
    return out


def verify_general_shifts_b1_p17_p257_and_k18() -> dict[str, Any]:
    """Verify 38 fixed-k lines, p=17 full periods, p=257 A_1 odd-t flip, k=18 status & B1."""
    gen = strict_json_loads(DATA_DIR / "results_l1b_general.json")
    k13 = strict_json_loads(DATA_DIR / "results_k13_32_n11.json")
    k18 = strict_json_loads(DATA_DIR / "results_k18_p257.json")

    ta_gen = gen["target_a_generalized_shifts"]
    tb_gen = gen["target_b_higher_lifts_and_n9_probes"]
    all_k: set[int] = {2}
    for blk in ta_gen["fermat_prime_shift_certificates"] + ta_gen["proth_prime_shift_certificates"]:
        p = int(blk["p"])
        assert is_prime_mr(p)
        pm1 = p - 1
        a_exp = (pm1 & -pm1).bit_length() - 1
        mod2 = 1 << a_exp
        mask = mod2 - 1
        all_k.update(int(x) for x in blk["certified_k_values"])
        rows = blk["certs_preview"] + blk["certs_tail"]
        if not rows:
            continue
        max_k = max(r["k"] for r in rows)
        max_h = max(r["h_min"] for r in rows) + 2
        g2 = next(g for g in range(2, 50) if pow(g, pm1 >> 1, p) == p - 1)
        g2_pow = pow(g2, pm1 >> a_exp, p)
        inv_g2 = pow(g2_pow, -1, p)
        gamma = pow(g2_pow, 1 << (a_exp - 1), p)
        assert gamma == p - 1
        dlogs = [0] * (max_k + 1)
        for b in range(1, max_k + 1):
            cur = (2 * b + 1) % p
            dl = 0
            for bit in range(a_exp):
                if pow(cur, 1 << (a_exp - 1 - bit), p) == gamma:
                    dl |= 1 << bit
                    cur = (cur * pow(inv_g2, 1 << bit, p)) % p
            assert cur == 1
            dlogs[b] = dl
        st_dp = [1]
        log_a = [0] * (max_h + 1)
        terms_by_k: list[list[tuple[int, int]]] = [[] for _ in range(max_k + 1)]
        for m in range(1, max_h + 1):
            old = st_dp
            max_d = min(m - 1, a_exp - 1)
            new_dp = [0] * (max_d + 1)
            for d in range(max_d + 1):
                bv = m - d
                vl = old[d] if d < len(old) else 0
                vr = (bv * old[d - 1]) & mask if (d >= 1 and d - 1 < len(old)) else 0
                sm = (vl + vr) & mask
                new_dp[d] = sm
                if 1 <= bv <= max_k and m >= 2:
                    terms_by_k[bv].append((m, ((sm << d) * dlogs[bv]) & mask))
            st_dp = new_dp
        cur_k = 0
        for row in rows:
            k_v = row["k"]
            while cur_k < k_v:
                cur_k += 1
                for m, term in terms_by_k[cur_k]:
                    log_a[m] = (log_a[m] + term) & mask
            h_min, r_v = row["h_min"], row["r"]
            assert (h_min * h_min < p) if r_v == 1 else (r_v == 2 and h_min * h_min < p * p)
            assert log_a[h_min + 1] == 0 and log_a[h_min] != 0
            cb = _comb_prefix_mod2pow((p**r_v) << row["J"], h_min, a_exp)
            nz_cb = [(j, cval) for j, cval in enumerate(cb) if j >= 1 and cval != 0]
            for s in range(2, h_min + 1):
                lim = h_min - s
                sh = sum(cval * log_a[s + j] for j, cval in nz_cb if j <= lim) & mask
                assert sh == 0
            sh1 = sum(cval * log_a[1 + j] for j, cval in nz_cb if j <= h_min - 1) & mask
            assert pow(g2_pow, sh1, p) == row["lambda_mod_p"] and sh1 != 0

    assert ta_gen["combined_certified_k_count"] == len(all_k) == 38
    assert sorted(all_k) == ta_gen["combined_certified_k_values"]
    gcd357 = ta_gen["gcd_357_a2_to_7_all_trivial_beyond_fermat"]
    assert [r["a"] for r in gcd357] == list(range(2, 8))
    assert all(r["extra_odd_factors_beyond_fermat"] == 1 for r in gcd357)
    assert set(ta_gen["k2_proth_vandermonde_primes"]) >= {str((5 << 55) + 1), str((5 << 127) + 1)}
    assert ta_gen["universal_k1_infinite_family_verified_count"] == 16
    assert tb_gen["five_valuation_saturation_k1"]["classes_mod_500_where_125_div_M_prime"] == [57, 72, 102, 267]
    assert tb_gen["mod_p2_burnside_reduction"]["p17_k1_289_div_M_all_s_mod_136"] == [15, 28, 35, 54, 56, 98, 121, 133]

    # Theorem B1: n >= max((p+1)/2, 3) + degenerate (p=3, k=1, n=2) check
    for p in sieve_primes_up_to(97):
        if p < 3:
            continue
        bp = (p - 1) // 2
        for n in range(max((p + 1) // 2, 3), 61):
            vp_e = a_block_prime_powers(bp, n - 1).get(p, 0)
            assert vp_e >= (1 << (n - 1 - bp)) > vp(n, p)
    assert a_block_small(1, 1) == 3 and (a_block_small(1, 1) + 4) // math.gcd(a_block_small(1, 1), 2) == 7

    # p = 17 full periods (4, 4, 32, 32, 64, 64, 64)
    c8_terms, _ = get_cover8_diffuse_poly()
    ta_13 = k13["target_a_finite_phase_criterion"]
    p17 = 17
    expected_pers = {1: 4, 2: 4, 3: 32, 4: 32, 5: 64, 6: 64, 7: 64}
    p17_rows = ta_13["core_identity_and_p17_checks"]["p17_c8_exact_finite_phase_certifications"]
    idx17 = 0
    for k_v in range(1, 8):
        a_mod = [1, 1] + [a_block_mod(k_v, m, p17) for m in range(2, 12)]
        hm = 10
        while hm >= 2 and a_mod[hm] == 1:
            hm -= 1
        per = expected_pers[k_v]
        for r_v in (1, 2, 3):
            if r_v == 1 and hm * (hm - 1) >= p17 - 1:
                continue
            nz_ts: list[int] = []
            vecs_full: list[tuple[int, ...]] = []
            for t in range(2 * per):
                cb = _comb_prefix_mod2pow((p17**r_v) * t, hm, 4)
                a_vec = [0] + [1] * 8
                for s in range(1, min(8, hm) + 1):
                    val = 1
                    for j in range(max(0, 2 - s), hm - s + 1):
                        if cb[j]:
                            val = (val * pow(a_mod[s + j], cb[j], p17)) % p17
                    a_vec[s] = val
                vecs_full.append(tuple(a_vec[1 : hm + 1]))
                if t >= per:
                    continue
                w2m, w3m, t4m = (a_vec[2] - 1) % p17, (a_vec[3] - 1) % p17, (2 * a_vec[4] - 1) % p17
                z_mid = sum(
                    (coeff % p17)
                    * pow(w2m, r2, p17)
                    * pow(a_vec[6], 28 - r2, p17)
                    * pow(a_vec[3], e3a, p17)
                    * pow(w3m, e3w, p17)
                    * pow(a_vec[5], e5a, p17)
                    * pow(t4m, nb, p17)
                    * pow(a_vec[4], no, p17)
                    for (r2, e3a, e3w, e5a, nb, no), coeff in c8_terms.items()
                ) % p17
                z_ge2 = (a_vec[8] * pow(a_vec[7], 8, p17) * z_mid) % p17
                p_prod = math.prod(pow(a_vec[s], math.comb(7, s - 1), p17) for s in range(2, 9)) % p17
                if (z_ge2 + (7 * a_vec[1] - 8) * p_prod) % p17 != 0:
                    nz_ts.append(t)
            assert all(vecs_full[t] == vecs_full[t + per] for t in range(per))
            assert any(vecs_full[t] != vecs_full[t + per // 2] for t in range(per // 2))
            row = p17_rows[idx17]
            idx17 += 1
            assert row["k"] == k_v and row["r"] == r_v and row["h_min"] == hm and row["period"] == per and row["nonzero_phases_count"] == len(nz_ts)
    assert idx17 == 15

    # p = 257 scan, A_1 odd-t flip, & honest k = 18 status + Phi_b / H_r / c=128 reductions
    p257 = 257
    g2_257 = next(g for g in range(2, 50) if pow(g, 128, p257) == p257 - 1)
    inv_g2 = pow(g2_257, -1, p257)
    dlogs257 = [0] * 65
    for b in range(1, 65):
        cur = (2 * b + 1) % p257
        dl = 0
        for bit in range(8):
            if pow(cur, 1 << (7 - bit), p257) == p257 - 1:
                dl |= 1 << bit
                cur = (cur * pow(inv_g2, 1 << bit, p257)) % p257
        dlogs257[b] = dl
    log_a257 = [0] * 75
    p257_rows = ta_13["p257_k1_to_64_scan"]
    for kv in range(1, 65):
        for m in range(max(2, kv), min(74, kv + 7) + 1):
            exp_k = stirling2_ie(m, kv) << (m - kv)
            log_a257[m] = (log_a257[m] + exp_k * dlogs257[kv]) & 255
        hm = 74
        while hm >= 2 and log_a257[hm] == 0:
            hm -= 1
        assert p257_rows[kv - 1]["h_min"] == hm
        if kv in (18, 34):
            t_sh = 2048 if kv == 18 else 4096
            assert "(-1)^t" in (p257_rows[kv - 1]["a1_shift_law_on_s2_flip"] or "")
            for tt in range(6):
                cb0 = _comb_prefix_mod2pow((p257**2) * tt, hm, 8)
                cb1 = _comb_prefix_mod2pow((p257**2) * (tt + t_sh), hm, 8)
                d_s1 = (sum(cb1[j] * log_a257[1 + j] for j in range(1, hm)) - sum(cb0[j] * log_a257[1 + j] for j in range(1, hm))) & 255
                d_s2 = (sum(cb1[j] * log_a257[2 + j] for j in range(1, hm - 1)) - sum(cb0[j] * log_a257[2 + j] for j in range(1, hm - 1))) & 255
                assert d_s2 == 128 and d_s1 == (128 if (tt & 1) else 0)

    assert k18["k18_resolved"] is False
    assert k18["status"] == "PARTIAL_CONDITIONAL_REDUCTION_COMPLETE"
    assert k18["newly_certified_k_count"] == 0 and k18["total_certified_k_count"] == 38
    k18_ps = k18["p257_phase_structure"]
    assert k18_ps["k18_vector_period"] == 4096 and k18_ps["k18_x2_eq_m1_total_phases"] == 32
    assert k18_ps["algebraic_min_nonzero_dr_1_to_24"] == 18
    for c_toy, exp_cnt in ((4, 432), (5, 575488)):
        sets_t = [m for m in range(1, 1 << c_toy) if 2 <= m.bit_count() <= c_toy - 1]
        nt = len(sets_t)
        im_t = [sum(1 << j for j in range(nt) if (sets_t[i] & sets_t[j]) != 0) for i in range(nt)]
        cnt_fams = 0

        def dfs_c(pos: int, av: int, nt_loc: int = nt, im_loc: list[int] = im_t) -> None:
            nonlocal cnt_fams
            if pos == nt_loc:
                cnt_fams += 1
                return
            dfs_c(pos + 1, av)
            if (av >> pos) & 1:
                dfs_c(pos + 1, av & im_loc[pos])

        dfs_c(0, (1 << nt) - 1)
        assert cnt_fams == exp_cnt
    k18_t639 = k18["c128_reductions_and_diagnostics"]["k18_t639_reduction"]
    assert k18_t639["truncated_diagnostic_exact_full_H_r"] is False
    assert k18_t639["evaluated_closed_part_mod_257"] == 132
    assert k18_t639["unresolved_nonzero_term_count"] == 18

    return {
        "certified_k_count": 38,
        "p17_periods": [expected_pers[k] for k in range(1, 8)],
        "k18_resolved": k18["k18_resolved"],
        "b1_verified_primes_le_97": True,
    }


def main() -> int:
    """Run all standalone Release 21 verification gates."""
    t0 = time.perf_counter()
    res = {
        "manifest_and_hygiene": verify_data_manifest_and_hygiene(),
        "n4_to_8_baselines": verify_n4_to_8_baselines(),
        "n9_k2_to_8_and_n10_ge4": verify_n9_k2_to_8_and_n10_ge4(),
        "n9_k1_4plus5": verify_n9_k1_and_4plus5_rust(),
        "n10_k3": verify_n10_k3(),
        "n11_k5_and_k6_to_10": verify_n11_k5_and_k6_to_10(),
        "n12_k11": verify_n12_k11_and_ntt_rust(),
        "general_shifts_and_k18": verify_general_shifts_b1_p17_p257_and_k18(),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
