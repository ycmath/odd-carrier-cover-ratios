#!/usr/bin/env python3
"""CAR-O03 Attack & Structural Reduction Engine for k = 18 at p = 257 (with k = 34 cross-check).

Pure Python stdlib only (int / math; zero floats in exact claims).
Strict adherence to the 28-item Homonym & Non-Materialization Firewall:
- Always write D_n(k) = fiber_n(k) / |L(n, k)| with explicit (k) argument.
- Align (n, k) <-> O_{k,n}, keeping |L(n, k)|, fiber_n(k), and |O_{k,n}| distinct.
- Always distinguish M(n, k) = A(k, n - 1) + 2n and M'(n, k) = M(n, k) / gcd(M(n, k), 2n).
- NEVER materialize exact big-integer A(k, m) for m >= 9 (all m >= 9 computations use mod 257).

Packaged in src/ (reads/writes relative to ../data/).
"""

from __future__ import annotations

import json
import math
import time
from functools import lru_cache
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parents[1] / "data"
P_MOD = 257
C_CORE = 128
M_257_K18 = (P_MOD * P_MOD) * 4096


# ---------------------------------------------------------------------------
# 1. Exact Modular & Stirling Primitives (Strictly Non-Materializing m >= 9)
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
    """Exact A(k, m) mod mod without materializing A(k, m)."""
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


def sylow2_dlog_257(x: int) -> int:
    """Exact dlog base 3 in GF(257)^* (order 256 = 2^8)."""
    g = 3
    inv_g = pow(g, -1, P_MOD)
    ans = 0
    cur = x % P_MOD
    for bit in range(8):
        if pow(cur, 1 << (7 - bit), P_MOD) == P_MOD - 1:
            ans |= 1 << bit
            cur = (cur * pow(inv_g, 1 << bit, P_MOD)) % P_MOD
    assert cur == 1 and pow(g, ans, P_MOD) == x % P_MOD
    return ans


def tilde_a_vec_257(k: int, n_val: int, h: int, c: int = C_CORE) -> list[int]:
    """Compute [0, A_1(n_val), ..., A_c(n_val)] mod 257 for given cutoff h."""
    am = [1, 1] + [a_block_mod(k, m, P_MOD) for m in range(2, h + 1)]
    cb = comb_mod_2pow(n_val, h, 8)
    av = [0] + [1] * c
    for s in range(1, min(c, h) + 1):
        val = 1
        for j in range(h - s + 1):
            if s + j >= 2 and cb[j]:
                val = (val * pow(am[s + j], cb[j], P_MOD)) % P_MOD
        av[s] = val
    return av


# ---------------------------------------------------------------------------
# 2. Phase Dynamics, Uniqueness of c = 128, & Algebraic Minimum Nonzero H_r
# ---------------------------------------------------------------------------


def analyze_p257_phase_structure() -> dict[str, object]:
    """Verify c=128 uniqueness, B^N shift law, full 4096-phase scan, and min-18 H_r proof."""
    t0 = time.perf_counter()

    # 1. Verify A(18, m) == 1 mod 257 for all m >= 26, h_min = 25, and no n in 4..29 hits 257 | M(n, 18)
    assert a_block_mod(18, 25, P_MOD) == 256
    assert all(a_block_mod(18, m, P_MOD) == 1 for m in range(26, 129))
    small_n_hits = [n for n in range(4, 30) if (a_block_mod(18, n - 1, P_MOD) + 2 * n) % P_MOD == 0]
    assert small_n_hits == []

    # 2. Verify shift law B^N(128 e_2) = 128 e_2 + 128 t e_1 (mod 256) for k=18 (T=2048) & k=34 (T=4096)
    shift_checks: dict[int, bool] = {}
    for k, h, t_shift in ((18, 25, 2048), (34, 41, 4096)):
        for t in range(8):
            av0 = tilde_a_vec_257(k, (P_MOD * P_MOD) * t, h)
            av1 = tilde_a_vec_257(k, (P_MOD * P_MOD) * (t + t_shift), h)
            assert av1[1] == ((-av0[1]) % P_MOD if t % 2 == 1 else av0[1])
            assert av1[2] == (-av0[2]) % P_MOD
            assert av1[3:] == av0[3:]
        shift_checks[k] = True

    # 3. Scan all 4096 phases of k = 18 at p = 257
    h18 = 25
    am18 = [1, 1] + [a_block_mod(18, m, P_MOD) for m in range(2, h18 + 1)]
    ell18 = [sylow2_dlog_257(am18[s]) for s in range(1, h18 + 1)]
    cur = ell18[:]
    seen_full: dict[tuple[int, ...], int] = {}
    by_s3: dict[tuple[int, ...], list[int]] = {}
    min_nz_s2 = 999
    min_nz_s3 = 999
    min_nz_s2_phases: list[int] = []
    x2_m1_count = 0
    x2_m1_even_t = 0
    x2_m1_odd_t = 0
    inv_513 = pow(P_MOD * P_MOD, -1, 4096)
    period = 0

    for n_mod in range(4097):
        key_full = tuple(cur)
        if key_full in seen_full:
            period = n_mod - seen_full[key_full]
            break
        seen_full[key_full] = n_mod
        by_s3.setdefault(tuple(cur[2:]), []).append(n_mod)
        nz_s3 = sum(1 for v in cur[2:] if v != 0)
        nz_s2 = nz_s3 + (1 if cur[1] != 0 else 0)
        if nz_s2 < min_nz_s2:
            min_nz_s2 = nz_s2
            min_nz_s2_phases = [n_mod]
        elif nz_s2 == min_nz_s2 and len(min_nz_s2_phases) < 10:
            min_nz_s2_phases.append(n_mod)
        if nz_s3 < min_nz_s3:
            min_nz_s3 = nz_s3
        if cur[1] in (64, 192):  # x^2 == -1 (mod 257)
            x2_m1_count += 1
            t_par = (n_mod * inv_513) % 4096
            if t_par % 2 == 0:
                x2_m1_even_t += 1
            else:
                x2_m1_odd_t += 1
        cur = [(cur[i] + (cur[i + 1] if i + 1 < h18 else 0)) & 255 for i in range(h18)]

    assert period == 4096
    assert min_nz_s2 == 22 and min_nz_s3 == 21
    assert len(by_s3) == 2048 and all(len(v) == 2 and v[1] - v[0] == 2048 for v in by_s3.values())
    assert x2_m1_count == 32 and x2_m1_even_t == 16 and x2_m1_odd_t == 16

    # 4. Algebraic proof across ALL x in GF(257)^* that min_{x != 0} #{r in 1..24 : d_r(x) != 0} == 18
    min_nonzero_dr = 999
    optimal_x: list[int] = []
    for x in range(1, P_MOD):
        nz_count = sum(
            1 for r in range(1, h18) if (pow((-x - 1) % P_MOD, r, P_MOD) - pow((x - 1) % P_MOD, r, P_MOD)) % P_MOD != 0
        )
        if nz_count < min_nonzero_dr:
            min_nonzero_dr = nz_count
            optimal_x = [x]
        elif nz_count == min_nonzero_dr:
            optimal_x.append(x)
    assert min_nonzero_dr == 18 and optimal_x == [16, 241]

    # 5. Interpolation lower bound check (3 * C(125, s - 2) >= 256 for all 3 <= s <= 25)
    min_interp_sets = min(3 * math.comb(C_CORE - 3, s - 2) for s in range(3, h18 + 1))
    assert min_interp_sets == 375 and min_interp_sets >= P_MOD - 1

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "k18_h_min": h18,
        "a18_25_mod_257": 256,
        "a18_m_eq_1_for_26_to_128": True,
        "small_n_4_to_29_div_257_hits": small_n_hits,
        "unique_c_mod_257_for_n_ge_27": C_CORE,
        "k18_k34_shift_law_verified": shift_checks,
        "k18_vector_period": period,
        "k18_distinct_A3_to_A25_tuples": len(by_s3),
        "k18_min_nonzero_w_s_ge2": min_nz_s2,
        "k18_min_nonzero_w_s_ge3": min_nz_s3,
        "k18_min_nonzero_sample_phases": min_nz_s2_phases,
        "k18_x2_eq_m1_total_phases": x2_m1_count,
        "k18_x2_eq_m1_even_t_phases": x2_m1_even_t,
        "k18_x2_eq_m1_odd_t_phases": x2_m1_odd_t,
        "algebraic_min_nonzero_dr_1_to_24": min_nonzero_dr,
        "optimal_x_mod_257": optimal_x,
        "min_3_hset_interpolation_pool_size": min_interp_sets,
    }


# ---------------------------------------------------------------------------
# 3. Small-c Brute-Force Cross-Checks of Phi_b and H_r (c = 4, 5, 6)
# ---------------------------------------------------------------------------


def verify_small_c_identities() -> dict[str, object]:
    """Validate Phi_b (c=4, 5), closed Phi_{h}/Phi_{h-1}, and one-sided H_r (c=4, 5, 6) mod 257."""
    t0 = time.perf_counter()
    av18_t0 = tilde_a_vec_257(18, 0, 25, 25)
    av18_639 = tilde_a_vec_257(18, (P_MOD * P_MOD) * 639, 25, 25)

    phi_b_checks: list[dict[str, object]] = []
    for c_toy in (4, 5):
        sets_t = [m for m in range(1, 1 << c_toy) if 2 <= m.bit_count() <= c_toy - 1]
        nt = len(sets_t)
        im_t = [sum(1 << j for j in range(nt) if (sets_t[i] & sets_t[j]) != 0) for i in range(nt)]
        fams_t: list[int] = []

        def dfs_t(pos: int, av: int, cur: int, im_l: list[int] = im_t, nt_l: int = nt, out_l: list[int] = fams_t) -> None:
            if pos == nt_l:
                out_l.append(cur)
                return
            dfs_t(pos + 1, av, cur)
            if (av >> pos) & 1:
                dfs_t(pos + 1, av & im_l[pos], cur | (1 << pos))

        dfs_t(0, (1 << nt) - 1, 0)

        def eval_z_ge2(a_vec: list[int], st_l: list[int] = sets_t, nt_l: int = nt, fm_l: list[int] = fams_t) -> int:
            tot = 0
            for fm in fm_l:
                pr = 1
                for idx in range(nt_l):
                    if (fm >> idx) & 1:
                        pr = (pr * (a_vec[st_l[idx].bit_count()] - 1)) % P_MOD
                tot = (tot + pr) % P_MOD
            return tot

        def eval_phi(b: int, a_vec: list[int], st_l: list[int] = sets_t) -> int:
            eb = [(1 << 0) | (1 << i) for i in range(1, b + 1)]
            hi = [m for m in st_l if m.bit_count() >= 3 and all((m & e) != 0 for e in eb)]
            nh = len(hi)
            hm = [sum(1 << j for j in range(nh) if (hi[i] & hi[j]) != 0) for i in range(nh)]
            ans = 0

            def rec(pos: int, av: int, pr: int) -> None:
                nonlocal ans
                if pos == nh:
                    ans = (ans + pr) % P_MOD
                    return
                rec(pos + 1, av, pr)
                if (av >> pos) & 1:
                    rec(pos + 1, av & hm[pos], (pr * (a_vec[hi[pos].bit_count()] - 1)) % P_MOD)

            rec(0, (1 << nh) - 1, 1)
            return ans

        for tag, a_base in (("k18_t0_trunc", av18_t0[:c_toy]), ("k18_t639_trunc", av18_639[:c_toy])):
            a_flip = list(a_base)
            a_flip[2] = (-a_base[2]) % P_MOD
            w_t, wp_t = (a_base[2] - 1) % P_MOD, (a_flip[2] - 1) % P_MOD
            q_tri = 1
            for s in range(3, c_toy):
                q_tri = (q_tri * pow(a_base[s], 3 * math.comb(c_toy - 3, s - 2) + math.comb(c_toy - 3, s - 3), P_MOD)) % P_MOD
            diff_formula = (
                math.comb(c_toy, 2) * (wp_t - w_t) * eval_phi(1, a_base)
                + sum(
                    c_toy * math.comb(c_toy - 1, b) * (pow(wp_t, b, P_MOD) - pow(w_t, b, P_MOD)) * eval_phi(b, a_base)
                    for b in range(2, c_toy)
                )
                + math.comb(c_toy, 3) * (pow(wp_t, 3, P_MOD) - pow(w_t, 3, P_MOD)) * q_tri
            ) % P_MOD
            diff_bf = (eval_z_ge2(a_flip) - eval_z_ge2(a_base)) % P_MOD
            assert diff_bf == diff_formula

            # Cross-check closed Phi_{c-1} (h = c - 1) and Phi_{c-2} (h - 1) against brute-force eval_phi
            h_toy = c_toy - 1
            c_toy_prod = 1
            inv_ph = 1
            for s in range(3, h_toy + 1):
                c_toy_prod = (c_toy_prod * pow(a_base[s], math.comb(c_toy - 1, s - 1), P_MOD)) % P_MOD
                inv_ph = (inv_ph * pow(a_base[s], math.comb(c_toy - 1 - h_toy, s - 1), P_MOD)) % P_MOD
            phi_h_closed = (c_toy_prod + (a_base[h_toy] - 1) * c_toy_prod * pow(inv_ph, -1, P_MOD)) % P_MOD
            assert phi_h_closed == eval_phi(h_toy, a_base)

            d_hm1 = c_toy - 1 - (h_toy - 1)
            f_hm1 = 1
            for s in range(3, h_toy + 1):
                f_hm1 = (f_hm1 * pow(a_base[s], math.comb(c_toy - 1, s - 1) - math.comb(d_hm1, s - 1), P_MOD)) % P_MOD
            inner_hm1 = ((a_base[h_toy - 1] - 1) * pow(a_base[h_toy], d_hm1, P_MOD)) % P_MOD if h_toy - 1 >= 3 else 0
            for i in range(d_hm1 + 1):
                t_i = (math.comb(d_hm1, i) * pow(a_base[h_toy] - 1, i, P_MOD)) % P_MOD
                for s in range(3, h_toy + 1):
                    if 0 <= s - 1 - i <= d_hm1 - i:
                        t_i = (t_i * pow(a_base[s], math.comb(d_hm1 - i, s - 1 - i), P_MOD)) % P_MOD
                inner_hm1 = (inner_hm1 + t_i) % P_MOD
            assert (f_hm1 * inner_hm1) % P_MOD == eval_phi(h_toy - 1, a_base)

        phi_b_checks.append({"c": c_toy, "no_singleton_families": len(fams_t), "phi_b_and_closed_top_match": True})

    # Verify one-sided H_r shadow formula on c = 4, 5, 6 with k=18 (t=639) weights
    hr_checks: list[dict[str, object]] = []
    for c_toy, r_list in ((4, (1, 2)), (5, (1, 2, 3)), (6, (3, 4))):
        a_w = av18_639[:c_toy]
        for r_e in r_list:
            star_e = [(1 << 0) | (1 << i) for i in range(1, r_e + 1)]
            hi_sets = [m for m in range(1, 1 << c_toy) if 3 <= m.bit_count() <= c_toy - 1 and all((m & e) != 0 for e in star_e)]
            h0 = [m for m in hi_sets if (m & 1) == 1]
            h_out = [m for m in hi_sets if (m & 1) == 0]
            nout = len(h_out)
            adj_out = [sum(1 << j for j in range(nout) if (h_out[i] & h_out[j]) != 0) for i in range(nout)]
            acc_bf = [0]

            def dfs_hr(
                pos: int,
                av_m: int,
                pr: int,
                chosen: list[int],
                h0_l: list[int] = h0,
                ho_l: list[int] = h_out,
                adj_l: list[int] = adj_out,
                acc_l: list[int] = acc_bf,
                aw_l: list[int] = a_w,
                no_l: int = nout,
            ) -> None:
                if pos == no_l:
                    term = pr
                    for s0 in h0_l:
                        if all((s0 & b) != 0 for b in chosen):
                            term = (term * aw_l[s0.bit_count()]) % P_MOD
                    acc_l[0] = (acc_l[0] + term) % P_MOD
                    return
                dfs_hr(pos + 1, av_m, pr, chosen)
                if (av_m >> pos) & 1:
                    chosen.append(ho_l[pos])
                    dfs_hr(pos + 1, av_m & adj_l[pos], (pr * (aw_l[ho_l[pos].bit_count()] - 1)) % P_MOD, chosen)
                    chosen.pop()

            dfs_hr(0, (1 << nout) - 1, 1, [])

            c_t = 1
            for s in range(3, c_toy):
                c_t = (c_t * pow(a_w[s], math.comb(c_toy - 1, s - 1), P_MOD)) % P_MOD
            u_pts = list(range(r_e + 1, c_toy))
            u_subs = [
                sum(1 << u_pts[i] for i in range(len(u_pts)) if (m >> i) & 1)
                for m in range(1 << len(u_pts))
                if 3 <= r_e + m.bit_count() <= c_toy - 1
            ]
            c_by_i = {
                ii: [sum(1 << u_pts[j] for j in range(len(u_pts)) if (m >> j) & 1) for m in range(1 << len(u_pts)) if m.bit_count() == ii]
                for ii in range(2, c_toy - 1)
            }
            acc_sh = 0
            for gm in range(1 << len(u_subs)):
                g_fam = [u_subs[i] for i in range(len(u_subs)) if (gm >> i) & 1]
                term = c_t
                for g_s in g_fam:
                    term = (term * (a_w[r_e + g_s.bit_count()] - 1)) % P_MOD
                for ii in range(2, c_toy - 1):
                    d_i = sum(1 for b_s in c_by_i[ii] if any((b_s & g_s) == 0 for g_s in g_fam))
                    if d_i:
                        term = (term * pow(a_w[ii + 1], -d_i, P_MOD)) % P_MOD
                acc_sh = (acc_sh + term) % P_MOD
            assert acc_bf[0] == acc_sh
            hr_checks.append({"c": c_toy, "r": r_e, "H_r_mod_257": acc_bf[0], "shadow_formula_match": True})

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "phi_b_checks": phi_b_checks,
        "one_sided_H_r_checks": hr_checks,
    }


# ---------------------------------------------------------------------------
# 4. Exact c = 128 Reductions for (k=18, t=0,1,639) & (k=34, t=0,1,1102)
# ---------------------------------------------------------------------------


def eval_c128_reductions(k: int, h: int, t: int, vper: int) -> dict[str, object]:
    """Compute all exact tractable c=128 terms, unresolved coefficients, and G<=1 diagnostic."""
    n_v = (P_MOD * P_MOD) * t
    av = tilde_a_vec_257(k, n_v, h, C_CORE)
    x = av[2]
    w, wp = (x - 1) % P_MOD, (-x - 1) % P_MOD

    m_r = [0] * C_CORE
    m_r[1] = math.comb(C_CORE, 2)
    for r in range(2, C_CORE):
        m_r[r] = C_CORE * math.comb(C_CORE - 1, r)

    def d_r(r: int) -> int:
        return (pow(wp, r, P_MOD) - pow(w, r, P_MOD)) % P_MOD

    c_val = 1
    h_tri = 1
    inv_ph = 1
    for s in range(3, h + 1):
        c_val = (c_val * pow(av[s], math.comb(C_CORE - 1, s - 1), P_MOD)) % P_MOD
        h_tri = (h_tri * pow(av[s], 3 * math.comb(C_CORE - 3, s - 2) + math.comb(C_CORE - 3, s - 3), P_MOD)) % P_MOD
        inv_ph = (inv_ph * pow(av[s], math.comb(C_CORE - 1 - h, s - 1), P_MOD)) % P_MOD
    h_h = (c_val * (1 + (av[h] - 1) * pow(inv_ph, -1, P_MOD))) % P_MOD

    # Exact closed H_{h-1} (Phi_{h-1})
    d_hm1 = C_CORE - 1 - (h - 1)
    f_hm1 = 1
    for s in range(3, h + 1):
        f_hm1 = (f_hm1 * pow(av[s], math.comb(C_CORE - 1, s - 1) - math.comb(d_hm1, s - 1), P_MOD)) % P_MOD
    inner_hm1 = ((av[h - 1] - 1) * pow(av[h], d_hm1, P_MOD)) % P_MOD
    for i in range(d_hm1 + 1):
        term_i = (math.comb(d_hm1, i) * pow(av[h] - 1, i, P_MOD)) % P_MOD
        for s in range(3, h + 1):
            if 0 <= s - 1 - i <= d_hm1 - i:
                term_i = (term_i * pow(av[s], math.comb(d_hm1 - i, s - 1 - i), P_MOD)) % P_MOD
        inner_hm1 = (inner_hm1 + term_i) % P_MOD
    h_hm1 = (f_hm1 * inner_hm1) % P_MOD

    # Two algebraically equivalent singleton formulas (P(t) = x^{127} * C)
    p_prod = pow(x, C_CORE - 1, P_MOD) * c_val % P_MOD
    sing1 = (p_prod * (2 * C_CORE - (C_CORE - 1) * (1 + (1 if t % 2 == 0 else -1)) * av[1])) % P_MOD
    a1_next = (-av[1]) % P_MOD if t % 2 == 1 else av[1]
    sing2 = (((C_CORE - 1) * a1_next - C_CORE) * (-p_prod) - ((C_CORE - 1) * av[1] - C_CORE) * p_prod) % P_MOD
    assert sing1 == sing2

    tri_term = (math.comb(C_CORE, 3) * d_r(3) * h_tri) % P_MOD
    hi_ge_h = (m_r[h] * d_r(h) * h_h + sum(m_r[r] * d_r(r) * c_val for r in range(h + 1, C_CORE))) % P_MOD
    term_hm1 = (m_r[h - 1] * d_r(h - 1) * h_hm1) % P_MOD
    eval_closed_part = (sing1 + tri_term + hi_ge_h + term_hm1) % P_MOD

    unresolved_terms = []
    for r in range(1, h - 1):
        cr = (m_r[r] * d_r(r)) % P_MOD
        if cr != 0:
            unresolved_terms.append({"r": r, "coeff_mod_257": cr})

    # Truncated diagnostic ONLY (|G| <= 1 subset families in eq. 755; NOT exact full H_r!)
    trunc_g_le1: dict[int, int] = {}
    for r in range(1, h + 1):
        u_sz = C_CORE - 1 - r
        g_min = max(0, 3 - r)
        g_max = h - r
        val = c_val  # empty G = {}
        for g in range(g_min, g_max + 1):
            term_g = (math.comb(u_sz, g) * (av[r + g] - 1)) % P_MOD
            prod_a = c_val
            for i in range(2, h):
                d_i = math.comb(u_sz, i) - math.comb(u_sz - g, i)
                if d_i:
                    prod_a = (prod_a * pow(av[i + 1], -d_i, P_MOD)) % P_MOD
            val = (val + term_g * prod_a) % P_MOD
        trunc_g_le1[r] = val

    return {
        "k": k,
        "h": h,
        "t": t,
        "N_mod_vector_period": n_v % vper,
        "A1_mod_257": av[1],
        "A2_mod_257": av[2],
        "x2_eq_m1": (x * x) % P_MOD == P_MOD - 1,
        "C_mod_257": c_val,
        "H_tri_mod_257": h_tri,
        "H_h_mod_257": h_h,
        "H_hm1_mod_257": h_hm1,
        "d_hm1_mod_257": d_r(h - 1),
        "singleton_term_mod_257": sing1,
        "triangle_term_mod_257": tri_term,
        "evaluated_closed_part_mod_257": eval_closed_part,
        "required_unresolved_sum_mod_257_not_equal": (-eval_closed_part) % P_MOD,
        "coeff_Phi1_or_H1_mod_257": (m_r[1] * d_r(1)) % P_MOD,
        "unresolved_nonzero_term_count": len(unresolved_terms),
        "unresolved_nonzero_terms": unresolved_terms,
        "truncated_diagnostic_G_card_le_1_only": {str(r): v for r, v in trunc_g_le1.items()},
        "truncated_diagnostic_exact_full_H_r": False,
    }


def analyze_tractability_and_witnesses() -> dict[str, object]:
    """Compute exact Phi_b/H_r subset pool sizes, k=18/34 c=128 reductions, and witness congruences."""
    t0 = time.perf_counter()

    # Exact Phi_b and H_r reductions
    k18_t0 = eval_c128_reductions(18, 25, 0, 4096)
    k18_t1 = eval_c128_reductions(18, 25, 1, 4096)
    k18_t639 = eval_c128_reductions(18, 25, 639, 4096)
    k34_t0 = eval_c128_reductions(34, 41, 0, 8192)
    k34_t1 = eval_c128_reductions(34, 41, 1, 8192)
    k34_t1102 = eval_c128_reductions(34, 41, 1102, 8192)

    assert k18_t0["evaluated_closed_part_mod_257"] == 239
    assert k18_t0["required_unresolved_sum_mod_257_not_equal"] == 18
    assert k18_t0["coeff_Phi1_or_H1_mod_257"] == 159
    assert k18_t0["unresolved_nonzero_term_count"] == 23

    assert k18_t1["evaluated_closed_part_mod_257"] == 244
    assert k18_t1["coeff_Phi1_or_H1_mod_257"] == 181
    assert k18_t1["unresolved_nonzero_term_count"] == 23

    assert (k18_t639["N_mod_vector_period"], k18_t639["A1_mod_257"], k18_t639["A2_mod_257"],
            k18_t639["C_mod_257"], k18_t639["H_tri_mod_257"], k18_t639["H_h_mod_257"],
            k18_t639["evaluated_closed_part_mod_257"]) == (127, 255, 241, 76, 142, 219, 132)
    assert k18_t639["coeff_Phi1_or_H1_mod_257"] == 12
    assert k18_t639["unresolved_nonzero_term_count"] == 18
    assert k18_t639["d_hm1_mod_257"] == 0  # 4 | 24 kills H_{24}

    assert k34_t0["evaluated_closed_part_mod_257"] == 35
    assert k34_t0["coeff_Phi1_or_H1_mod_257"] == 159
    assert k34_t0["unresolved_nonzero_term_count"] == 38  # b=32 collides: (-46)^32 == 44^32 == -1
    assert all(row["r"] != 32 for row in k34_t0["unresolved_nonzero_terms"])  # type: ignore[union-attr]
    assert (pow((-46) % P_MOD, 32, P_MOD), pow(44, 32, P_MOD)) == (256, 256)

    assert k34_t1["evaluated_closed_part_mod_257"] == 1
    assert k34_t1["coeff_Phi1_or_H1_mod_257"] == 138
    assert k34_t1["unresolved_nonzero_term_count"] == 39

    assert (k34_t1102["N_mod_vector_period"], k34_t1102["A1_mod_257"], k34_t1102["A2_mod_257"],
            k34_t1102["C_mod_257"], k34_t1102["H_tri_mod_257"], k34_t1102["H_h_mod_257"],
            k34_t1102["evaluated_closed_part_mod_257"]) == (78, 167, 241, 67, 63, 16, 212)
    assert k34_t1102["coeff_Phi1_or_H1_mod_257"] == 12
    assert k34_t1102["unresolved_nonzero_term_count"] == 30

    # All 32 x^2 == -1 phases at k = 18
    x2_m1_rows = []
    inv_513 = pow(P_MOD * P_MOD, -1, 4096)
    for n_mod in range(4096):
        t_par = (n_mod * inv_513) % 4096
        av_probe = tilde_a_vec_257(18, (P_MOD * P_MOD) * t_par, 25, 4)
        if (av_probe[2] * av_probe[2]) % P_MOD == P_MOD - 1:
            red = eval_c128_reductions(18, 25, t_par, 4096)
            assert red["unresolved_nonzero_term_count"] == 18
            x2_m1_rows.append(
                {
                    "n_mod_4096": n_mod,
                    "t": t_par,
                    "t_parity": t_par % 2,
                    "A1": red["A1_mod_257"],
                    "A2": red["A2_mod_257"],
                    "const_term": red["evaluated_closed_part_mod_257"],
                    "c_H1": red["coeff_Phi1_or_H1_mod_257"],
                }
            )
    assert len(x2_m1_rows) == 32
    assert all(row["const_term"] != 0 and row["c_H1"] in (12, 245) for row in x2_m1_rows)

    # Exact subset pool dimensions for k=18 H_r (r=1..25) showing intractability of r=1..23
    pool_sizes = []
    for r in range(1, 26):
        u_sz = C_CORE - 1 - r
        g_lo = max(0, 3 - r)
        g_hi = 25 - r
        pool_cnt = sum(math.comb(u_sz, g) for g in range(g_lo, g_hi + 1))
        pool_sizes.append(
            {
                "r": r,
                "universe_U_size": u_sz,
                "g_range": [g_lo, g_hi],
                "subset_pool_count_str": str(pool_cnt),
                "subset_pool_bit_length": pool_cnt.bit_length(),
                "exact_closed_form_tractable": r >= 24,
            }
        )

    # Exact witness congruence pairs mod 257^2 * 4096
    witness_pairs = {
        "modulus_257sq_4096": M_257_K18,
        "t0_pair_n_mod": [C_CORE, (C_CORE + (P_MOD * P_MOD) * 2048) % M_257_K18],
        "t639_pair_n_mod": [
            (C_CORE + (P_MOD * P_MOD) * 639) % M_257_K18,
            (C_CORE + (P_MOD * P_MOD) * (639 + 2048)) % M_257_K18,
        ],
        "conditional_density_denominator": M_257_K18,
    }

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "k18_t0_reduction": k18_t0,
        "k18_t1_reduction": k18_t1,
        "k18_t639_reduction": k18_t639,
        "k34_t0_reduction": k34_t0,
        "k34_t1_reduction": k34_t1,
        "k34_t1102_reduction": k34_t1102,
        "k18_all_32_x2_m1_phases": x2_m1_rows,
        "k18_H_r_subset_pool_dimensions": pool_sizes,
        "witness_congruences": witness_pairs,
    }


def main() -> int:
    t_start = time.perf_counter()
    print("=== CAR-O03 Attack & Reduction Analysis: k = 18 at p = 257 ===", flush=True)

    print("1. Analyzing p=257 phase structure, c=128 uniqueness, and min-18 algebraic bound...", flush=True)
    phase_res = analyze_p257_phase_structure()
    print(
        f"   Done in {phase_res['elapsed_sec']}s (period={phase_res['k18_vector_period']}, "
        f"min_nz_w_s={phase_res['k18_min_nonzero_w_s_ge2']}, min_nonzero_dr={phase_res['algebraic_min_nonzero_dr_1_to_24']})",
        flush=True,
    )

    print("2. Validating Phi_b and one-sided H_r identities on small c (4, 5, 6)...", flush=True)
    small_res = verify_small_c_identities()
    print(f"   Done in {small_res['elapsed_sec']}s (all small-c checks PASS)", flush=True)

    print("3. Computing exact c=128 reductions (k=18 t=0,1,639; k=34 t=0,1,1102; all 32 x^2=-1 phases)...", flush=True)
    c128_res = analyze_tractability_and_witnesses()
    print(
        f"   Done in {c128_res['elapsed_sec']}s: "
        f"k18_t0 rem={c128_res['k18_t0_reduction']['unresolved_nonzero_term_count']} (need != 18 mod 257), "
        f"k18_t639 rem={c128_res['k18_t639_reduction']['unresolved_nonzero_term_count']} (const=132, c_H1=12)",
        flush=True,
    )

    payload = {
        "schema_version": "1.0",
        "target_k": 18,
        "target_prime": P_MOD,
        "c_core": C_CORE,
        "k18_resolved": False,
        "status": "PARTIAL_CONDITIONAL_REDUCTION_COMPLETE",
        "newly_certified_k_count": 0,
        "total_certified_k_count": 38,
        "total_elapsed_sec": round(time.perf_counter() - t_start, 3),
        "p257_phase_structure": phase_res,
        "small_c_validation": small_res,
        "c128_reductions_and_diagnostics": c128_res,
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    out_path = DATA_DIR / "results_k18_p257.json"
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
