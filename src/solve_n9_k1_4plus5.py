#!/usr/bin/env python3
"""Full 4+5 bipartite scalar verification and decision engine for D_9(1) not in Z.

Pure Python stdlib (zero third-party imports, ruff clean, LF-only, zero __pycache__).
Strict adherence to the 28-item Homonym Firewall:
- Always write D_n(k) with explicit (k), aligning (n, k) with O_{k,n}.
- Distinguish |L(n, k)| = e_{(k)}^{n-1}(e_{(k)} + 2n), fiber_n(k), and |O_{k,n}|.
- Distinguish M(n, k) = e_{(k)} + 2n and M'(n, k) = M(n, k) / gcd(M(n, k), 2n).
- NEVER materialize exact A(k, m) for m >= 9.

Compiles kg94_4plus5.rs strictly into %TEMP% keyed by source SHA-256 (zero binaries inside repo).
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True

SRC_DIR = Path(__file__).resolve().parent
DATA_DIR = SRC_DIR.parent / "data"
RS_SRC = SRC_DIR / "kg94_4plus5.rs"
JSON_OUT = DATA_DIR / "results_n9_k1_4plus5.json"
REF_N9_K1_JSON = DATA_DIR / "results_n9_k1.json"

P_MOD = 3**126 + 2
Q_MOD = (1 << 61) - 1
EXPECTED_IH1_MOD_P = 417421511303280416027289872597518969689369680071702377147201
EXPECTED_FORBIDDEN_MOD_P = 370292960403746968877900601150983062635084215605369097595998


def stirling2(n: int, b: int) -> int:
    """Exact Stirling number of the second kind S(n, b)."""
    if n == 0 and b == 0:
        return 1
    if n <= 0 or b <= 0 or b > n:
        return 0
    dp = [0] * (b + 1)
    dp[0] = 1
    for _ in range(1, n + 1):
        for j in range(b, 0, -1):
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
    """Exact A(k, m) mod mod without materializing m >= 9 blocks."""
    if m >= 9:
        a_lb, _ = pe_log2_bounds(a_block_prime_powers(k, m))
        assert mod.bit_length() <= (a_lb // D_LOG_GUARD) - 1, (
            f"Refusing a_block_mod(k={k}, m={m}) when mod_bits={mod.bit_length()}"
        )
    ans = 1 % mod
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) << (m - b)
        ans = (ans * pow(2 * b + 1, exp, mod)) % mod
    return ans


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
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_pocklington_p_and_q() -> dict[str, object]:
    """Verify P = M'(9, 1) = 3^{126} + 2 and Q = 2^{61} - 1 primality & M(9,1) relation."""
    m_mod_18 = (a_block_mod(1, 8, 18) + 18) % 18
    assert m_mod_18 == 9
    assert (a_block_mod(1, 8, P_MOD) + 18) % P_MOD == 0
    f_primes = [2, 5, 29, 73, 2857, 16493, 530713, 1180369, 109688713]
    f_part = 1
    for q in f_primes:
        assert is_prime_det_64(q)
        f_part *= q
    assert (P_MOD - 1) % f_part == 0
    assert f_part * f_part > P_MOD
    assert math.gcd(f_part, (P_MOD - 1) // f_part) == 1
    assert pow(14, P_MOD - 1, P_MOD) == 1
    assert all(math.gcd(pow(14, (P_MOD - 1) // q, P_MOD) - 1, P_MOD) == 1 for q in f_primes)
    assert is_prime_det_64(Q_MOD)
    assert math.gcd(3, Q_MOD) == 1
    return {
        "P_bits": P_MOD.bit_length(),
        "P_digits": len(str(P_MOD)),
        "P_pocklington_witness": 14,
        "P_prime_verified": True,
        "Q_value": str(Q_MOD),
        "Q_bits": Q_MOD.bit_length(),
        "Q_prime_verified": True,
    }


def burnside_s5_x_sk(k_labels: int) -> int:
    """Exact Burnside orbit count of S_5 x S_{k_labels} acting on 1024^{k_labels}."""
    import itertools

    k5_edges = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    eidx = {e: idx for idx, e in enumerate(k5_edges)}
    parts = {
        (1, 1, 1, 1, 1): 1,
        (2, 1, 1, 1): 10,
        (2, 2, 1): 15,
        (3, 1, 1): 20,
        (3, 2): 20,
        (4, 1): 30,
        (5,): 24,
    }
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
            p_by_cyc[ct] = [
                sum(1 << ep[i] for i in range(10) if (m >> i) & 1) for m in range(1024)
            ]
    total = Fraction(0)
    for ct5, mult5 in parts.items():
        pt = p_by_cyc[ct5]
        fix_by_l = {}
        cur_map = list(range(1024))
        for cyc_len in range(1, k_labels + 1):
            cur_map = [pt[cur_map[x]] for x in range(1024)]
            fix_by_l[cyc_len] = sum(1 for x in range(1024) if cur_map[x] == x)
        for h_pm in itertools.permutations(range(k_labels)):
            vis = [False] * k_labels
            prod_fix = 1
            for x in range(k_labels):
                if not vis[x]:
                    cur = x
                    ln = 0
                    while not vis[cur]:
                        vis[cur] = True
                        cur = h_pm[cur]
                        ln += 1
                    prod_fix *= fix_by_l[ln]
            total += Fraction(mult5 * prod_fix, 120 * math.factorial(k_labels))
    assert total.denominator == 1
    return total.numerator


def verify_tables_mod_p_and_q(z_p: int, z_q: int, rust_out: dict[str, object]) -> dict[str, object]:
    """Independently build B(A, C) and OUTER_15 mod P and Q in Python and match checksums."""
    t0 = time.perf_counter()
    k5_edges = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    k5_em = [(1 << a) | (1 << b) for a, b in k5_edges]
    edisj = [sum(1 << j for j in range(10) if (k5_em[i] & k5_em[j]) == 0) for i in range(10)]
    dj_arr = [0] * 1024
    for i in range(10):
        b = 1 << i
        di = edisj[i]
        for m in range(b):
            dj_arr[m | b] = dj_arr[m] | di

    pop10 = [m.bit_count() for m in range(1024)]
    pow_zp = [pow(z_p, i, P_MOD) for i in range(11)]
    pow_1pzp = [pow((1 + z_p) % P_MOD, i, P_MOD) for i in range(21)]
    pow_zq = [pow(z_q, i, Q_MOD) for i in range(11)]
    pow_1pzq = [pow((1 + z_q) % Q_MOD, i, Q_MOD) for i in range(21)]

    bp_chk = 0
    bq_chk = 0
    for c_mask in range(1024):
        arr_p = [
            (pow_zp[pop10[j_mask]] * pow_1pzp[pop10[c_mask & ~dj_arr[j_mask]]]) % P_MOD
            for j_mask in range(1024)
        ]
        arr_q = [
            (pow_zq[pop10[j_mask]] * pow_1pzq[pop10[c_mask & ~dj_arr[j_mask]]]) % Q_MOD
            for j_mask in range(1024)
        ]
        for bit in range(10):
            step = 1 << bit
            for base in range(0, 1024, step << 1):
                for m in range(base + step, base + (step << 1)):
                    arr_p[m] += arr_p[m ^ step]
                    arr_q[m] += arr_q[m ^ step]
        off = c_mask * 1024
        for j_mask in range(1024):
            idx1 = off + j_mask + 1
            bp_chk = (bp_chk + idx1 * (arr_p[j_mask] % P_MOD)) % P_MOD
            bq_chk = (bq_chk + idx1 * (arr_q[j_mask] % Q_MOD)) % Q_MOD

    one_x_p = [(pow_1pzp[mv] + z_p) % P_MOD for mv in range(5)]
    one_x_q = [(pow_1pzq[mv] + z_q) % Q_MOD for mv in range(5)]
    op_chk = 0
    oq_chk = 0
    for m0 in range(5):
        for m1 in range(5):
            for m2 in range(5):
                for m3 in range(5):
                    for m4 in range(5):
                        s_m = m0 + m1 + m2 + m3 + m4
                        vp = (
                            one_x_p[m0] * one_x_p[m1] * one_x_p[m2] * one_x_p[m3] * one_x_p[m4]
                            + z_p * pow_1pzp[s_m]
                        ) % P_MOD
                        vq = (
                            one_x_q[m0] * one_x_q[m1] * one_x_q[m2] * one_x_q[m3] * one_x_q[m4]
                            + z_q * pow_1pzq[s_m]
                        ) % Q_MOD
                        idx1 = 1 + m0 + (m1 << 3) + (m2 << 6) + (m3 << 9) + (m4 << 12)
                        op_chk = (op_chk + idx1 * vp) % P_MOD
                        oq_chk = (oq_chk + idx1 * vq) % Q_MOD

    assert str(bp_chk) == rust_out["B_checksum_mod_P"]
    assert str(bq_chk) == rust_out["B_checksum_mod_Q"]
    assert str(op_chk) == rust_out["OUTER_checksum_mod_P"]
    assert str(oq_chk) == rust_out["OUTER_checksum_mod_Q"]
    return {
        "table_checksums_matched": True,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "B_checksum_mod_P": str(bp_chk),
        "B_checksum_mod_Q": str(bq_chk),
        "OUTER_checksum_mod_P": str(op_chk),
        "OUTER_checksum_mod_Q": str(oq_chk),
    }


def compile_and_run_rust() -> tuple[float, dict[str, object]]:
    """Compile kg94_4plus5.rs into %TEMP% keyed by source SHA-256 and run --mode all."""
    src_tag = hashlib.sha256(RS_SRC.read_bytes()).hexdigest()[:12]
    exe_path = Path(os.environ.get("TEMP") or tempfile.gettempdir()) / f"kg94_4plus5_{src_tag}.exe"
    comp_sec = 0.0
    if not exe_path.exists():
        t_comp = time.perf_counter()
        comp = subprocess.run(
            [
                "rustc",
                "-C",
                "opt-level=3",
                "-C",
                "target-cpu=native",
                str(RS_SRC),
                "-o",
                str(exe_path),
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        if comp.stderr.strip():
            print(comp.stderr.strip(), file=sys.stderr)
        comp_sec = round(time.perf_counter() - t_comp, 3)

    run = subprocess.run(
        [str(exe_path), "--mode", "all"],
        capture_output=True,
        text=True,
        check=True,
    )
    return comp_sec, json.loads(run.stdout)


def check_delta_consistency(r9: dict[str, object], rust_out: dict[str, object]) -> dict[str, object]:
    """Verify z convention, forbidden target, tilde_Delta(9,1) mod P, and Delta(9,1) mod P."""
    r2_ge1 = r9["r2_ge1_and_v3"]
    r2_zero = r9["r2_zero_closed_sectors_mod_P"]
    utm = r9["updated_target_and_mixed_crt"]

    r_ge1_net = int(r2_ge1["tilde_r2_ge1_net_mod_P"])
    g9_exp_4704 = pow(3, 4704, P_MOD)
    assert (r_ge1_net * g9_exp_4704) % P_MOD == int(r2_ge1["G9_delta_r2_ge1_mod_P"])

    r_tau3 = int(r2_zero["tau3"]["mod_P"])
    r_tau2 = int(r2_zero["tau2"]["mod_P"])
    r_tau1 = int(r2_zero["tau1"]["mod_P"])
    r_b3_2 = int(r2_zero["b3_2"]["mod_P"])

    b3_ge2_sum = (r_ge1_net + r_tau3 + r_tau2 + r_tau1 + r_b3_2) % P_MOD
    rem_target_b3_0_1 = (-b3_ge2_sum) % P_MOD
    assert str(rem_target_b3_0_1) == utm["rem_target_after_tau1_tau2_tau3_b3_2_mod_P"]

    ih1_mod_p = int(rust_out["I_H1_mod_P"])
    assert ih1_mod_p == EXPECTED_IH1_MOD_P
    b3_1_full_mod_p = (84 * 80 * pow(3, 2224, P_MOD) * ih1_mod_p) % P_MOD
    forb_mod_p = ((rem_target_b3_0_1 - b3_1_full_mod_p) * pow(pow(3, 2304, P_MOD), -1, P_MOD)) % P_MOD
    assert forb_mod_p == EXPECTED_FORBIDDEN_MOD_P
    assert str(forb_mod_p) == rust_out["forbidden_residue_mod_P"]

    ikg_mod_p = int(rust_out["I_KG94_mod_P"])
    assert ikg_mod_p == int(rust_out["I_KG94_mod_P_naive"])
    assert rust_out["I_KG94_mod_Q"] == rust_out["I_KG94_mod_Q_naive"]

    b3_0_full_mod_p = (pow(3, 2304, P_MOD) * ikg_mod_p) % P_MOD
    tilde_delta_mod_p = (b3_ge2_sum + b3_1_full_mod_p + b3_0_full_mod_p) % P_MOD
    assert tilde_delta_mod_p == (pow(3, 2304, P_MOD) * (ikg_mod_p - forb_mod_p)) % P_MOD

    delta_mod_p = (g9_exp_4704 * tilde_delta_mod_p) % P_MOD

    # Cross-check with centered decomposition in results_n9_k1.json
    b3_0_tau1 = int(r9["extended_ck_and_tau1_kg94"]["b3_0_tau1_le_mod_P"])
    b3_0_low_tau2 = int(utm["b3_0_low_tau2_c0_to_c10_mod_P"])
    b3_1_low = int(utm["b3_1_low_c0_to_c9_mod_P"])
    rem_centered = int(utm["rem_target_after_centered_mod_P"])
    assert rem_centered == (-b3_ge2_sum - b3_0_tau1 - b3_0_low_tau2 - b3_1_low) % P_MOD
    tail_mod_p = (b3_0_full_mod_p + b3_1_full_mod_p - b3_0_tau1 - b3_0_low_tau2 - b3_1_low) % P_MOD
    assert (tail_mod_p - rem_centered) % P_MOD == tilde_delta_mod_p

    matches_forbidden = ikg_mod_p == forb_mod_p
    assert not matches_forbidden
    assert tilde_delta_mod_p != 0
    assert delta_mod_p != 0

    return {
        "b3_ge2_sum_mod_P": str(b3_ge2_sum),
        "rem_target_b3_0_1_mod_P": str(rem_target_b3_0_1),
        "b3_1_full_mod_P": str(b3_1_full_mod_p),
        "b3_0_full_mod_P": str(b3_0_full_mod_p),
        "centered_tail_mod_P": str(tail_mod_p),
        "rem_target_after_centered_mod_P": str(rem_centered),
        "forbidden_residue_mod_P": str(forb_mod_p),
        "I_KG94_mod_P": str(ikg_mod_p),
        "tilde_Delta_9_1_mod_P": str(tilde_delta_mod_p),
        "Delta_9_1_mod_P": str(delta_mod_p),
        "matches_forbidden_residue": matches_forbidden,
        "P_divides_Delta_9_1": False,
        "D_9_1_not_in_Z": True,
    }


def main() -> int:
    t_start = time.perf_counter()
    primes_info = verify_pocklington_p_and_q()

    z_p = (6560 * pow(pow(3, 16, P_MOD), -1, P_MOD)) % P_MOD
    z_q = (6560 * pow(pow(3, 16, Q_MOD), -1, Q_MOD)) % Q_MOD

    burnside_h1 = burnside_s5_x_sk(3)
    burnside_kg = burnside_s5_x_sk(4)
    assert burnside_h1 == 1_540_146
    assert burnside_kg == 385_546_051

    comp_sec, rust_out = compile_and_run_rust()
    assert str(z_p) == rust_out["z_mod_P"]
    assert str(z_q) == rust_out["z_mod_Q"]
    assert rust_out["selftest_passed"] is True
    assert rust_out["gate1_passed"] is True
    assert rust_out["gate2_passed"] is True
    assert rust_out["full_eval_done"] is True
    assert rust_out["H1_orbits"] == burnside_h1
    assert rust_out["H1_mult_sum"] == str(1024**3)
    assert rust_out["KG_orbits"] == burnside_kg
    assert rust_out["KG_mult_sum"] == str(2**40)

    table_checks = verify_tables_mod_p_and_q(z_p, z_q, rust_out)

    with open(REF_N9_K1_JSON, encoding="utf-8") as f:
        r9 = json.load(f)
    delta_checks = check_delta_consistency(r9, rust_out)

    total_sec = round(time.perf_counter() - t_start, 3)
    result = {
        "pair": "(9, 1)",
        "orbit_notation": "O_{1,9}",
        "status": "PROVED (D_9(1) not in Z; I_{KG(9,4)}(z) != forbidden_residue mod P = 3^{126} + 2)",
        "total_elapsed_sec": total_sec,
        "rust_compile_sec": comp_sec,
        "rust_threads_cap": 8,
        "rust_binary_location": "%TEMP%/kg94_4plus5.exe",
        "moduli_and_primality": primes_info,
        "z_convention": {
            "formula": "w_4 / a_5 = (3^8 - 1) * 3^{-16} = 6560 * 3^{-16}",
            "z_mod_P": str(z_p),
            "z_mod_Q": str(z_q),
        },
        "burnside_checks": {
            "S5_x_S3_H1_orbits": burnside_h1,
            "H1_mult_sum": str(1024**3),
            "S5_x_S4_KG94_orbits": burnside_kg,
            "KG94_mult_sum": str(2**40),
        },
        "validation_gates": {
            "selftest_montgomery_and_B_symmetry": True,
            "gate1_H1_match": True,
            "gate2_poly_c0_to_c12_and_z0_and_orbits": True,
            "gate3_mod_P_and_Q_naive_and_table_checksums": True,
            "gate4_I_KG94_ne_forbidden_mod_P": True,
            "python_table_checksums": table_checks,
        },
        "rust_engine_output": rust_out,
        "delta_and_verdict": delta_checks,
        "firewall_compliance": {
            "non_materialization_m_ge_9": True,
            "pure_stdlib_python": True,
            "zero_crate_rust": True,
            "no_repo_binaries": True,
            "no_pycache": True,
        },
    }

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(result, indent=2) + "\n"
    JSON_OUT.write_bytes(payload.encode("utf-8"))

    # Hygiene self-check inside SRC_DIR and DATA_DIR
    for check_dir in (SRC_DIR, DATA_DIR):
        for p in check_dir.iterdir():
            if p.name == "__pycache__" or p.suffix in {".exe", ".pdb", ".obj"}:
                raise RuntimeError(f"Prohibited artifact found in workspace: {p}")
    assert os.environ.get("PYTHONDONTWRITEBYTECODE") or sys.dont_write_bytecode

    print(
        f"[PROVED] D_9(1) not in Z | I_KG94(z) mod P = {delta_checks['I_KG94_mod_P']} "
        f"!= forbidden {delta_checks['forbidden_residue_mod_P']} "
        f"| I_KG94(z) mod Q = {rust_out['I_KG94_mod_Q']} "
        f"| full_eval={rust_out['full_eval_elapsed_sec']}s | total={total_sec}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
