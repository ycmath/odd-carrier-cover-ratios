#!/usr/bin/env python3
"""Pytest release gate for CAR-O03 Release 21 (v1.0.1).

Run cleanly with zero cache directories:
    ruff check --no-cache .
    python -B -m pytest -p no:cacheprovider -v verification/test_release21_gate.py
"""

from __future__ import annotations

import ast
import os
import sys
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[1]
VERIF_DIR = ROOT / "verification"
if str(VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(VERIF_DIR))

import verify_release21_gate as v21  # noqa: E402


def test_verification_scripts_have_zero_src_imports() -> None:
    """Enforce zero imports from src/ and pure-stdlib hygiene across verification/."""
    for fn in ("verify_release21_gate.py", "test_release21_gate.py"):
        py_path = VERIF_DIR / fn
        v21.check_python_hygiene_and_non_mat(py_path, forbid_src_imports=True)
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                assert all(a.name.split(".")[0] != "src" for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert node.module.split(".")[0] != "src"


def test_zero_binaries_and_caches_in_release21() -> None:
    """Assert zero .exe/.pdb/.obj/binaries, zero .pyc, and zero cache/target dirs in workspace."""
    bad_dirs: list[str] = []
    bad_bins: list[str] = []
    binary_exts = {".exe", ".pdb", ".obj", ".dll", ".so", ".dylib", ".pyc", ".pyo"}
    for dirpath, dirnames, filenames in os.walk(ROOT):
        for d in dirnames:
            if d in ("__pycache__", ".pytest_cache", ".ruff_cache", "target"):
                bad_dirs.append(str(Path(dirpath) / d))
        dirnames[:] = sorted(d for d in dirnames if d not in (".git", "paper"))
        dp = Path(dirpath)
        for fn in filenames:
            fp = dp / fn
            if fp.suffix.lower() in binary_exts:
                bad_bins.append(fp.relative_to(ROOT).as_posix())
    assert bad_dirs == [], f"Forbidden cache/target dirs: {bad_dirs}"
    assert bad_bins == [], f"Forbidden binaries/bytecode: {bad_bins}"


def test_data_manifest_hygiene_and_homonym_firewall() -> None:
    """Verify data_manifest_sha256.json, 9 frozen JSONs, AST m<=8, Homonym Firewall & metadata."""
    res = v21.verify_data_manifest_and_hygiene()
    assert res["src_files_audited"] == 11
    assert res["data_certificates_verified"] == 9
    assert res["cr_files"] == 0
    assert res["binaries_and_caches"] == 0


def test_n4_to_8_exact_baselines_25_of_25() -> None:
    """Verify all 25/25 exact pairs (n=4..8, k=1..n-1), Cover_8[diffuse], and mod-4/mod-16 laws."""
    res = v21.verify_n4_to_8_baselines()
    assert res["exact_n4_to_8_pairs"] == 25
    assert res["n6_last6"] == ["677028", "404823", "594331", "503744", "311820"]
    assert res["n7_last6"] == ["165918", "062918", "073468", "354003", "047176", "056652"]


def test_n9_k2_to_8_and_n10_ge4() -> None:
    """Verify D_9(2) 5-adic CRT, n=9 (k=4..8) & (9,3) checks, and n=10 (k>=4) without m>=9 mat."""
    res = v21.verify_n9_k2_to_8_and_n10_ge4()
    assert res["n9_k2_q0_mod_1e9p7"] == 905402134
    assert res["n10_k4_to_9_margins"] == [7251, 91911, 160402, 167263, 167553, 167557]


def test_n9_k1_pocklington_and_4plus5_rust() -> None:
    """Verify D_9(1) Pocklington P=3^{126}+2, Q=2^{61}-1, and live %TEMP%\\kg94_4plus5.exe gates."""
    res = v21.verify_n9_k1_and_4plus5_rust()
    assert res["D_9_1_not_in_Z"] is True
    assert res["rust_gates_replayed"] == ["selftest", "gate1", "gate2"]


def test_n10_k3_repaired_dual_modulus() -> None:
    """Verify repaired D_{10}(3) (8944 r2_eq1 keys, q0_T1=277836500, q0_T2=475963253)."""
    res = v21.verify_n10_k3()
    assert res["unique_keys_r2_eq1"] == 8944
    assert res["q0_T1_mod_1e9p7"] == 277836500
    assert res["q0_T2_mod_1e9p7"] == 475963253


def test_n11_k5_and_k6_to_10() -> None:
    """Verify D_{11}(5) DecMod CRT and D_{11}(k=6..10) non-materializing triple-modulus proofs."""
    res = v21.verify_n11_k5_and_k6_to_10()
    assert res["n11_k5_q0_T1_mod_1e9p7"] == 428259169
    assert res["n11_k5_q0_T2_mod_1e9p7"] == 49138609
    assert len(res["n11_k6_to_10_T1_margins"]) == 5
    assert all(m > 90_000 for m in res["n11_k6_to_10_T1_margins"])
    assert res["decmod_no_a19_prod"] is True


def test_n12_k11_and_ntt_rust() -> None:
    """Verify v1.0.1 D_{12}(k>=11) 1,254-subcase dual-modulus T_*/T_*' proof, erratum cross-checks, and live NTT."""
    res = v21.verify_n12_k11_and_ntt_rust()
    assert res["proven"] is True
    assert res["k7_subcases"] == 1_254
    assert res["k7_labelled_mass"] == [2_350_602, 1]
    assert res["T_star_q0_mod_1e9p7"] == 342_914_800
    assert res["T_prime_q0_mod_1e9p7"] == 960_231_448
    assert res["T_star_margin"] == 619_808
    assert res["T_prime_margin"] == 607_359
    assert res["T_star_true_q_margin"] == 619_803
    assert res["T_prime_true_q_margin"] == 607_355
    assert res["T_star_tail_margin"] == 22_969
    assert res["T_prime_tail_margin"] == 10_521
    assert res["ground_set_k7_mod_p61_match"] is True
    assert res["ground_set_s1_to_5_unpruned_match"] is True
    assert res["noncancellation_affected_primes"] == [3, 11, 13]
    assert res["noncancellation_invariant_primes"] == [5, 7]
    assert res["n11_k5_containment_clearance"] is True
    assert res["n11_both_impls_containment_clearance"] is True
    assert res["gate3_mutations_rejected"] == 4
    assert res["rust_replayed"] == ["mul_105k_limbs", "barrett_check", "orbits_check"]


def test_general_shifts_b1_p17_p257_and_k18() -> None:
    """Verify 38 fixed-k lines, p=17 periods, p=257 A_1 flip, honest k=18 status & B1."""
    res = v21.verify_general_shifts_b1_p17_p257_and_k18()
    assert res["certified_k_count"] == 38
    assert res["p17_periods"] == [4, 4, 32, 32, 64, 64, 64]
    assert res["k18_resolved"] is False
    assert res["b1_verified_primes_le_97"] is True
