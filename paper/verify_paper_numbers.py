#!/usr/bin/env python3
"""Positional number, table, inequality, firewall, JSON-sync, and mutation gate."""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import math
import re
import shutil
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

PAPER_DIR = Path(__file__).resolve().parent
DATA_DIR = PAPER_DIR.parent / "data"
SRC_DIR = PAPER_DIR.parent / "src"
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"

RE_TABLE_ENV = re.compile(r"\\begin\{table\}.*?\\end\{table\}", re.S)
RE_TABULAR = re.compile(r"\\begin\{tabular\}\{[^}]*\}(.*?)\\end\{tabular\}", re.S)
RE_LABEL = re.compile(r"\\label\{(tab:[^}]+)\}")


def _extract_caption(block: str) -> str:
    """Extract balanced-brace argument of \\caption{...}."""
    idx = block.find(r"\caption{")
    if idx < 0:
        return ""
    pos = idx + len(r"\caption{")
    depth = 1
    out: list[str] = []
    while pos < len(block) and depth > 0:
        ch = block[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        out.append(ch)
        pos += 1
    return "".join(out)


def _resolve_json_path(spec: str, cache: dict[str, Any], data_dir: Path = DATA_DIR) -> Any:
    """Resolve `filename:dot.path[idx]` strictly against ../data/*.json (never returns None silently)."""
    fname, key_path = spec.split(":", 1)
    if fname not in cache:
        p = data_dir / fname
        if not p.is_file():
            raise FileNotFoundError(f"Missing required certificate file: {p}")
        cache[fname] = json.loads(p.read_text(encoding="utf-8"))
    cur: Any = cache[fname]
    for part in key_path.split("."):
        m = re.match(r"^([^\[]+)\[(-?\d+)\]$", part)
        if m:
            cur = cur[m.group(1)][int(m.group(2))]
        else:
            cur = cur[part]
    if cur is None:
        raise ValueError(f"Null value resolved for {spec}")
    return cur


def _strip_tex_num(text: str) -> str:
    return text.replace("{,}", "").replace(",", "").replace("$", "").strip()


def _json_matches(got: str, jval: Any) -> bool:
    """Compare a printed literal with a JSON scalar or a JSON list printed as a comma-separated tuple/set."""
    if isinstance(jval, list):
        printed = re.sub(r"[\s$(){}\\]", "", got)
        return printed == ",".join(str(x) for x in jval)
    return _strip_tex_num(got) == str(jval)


def _tex_int(value: int) -> str:
    """Format an integer with TeX thousands separators, e.g. 619803 -> 619{,}803."""
    return f"{value:,}".replace(",", "{,}")


def _verify_derived_checks(
    texts: dict[str, str],
    manifest: dict[str, Any],
    json_cache: dict[str, Any],
    data_dir: Path,
    errors: list[str],
) -> None:
    """Recompute printed brackets, logarithmic bounds and source digests from the certificates."""
    scale = 1 << 1024
    for fb in manifest.get("fraction_brackets", []):
        src = texts.get(fb["file"], "")
        matches = list(re.finditer(fb["regex"], src))
        if len(matches) != 1:
            errors.append(f"{fb['id']}: expected 1 bracket match in {fb['file']}, found {len(matches)}")
            continue
        p_lo, p_hi = Fraction(matches[0].group(1)), Fraction(matches[0].group(2))
        try:
            lo = Fraction(int(_resolve_json_path(fb["json_hex_lo"], json_cache, data_dir), 16), scale)
            hi = Fraction(int(_resolve_json_path(fb["json_hex_hi"], json_cache, data_dir), 16) + 1, scale)
        except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
            errors.append(f"{fb['id']}: bracket JSON check failed ({exc})")
            continue
        if not (p_lo < lo <= hi < p_hi):
            errors.append(f"{fb['id']}: printed bracket ({p_lo}, {p_hi}) does not contain [{float(lo)}, {float(hi)}]")
        dist_matches = list(re.finditer(fb["dist_regex"], src))
        if len(dist_matches) != 1:
            errors.append(f"{fb['id']}: expected 1 distance bound match in {fb['file']}, found {len(dist_matches)}")
            continue
        k_printed = int(dist_matches[0].group(1))
        min_dist = Fraction(1, 1 << k_printed)
        if not (min(p_lo, 1 - p_hi) > min_dist):
            errors.append(f"{fb['id']}: printed bracket is not at distance > 2^-{k_printed} from Z")
        elif k_printed != int(fb["min_distance_neg_log2"]):
            errors.append(
                f"{fb['id']}: printed distance exponent 2^-{k_printed} differs from expected 2^-{fb['min_distance_neg_log2']}"
            )
    for lb in manifest.get("log2_upper_bounds", []):
        src = texts.get(lb["file"], "")
        matches = list(re.finditer(lb["regex"], src))
        if len(matches) != 1:
            errors.append(f"{lb['id']}: expected 1 match in {lb['file']}, found {len(matches)}")
            continue
        bound = int(_strip_tex_num(matches[0].group(1)))
        try:
            exps = _resolve_json_path(lb["json_exponents"], json_cache, data_dir)
        except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
            errors.append(f"{lb['id']}: exponent JSON check failed ({exc})")
            continue
        log2_val = sum(int(exps[str(p)]) * math.log2(p) for p in lb["primes"])
        if not (bound - log2_val > 1.0):
            errors.append(f"{lb['id']}: log2 value {log2_val:.3f} is not safely below printed bound {bound}")
    for sc in manifest.get("source_digests", []):
        src_path = SRC_DIR / sc["source_file"]
        if not src_path.is_file():
            errors.append(f"{sc['id']}: missing source file {src_path}")
            continue
        actual = hashlib.sha256(src_path.read_bytes()).hexdigest()
        try:
            recorded = _resolve_json_path(sc["json_check"], json_cache, data_dir)
        except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
            errors.append(f"{sc['id']}: digest JSON check failed ({exc})")
            continue
        if actual != recorded:
            errors.append(f"{sc['id']}: {src_path.name} SHA-256 {actual} differs from recorded {recorded}")
        if actual not in texts.get(sc["file"], ""):
            errors.append(f"{sc['id']}: SHA-256 of {src_path.name} missing from {sc['file']}")


def _parse_tables(texts: dict[str, str]) -> dict[str, dict[str, Any]]:
    """Extract all labeled table environments and their booktabs headers/rows."""
    found: dict[str, dict[str, Any]] = {}
    for rel, src in sorted(texts.items()):
        if not rel.startswith("sections/") or not rel.endswith(".tex"):
            continue
        for tm in RE_TABLE_ENV.finditer(src):
            block = tm.group(0)
            lm = RE_LABEL.search(block)
            tab_m = RE_TABULAR.search(block)
            if not lm or not tab_m:
                raise AssertionError(f"Unlabeled or malformed table in {rel}")
            label = lm.group(1)
            if label in found:
                raise AssertionError(f"Duplicate table label {label}")
            caption = _extract_caption(block)
            body = tab_m.group(1)
            mid_pos = body.find(r"\midrule")
            top_pos = body.find(r"\toprule")
            bot_pos = body.find(r"\bottomrule")
            if top_pos < 0 or mid_pos < 0 or bot_pos < 0:
                raise AssertionError(f"Table {label} in {rel} missing booktabs rules")
            head_chunk = body[top_pos + len(r"\toprule") : mid_pos]
            data_chunk = body[mid_pos + len(r"\midrule") : bot_pos]

            def split_rows(chunk: str) -> list[list[str]]:
                rows_out: list[list[str]] = []
                for raw_row in chunk.split(r"\\"):
                    clean = raw_row.strip()
                    if not clean or clean.startswith("%"):
                        continue
                    cells = [c.strip() for c in clean.split("&")]
                    rows_out.append(cells)
                return rows_out

            found[label] = {
                "file": rel,
                "caption": caption,
                "header_rows": split_rows(head_chunk),
                "rows": split_rows(data_chunk),
            }
    return found


def _verify_data_manifest(
    json_cache: dict[str, Any],
    data_dir: Path,
    errors: list[str],
) -> list[dict[str, Any]]:
    """Verify every certificate in data_manifest_sha256.json exists with exact byte length and SHA-256."""
    try:
        d_man = _resolve_json_path("data_manifest_sha256.json:certificates", json_cache, data_dir)
    except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
        errors.append(f"Data manifest error: {exc}")
        return []
    for cert in d_man:
        fname = cert["filename"]
        p = data_dir / fname
        if not p.is_file():
            errors.append(f"Missing manifest certificate file: {p}")
            continue
        actual_bytes = p.stat().st_size
        expected_bytes = int(cert["bytes"])
        if actual_bytes != expected_bytes:
            errors.append(f"Byte size mismatch for {fname}: got {actual_bytes}, expected {expected_bytes}")
        actual_sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual_sha != cert["sha256"]:
            errors.append(f"SHA-256 mismatch for {fname}: got {actual_sha}, expected {cert['sha256']}")
    return d_man


def _verify_tables_against_json(
    parsed_tables: dict[str, dict[str, Any]],
    json_cache: dict[str, Any],
    data_dir: Path,
    errors: list[str],
    sec_a_text: str,
) -> None:
    """Cross-verify Table 2, Table 4, and Table 6 cells directly against data/*.json."""
    try:
        d_n9 = _resolve_json_path("results_l1b_n9.json:target_a_n9_k2", json_cache, data_dir)
        d_n9p = _resolve_json_path("results_l1b_n9.json:n9_prime_probes", json_cache, data_dir)
        d_n10_certs = _resolve_json_path("results_l1b_n9.json:target_b_n10.k4_to_9_certificates", json_cache, data_dir)
        d_n10_k3 = _resolve_json_path("results_n10_k3.json:proof_D10_3", json_cache, data_dir)
        d_n11_k5 = _resolve_json_path("results_n11_k5.json:proof_D11_5", json_cache, data_dir)
        d_n11_k6 = _resolve_json_path(
            "results_k13_32_n11.json:target_b_n11_k6_to_10_proofs.k6_to_10_certificates", json_cache, data_dir
        )
        d_p17 = _resolve_json_path(
            "results_k13_32_n11.json:target_a_finite_phase_criterion.core_identity_and_p17_checks.p17_c8_exact_finite_phase_certifications",
            json_cache,
            data_dir,
        )
        d_n12_g3 = _resolve_json_path("results_n12_k11.json:gate3_dual_modulus_proof", json_cache, data_dir)
        d_n12_g1a = _resolve_json_path("results_n12_k11.json:gate1a_combinatorics_and_bounds", json_cache, data_dir)
        d_man = _resolve_json_path("data_manifest_sha256.json:certificates", json_cache, data_dir)
    except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
        errors.append(f"JSON resolution error during table verification: {exc}")
        return

    # Table 2 (tab:finite-certs) mathematical & JSON bindings
    t2 = parsed_tables.get("tab:finite-certs")
    if t2 and len(t2["rows"]) == 8:
        r91, r92, r103, r104, r105, r115, r116, r12 = t2["rows"]
        if _strip_tex_num(r91[1]) != "9" or str(d_n9p["M_prime_9_1_bits"]) not in r91[2]:
            errors.append("tab:finite-certs row (9,1) mismatch against gcd=9 and M_prime_9_1_bits")
        if (
            _strip_tex_num(r92[1]) != str(d_n9["gcd_M_18"])
            or _strip_tex_num(r92[2]) != str(d_n9["M_prime_9_2_bits"])
            or str(d_n9["bit_margin_T1"]) not in r92[4]
            or str(d_n9["bit_margin_T2"]) not in r92[4]
            or str(d_n9["q0_mod_1e9p7"]) not in r92[5]
        ):
            errors.append("tab:finite-certs row (9,2) JSON mismatch")
        if (
            _strip_tex_num(r103[1]) != str(d_n10_k3["gcd_M_20"])
            or str(d_n10_k3["bit_margin_T1_over_qmax_tight"]) not in r103[4]
            or "1{,}145" not in r103[4]
            or str(d_n10_k3["q0_T1_mod_1e9p7"]) not in r103[5]
            or str(d_n10_k3["q0_T2_mod_1e9p7"]) not in r103[5]
        ):
            errors.append("tab:finite-certs row (10,3) JSON mismatch")
        c10_4 = d_n10_certs[0]
        if "7{,}251" not in r104[4] or str(c10_4["q0_mod_1e9p7"]) not in r104[5]:
            errors.append("tab:finite-certs row (10,4) JSON mismatch")
        m10_lo = min(c["bit_margin_q0_over_qmax"] for c in d_n10_certs[1:])
        m10_hi = max(c["bit_margin_q0_over_qmax"] for c in d_n10_certs[1:])
        if _strip_tex_num(r105[4]).replace("\\text{--}", "-") != f"{m10_lo}-{m10_hi}":
            errors.append("tab:finite-certs row (10,5..9) margin JSON mismatch")
        if (
            str(d_n11_k5["M_prime_11_5_bits_range"][0]) not in r115[2]
            or str(d_n11_k5["M_prime_11_5_bits_range"][1]) not in r115[2]
            or "43{,}550" not in r115[4]
            or "46{,}043" not in r115[4]
            or str(d_n11_k5["T1"]["q0_mod_1e9p7"]) not in r115[5]
            or str(d_n11_k5["T2"]["q0_mod_1e9p7"]) not in r115[5]
        ):
            errors.append("tab:finite-certs row (11,5) JSON mismatch")
        m11_lo = min(c["q0_T1_bits_lower"] - c["q_max_loose_1012_upper_bits"] for c in d_n11_k6)
        m11_hi = max(c["q0_T3_bits_lower"] - c["q_max_loose_1012_upper_bits"] for c in d_n11_k6)
        if f"{m11_lo:,}".replace(",", "{,}") not in r116[4] or f"{m11_hi:,}".replace(",", "{,}") not in r116[4]:
            errors.append("tab:finite-certs row (11,6..10) margin JSON mismatch")
        exp_m12 = (
            f"$+{_tex_int(d_n12_g1a['t_prime_true_q_margin_bits'])},\\allowbreak\\; "
            f"+{_tex_int(d_n12_g1a['t_star_true_q_margin_bits'])}$"
        )
        exp_q12 = (
            f"${d_n12_g3['T_prime_summary']['q0_trunc_mod_1e9p7']},\\allowbreak\\; "
            f"{d_n12_g3['T_star_summary']['q0_trunc_mod_1e9p7']}$ (trunc.)"
        )
        if r12[4] != exp_m12 or r12[5] != exp_q12:
            errors.append("tab:finite-certs row (12,>=11) JSON mismatch")

    # Table 4 (tab:p17-periods) tied to all 15 entries of p17_c8_exact_finite_phase_certifications
    t4 = parsed_tables.get("tab:p17-periods")
    if t4 and len(t4["rows"]) == 7:
        by_kr = {(row["k"], row["r"]): row for row in d_p17}
        for row in t4["rows"]:
            k_val = int(_strip_tex_num(row[0]))
            hm_val = int(_strip_tex_num(row[1]))
            per_val = int(_strip_tex_num(row[2]))
            r2 = by_kr.get((k_val, 2))
            r3 = by_kr.get((k_val, 3))
            if r2 is None or r3 is None:
                errors.append(f"Missing p=17 JSON row for k={k_val}")
                continue
            if hm_val != r2["h_min"] or per_val != r2["period"]:
                errors.append(f"tab:p17-periods k={k_val}: h_min/T_min mismatch against JSON")
            g_ph = math.gcd(r2["nonzero_phases_count"], r2["period"])
            num_ph = r2["nonzero_phases_count"] // g_ph
            den_ph = r2["period"] // g_ph
            exp_ph = "1" if num_ph == den_ph == 1 else f"{num_ph}/{den_ph}"
            if _strip_tex_num(row[3]) != exp_ph:
                errors.append(f"tab:p17-periods k={k_val}: active phases mismatch {row[3]} vs {exp_ph}")
            exp_d2 = f"{r2['density_num_exact']}/{r2['density_den_exact']}"
            exp_d3 = f"{r3['density_num_exact']}/{r3['density_den_exact']}"
            if _strip_tex_num(row[4]) != exp_d2 or _strip_tex_num(row[5]) != exp_d3:
                errors.append(f"tab:p17-periods k={k_val}: density mismatch")

    # Table 6 (tab:artifact-sha256) and total byte count against data_manifest_sha256.json
    total_bytes = sum(int(c["bytes"]) for c in d_man)
    total_tex = f"{total_bytes:,}".replace(",", "{,}")
    if sec_a_text and total_tex not in sec_a_text:
        errors.append(f"Missing total certificate byte count {total_tex} in sections/A_artifact_map.tex")
    for cert in d_man:
        fname = cert["filename"]
        sha = cert["sha256"]
        size_tex = f"{int(cert['bytes']):,}".replace(",", "{,}")
        if sha not in sec_a_text:
            errors.append(f"Missing SHA-256 for {fname} in sections/A_artifact_map.tex")
        if size_tex not in sec_a_text:
            errors.append(f"Missing byte size {size_tex} for {fname} in sections/A_artifact_map.tex")


def verify_all(
    texts: dict[str, str],
    manifest: dict[str, Any],
    check_data_dir: bool = True,
    data_dir: Path = DATA_DIR,
) -> list[str]:
    """Run all positional, table, inequality, rounding, firewall, and JSON checks in memory."""
    errors: list[str] = []
    json_cache: dict[str, Any] = {}

    for req in manifest["required_tex_files"]:
        if req not in texts:
            errors.append(f"Missing required TeX file: {req}")

    # 1. Positional bindings + strict ../data/*.json truth comparison
    for item in manifest["positional_bindings"]:
        rel = item["file"]
        src = texts.get(rel, "")
        matches = list(re.finditer(item["regex"], src, re.S))
        if len(matches) != 1:
            errors.append(f"{item['id']}: expected 1 match in {rel}, found {len(matches)}")
            continue
        got = matches[0].group(item["group"])
        if got != item["expected"]:
            errors.append(f"{item['id']}: got {got!r}, expected {item['expected']!r}")
        if check_data_dir and "json_check" in item:
            try:
                jval = _resolve_json_path(item["json_check"], json_cache, data_dir)
            except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
                errors.append(f"{item['id']}: JSON check failed ({exc})")
            else:
                if not _json_matches(got, jval):
                    errors.append(f"{item['id']}: JSON mismatch {got!r} vs {jval!r}")

    # 2. Verbatim inequalities & forbidden flips
    for ineq in manifest["critical_inequalities"]:
        src = texts.get(ineq["file"], "")
        if ineq["literal"] not in src:
            errors.append(f"{ineq['id']}: missing literal {ineq['literal']!r} in {ineq['file']}")
        if ineq["forbidden"] in src:
            errors.append(f"{ineq['id']}: forbidden flipped inequality {ineq['forbidden']!r}")

    # 3. Conservative rounding checks
    for rc in manifest["rounding_checks"]:
        src = texts.get(rc["file"], "")
        m = re.search(rc["regex"], src)
        if not m:
            errors.append(f"{rc['id']}: missing rounded expression in {rc['file']}")
            continue
        val_approx = float(m.group(rc["group"])) * 1e8
        if check_data_dir:
            try:
                iv = _resolve_json_path(rc["source_json"], json_cache, data_dir)
            except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
                errors.append(f"{rc['id']}: rounding JSON check failed ({exc})")
            else:
                lo, hi = float(iv[0]), float(iv[1])
                if rc["relation"] == "conservative_lower_bound_scaled_1e8":
                    if not (val_approx <= lo and lo <= hi):
                        errors.append(f"{rc['id']}: {val_approx} exceeds interval lower bound [{lo}, {hi}]")
                elif not (lo <= val_approx <= hi):
                    errors.append(f"{rc['id']}: {val_approx} outside JSON interval [{lo}, {hi}]")

    # 4. Full table registration, header+unit checks, caption checks, row/cell checks
    try:
        parsed_tables = _parse_tables(texts)
    except AssertionError as exc:
        errors.append(str(exc))
        parsed_tables = {}

    declared_ids = {t["id"] for t in manifest["tables"]}
    if set(parsed_tables.keys()) != declared_ids:
        errors.append(
            f"Table registry mismatch: parsed={sorted(parsed_tables)} vs manifest={sorted(declared_ids)}"
        )
    for t_spec in manifest["tables"]:
        tid = t_spec["id"]
        pt = parsed_tables.get(tid)
        if pt is None:
            continue
        if pt["file"] != t_spec["file"]:
            errors.append(f"{tid}: moved from {t_spec['file']} to {pt['file']}")
        for cap_frag in t_spec["caption_contains"]:
            if cap_frag not in pt["caption"]:
                errors.append(f"{tid}: missing caption fragment {cap_frag!r}")
        if pt["header_rows"] != t_spec["header_rows"]:
            errors.append(f"{tid}: header mismatch {pt['header_rows']!r} vs {t_spec['header_rows']!r}")
        if pt["rows"] != t_spec["rows"]:
            errors.append(f"{tid}: table row/cell mismatch")

    # 5. Homonym & Non-Materialization Firewall + K=18 open accuracy + index order check
    for rel, src in sorted(texts.items()):
        if not rel.endswith(".tex"):
            continue
        if re.search(r"(?<![A-Za-z\\])D_(?:[nk]|\d+|\{(?:[nk]|\d+)\})\s*(?!\()", src):
            errors.append(f"Bare D_n without explicit (k) argument in {rel}")
        if re.search(r"O_\{(?:n,k|12,k|k,n\s*\+?\s*0\s*reversed)\}|O_\{n,\s*k\}", src):
            errors.append(f"Reversed clone index O_{{n,k}} in {rel}")
        for sent in re.split(r"(?<=[.!?])\s+", src):
            low = sent.lower()
            if "materializ" in low and ("a(k,m)" in low or "a(11," in low or "a(5," in low or "a(3," in low):
                if not any(neg in low for neg in ("without", "never", "avoid", "non-materializ")):
                    errors.append(f"Unsafe materialization phrasing in {rel}: {sent[:120]}")

    if check_data_dir:
        _verify_derived_checks(texts, manifest, json_cache, data_dir, errors)
        _verify_data_manifest(json_cache, data_dir, errors)
        try:
            k18_resolved = _resolve_json_path("results_k18_p257.json:k18_resolved", json_cache, data_dir)
            if k18_resolved is not False:
                errors.append(f"Expected k18_resolved == False, got {k18_resolved!r}")
        except (FileNotFoundError, KeyError, IndexError, TypeError, ValueError) as exc:
            errors.append(f"Missing or malformed results_k18_p257.json: {exc}")

        sec_a = texts.get("sections/A_artifact_map.tex", "")
        _verify_tables_against_json(parsed_tables, json_cache, data_dir, errors, sec_a)

    return errors


def load_texts(manifest: dict[str, Any]) -> dict[str, str]:
    """Load all TeX files inside paper/ into memory."""
    texts: dict[str, str] = {}
    for p in sorted(PAPER_DIR.rglob("*.tex")):
        rel = p.relative_to(PAPER_DIR).as_posix()
        texts[rel] = p.read_text(encoding="utf-8")
    for req in manifest["required_tex_files"]:
        if req not in texts:
            raise FileNotFoundError(f"Missing required TeX file: {req}")
    return texts


def run_mutation_suite(orig_texts: dict[str, str], manifest: dict[str, Any]) -> int:
    """Apply the in-memory mutations plus 2 data-dir filesystem guards; assert every one fails."""
    mutations: list[tuple[str, str, str, str]] = [
        (
            "cell-swap",
            "sections/04_vandermonde_shifts_and_infinite_families.tex",
            "$15/16$ & $15/4624$",
            "$31/32$ & $15/4624$",
        ),
        (
            "row-swap",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "$(9, 2)$ & $9$ & $19{,}073$ & $5^{30100},\\allowbreak\\; 5^{30110}$ & $+9,\\; +34$ & $905402134$ ($T_2$) \\\\\n$(10, 3)$ & $5$ & $619{,}696$ & $a_8^9 a_7^{21},\\allowbreak\\; a_8^9 a_7^{21} a_5$ & $+562,\\allowbreak\\; +1{,}145$ & $277836500,\\allowbreak\\; 475963253$ \\\\",
            "$(10, 3)$ & $5$ & $619{,}696$ & $a_8^9 a_7^{21},\\allowbreak\\; a_8^9 a_7^{21} a_5$ & $+562,\\allowbreak\\; +1{,}145$ & $277836500,\\allowbreak\\; 475963253$ \\\\\n$(9, 2)$ & $9$ & $19{,}073$ & $5^{30100},\\allowbreak\\; 5^{30110}$ & $+9,\\; +34$ & $905402134$ ($T_2$) \\\\",
        ),
        (
            "header-swap",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "Modulus $T$ & Margin (bits)",
            "Margin (bits) & Modulus $T$",
        ),
        (
            "unit-change",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "Margin (bits)",
            "Margin (digits)",
        ),
        (
            "prose-unit-swap",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "a $5{,}742$-digit ($19{,}073$-bit) integer",
            "a $5{,}742$-digit ($19{,}073$-digit) integer",
        ),
        (
            "inequality-flip",
            "sections/01_introduction.tex",
            "h_{\\min}^2 < p^r",
            "h_{\\min}^2 > p^r",
        ),
        (
            "quotient-ineq-flip",
            "sections/02_cover_polynomial_and_quotient_method.tex",
            "or $q_0 > q_{\\max}$",
            "or $q_0 < q_{\\max}$",
        ),
        (
            "annotation-swap",
            "sections/04_vandermonde_shifts_and_infinite_families.tex",
            "\\label{tab:p17-periods}",
            "\\label{tab:fixed-k-lines}",
        ),
        (
            "annotation-literal-swap",
            "sections/04_vandermonde_shifts_and_infinite_families.tex",
            "yielding $38$ distinct widths in $\\{1..16390\\}$.",
            "yielding $37$ distinct widths in $\\{1..16390\\}$.",
        ),
        (
            "parameter-change",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "32{,}627",
            "32{,}628",
        ),
        (
            "abstract-width-change",
            "sections/00_title_abstract.tex",
            "$(10,k \\ge 3)$",
            "$(10,k \\ge 2)$",
        ),
        (
            "clone-index-reversal",
            "sections/01_introduction.tex",
            "|O_{k,n}| = F(k,n)\\,\\mathrm{fiber}_n(k)",
            "|O_{n,k}| = F(k,n)\\,\\mathrm{fiber}_n(k)",
        ),
        (
            "pair-label-swap",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "$756$ pairs of triples sharing an edge plus $1{,}890$ pairs intersecting in one vertex",
            "$1{,}890$ pairs of triples sharing an edge plus $756$ pairs intersecting in one vertex",
        ),
        (
            "n8-sector-perturbation",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            "16{,}775{,}500",
            "16{,}775{,}501",
        ),
        (
            "trace-seed-corruption",
            "sections/04_vandermonde_shifts_and_infinite_families.tex",
            "\\hat{a}_1 = 1",
            "\\hat{a}_1 = 3",
        ),
        (
            "fiber-to-Okn",
            "sections/01_introduction.tex",
            r"D_n(k) = \frac{\mathrm{fiber}_n(k)}{|L(n,k)|}",
            r"D_n(k) = \frac{|O_{k,n}|}{|L(n,k)|}",
        ),
        (
            "n12-tail-sign-flip",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"R_{\mathrm{trunc}} \equiv 64 q - 8 S_{\mathrm{small}} \pmod{T}",
            r"R_{\mathrm{trunc}} \equiv 64 q + 8 S_{\mathrm{small}} \pmod{T}",
        ),
        (
            "k7-subcase-revert",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"a total of $1{,}254$ subcases",
            r"a total of $1{,}059$ subcases",
        ),
        (
            "signed-sum-guard-flip",
            "sections/02_cover_polynomial_and_quotient_method.tex",
            r"c^2 q_{\max} + c\,|S_{\mathrm{small}}| < 2^{-1000}\,T",
            r"c^2 q_{\max} + c\,|S_{\mathrm{small}}| > 2^{-1000}\,T",
        ),
        (
            "fraction-bracket-shift",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"0.9069 < \mathrm{frac}(R_{\mathrm{trunc}}/T_*) < 0.9070",
            r"0.9070 < \mathrm{frac}(R_{\mathrm{trunc}}/T_*) < 0.9071",
        ),
        (
            "n12-checksum-swap",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"and residues $342914800$ and $960231448$ modulo",
            r"and residues $960231448$ and $342914800$ modulo",
        ),
        (
            "dist-2neg4-to-2neg1",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"distance greater than $2^{-4}$",
            r"distance greater than $2^{-1}$",
        ),
        (
            "thm35-k-quantifier-widen",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"For every $k \ge 11$, $D_{12}(k) = D_{12}(11) \notin \mathbb{Z}$.",
            r"For every $k \ge 10$, $D_{12}(k) = D_{12}(11) \notin \mathbb{Z}$.",
        ),
        (
            "prop27-bs-tail-negate",
            "sections/02_cover_polynomial_and_quotient_method.tex",
            r"and $B S_{\mathrm{tail}} \equiv 0 \pmod{T}$",
            r"and $B S_{\mathrm{tail}} \not\equiv 0 \pmod{T}$",
        ),
        (
            "prop27-bs-big-negate",
            "sections/02_cover_polynomial_and_quotient_method.tex",
            r"$B S_{\mathrm{big}} \equiv 0 \pmod{T}$",
            r"$B S_{\mathrm{big}} \not\equiv 0 \pmod{T}$",
        ),
        (
            "prop27-omitted-negate",
            "sections/02_cover_polynomial_and_quotient_method.tex",
            r"$(c - B) S_{\mathrm{omitted}} \equiv 0 \pmod{T}$",
            r"$(c - B) S_{\mathrm{omitted}} \not\equiv 0 \pmod{T}$",
        ),
        (
            "guard-1001-to-999",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"All four margins exceed $1{,}001$ bits",
            r"All four margins exceed $999$ bits",
        ),
        (
            "t-star-exp-corrupt",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"3^{47000000}",
            r"3^{47000001}",
        ),
        (
            "t-star-interval-corrupt",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"[176{,}723{,}233,\; 176{,}724{,}030]",
            r"[176{,}723{,}999,\; 176{,}724{,}030]",
        ),
        (
            "remark-prime-invar-corrupt",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"in the channels $p \in \{5, 7\}$",
            r"in the channels $p \in \{5, 11\}$",
        ),
        (
            "remark-prime-aff-corrupt",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"In each channel $p \in \{3, 11, 13\}$",
            r"In each channel $p \in \{3, 7, 13\}$",
        ),
        (
            "remark-s-range-corrupt",
            "sections/03_exact_arity_closures_n8_to_n12.tex",
            r"and differ for $s \in \{1, \dots, 5\}$",
            r"and differ for $s \in \{1, \dots, 4\}$",
        ),
        (
            "app-doi-corrupt",
            "sections/A_artifact_map.tex",
            r"10.5281/zenodo.25221840",
            r"10.5281/zenodo.25221841",
        ),
    ]

    for kind, rel, old, new in mutations:
        mutated = dict(orig_texts)
        if old not in mutated[rel]:
            raise RuntimeError(f"Mutation setup error ({kind}): target string not found in {rel}")
        mutated[rel] = mutated[rel].replace(old, new, 1)
        errs = verify_all(mutated, manifest, check_data_dir=True)
        if not errs:
            raise AssertionError(f"Mutation {kind!r} was NOT caught by verify_all!")
        print(f"  [MUTATION REJECTED] {kind}: {errs[0]}")

    with tempfile.TemporaryDirectory(prefix="car21_empty_data_") as empty_dir:
        errs = verify_all(orig_texts, manifest, check_data_dir=True, data_dir=Path(empty_dir))
        if not errs:
            raise AssertionError("missing-data-dir check returned zero errors!")
        print(f"  [MUTATION REJECTED] missing-json-dir: {errs[0]}")

    with tempfile.TemporaryDirectory(prefix="car21_missing_single_") as single_dir:
        tmp_data = Path(single_dir) / "data"
        shutil.copytree(DATA_DIR, tmp_data)
        (tmp_data / "results_n9_k1.json").unlink()
        errs = verify_all(orig_texts, manifest, check_data_dir=True, data_dir=tmp_data)
        if not errs:
            raise AssertionError("missing-single-json check returned zero errors!")
        print(f"  [MUTATION REJECTED] missing-single-json: {errs[0]}")
    return len(mutations) + 2


def _dump_manifest(obj: Any, indent: int = 0, key: str | None = None) -> str:
    """Serialize the manifest in its reviewed layout: scalar lists inline, table rows one per line."""
    pad = "  " * indent
    inner = "  " * (indent + 1)
    if isinstance(obj, dict):
        items = [f'{inner}{json.dumps(k)}: {_dump_manifest(v, indent + 1, k)}' for k, v in obj.items()]
        return "{\n" + ",\n".join(items) + "\n" + pad + "}"
    if isinstance(obj, list):
        if all(not isinstance(x, (dict, list)) for x in obj) and key != "required_tex_files":
            return "[" + ", ".join(json.dumps(x) for x in obj) + "]"
        if key == "header_rows":
            return "[" + ", ".join(_dump_manifest(x, indent + 1, key) for x in obj) + "]"
        items = [inner + _dump_manifest(x, indent + 1, key) for x in obj]
        return "[\n" + ",\n".join(items) + "\n" + pad + "]"
    return json.dumps(obj)


def write_manifest(texts: dict[str, str], manifest: dict[str, Any]) -> int:
    """Re-freeze positional expectations and table cells from the TeX sources and print the diff."""
    old_txt = MANIFEST_PATH.read_text(encoding="utf-8")
    new = json.loads(old_txt)
    for item in new["positional_bindings"]:
        matches = list(re.finditer(item["regex"], texts.get(item["file"], ""), re.S))
        if len(matches) != 1:
            print(f"[FAIL] {item['id']}: expected 1 match, found {len(matches)}", file=sys.stderr)
            return 1
        item["expected"] = matches[0].group(item["group"])
    parsed = _parse_tables(texts)
    for t_spec in new["tables"]:
        pt = parsed.get(t_spec["id"])
        if pt is None:
            print(f"[FAIL] table {t_spec['id']} not found", file=sys.stderr)
            return 1
        t_spec["header_rows"] = pt["header_rows"]
        t_spec["rows"] = pt["rows"]
    new_txt = _dump_manifest(new) + "\n"
    diff = list(
        difflib.unified_diff(
            old_txt.splitlines(), new_txt.splitlines(), "number_manifest.json (old)", "number_manifest.json (new)", lineterm=""
        )
    )
    print("\n".join(diff) if diff else "[INFO] number_manifest.json unchanged")
    tmp = MANIFEST_PATH.with_suffix(".json.tmp")
    tmp.write_bytes(new_txt.encode("utf-8"))
    tmp.replace(MANIFEST_PATH)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify positional numbers, tables, and inequalities.")
    parser.add_argument("--mutation-test", action="store_true", help="Run in-memory mutation test suite.")
    parser.add_argument(
        "--write-manifest",
        action="store_true",
        help="Re-freeze expected literals and table cells from the TeX sources, print the diff, then verify.",
    )
    args = parser.parse_args()

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    texts = load_texts(manifest)
    if args.write_manifest:
        rc = write_manifest(texts, manifest)
        if rc != 0:
            return rc
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    errs = verify_all(texts, manifest, check_data_dir=True)
    if errs:
        for e in errs:
            print(f"[FAIL] {e}", file=sys.stderr)
        return 1
    print(f"[PASS] Verified {len(manifest['positional_bindings'])} bindings, "
          f"{len(manifest['critical_inequalities'])} inequalities, {len(manifest['tables'])} tables.")

    if args.mutation_test:
        n_mut = run_mutation_suite(texts, manifest)
        m_cnt = re.search(r"\$(\d+)\$-mutation positional and certificate gate", texts["sections/A_artifact_map.tex"])
        if not m_cnt or int(m_cnt.group(1)) != n_mut:
            print(f"[FAIL] Appendix A mutation count differs from the {n_mut} mutations run", file=sys.stderr)
            return 1
        print(f"[PASS] All {n_mut} adversarial mutations (including missing JSON guards) rejected cleanly.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
