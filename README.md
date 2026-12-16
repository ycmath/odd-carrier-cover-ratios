# CAR-O03 Release 21: Non-Integrality of Odd Flat Carrier Cover Ratios

**Author:** Won Chul Yang — Independent Researcher ([wcy0969@gmail.com](mailto:wcy0969@gmail.com), ORCID: [`0009-0004-6447-2688`](https://orcid.org/0009-0004-6447-2688))
**Version:** `1.0.1` (`2026-12-16`) — surgical erratum superseding `v1.0.0` (`2026-12-14`, Zenodo Version DOI [`10.5281/zenodo.25221840`](https://doi.org/10.5281/zenodo.25221840); Concept DOI [`10.5281/zenodo.25221839`](https://doi.org/10.5281/zenodo.25221839)); see [`ERRATUM_v1_0_1.md`](ERRATUM_v1_0_1.md).
**Repository:** [`ycmath/odd-carrier-cover-ratios`](https://github.com/ycmath/odd-carrier-cover-ratios)
**Continuation of:** Release 20 ([`odd-carrier-all-strata-assembly`](https://github.com/ycmath/odd-carrier-all-strata-assembly/tree/0bea9a9), commit `0bea9a9`, expanded Section-6 edition: DOI pending Zenodo mint; prior v1.0.0 R-#15 snapshot archived at version DOI [`10.5281/zenodo.25179277`](https://doi.org/10.5281/zenodo.25179277), concept DOI [`10.5281/zenodo.25179276`](https://doi.org/10.5281/zenodo.25179276)) within the Dual-Rail Carrier Program (`R-#13` [`10.5281/zenodo.21887403`](https://doi.org/10.5281/zenodo.21887403), `R-#14` [`10.5281/zenodo.22069704`](https://doi.org/10.5281/zenodo.22069704)).

---

## Mathematical Overview

On the odd flat carrier $M_k$ ($|M_k| = 2k + 3$, $2k + 1$ atoms), coordinates $(n, k)$ correspond to the set $O_{k,n}$ of constant-free $n$-ary operations preserving the base relation, whose exact cardinality factors as $|O_{k,n}| = F(k, n)\, Z_{\mathrm{Cover}_n}(w)$ with block weight

$$A(k, m) = \prod_{b=1}^{\min(k, m)} (2b + 1)^{S(m, b)\, 2^{m - b}}, \qquad e_{(k)} = A(k, n - 1).$$

Keeping all counting quantities strictly distinct—signature-layer count $|L(n, k)| = e_{(k)}^{n - 1}(e_{(k)} + 2n)$, fiber numerator $\mathrm{fiber}_n(k)$, clone cardinality $|O_{k,n}|$, full modulus $M(n, k) = e_{(k)} + 2n$, and reduced odd coprime modulus $M'(n, k) = M(n, k) / \gcd(M(n, k), 2n)$—the diffuse cover-ratio non-integrality problem (`CAR-O03`) asks whether

$$D_n(k) = \frac{\mathrm{fiber}_n(k)}{|L(n, k)|} \notin \mathbb{Z} \quad \Longleftrightarrow \quad M'(n, k) \nmid \Delta(n, k) \qquad (\forall\, n \ge 4,\ k \ge 1),$$

where $\Delta(n, k) = d_{\mathrm{inact}}(n, k) - d_{\mathrm{act}}(n, k)$.

### Verified Closures & Structural Results in Release 21

1. **Exact Baselines (`n = 4..8`, all `k >= 1`, `25/25` pairs):** Recomputed independently across all `25` pairs $(n, k)$ ($4 \le n \le 8$, $1 \le k \le n - 1$), including exact `Cover_8[diffuse]` `224`-term polynomial evaluation (`k = 1..7`) and universal dyadic laws (`mod 4` for `n >= 4, k >= 1`; `mod 16` for `n >= 4, k = 1`).
2. **Complete `n = 9` Closure (`D_9(k) ∉ ℤ` for all `k >= 1`, sealing all `4 <= n <= 9`):**
   - `D_9(2) ∉ ℤ`: Proved via `5`-adic EKR Quotient-Modulo-$T$ over $T_1 = 5^{30100}$ (`+9` bits) and $T_2 = 5^{30110}$ (`+34` bits, $q_0 \bmod (10^9 + 7) = 905402134$), using tightened upper bound $U_{\mathrm{tight}}(9, 2)$ (`88,951` bits) and `M'(9, 2) = 3^{126} \cdot 5^{8128} + 2` (`19,073` bits).
   - `D_9(4..8) ∉ ℤ` replayed (`k = 3` inherited from Release 20).
   - `D_9(1) ∉ ℤ`: Pocklington primality of $P = M'(9, 1) = 3^{126} + 2$ (`witness = 14`), exact `r_2 >= 1` and `r_2 = 0` (`tau = 1, 2, 3`, `b_3 = 2`) closures mod $P$, and full `4+5` bipartite Rust scalar evaluation of $I_{\mathrm{KG}(9,4)}(z)$ across `385,546,051` $S_5 \times S_4$ Burnside orbits simultaneously mod $P$ and Mersenne prime $Q = 2^{61} - 1$, proving $\widetilde{\Delta}(9, 1) \not\equiv 0 \pmod P$ and resolving the earliest open pair from Release 20.
3. **`n = 10` Closure for all `k >= 3` (`D_{10}(k) ∉ ℤ`):**
   - `D_{10}(3) ∉ ℤ`: Repaired `r_2 = 1` COLEX evaluation (`8,944` unique keys) and composite dual-modulus CRT over $T_1 = a_8^9 a_7^{21}$ (`q_0 mod (10^9+7) = 277836500`, `+188` loose / `+562` tight bits) and $T_2 = a_8^9 a_7^{21} a_5$ (`q_0 mod (10^9+7) = 475963253`, `+771` loose / `+1,145` tight bits).
   - `D_{10}(k) ∉ ℤ` for all `k >= 4` (including stabilized `k >= 9`): Even-`n` middle-layer `(2 a_5 - 1)` folding (`T = a_8^9` for `k = 4`, `T = a_8^8` vs `a_8^8 a_7` for `k = 5..9`, margins `+7,251` to `+167,557` bits).
4. **`n = 11` Closure for all `k >= 5` (`D_{11}(k) ∉ ℤ`):**
   - `D_{11}(5) ∉ ℤ`: Reused `6,530`-term `r_2 >= 2` profile, closed `h <= 3` `r_2 = 1` polynomial `C`, exact `h >= 4` vanishing, and trapped-Decimal dual-modulus CRT over `{3, 5, 7, 11}` (`+42,539` / `+45,032` loose bit margins, `q_0(T_1) mod (10^9+7) = 428259169`, `q_0(T_2) mod (10^9+7) = 49138609`).
   - `D_{11}(k) ∉ ℤ` for `k = 6..10` (stabilizing for all `k >= 10`): `1012` vs `385` (`627`-bit slack), `r_2 = 1` `v_5` vanishing (`add[5] = 28,615`), non-materializing `u_9` prime-power folding, and triple-modulus CRT (`+93,969` to `+537,829` bits).
5. **Stabilized `n = 12` Closure for all `k >= 11` (`D_{12}(k) ∉ ℤ` — Re-Certified in `v1.0.1`):**
   - Two-sided quotient identity $(8 - E) S = (64 - E^2) q$ where $E = A(11, 11)/3$ and $M'(12, 11) = E + 8$, evaluated by a zero-crate 3-prime 62-bit Montgomery NTT solver across `32,627` Burnside orbits (`103` $S_{10}$-orbits, `31,730` $S_9$-orbits, and `794` $S_8$-orbits), the exact **`1,254`-subcase** $K_7$ evaluator (`2,350,602 + 1` labelled mass, fixing `v1.0.0`'s inverted `1,059`-subcase containment test), and `71,881 / 58,270` candidate tuples under dual moduli $T_* \mid E^2$ and $T_*' \mid E^2$ with full `5`-channel consistency.
   - Certified true safety margins: **`+619,803` bits** ($T_*$) and **`+607,355` bits** ($T_*'$) on the $q$-side, and **`+22,969` bits** ($T_*$) and **`+10,521` bits** ($T_*'$) on the explicit BIG-complement tail (`(2, 11)`), satisfying the Proposition 2.7(b) signed-sum guard $64 q_{\max} + 8 |S_{\mathrm{small}}| < 2^{-1000} T$. Diagnostic truncated quotient checksums: $q_{0,\mathrm{trunc}}(T_*) \bmod (10^9+7) = 342914800$ (`+619,808`b diagnostic) and $q_{0,\mathrm{trunc}}(T_*') \bmod (10^9+7) = 960231448$ (`+607,359`b diagnostic). See [`ERRATUM_v1_0_1.md`](ERRATUM_v1_0_1.md); none of the other Release 21 computations (`n = 4..9`, `D_{10}(k >= 3)`, `D_{11}(k >= 5)`, and all `38` fixed-`k` lines) invoke the $n = 12$ $K_7$ routine, and all eight non-`n=12` frozen JSON certificates remain byte-identical to `v1.0.0`.
6. **Generalized Proth / 2-Power-Order Shifts & Structural Theorems:**
   - Expanded fixed-`k` certified lines from `23` to **`38`** across Fermat primes $\{17, 257, 65537\}$ and Proth primes (`5 * 2^{55} + 1` and `5 * 2^{127} + 1` giving the first Vandermonde `k = 2` proofs), plus an infinite Zsigmondy family for `k = 1` ($\mathrm{ord}_p(3) = 2^e \ge 16$).
   - Verified `p = 17, c = 8` full periods `(4, 4, 32, 32, 64, 64, 64)`, `p = 257` parity-dependent `A_1(t + T) \equiv (-1)^t A_1(t) \pmod{257}` flip (`k = 18, 34`), Universal Fixed-Prime Exclusion (Theorem B1: $n \ge \max((p + 1)/2, 3)$, noting degenerate $(p = 3, k = 1, n = 2)$), mod-`125` saturation, and mod-$p^2$ Burnside hyperplane/large-set reduction.

### Honest Open Remainder

- **Single pairs:** Earliest unresolved pair shifts from `(9, 1)` to **`(10, 1)`**. Open pairs: `(10, 1..2)`, `(11, 1..4)`, `(12, 1..10)`, `n >= 13`, and general `(n, k)`.
- **Fixed-`k` shift lines (`k = 18` at `p = 257`):** `k18_resolved = false` (`PARTIAL_CONDITIONAL_REDUCTION_COMPLETE`; total certified fixed-`k` lines remain `38`). At `p = 257, r = 2, t = 639`, the closed part evaluates to `132 mod 257` with `18` nonzero correction terms `H_r` unresolved.

---

## Repository Layout

```text
odd-carrier-cover-ratios/
├── .gitignore
├── .zenodo.json
├── CITATION.cff
├── ERRATUM_v1_0_1.md                        # v1.0.1 erratum notice & D_{12}(k>=11) re-certification
├── LICENSE                                  # Apache-2.0 (code & data)
├── LICENSE-text                             # CC BY 4.0 (manuscript & text)
├── README.md
├── src/
│   ├── general_car_o03_shifts.py            # n=4..8 exact, 38 fixed-k lines, Proth/Zsigmondy, B1..B4
│   ├── attack_car_o03_n9_n10.py             # D_9(2) 5-adic proof, n=9 k=4..8, n=10 k>=4
│   ├── attack_n10_k3.py                     # D_{10}(3) composite dual-modulus CRT proof
│   ├── attack_n9_k1.py                      # (9,1) closed sectors mod P=3^{126}+2 & mixed-CRT map
│   ├── attack_k13_32_and_n11.py             # D_{11}(k>=6), p=17 periods, p=257 odd-t flip
│   ├── prove_n11_k5.py                      # D_{11}(5) DecMod dual-modulus CRT proof
│   ├── attack_k18_p257.py                   # (k=18, p=257) partial conditional reduction
│   ├── solve_n9_k1_4plus5.py                # D_9(1) Rust 4+5 orchestrator & cross-checker
│   ├── kg94_4plus5.rs                       # Zero-crate 8-thread Rust 4+5 evaluator (mod P & Q)
│   ├── prove_n12_k11.py                     # D_{12}(k>=11) two-sided quotient driver
│   └── n12_k11_ntt.rs                       # Zero-crate 6-thread Rust 3-prime Montgomery NTT
├── data/
│   ├── data_manifest_sha256.json            # SHA-256 manifest over all 9 frozen certificates
│   ├── results_l1b_general.json
│   ├── results_l1b_n9.json
│   ├── results_n10_k3.json
│   ├── results_n9_k1.json
│   ├── results_k13_32_n11.json
│   ├── results_n11_k5.json
│   ├── results_k18_p257.json
│   ├── results_n9_k1_4plus5.json
│   └── results_n12_k11.json
├── verification/
│   ├── verify_release21_gate.py             # Pure-stdlib independent verifier (0 imports from src/)
│   └── test_release21_gate.py               # Standalone pytest release gate
└── paper/                                   # LaTeX manuscript & deterministic PDF build
```

---

## Verification & Hygiene Discipline

All Python scripts use **pure stdlib only** (`int`, `Fraction`, trapped `decimal.Decimal`, `math`), enforce strict **`m <= 8` non-materialization** (big-integer `A(k, m)` for `m >= 9` is never materialized anywhere), enforce the **Homonym Firewall** (explicit $D_n(k)$, aligned $(n, k) \leftrightarrow O_{k,n}$, and five distinct counting quantities), remain **LF-only (`0` CR bytes)**, and leave **zero** `__pycache__` / `.pytest_cache` / `.ruff_cache` / `target/` directories or binary executables inside the repository (Rust `.rs` engines compile strictly into `%TEMP%`).

Run the independent lint and verification gate:

```bash
ruff check --no-cache .
python -B -m pytest -p no:cacheprovider -v verification/test_release21_gate.py
```

Or run the standalone verifier directly:

```bash
python -B -X utf8 verification/verify_release21_gate.py
```

---

## Licensing

- **Code, Rust solvers, verification suite, and frozen JSON certificates (`src/`, `data/`, `verification/`):** Licensed under the **Apache License, Version 2.0** ([`LICENSE`](LICENSE)).
- **Manuscript and expository documentation (`paper/`, prose):** Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([`LICENSE-text`](LICENSE-text)).
