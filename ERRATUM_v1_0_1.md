# Erratum Notice — CAR-O03 Release 21 `v1.0.1`

**Author:** Won Chul Yang — Independent Researcher ([wcy0969@gmail.com](mailto:wcy0969@gmail.com), ORCID: [`0009-0004-6447-2688`](https://orcid.org/0009-0004-6447-2688))
**Erratum Release:** `v1.0.1` (`2026-12-16`)
**Supersedes:** Release 21 `v1.0.0` (`2026-12-14`, Zenodo Version DOI: [`10.5281/zenodo.25221840`](https://doi.org/10.5281/zenodo.25221840); Zenodo Concept DOI: [`10.5281/zenodo.25221839`](https://doi.org/10.5281/zenodo.25221839))
**Repository:** [`ycmath/odd-carrier-cover-ratios`](https://github.com/ycmath/odd-carrier-cover-ratios)

---

## 1. Executive Summary

Release 21 `v1.0.1` is a **surgical scientific erratum release** correcting an inverted set-containment test in the $K_7$ subcase evaluator of the stabilized $n = 12$ solver (`src/n12_k11_ntt.rs`) and tightening the accompanying driver (`src/prove_n12_k11.py`), frozen certificate (`data/results_n12_k11.json`), and standalone verification gate (`verification/verify_release21_gate.py`, `verification/test_release21_gate.py`).

- **Main Theorem Status:** The stabilized non-integrality result **$D_{12}(k) \notin \mathbb{Z}$ for all $k \ge 11$** ($\mathcal{O}_{k,12}$) **remains proved** and is **fully re-certified** in `v1.0.1` under both nested moduli $T_*$ and $T_*'$ with exact $5$-channel dual-modulus consistency and governing lower-modulus safety margins of **`+10,521` bits** (tail) and **`+607,355` bits** ($q$-side).
- **Exact Scope:** Release 21 `v1.0.1` keeps the exact theorem scope of Release 21 `v1.0.0` ($n = 4..9$ all $k \ge 1$, $D_{10}(k)$ for $k \ge 3$, $D_{11}(k)$ for $k \ge 5$, $D_{12}(k)$ for $k \ge 11$, and $38$ certified fixed-$k$ shift lines).
- **Zero Collateral Impact:** Programmatic source-level and mathematical audit confirms that **none of the other Release 21 computations** — specifically $n = 4..9$ (all $k \ge 1$), $D_{10}(k)$ for $k \ge 3$, $D_{11}(k)$ for $k \ge 5$ (covering both `src/prove_n11_k5.py` and `src/attack_k13_32_and_n11.py`), and all $38$ fixed-$k$ shift lines — invoke the $n = 12$ $K_7$ routine, and the other `8` frozen JSON certificates in `data/` remain **byte-for-byte identical** to `v1.0.0`.

---

## 2. Exact Defect in `v1.0.0` (`src/n12_k11_ntt.rs`)

At $n = 12, r = 3$, let $F_2 = \{\{0, 1\}, \{0, 2\}, \{0, 3\}\}$, $W = \{4, \dots, 10\}$ carrying $H = K_7$, and isolated vertex $11$. Each $K_6$ clique $C_6(a) = W \setminus \{a\}$ corresponds by complementation in $[12] \setminus \{0\}$ to the outer $5$-set $S_5(a) = \{1, 2, 3, 11, a\}$. In Case 2 ($Y_7 = \emptyset$), choosing $s = |Y_6| \in \{0..7\}$ outer $5$-sets indexed by $A \subset W$ ($|A| = s$, $V = W \setminus A$, $v = 7 - s$):

- An inner $4$-set $\{0\} \cup C_3$ (resp. inner $5$-set $\{0\} \cup C_4$) is disjoint from some $S_5(a) \in Y_6$ if and only if $\exists\, a \in A$ with $a \notin C_3$ (resp. $a \notin C_4$), i.e., **$A \not\subseteq C$** (`(c & a_mask) != a_mask`), yielding exact covered counts $d_3 = |\mathcal{D}_3| = 35 - \binom{v}{4}$ and $d_4 = |\mathcal{D}_4| = 35 - \binom{v}{3}$.
- An outer $6$-set $\{1, 2, 3, 11\} \cup (W \setminus C_5)$ is uncovered by $Y_6$ if and only if **$A \subseteq C_5$**, i.e., $W \setminus C_5 \in E(K_v)$ on $V$, giving $\binom{v}{2}$ optional $5$-cliques and $g_v$ unlabeled $S_v$ graph orbits.

In Release 21 `v1.0.0`, `compute_k7_shared_poly` (`src/n12_k11_ntt.rs`, lines `2130-2157`) inverted this containment test to `(c & v_mask) != c` ($C \not\subseteq V$) and enumerated $5$-subsets inside $V$ rather than containing $A$:

| $s = \|Y_6\|$ | $v = 7 - s$ | Exact $d_3 / d_4$ | `v1.0.0` $d_3 / d_4$ | Exact $\mathrm{rem}_{K_5}$ / `v1.0.0` | Exact Orbits $g_v$ / `v1.0.0` | Coincides? |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `7` | `0 / 0` | `0 / 0` | `21 / 21` | `1044 / 1044` | Yes |
| `1` | `6` | `20 / 15` | `15 / 20` | `15 / 6` | `156 / 7` | **No** |
| `2` | `5` | `30 / 25` | `25 / 30` | `10 / 1` | `34 / 2` | **No** |
| `3` | `4` | `34 / 31` | `31 / 34` | `6 / 0` | `11 / 1` | **No** |
| `4` | `3` | `35 / 34` | `34 / 35` | `3 / 0` | `4 / 1` | **No** |
| `5` | `2` | `35 / 35` | `35 / 35` | `1 / 0` | `2 / 1` | **No** |
| `6` | `1` | `35 / 35` | `35 / 35` | `0 / 0` | `1 / 1` | Yes |
| `7` | `0` | `35 / 35` | `35 / 35` | `0 / 0` | `1 / 1` | Yes |

- **Subcase & Labelled-Mass Discrepancy:** Adding Case 1 ($Y_7 = \{K_7\}$) gives **`1,254`** exact subcases (labelled mass $\sum_{s=0}^7 \binom{7}{s} 2^{\binom{7-s}{2}} + 1 = \mathbf{2{,}350{,}602 + 1}$) versus `v1.0.0`'s inverted **`1,059`** subcases (labelled mass `2,097,741 + 1`), disagreeing strictly on **$s \in \{1, 2, 3, 4, 5\}$** (coinciding at $s \in \{0, 6, 7\}$). In `v1.0.0`, `src/prove_n12_k11.py` and `verification/verify_release21_gate.py` tested only the weak upper bound `k7_subcases <= 1_254`, which masked `1,059`.
- **Exact Non-Cancellation Proof Across Prime Channels:** At $k = 11$, the inverted $s = 1$ branch uniquely admitted $e_8 = 15$ ($Z = U = \emptyset$, all $20$ remaining inner $4$-sets chosen), creating the strict unique minimum-valuation error monomial
  $$-7 h_m \cdot 12 \binom{11}{3}\, w_2^3 a_3^{27} w_3^{28 - m} a_{10}^8 a_9^m a_4^{130} w_4^{20} a_5^{310} w_5 a_6^{462} a_7^{19} a_8^{15} \qquad (h_{21} = 8,\; h_{22} = 56),$$
  whereas the exact branch enforces $e_8 \ge 20$. Accounting for $v_{11}(w_2^3) = 3$ (all other $v_p(w_m) = 0$ for $m \in \{2..8\}$, $p \in \{3, 5, 7, 11, 13\}$) and verifying exhaustively over all `922` differing monomials of $P_{\mathrm{corr}} - P_{\mathrm{v1.0.0}}$ (every non-leading difference exceeds the leader by at least $v_8 - 5 v_7 - 15 v_6 - 15 v_5 = 17{,}171;\; 5{,}135;\; 839 > 0$):
  - Class $(3, 21)$: $(v_3, v_{11}, v_{13}) = (46{,}991{,}677;\; 13{,}372{,}750;\; 3{,}383{,}604) < (47{,}000{,}000;\; 13{,}450{,}000;\; 3{,}409{,}000)$ — corrupts **$p \in \{3, 11, 13\}$** under both $T_*$ and $T_*'$.
  - Class $(3, 22)$: $(v_3, v_{11}, v_{13}) = (47{,}491{,}061;\; 13{,}483{,}966;\; 3{,}404{,}772)$ — corrupts **$p = 13$** under both $T_*$ and $T_*'$.
  - Channels **$p \in \{5, 7\}$** vanish identically across all differing monomials ($v_5 \ge 2{,}578{,}334 > 2{,}229{,}000$ and $v_7 \ge 14{,}539{,}940 > 13{,}504{,}000$), leaving $p \in \{5, 7\}$ **bit-for-bit unchanged**. Because $5^{2229000} \cdot 7^{13504000}$ has exact bit-length `43,086,099` ($\log_2(5^{2229000} \cdot 7^{13504000}) = 43{,}086{,}098.591\ldots < 43{,}086{,}100 \ll 176.1\text{M}$ bits), `v1.0.0`'s original $D_{12}(k \ge 11)$ certificate was voided and is replaced in `v1.0.1`.

---

## 3. Exact Corrected `v1.0.1` Re-Certification of $D_{12}(k \ge 11)$

Replacing `compute_k7_shared_poly` in `src/n12_k11_ntt.rs` with the exact `1,254`-subcase routine (cross-checked against literal full-ground-set enumeration on $[12]$ modulo $2^{61} - 1$ for both the bounded `e_8 <= 15` sector across $s \in \{0..7\}$ and unpruned fixed-$s$ comparisons across all affected $s \in \{1..5\}$), enforcing exact `k7_subcases == 1_254` and labelled mass `2,350,602 + 1`, and executing an end-to-end replay directly from the shipped `src/n12_k11_ntt.rs` (SHA-256 `2b372dcbb613769f8b068fa77ce365bc99c745860d72603b11e601ea148c31ec`) via `src/prove_n12_k11.py` to generate `data/results_n12_k11.json` (`14,924` bytes, SHA-256 `d7f4cf5c884cf310e076b16523004a3599000c2cf07034695c3294ddf10be5d6`) under the identical dual moduli $T_* = 3^{47000000} 5^{2229000} 7^{13504000} 11^{13450000} 13^{3409000}$ and $T_*' = 3^{46998000} 5^{2228500} 7^{13503000} 11^{13449000} 13^{3408500}$ yields:

- **Orbit & Tuples Invariants:** `32,627` Burnside orbits (`103` $S_{10}$, `31,730` $S_9$, `794` $S_8$), `2` $K_7$ orbits, **`1,254`** $K_7$ subcases (`1,674` distinct class-indexed $(r, m, e_8, e_7, z)$ tuples summed over classes, previously `1,577`), `71,881 / 58,270` candidate tuples, `10` BIG classes, `14` RED classes, `67` omitted classes, and `99` small classes (dominant small class `(2, 11)` maximized over the explicit complement of the `10` BIG classes: `max_small_b_upper_bits = 176,700,253`, $8 |S_{\mathrm{small}}| \le 2^{176700264}$).
- **Exact Bit-for-Bit Channel Invariance & Corrections (`T_*` / `T_*'`):**
  - `e_s_red_ck` is **bit-for-bit identical** to `v1.0.0` across all `5` prime channels ($p \in \{3, 5, 7, 11, 13\}$) for both $T_*$ and $T_*'$.
  - `s_big_ck` is **bit-for-bit identical** to `v1.0.0` on $p = 5$ (`T_*`: `365284352`; `T_*'`: `61239841`) and $p = 7$ (`T_*`: `391057905`; `T_*'`: `920962666`), and updates exclusively on $p = 3$ (`T_*`: `726110141 -> 285760371`; `T_*'`: `707905139 -> 10781227`), $p = 11$ (`T_*`: `930323208 -> 522745909`; `T_*'`: `821328525 -> 392735298`), and $p = 13$ (`T_*`: `104046184 -> 644078780`; `T_*'`: `757632511 -> 439831793`).
  - Exact dual-modulus channel consistency $R_{\mathrm{trunc}}(T_*) \equiv R_{\mathrm{trunc}}(T_*') \pmod{p^{e'_p}}$ and $q_{0,\mathrm{trunc}}(T_*) \equiv q_{0,\mathrm{trunc}}(T_*') \pmod{p^{e'_p}}$ holds across all `5` prime channels.

| Quantity | `T_*` (`v1.0.1` Corrected) | `T_*'` (`v1.0.1` Corrected) | `v1.0.0` (Superseded) |
| :--- | :--- | :--- | :--- |
| $R_{\mathrm{trunc}} \bmod (10^9 + 7)$ | `355472420` | `520756593` | `944168734` / `493242653` |
| $q_{0,\mathrm{trunc}} \bmod (10^9 + 7)$ (diagnostic) | **`342914800`** | **`960231448`** | `922728589` / `147301537` |
| $\mathrm{frac}(R_{\mathrm{trunc}} / T)$ top 64 bits | `0xe830d6d8b9269d96` ($\approx 0.9070$) | `0x7cf232ae30c1053a` ($\approx 0.4881$) | `0x873dde1d...` / `0xffd6722b...` |
| $\mathrm{frac}(q_{0,\mathrm{trunc}} / T)$ top 64 bits | `0x8fa0c35b62e49a76` ($\approx 0.5610$) | `0x51f3c8cab8c30414` ($\approx 0.3201$) | `0x3e1cf778...` / `0x53ff59c8...` |
| True $q$-side margin ($\log_2 T_{\mathrm{lo}} - (\log_2 q_{\max} + 6)$) | **`+619,803` bits** | **`+607,355` bits** | `+619,803` / `+607,355` |
| True tail margin ($\log_2 T_{\mathrm{lo}} - \log_2(8|S_{\mathrm{small}}|)$) | **`+22,969` bits** | **`+10,521` bits** | `+22,969` / `+10,521` |
| Diagnostic $q_{0,\mathrm{trunc}}$ margin over $q_{\max,\mathrm{loose}}$ | `+619,808` bits | `+607,359` bits | `+619,806` / `+607,359` |
| Distance of $\mathrm{frac}(R_{\mathrm{trunc}} / T)$ from $\mathbb{Z}$ | $\ge 2^{-4}$ (`> 2^{-1000}`) | $\ge 2^{-2}$ (`> 2^{-1000}`) | `> 2^{-1000}` |

---

## 4. Proposition 2.7(b) Signed-Tail Guard Clarification

In the shifted-fraction exclusion criterion (**Proposition 2.7(b)** of the accompanying manuscript: $R_{\mathrm{trunc}} \equiv c^2 q - c S_{\mathrm{small}} \pmod{T}$ for any putative integral quotient $q \in [1, q_{\max}]$, here $c = 8$ so $R_{\mathrm{trunc}} \equiv 64 q - 8 S_{\mathrm{small}} \pmod{T}$), the triangle-inequality exclusion hypothesis for $\varepsilon = 2^{-1000}$ is the **signed-sum bound**
$$c^2 q_{\max} + c |S_{\mathrm{small}}| < 2^{-1000} T.$$
For odd $T$ (automatic here since $T \mid E^2$ and $E$ is odd), this is strictly implied whenever each term individually satisfies $c^2 q_{\max} \le 2^{-1001} T$ and $c |S_{\mathrm{small}}| \le 2^{-1001} T$ (strictness holds automatically because the left-hand sides are integers). Requiring only $< 2^{-1000} T$ per term would be insufficient in general when $S_{\mathrm{small}} < 0$, since $c^2 q - c S_{\mathrm{small}}$ can reach $2^{-999} T$. All Release 21 code and verification gates enforce integer bit-margins $\ge 1{,}001$ per term, and the actual lower-modulus margins at $(12, \ge 11)$ are `+607,355` bits ($q$-side) and `+10,521` bits (tail), exceeding `1,001` bits by more than `9,500` bits.

Note also that when $S_{\mathrm{small}} \ne 0$, $q_{0,\mathrm{trunc}} = (c^2)^{-1} R_{\mathrm{trunc}} \bmod T$ is reported strictly as a diagnostic checksum (reducing to $q_0$ of Proposition 2.7(a) when $S_{\mathrm{small}} = 0$); the non-integrality proof relies solely on certifying $\mathrm{frac}(R_{\mathrm{trunc}} / T) \in (2^{-1000}, 1 - 2^{-1000})$ together with the true $q$-side and tail safety margins.

---

## 5. Programmatic Clearance of the Other Release 21 Computations

An exhaustive static and structural audit across every source file in `src/` and `verification/` (enforced continuously by `verification/verify_release21_gate.py`) confirms that the containment-inversion defect occurred **exclusively** in `src/n12_k11_ntt.rs` (`compute_k7_shared_poly`), and that none of the other Release 21 computations invoke that routine:

1. **Exact Baselines ($n = 4..8$, all $k \ge 1$, `25/25` pairs) & Complete $n = 9$ Closure ($D_9(k) \notin \mathbb{Z}$ for all $k \ge 1$):** Do not invoke the $n = 12$ $K_7$ routine; `data/results_l1b_general.json`, `data/results_l1b_n9.json`, `data/results_n9_k1.json`, and `data/results_n9_k1_4plus5.json` are byte-identical to `v1.0.0`.
2. **$n = 10$ Closure ($D_{10}(k) \notin \mathbb{Z}$ for all $k \ge 3$):** Does not invoke the $n = 12$ $K_7$ routine; `data/results_n10_k3.json` and `data/results_l1b_n9.json` are byte-identical to `v1.0.0`.
3. **$n = 11$ Closure ($D_{11}(k) \notin \mathbb{Z}$ for all $k \ge 5$):** Does not invoke the $n = 12$ $K_7$ routine. In **both** `src/prove_n11_k5.py` ($k = 5$) and `src/attack_k13_32_and_n11.py` (`build_n11_r2_ge2_profile`, $k = 6..10$ stabilized), $r_2 = 2$ enumeration is restricted strictly to `b3_tot >= 15` (`orbs8_le13 = generate_graph_orbits(8, max_edges=13)`, so no $K_6$, $K_7$, or $K_8$ appears in the enumerated sector; $K_8$ and $K_7 + d$ lie in the omitted sector annihilated purely by valuation $8 v_9 + 14 v_8 \ge e_p$), and the $r_2 = 3, b_3 = 0$ shortcut uses the exact non-inverted containment direction `(x & v6)` for `fb4 == 1` and direct bitmask tests for `fb4 >= 2`. Both `data/results_n11_k5.json` and `data/results_k13_32_n11.json` are byte-identical to `v1.0.0`.
4. **Fixed-$k$ Vandermonde / Proth / Zsigmondy Shift Lines (`38` certified widths) & `k = 18` at `p = 257`:** Do not invoke the $n = 12$ $K_7$ routine; `data/results_l1b_general.json`, `data/results_k13_32_n11.json`, and `data/results_k18_p257.json` are byte-identical to `v1.0.0`.
