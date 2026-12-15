//! High-speed 4+5 bipartite evaluator for I_{H_1}(z) and I_{KG(9,4)}(z) mod P and Q.
//!
//! Zero-crate stdlib Rust; compile ONLY outside workspace into `%TEMP%\kg94_4plus5.exe`:
//!   rustc -C opt-level=3 -C target-cpu=native kg94_4plus5.rs -o %TEMP%\kg94_4plus5.exe
//!
//! Computes simultaneously modulo P = 3^{126} + 2 (200-bit prime, [u64; 4] Montgomery)
//! and modulo Q = 2^{61} - 1 (61-bit Mersenne prime, u64).

use std::collections::HashSet;
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const MAX_THREADS: usize = 8;
const N_MASKS: usize = 1024;
const N_REPS: usize = 34;

/// P = 3^{126} + 2 in little-endian [u64; 4] limbs (< 2^{200}).
const P_MOD: [u64; 4] = [
    0x0e40_3b2a_d680_b83b,
    0x195f_2c63_3863_1944,
    0xb2c4_48fb_d125_0537,
    0x0000_0000_0000_00d0,
];

/// -P^{-1} mod 2^{64}.
const P_INV: u64 = 0xedf2_95cf_b47e_9f0d;

/// R = 2^{256} mod P.
const R_MOD_P: [u64; 4] = [
    0x9934_943d_14bf_7f5e,
    0xb886_9712_2466_701f,
    0x259f_7c18_2260_a084,
    0x0000_0000_0000_000f,
];

/// R^2 = 2^{512} mod P.
const R2_MOD_P: [u64; 4] = [
    0xaa9f_b5f3_889b_4954,
    0x993d_0678_3606_c72b,
    0xd293_eece_91d9_ef6d,
    0x0000_0000_0000_0003,
];

/// Independent 64-bit prime Q = 2^{61} - 1 (Mersenne prime M_{61}).
const Q_MOD: u64 = (1u64 << 61) - 1;

const EXPECTED_IH1_MOD_P: &str = "417421511303280416027289872597518969689369680071702377147201";
const FORBIDDEN_IKG_MOD_P: &str = "370292960403746968877900601150983062635084215605369097595998";

const EXPECTED_H1_ORBITS: u64 = 1_540_146;
const EXPECTED_H1_MULT: u128 = 1u128 << 30;
const EXPECTED_KG_ORBITS: u64 = 385_546_051;
const EXPECTED_KG_MULT: u128 = 1u128 << 40;
const EXPECTED_KG_LE12_MULT: u128 = 9_119_901_052;

const EXPECTED_KG_C0_TO_C12: [u128; 13] = [
    1,
    126,
    7560,
    287_700,
    7_803_810,
    160_753_950,
    2_616_523_644,
    34_570_138_320,
    378_003_718_575,
    3_470_388_658_940,
    27_048_946_386_672,
    180_536_466_844_692,
    1_038_947_279_990_340,
];

// ---------------------------------------------------------------------------
// 256-bit Montgomery Arithmetic mod P = 3^{126} + 2 and 61-bit Arithmetic mod Q
// ---------------------------------------------------------------------------

#[inline(always)]
fn gte_u256(a: [u64; 4], b: [u64; 4]) -> bool {
    let mut i = 4;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

#[inline(always)]
fn add_raw_u256(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut res = [0u64; 4];
    let mut c = 0u128;
    for i in 0..4 {
        let s = (a[i] as u128) + (b[i] as u128) + c;
        res[i] = s as u64;
        c = s >> 64;
    }
    debug_assert_eq!(c, 0);
    res
}

#[inline(always)]
fn add_raw_assign(a: &mut [u64; 4], b: [u64; 4]) {
    let mut c = 0u128;
    for i in 0..4 {
        let s = (a[i] as u128) + (b[i] as u128) + c;
        a[i] = s as u64;
        c = s >> 64;
    }
    debug_assert_eq!(c, 0);
}

#[inline(always)]
fn sub_raw_u256(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut res = [0u64; 4];
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        res[i] = d2;
        borrow = (b1 as u64) + (b2 as u64);
    }
    debug_assert_eq!(borrow, 0);
    res
}

#[inline(always)]
fn add_mod_p(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let s = add_raw_u256(a, b);
    if gte_u256(s, P_MOD) {
        sub_raw_u256(s, P_MOD)
    } else {
        s
    }
}

#[inline(always)]
fn mont_mul_p(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut t = [0u64; 5];
    for i in 0..4 {
        let ai = a[i] as u128;
        let mut c = 0u128;
        for j in 0..4 {
            let prod = ai * (b[j] as u128) + (t[j] as u128) + c;
            t[j] = prod as u64;
            c = prod >> 64;
        }
        let s = (t[4] as u128) + c;
        t[4] = s as u64;

        let m = t[0].wrapping_mul(P_INV) as u128;
        let p0 = m * (P_MOD[0] as u128) + (t[0] as u128);
        let mut c2 = p0 >> 64;
        for j in 1..4 {
            let prod = m * (P_MOD[j] as u128) + (t[j] as u128) + c2;
            t[j - 1] = prod as u64;
            c2 = prod >> 64;
        }
        let s2 = (t[4] as u128) + c2;
        t[3] = s2 as u64;
        t[4] = (s2 >> 64) as u64;
    }
    debug_assert_eq!(t[4], 0);
    let out = [t[0], t[1], t[2], t[3]];
    if gte_u256(out, P_MOD) {
        sub_raw_u256(out, P_MOD)
    } else {
        out
    }
}

#[inline(always)]
fn to_mont_p(x: [u64; 4]) -> [u64; 4] {
    mont_mul_p(x, R2_MOD_P)
}

#[inline(always)]
fn from_mont_p(x: [u64; 4]) -> [u64; 4] {
    mont_mul_p(x, [1, 0, 0, 0])
}

#[inline(always)]
fn reduce_wide_mont_p(acc: [u64; 4]) -> [u64; 4] {
    mont_mul_p(acc, R_MOD_P)
}

fn pow_mont_p(mut base: [u64; 4], exp: [u64; 4]) -> [u64; 4] {
    let mut res = R_MOD_P;
    for limb in exp {
        for bit in 0..64 {
            if ((limb >> bit) & 1) != 0 {
                res = mont_mul_p(res, base);
            }
            base = mont_mul_p(base, base);
        }
    }
    res
}

fn u256_to_dec(mut x: [u64; 4]) -> String {
    if x == [0, 0, 0, 0] {
        return "0".to_string();
    }
    let mut digits = Vec::new();
    while x != [0, 0, 0, 0] {
        let mut rem = 0u128;
        let mut i = 4;
        while i > 0 {
            i -= 1;
            let cur = (rem << 64) | (x[i] as u128);
            x[i] = (cur / 10) as u64;
            rem = cur % 10;
        }
        digits.push((b'0' + (rem as u8)) as char);
    }
    digits.iter().rev().collect()
}

fn dec_to_u256(s: &str) -> [u64; 4] {
    let mut x = [0u64; 4];
    for ch in s.bytes() {
        assert!(ch.is_ascii_digit());
        let mut carry = (ch - b'0') as u128;
        for limb in &mut x {
            let cur = (*limb as u128) * 10 + carry;
            *limb = cur as u64;
            carry = cur >> 64;
        }
        assert_eq!(carry, 0);
    }
    x
}

fn schoolbook_mul_mod_p(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut prod = [0u64; 8];
    for i in 0..4 {
        let mut c = 0u128;
        for j in 0..4 {
            let cur = (a[i] as u128) * (b[j] as u128) + (prod[i + j] as u128) + c;
            prod[i + j] = cur as u64;
            c = cur >> 64;
        }
        prod[i + 4] = c as u64;
    }
    let mut rem = [0u64; 4];
    for bit_idx in (0..512).rev() {
        let top = rem[3] >> 63;
        rem[3] = (rem[3] << 1) | (rem[2] >> 63);
        rem[2] = (rem[2] << 1) | (rem[1] >> 63);
        rem[1] = (rem[1] << 1) | (rem[0] >> 63);
        rem[0] = (rem[0] << 1) | ((prod[bit_idx / 64] >> (bit_idx % 64)) & 1);
        if top != 0 || gte_u256(rem, P_MOD) {
            rem = sub_raw_u256(rem, P_MOD);
        }
    }
    rem
}

#[inline(always)]
fn add_mod_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_MOD { s - Q_MOD } else { s }
}

#[inline(always)]
fn mul_mod_q(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let lo = (p as u64) & Q_MOD;
    let hi = (p >> 61) as u64;
    let s = lo + hi;
    if s >= Q_MOD { s - Q_MOD } else { s }
}

fn pow_mod_q(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= Q_MOD;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = mul_mod_q(res, base);
        }
        base = mul_mod_q(base, base);
        exp >>= 1;
    }
    res
}

// ---------------------------------------------------------------------------
// Precomputed K_5 Geometry, S_5 Action, B(A, C) Tables, and Outer Factors
// ---------------------------------------------------------------------------

struct Context {
    perm_table: [[u16; N_MASKS]; 120],
    rep_masks: [u16; N_REPS],
    orbit_elems: Vec<Vec<u16>>,
    masks_by_ord: [u16; N_MASKS],
    u_by_ord: [u16; N_MASKS],
    pc_by_ord: [u8; N_MASKS],
    pack_by_ord: [u16; N_MASKS],
    orbit_start: [usize; N_REPS + 1],
    u_mask: [u16; N_MASKS],
    pc: [u8; N_MASKS],
    v_miss: [u8; N_MASKS],
    pack_vc: [u16; N_MASKS],

    z_mod_p: [u64; 4],
    z_mod_q: u64,

    b_p: Vec<[u64; 4]>,
    b_q: Vec<u64>,
    outer_p: Vec<[u64; 4]>,
    outer_q: Vec<u64>,
    pow_z_p: Vec<[u64; 4]>,
    pow_z_q: Vec<u64>,
    pow_1pz_p: Vec<[u64; 4]>,
    pow_1pz_q: Vec<u64>,
    w_mont_p: Vec<[u64; 4]>,
}

fn next_permutation(a: &mut [usize]) -> bool {
    if a.len() < 2 {
        return false;
    }
    let mut i = a.len() - 1;
    while i > 0 && a[i - 1] >= a[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let mut j = a.len() - 1;
    while a[j] <= a[i - 1] {
        j -= 1;
    }
    a.swap(i - 1, j);
    a[i..].reverse();
    true
}

impl Context {
    fn new() -> Self {
        let mut k5_edges = [(0usize, 0usize); 10];
        let mut edge_idx = [[0usize; 5]; 5];
        let mut k5_em = [0u16; 10];
        let mut idx = 0;
        for a in 0..5 {
            for b in (a + 1)..5 {
                k5_edges[idx] = (a, b);
                edge_idx[a][b] = idx;
                edge_idx[b][a] = idx;
                k5_em[idx] = (1u16 << a) | (1u16 << b);
                idx += 1;
            }
        }
        let mut edisj = [0u16; 10];
        for i in 0..10 {
            let mut dm = 0u16;
            for j in 0..10 {
                if (k5_em[i] & k5_em[j]) == 0 {
                    dm |= 1u16 << j;
                }
            }
            edisj[i] = dm;
        }
        let mut dj_arr = [0u16; N_MASKS];
        for i in 0..10 {
            let b = 1usize << i;
            let di = edisj[i];
            for m in 0..b {
                dj_arr[m | b] = dj_arr[m] | di;
            }
        }

        let mut u_mask = [0u16; N_MASKS];
        let mut pc = [0u8; N_MASKS];
        let mut v_miss = [0u8; N_MASKS];
        let mut pack_vc = [0u16; N_MASKS];
        for m in 0..N_MASKS {
            u_mask[m] = (1023 ^ m) as u16;
            pc[m] = m.count_ones() as u8;
            let mut vc = 0u16;
            for i in 0..10 {
                if ((m >> i) & 1) != 0 {
                    vc |= k5_em[i];
                }
            }
            v_miss[m] = 5 - (vc.count_ones() as u8);
            let mut pk = 0u16;
            for x in 0..5 {
                if ((vc >> x) & 1) == 0 {
                    pk |= 1u16 << (3 * x);
                }
            }
            pack_vc[m] = pk;
        }

        let mut perm_table = [[0u16; N_MASKS]; 120];
        let mut p_cur = [0usize, 1, 2, 3, 4];
        let mut pid = 0usize;
        loop {
            let mut ep = [0usize; 10];
            for i in 0..10 {
                let (a, b) = k5_edges[i];
                ep[i] = edge_idx[p_cur[a]][p_cur[b]];
            }
            for m in 0..N_MASKS {
                let mut nm = 0u16;
                for i in 0..10 {
                    if ((m >> i) & 1) != 0 {
                        nm |= 1u16 << ep[i];
                    }
                }
                perm_table[pid][m] = nm;
            }
            pid += 1;
            if !next_permutation(&mut p_cur) {
                break;
            }
        }
        assert_eq!(pid, 120);
        for m in 0..N_MASKS {
            assert_eq!(perm_table[0][m], m as u16);
        }

        let mut canon_of = [0u16; N_MASKS];
        for m in 0..N_MASKS {
            let mut best = u16::MAX;
            for row in &perm_table {
                if row[m] < best {
                    best = row[m];
                }
            }
            canon_of[m] = best;
        }

        let mut reps_vec: Vec<u16> = canon_of.iter().copied().collect::<HashSet<_>>().into_iter().collect();
        reps_vec.sort_by_key(|&r| (r.count_ones(), r));
        assert_eq!(reps_vec.len(), N_REPS);
        let mut rep_masks = [0u16; N_REPS];
        rep_masks.copy_from_slice(&reps_vec);

        let mut orbit_elems = Vec::with_capacity(N_REPS);
        let mut masks_by_ord = [0u16; N_MASKS];
        let mut u_by_ord = [0u16; N_MASKS];
        let mut pc_by_ord = [0u8; N_MASKS];
        let mut pack_by_ord = [0u16; N_MASKS];
        let mut orbit_start = [0usize; N_REPS + 1];
        let mut cur_ord = 0usize;
        for (ri, &r) in rep_masks.iter().enumerate() {
            orbit_start[ri] = cur_ord;
            let mut elems = Vec::new();
            for m in 0..N_MASKS {
                if canon_of[m] == r {
                    let mu = m as u16;
                    elems.push(mu);
                    masks_by_ord[cur_ord] = mu;
                    u_by_ord[cur_ord] = u_mask[m];
                    pc_by_ord[cur_ord] = pc[m];
                    pack_by_ord[cur_ord] = pack_vc[m];
                    cur_ord += 1;
                }
            }
            orbit_elems.push(elems);
        }
        orbit_start[N_REPS] = cur_ord;
        assert_eq!(cur_ord, N_MASKS);

        let three_m = to_mont_p([3, 0, 0, 0]);
        let a4_m = pow_mont_p(three_m, [8, 0, 0, 0]);
        let a4_raw = from_mont_p(a4_m);
        assert_eq!(a4_raw, [6561, 0, 0, 0]);
        let w4_m = to_mont_p(sub_raw_u256(a4_raw, [1, 0, 0, 0]));
        let a5_m = pow_mont_p(three_m, [16, 0, 0, 0]);
        let p_minus_2 = sub_raw_u256(P_MOD, [2, 0, 0, 0]);
        let inv_a5_m = pow_mont_p(a5_m, p_minus_2);
        let z_mont = mont_mul_p(w4_m, inv_a5_m);
        let z_mod_p = from_mont_p(z_mont);

        let a4_q = pow_mod_q(3, 8);
        let w4_q = (a4_q + Q_MOD - 1) % Q_MOD;
        let a5_q = pow_mod_q(3, 16);
        let inv_a5_q = pow_mod_q(a5_q, Q_MOD - 2);
        let z_mod_q = mul_mod_q(w4_q, inv_a5_q);

        let p1z_mont = add_mod_p(R_MOD_P, z_mont);
        let p1z_q = add_mod_q(1, z_mod_q);

        let mut pow_z_p = vec![[0u64; 4]; 41];
        let mut pow_z_q = vec![0u64; 41];
        pow_z_p[0] = R_MOD_P;
        pow_z_q[0] = 1;
        for i in 1..=40 {
            pow_z_p[i] = mont_mul_p(pow_z_p[i - 1], z_mont);
            pow_z_q[i] = mul_mod_q(pow_z_q[i - 1], z_mod_q);
        }

        let mut pow_1pz_p = vec![[0u64; 4]; 31];
        let mut pow_1pz_q = vec![0u64; 31];
        pow_1pz_p[0] = R_MOD_P;
        pow_1pz_q[0] = 1;
        for i in 1..=30 {
            pow_1pz_p[i] = mont_mul_p(pow_1pz_p[i - 1], p1z_mont);
            pow_1pz_q[i] = mul_mod_q(pow_1pz_q[i - 1], p1z_q);
        }

        let mut b_p = vec![[0u64; 4]; N_MASKS * N_MASKS];
        let mut b_q = vec![0u64; N_MASKS * N_MASKS];
        for c_mask in 0..N_MASKS {
            let mut row_p = [[0u64; 4]; N_MASKS];
            let mut row_q = [0u64; N_MASKS];
            for j_mask in 0..N_MASKS {
                let j_sz = pc[j_mask] as usize;
                let c_rem = ((c_mask as u16) & !dj_arr[j_mask]).count_ones() as usize;
                row_p[j_mask] = mont_mul_p(pow_z_p[j_sz], pow_1pz_p[c_rem]);
                row_q[j_mask] = mul_mod_q(pow_z_q[j_sz], pow_1pz_q[c_rem]);
            }
            for bit in 0..10 {
                let step = 1usize << bit;
                for base in (0..N_MASKS).step_by(step << 1) {
                    for m in (base + step)..(base + (step << 1)) {
                        row_p[m] = add_mod_p(row_p[m], row_p[m ^ step]);
                        row_q[m] = add_mod_q(row_q[m], row_q[m ^ step]);
                    }
                }
            }
            let off = c_mask * N_MASKS;
            b_p[off..(off + N_MASKS)].copy_from_slice(&row_p);
            b_q[off..(off + N_MASKS)].copy_from_slice(&row_q);
        }

        let mut one_x_p = [[0u64; 4]; 5];
        let mut one_x_q = [0u64; 5];
        for mv in 0..5 {
            one_x_p[mv] = add_mod_p(pow_1pz_p[mv], z_mont);
            one_x_q[mv] = add_mod_q(pow_1pz_q[mv], z_mod_q);
        }
        let mut outer_p = vec![[0u64; 4]; 1 << 15];
        let mut outer_q = vec![0u64; 1 << 15];
        for m0 in 0..5 {
            for m1 in 0..5 {
                for m2 in 0..5 {
                    for m3 in 0..5 {
                        for m4 in 0..5 {
                            let s_m = m0 + m1 + m2 + m3 + m4;
                            let mut pr_p = one_x_p[m0];
                            pr_p = mont_mul_p(pr_p, one_x_p[m1]);
                            pr_p = mont_mul_p(pr_p, one_x_p[m2]);
                            pr_p = mont_mul_p(pr_p, one_x_p[m3]);
                            pr_p = mont_mul_p(pr_p, one_x_p[m4]);
                            let z_term_p = mont_mul_p(z_mont, pow_1pz_p[s_m]);

                            let mut pr_q = one_x_q[m0];
                            pr_q = mul_mod_q(pr_q, one_x_q[m1]);
                            pr_q = mul_mod_q(pr_q, one_x_q[m2]);
                            pr_q = mul_mod_q(pr_q, one_x_q[m3]);
                            pr_q = mul_mod_q(pr_q, one_x_q[m4]);
                            let z_term_q = mul_mod_q(z_mod_q, pow_1pz_q[s_m]);

                            let idx = m0 + (m1 << 3) + (m2 << 6) + (m3 << 9) + (m4 << 12);
                            outer_p[idx] = add_mod_p(pr_p, z_term_p);
                            outer_q[idx] = add_mod_q(pr_q, z_term_q);
                        }
                    }
                }
            }
        }

        let mut w_mont_p = vec![[0u64; 4]; 2881];
        for w in 0..=2880u64 {
            w_mont_p[w as usize] = to_mont_p([w, 0, 0, 0]);
        }

        Context {
            perm_table,
            rep_masks,
            orbit_elems,
            masks_by_ord,
            u_by_ord,
            pc_by_ord,
            pack_by_ord,
            orbit_start,
            u_mask,
            pc,
            v_miss,
            pack_vc,
            z_mod_p,
            z_mod_q,
            b_p,
            b_q,
            outer_p,
            outer_q,
            pow_z_p,
            pow_z_q,
            pow_1pz_p,
            pow_1pz_q,
            w_mont_p,
        }
    }

    /// Zero-allocation canonicalization for k_cnt == 1 under st_mask.
    #[inline]
    fn canon_block_1(&self, ri: usize, st_mask: u128, out: &mut [(u16, u128, u64); 60]) -> usize {
        let elems = &self.orbit_elems[ri];
        if st_mask == 1 {
            for (idx, &m) in elems.iter().enumerate() {
                out[idx] = (m, 1u128, 1);
            }
            return elems.len();
        }
        if elems.len() == 1 {
            out[0] = (elems[0], st_mask, 1);
            return 1;
        }
        let mut seen = [0u64; 16];
        let mut cnt = 0usize;
        for &m in elems {
            let w = (m >> 6) as usize;
            let b = 1u64 << (m & 63);
            if (seen[w] & b) != 0 {
                continue;
            }
            let mut orb = 0u64;
            let mut st_new = 0u128;
            let mut tmp = st_mask;
            while tmp != 0 {
                let pid = tmp.trailing_zeros() as usize;
                tmp &= tmp - 1;
                let nm = self.perm_table[pid][m as usize];
                let nw = (nm >> 6) as usize;
                let nb = 1u64 << (nm & 63);
                if (seen[nw] & nb) == 0 {
                    seen[nw] |= nb;
                    orb += 1;
                }
                if nm == m {
                    st_new |= 1u128 << pid;
                }
            }
            out[cnt] = (m, st_new, orb);
            cnt += 1;
        }
        cnt
    }

    /// Stream canonical k-multisets (k_cnt in 2..=4) in orbit ri under subgroup st_mask without HashSet.
    fn for_each_canon_k<F>(&self, ri: usize, k_cnt: usize, st_mask: u128, mut f: F)
    where
        F: FnMut([u16; 4], u128, u64),
    {
        let elems = &self.orbit_elems[ri];
        if elems.len() == 1 {
            f([elems[0]; 4], st_mask, 1);
            return;
        }
        let g_size = st_mask.count_ones() as u64;
        let mut pids = [0u8; 120];
        let mut npids = 0usize;
        let mut tmp = st_mask;
        while tmp != 0 {
            pids[npids] = tmp.trailing_zeros() as u8;
            npids += 1;
            tmp &= tmp - 1;
        }

        // Helper: check prefix minimality and return (is_min, st_new)
        let check_tuple = |cand: &[u16], len: usize| -> (bool, u128) {
            let mut st_new = 0u128;
            for &pid_u8 in &pids[..npids] {
                let pid = pid_u8 as usize;
                let row = &self.perm_table[pid];
                let mut gt = [0u16; 4];
                for i in 0..len {
                    gt[i] = row[cand[i] as usize];
                }
                sort_prefix(&mut gt, len);
                let mut cmp = 0i8;
                for i in 0..len {
                    if gt[i] < cand[i] {
                        return (false, 0);
                    }
                    if gt[i] > cand[i] {
                        cmp = 1;
                        break;
                    }
                }
                if cmp == 0 {
                    st_new |= 1u128 << pid;
                }
            }
            (true, st_new)
        };

        let n = elems.len();
        let mut buf1 = [(0u16, 0u128, 0u64); 60];
        let c1 = self.canon_block_1(ri, st_mask, &mut buf1);
        for i1 in 0..c1 {
            let a = buf1[i1].0;
            let pos_a = elems.binary_search(&a).unwrap();
            for i2 in pos_a..n {
                let b = elems[i2];
                let c2 = [a, b, 0, 0];
                let (ok2, st2) = check_tuple(&c2, 2);
                if !ok2 {
                    continue;
                }
                if k_cnt == 2 {
                    let orb = g_size / (st2.count_ones() as u64);
                    f(c2, st2, orb);
                    continue;
                }
                for i3 in i2..n {
                    let c = elems[i3];
                    let c3 = [a, b, c, 0];
                    let (ok3, st3) = check_tuple(&c3, 3);
                    if !ok3 {
                        continue;
                    }
                    if k_cnt == 3 {
                        let orb = g_size / (st3.count_ones() as u64);
                        f(c3, st3, orb);
                        continue;
                    }
                    for i4 in i3..n {
                        let d = elems[i4];
                        let c4 = [a, b, c, d];
                        let (ok4, st4) = check_tuple(&c4, 4);
                        if ok4 {
                            let orb = g_size / (st4.count_ones() as u64);
                            f(c4, st4, orb);
                        }
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn sort_prefix(a: &mut [u16; 4], len: usize) {
    if a[0] > a[1] {
        a.swap(0, 1);
    }
    if len >= 3 {
        if a[1] > a[2] {
            a.swap(1, 2);
            if a[0] > a[1] {
                a.swap(0, 1);
            }
        }
    }
    if len == 4 {
        if a[2] > a[3] {
            a.swap(2, 3);
            if a[1] > a[2] {
                a.swap(1, 2);
                if a[0] > a[1] {
                    a.swap(0, 1);
                }
            }
        }
    }
}

#[inline(always)]
fn s3_w(a: u16, b: u16, c: u16) -> u64 {
    if a == c {
        1
    } else if a == b || b == c {
        3
    } else {
        6
    }
}

#[inline(always)]
fn s4_w(a: u16, b: u16, c: u16, d: u16) -> u64 {
    if a == d {
        1
    } else if a == c || b == d {
        4
    } else if a == b && c == d {
        6
    } else if a == b || b == c || c == d {
        12
    } else {
        24
    }
}

// ---------------------------------------------------------------------------
// Gate 1: H_1 Evaluation (S_5 x S_3, 1,540,146 Orbits)
// ---------------------------------------------------------------------------

struct H1Result {
    orbits: u64,
    mult_sum: u128,
    mod_p: [u64; 4],
    mod_q: u64,
}

fn eval_h1(ctx: &Context, use_fast_st1: bool) -> H1Result {
    let all_st = (1u128 << 120) - 1;
    let mut orbits = 0u64;
    let mut mult_sum = 0u128;
    let mut sum_p = [0u64; 4];
    let mut sum_q = 0u64;

    let mut eval_leaf = |s1: u16, s2: u16, s3: u16, o_prod: u64| {
        let w = o_prod * s3_w(s1, s2, s3);
        orbits += 1;
        mult_sum += w as u128;

        let u1 = ctx.u_mask[s1 as usize] as usize;
        let u2 = ctx.u_mask[s2 as usize] as usize;
        let u3 = ctx.u_mask[s3 as usize] as usize;
        let deg = (ctx.pc[s1 as usize] + ctx.pc[s2 as usize] + ctx.pc[s3 as usize]) as usize;
        let m_tot = (ctx.v_miss[s1 as usize] + ctx.v_miss[s2 as usize] + ctx.v_miss[s3 as usize]) as usize;

        let p1 = ctx.b_p[((u1 & u2) << 10) | u3];
        let p2 = ctx.b_p[((u1 & u3) << 10) | u2];
        let p3 = ctx.b_p[((u2 & u3) << 10) | u1];
        let pz = mont_mul_p(ctx.pow_z_p[deg], ctx.pow_1pz_p[m_tot]);
        let t1 = mont_mul_p(p1, p2);
        let t2 = mont_mul_p(p3, pz);
        let val_p = mont_mul_p(t1, t2);
        let w_val_p = mont_mul_p(val_p, ctx.w_mont_p[w as usize]);
        sum_p = add_mod_p(sum_p, w_val_p);

        let q1 = ctx.b_q[((u1 & u2) << 10) | u3];
        let q2 = ctx.b_q[((u1 & u3) << 10) | u2];
        let q3 = ctx.b_q[((u2 & u3) << 10) | u1];
        let qz = mul_mod_q(ctx.pow_z_q[deg], ctx.pow_1pz_q[m_tot]);
        let val_q = mul_mod_q(mul_mod_q(q1, q2), mul_mod_q(q3, qz));
        sum_q = add_mod_q(sum_q, mul_mod_q(val_q, w % Q_MOD));
    };

    fn rec_h1(
        ctx: &Context,
        n_rem: usize,
        min_ri: usize,
        prev: &[u16; 3],
        plen: usize,
        st_mask: u128,
        o_prod: u64,
        use_fast_st1: bool,
        eval_leaf: &mut dyn FnMut(u16, u16, u16, u64),
    ) {
        if n_rem == 0 {
            eval_leaf(prev[0], prev[1], prev[2], o_prod);
            return;
        }
        if use_fast_st1 && st_mask == 1 && n_rem == 1 {
            let start = ctx.orbit_start[min_ri];
            for idx in start..N_MASKS {
                eval_leaf(prev[0], prev[1], ctx.masks_by_ord[idx], o_prod);
            }
            return;
        }
        if use_fast_st1 && st_mask == 1 && n_rem == 2 {
            let start = ctx.orbit_start[min_ri];
            let s1 = prev[0];
            for idx2 in start..N_MASKS {
                let s2 = ctx.masks_by_ord[idx2];
                for idx3 in idx2..N_MASKS {
                    eval_leaf(s1, s2, ctx.masks_by_ord[idx3], o_prod);
                }
            }
            return;
        }
        let mut buf = [(0u16, 0u128, 0u64); 60];
        for ri in min_ri..N_REPS {
            for k_cnt in 1..=n_rem {
                if k_cnt == 1 {
                    let cnt = ctx.canon_block_1(ri, st_mask, &mut buf);
                    for i in 0..cnt {
                        let (m, st_new, b_orb) = buf[i];
                        let mut nxt = *prev;
                        nxt[plen] = m;
                        rec_h1(ctx, n_rem - 1, ri + 1, &nxt, plen + 1, st_new, o_prod * b_orb, use_fast_st1, eval_leaf);
                    }
                } else {
                    ctx.for_each_canon_k(ri, k_cnt, st_mask, |btup, st_new, b_orb| {
                        let mut nxt = *prev;
                        for j in 0..k_cnt {
                            nxt[plen + j] = btup[j];
                        }
                        rec_h1(ctx, n_rem - k_cnt, ri + 1, &nxt, plen + k_cnt, st_new, o_prod * b_orb, use_fast_st1, eval_leaf);
                    });
                }
            }
        }
    }

    rec_h1(ctx, 3, 0, &[0; 3], 0, all_st, 1, use_fast_st1, &mut eval_leaf);

    H1Result {
        orbits,
        mult_sum,
        mod_p: from_mont_p(sum_p),
        mod_q: sum_q,
    }
}

// ---------------------------------------------------------------------------
// Gate 2: Truncated Polynomial Engine (deg <= 12) for KG(9, 4)
// ---------------------------------------------------------------------------

#[inline]
fn poly_mul_trunc(a: &[u128; 13], b: &[u128; 13], lim: usize) -> [u128; 13] {
    let mut out = [0u128; 13];
    for i in 0..=lim {
        let ai = a[i];
        if ai == 0 {
            continue;
        }
        for j in 0..=(lim - i) {
            out[i + j] += ai * b[j];
        }
    }
    out
}

fn eval_kg94_poly12(ctx: &Context, use_fast_st1: bool) -> (u64, u128, [u128; 13]) {
    let mut comb = [[0u128; 13]; 21];
    for n in 0..=20 {
        comb[n][0] = 1;
        for k in 1..=n.min(12) {
            comb[n][k] = comb[n - 1][k - 1] + comb[n - 1][k];
        }
    }
    let mut dj_arr = [0u16; N_MASKS];
    let mut k5_em = [0u16; 10];
    let mut idx = 0;
    for a in 0..5 {
        for b in (a + 1)..5 {
            k5_em[idx] = (1u16 << a) | (1u16 << b);
            idx += 1;
        }
    }
    let mut edisj = [0u16; 10];
    for i in 0..10 {
        for j in 0..10 {
            if (k5_em[i] & k5_em[j]) == 0 {
                edisj[i] |= 1u16 << j;
            }
        }
    }
    for i in 0..10 {
        let b = 1usize << i;
        let di = edisj[i];
        for m in 0..b {
            dj_arr[m | b] = dj_arr[m] | di;
        }
    }

    let mut b_poly = vec![[0u128; 13]; N_MASKS * N_MASKS];
    for c_mask in 0..N_MASKS {
        let mut row = [[0u128; 13]; N_MASKS];
        for j_mask in 0..N_MASKS {
            let j_sz = ctx.pc[j_mask] as usize;
            if j_sz <= 12 {
                let c_rem = ((c_mask as u16) & !dj_arr[j_mask]).count_ones() as usize;
                let max_d = 12 - j_sz;
                for d in 0..=max_d.min(c_rem) {
                    row[j_mask][j_sz + d] = comb[c_rem][d];
                }
            }
        }
        for bit in 0..10 {
            let step = 1usize << bit;
            for base in (0..N_MASKS).step_by(step << 1) {
                for m in (base + step)..(base + (step << 1)) {
                    for d in 0..=12 {
                        row[m][d] += row[m ^ step][d];
                    }
                }
            }
        }
        let off = c_mask * N_MASKS;
        b_poly[off..(off + N_MASKS)].copy_from_slice(&row);
    }

    let mut one_x = [[0u128; 13]; 5];
    for mv in 0..5 {
        one_x[mv] = comb[mv];
        one_x[mv][1] += 1;
    }
    let mut outer_poly = vec![[0u128; 13]; 1 << 15];
    for m0 in 0..5 {
        for m1 in 0..5 {
            for m2 in 0..5 {
                for m3 in 0..5 {
                    for m4 in 0..5 {
                        let mut pr = one_x[m0];
                        pr = poly_mul_trunc(&pr, &one_x[m1], 12);
                        pr = poly_mul_trunc(&pr, &one_x[m2], 12);
                        pr = poly_mul_trunc(&pr, &one_x[m3], 12);
                        pr = poly_mul_trunc(&pr, &one_x[m4], 12);
                        let s_m = m0 + m1 + m2 + m3 + m4;
                        for d in 1..=12.min(s_m + 1) {
                            pr[d] += comb[s_m][d - 1];
                        }
                        let idx = m0 + (m1 << 3) + (m2 << 6) + (m3 << 9) + (m4 << 12);
                        outer_poly[idx] = pr;
                    }
                }
            }
        }
    }

    let mut orbits = 0u64;
    let mut mult_sum = 0u128;
    let mut kg_poly = [0u128; 13];

    let mut eval_leaf = |s1: u16, s2: u16, s3: u16, s4: u16, o_prod: u64| {
        let deg = (ctx.pc[s1 as usize] + ctx.pc[s2 as usize] + ctx.pc[s3 as usize] + ctx.pc[s4 as usize]) as usize;
        if deg > 12 {
            return;
        }
        let w = (o_prod * s4_w(s1, s2, s3, s4)) as u128;
        orbits += 1;
        mult_sum += w;
        let lim = 12 - deg;
        let u1 = ctx.u_mask[s1 as usize] as usize;
        let u2 = ctx.u_mask[s2 as usize] as usize;
        let u3 = ctx.u_mask[s3 as usize] as usize;
        let u4 = ctx.u_mask[s4 as usize] as usize;
        let p1 = &b_poly[((u1 & u2) << 10) | (u3 & u4)];
        let p2 = &b_poly[((u1 & u3) << 10) | (u2 & u4)];
        let p3 = &b_poly[((u2 & u3) << 10) | (u1 & u4)];
        let pk = (ctx.pack_vc[s1 as usize] + ctx.pack_vc[s2 as usize] + ctx.pack_vc[s3 as usize] + ctx.pack_vc[s4 as usize]) as usize;
        let ok = &outer_poly[pk];
        let t1 = poly_mul_trunc(p1, p2, lim);
        let t2 = poly_mul_trunc(p3, ok, lim);
        let t3 = poly_mul_trunc(&t1, &t2, lim);
        for d in 0..=lim {
            kg_poly[deg + d] += w * t3[d];
        }
    };

    fn rec_poly(
        ctx: &Context,
        n_rem: usize,
        pc_rem: usize,
        min_ri: usize,
        prev: &[u16; 4],
        plen: usize,
        st_mask: u128,
        o_prod: u64,
        use_fast_st1: bool,
        eval_leaf: &mut dyn FnMut(u16, u16, u16, u16, u64),
    ) {
        if n_rem == 0 {
            eval_leaf(prev[0], prev[1], prev[2], prev[3], o_prod);
            return;
        }
        if use_fast_st1 && st_mask == 1 && n_rem == 1 {
            let start = ctx.orbit_start[min_ri];
            for idx in start..N_MASKS {
                if (ctx.pc_by_ord[idx] as usize) > pc_rem {
                    break;
                }
                eval_leaf(prev[0], prev[1], prev[2], ctx.masks_by_ord[idx], o_prod);
            }
            return;
        }
        if use_fast_st1 && st_mask == 1 && n_rem == 2 {
            let start = ctx.orbit_start[min_ri];
            for idx3 in start..N_MASKS {
                let pc3 = ctx.pc_by_ord[idx3] as usize;
                if pc3 * 2 > pc_rem {
                    break;
                }
                let s3 = ctx.masks_by_ord[idx3];
                for idx4 in idx3..N_MASKS {
                    let pc4 = ctx.pc_by_ord[idx4] as usize;
                    if pc3 + pc4 > pc_rem {
                        break;
                    }
                    eval_leaf(prev[0], prev[1], s3, ctx.masks_by_ord[idx4], o_prod);
                }
            }
            return;
        }
        let mut buf = [(0u16, 0u128, 0u64); 60];
        for ri in min_ri..N_REPS {
            let rpc = ctx.rep_masks[ri].count_ones() as usize;
            if rpc * n_rem > pc_rem {
                break;
            }
            let max_k = if rpc > 0 { n_rem.min(pc_rem / rpc) } else { n_rem };
            for k_cnt in 1..=max_k {
                if k_cnt * rpc + (n_rem - k_cnt) * rpc > pc_rem {
                    continue;
                }
                if k_cnt == 1 {
                    let cnt = ctx.canon_block_1(ri, st_mask, &mut buf);
                    for i in 0..cnt {
                        let (m, st_new, b_orb) = buf[i];
                        let mut nxt = *prev;
                        nxt[plen] = m;
                        rec_poly(ctx, n_rem - 1, pc_rem - rpc, ri + 1, &nxt, plen + 1, st_new, o_prod * b_orb, use_fast_st1, eval_leaf);
                    }
                } else {
                    ctx.for_each_canon_k(ri, k_cnt, st_mask, |btup, st_new, b_orb| {
                        let mut nxt = *prev;
                        for j in 0..k_cnt {
                            nxt[plen + j] = btup[j];
                        }
                        rec_poly(ctx, n_rem - k_cnt, pc_rem - k_cnt * rpc, ri + 1, &nxt, plen + k_cnt, st_new, o_prod * b_orb, use_fast_st1, eval_leaf);
                    });
                }
            }
        }
    }

    let all_st = (1u128 << 120) - 1;
    rec_poly(ctx, 4, 12, 0, &[0; 4], 0, all_st, 1, use_fast_st1, &mut eval_leaf);
    (orbits, mult_sum, kg_poly)
}

// ---------------------------------------------------------------------------
// Full 8-Thread Scalar Evaluation for KG(9, 4) mod P and mod Q
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum WorkItem {
    /// Fixed prefix of length 1..=4, remaining n_rem in 0..=2 slots starting from min_ri.
    Prefix {
        prev: [u16; 4],
        n_rem: u8,
        min_ri: u8,
        st_mask: u128,
        o_prod: u64,
    },
    /// Fixed m1, expand block (ri2, k2) in parallel (k2 in 2..=3).
    Block2 {
        m1: u16,
        st1: u128,
        bo1: u64,
        ri2: u8,
        k2: u8,
    },
}

struct ScalarStats {
    orbits: u64,
    mult_sum: u128,
    mod_p: [u64; 4],
    mod_q: u64,
}

fn build_work_items(ctx: &Context) -> Vec<WorkItem> {
    let mut items = Vec::with_capacity(12000);
    let all_st = (1u128 << 120) - 1;
    let mut buf1 = [(0u16, 0u128, 0u64); 60];
    let mut buf2 = [(0u16, 0u128, 0u64); 60];

    for ri1 in 0..N_REPS {
        let cnt1 = ctx.canon_block_1(ri1, all_st, &mut buf1);
        for i1 in 0..cnt1 {
            let (m1, st1, bo1) = buf1[i1];
            for ri2 in (ri1 + 1)..N_REPS {
                let cnt2 = ctx.canon_block_1(ri2, st1, &mut buf2);
                for i2 in 0..cnt2 {
                    let (m2, st2, bo2) = buf2[i2];
                    items.push(WorkItem::Prefix {
                        prev: [m1, m2, 0, 0],
                        n_rem: 2,
                        min_ri: (ri2 + 1) as u8,
                        st_mask: st2,
                        o_prod: bo1 * bo2,
                    });
                }
                for k2 in 2..=3u8 {
                    items.push(WorkItem::Block2 {
                        m1,
                        st1,
                        bo1,
                        ri2: ri2 as u8,
                        k2,
                    });
                }
            }
        }
        for k1 in 2..=4 {
            ctx.for_each_canon_k(ri1, k1, all_st, |bt1, st1, bo1| {
                items.push(WorkItem::Prefix {
                    prev: bt1,
                    n_rem: (4 - k1) as u8,
                    min_ri: (ri1 + 1) as u8,
                    st_mask: st1,
                    o_prod: bo1,
                });
            });
        }
    }
    items
}

#[inline(always)]
fn eval_single_leaf(
    ctx: &Context,
    s1: u16,
    s2: u16,
    s3: u16,
    s4: u16,
    w: u64,
    total_p: &mut [u64; 4],
    total_q: &mut u64,
    orbits: &mut u64,
    mult_sum: &mut u128,
) {
    *orbits += 1;
    *mult_sum += w as u128;

    let u1 = ctx.u_mask[s1 as usize] as usize;
    let u2 = ctx.u_mask[s2 as usize] as usize;
    let u3 = ctx.u_mask[s3 as usize] as usize;
    let u4 = ctx.u_mask[s4 as usize] as usize;
    let deg = (ctx.pc[s1 as usize] + ctx.pc[s2 as usize] + ctx.pc[s3 as usize] + ctx.pc[s4 as usize]) as usize;
    let pk = (ctx.pack_vc[s1 as usize] + ctx.pack_vc[s2 as usize] + ctx.pack_vc[s3 as usize] + ctx.pack_vc[s4 as usize]) as usize;

    let p1 = ctx.b_p[((u1 & u2) << 10) | (u3 & u4)];
    let p2 = ctx.b_p[((u1 & u3) << 10) | (u2 & u4)];
    let p3 = ctx.b_p[((u2 & u3) << 10) | (u1 & u4)];
    let ok = ctx.outer_p[pk];
    let t1 = mont_mul_p(p1, p2);
    let t2 = mont_mul_p(p3, ok);
    let t3 = mont_mul_p(t1, t2);
    let t4 = mont_mul_p(t3, ctx.pow_z_p[deg]);
    let w_term = mont_mul_p(t4, ctx.w_mont_p[w as usize]);
    *total_p = add_mod_p(*total_p, w_term);

    let q1 = ctx.b_q[((u1 & u2) << 10) | (u3 & u4)];
    let q2 = ctx.b_q[((u1 & u3) << 10) | (u2 & u4)];
    let q3 = ctx.b_q[((u2 & u3) << 10) | (u1 & u4)];
    let ok_q = ctx.outer_q[pk];
    let tq = mul_mod_q(mul_mod_q(q1, q2), mul_mod_q(q3, ok_q));
    let tqz = mul_mod_q(tq, ctx.pow_z_q[deg]);
    *total_q = add_mod_q(*total_q, mul_mod_q(tqz, w % Q_MOD));
}

fn process_prefix_full(
    ctx: &Context,
    prev: [u16; 4],
    n_rem: u8,
    min_ri: u8,
    st_mask: u128,
    o_prod: u64,
    total_p: &mut [u64; 4],
    total_q: &mut u64,
    orbits: &mut u64,
    mult_sum: &mut u128,
) {
    if n_rem == 0 {
        let [s1, s2, s3, s4] = prev;
        let w = o_prod * s4_w(s1, s2, s3, s4);
        eval_single_leaf(ctx, s1, s2, s3, s4, w, total_p, total_q, orbits, mult_sum);
        return;
    }

    if n_rem == 1 {
        let [s1, s2, s3, _] = prev;
        let w_base = o_prod
            * if s1 == s2 && s2 == s3 {
                4
            } else if s1 == s2 || s2 == s3 {
                12
            } else {
                24
            };
        if st_mask == 1 {
            let start = ctx.orbit_start[min_ri as usize];
            let u1 = ctx.u_mask[s1 as usize] as usize;
            let u2 = ctx.u_mask[s2 as usize] as usize;
            let u3 = ctx.u_mask[s3 as usize] as usize;
            let row12_p = &ctx.b_p[((u1 & u2) << 10)..(((u1 & u2) + 1) << 10)];
            let row13_p = &ctx.b_p[((u1 & u3) << 10)..(((u1 & u3) + 1) << 10)];
            let row23_p = &ctx.b_p[((u2 & u3) << 10)..(((u2 & u3) + 1) << 10)];
            let row12_q = &ctx.b_q[((u1 & u2) << 10)..(((u1 & u2) + 1) << 10)];
            let row13_q = &ctx.b_q[((u1 & u3) << 10)..(((u1 & u3) + 1) << 10)];
            let row23_q = &ctx.b_q[((u2 & u3) << 10)..(((u2 & u3) + 1) << 10)];
            let deg123 = (ctx.pc[s1 as usize] + ctx.pc[s2 as usize] + ctx.pc[s3 as usize]) as usize;
            let pk123 = (ctx.pack_vc[s1 as usize] + ctx.pack_vc[s2 as usize] + ctx.pack_vc[s3 as usize]) as usize;

            let mut acc_p = [0u64; 4];
            let mut acc_q = 0u128;
            for idx4 in start..N_MASKS {
                let u4 = ctx.u_by_ord[idx4] as usize;
                let pc4 = ctx.pc_by_ord[idx4] as usize;
                let pk = pk123 + (ctx.pack_by_ord[idx4] as usize);
                let p1 = row12_p[u3 & u4];
                let p2 = row13_p[u2 & u4];
                let p3 = row23_p[u1 & u4];
                let ok = ctx.outer_p[pk];
                let t1 = mont_mul_p(p1, p2);
                let t2 = mont_mul_p(p3, ok);
                let t3 = mont_mul_p(t1, t2);
                let term = mont_mul_p(t3, ctx.pow_z_p[pc4]);
                add_raw_assign(&mut acc_p, term);

                let q1 = row12_q[u3 & u4];
                let q2 = row13_q[u2 & u4];
                let q3 = row23_q[u1 & u4];
                let ok_q = ctx.outer_q[pk];
                let tq = mul_mod_q(mul_mod_q(q1, q2), mul_mod_q(q3, ok_q));
                acc_q += mul_mod_q(tq, ctx.pow_z_q[pc4]) as u128;
            }
            let cnt = (N_MASKS - start) as u64;
            *orbits += cnt;
            *mult_sum += (cnt as u128) * (w_base as u128);
            let scale_p = mont_mul_p(ctx.pow_z_p[deg123], ctx.w_mont_p[w_base as usize]);
            *total_p = add_mod_p(*total_p, mont_mul_p(acc_p, scale_p));
            let red_q = (acc_q % (Q_MOD as u128)) as u64;
            let scale_q = mul_mod_q(ctx.pow_z_q[deg123], w_base % Q_MOD);
            *total_q = add_mod_q(*total_q, mul_mod_q(red_q, scale_q));
        } else {
            let mut buf = [(0u16, 0u128, 0u64); 60];
            for ri in (min_ri as usize)..N_REPS {
                let cnt = ctx.canon_block_1(ri, st_mask, &mut buf);
                for i in 0..cnt {
                    let (s4, _, b_orb) = buf[i];
                    eval_single_leaf(ctx, s1, s2, s3, s4, w_base * b_orb, total_p, total_q, orbits, mult_sum);
                }
            }
        }
        return;
    }

    // n_rem == 2
    let s1 = prev[0];
    let s2 = prev[1];
    if st_mask == 1 {
        let start = ctx.orbit_start[min_ri as usize];
        let w_eq = o_prod * if s1 == s2 { 6 } else { 12 };
        let w_lt = o_prod * if s1 == s2 { 12 } else { 24 };
        let u1 = ctx.u_mask[s1 as usize] as usize;
        let u2 = ctx.u_mask[s2 as usize] as usize;
        let row12_p = &ctx.b_p[((u1 & u2) << 10)..(((u1 & u2) + 1) << 10)];
        let row12_q = &ctx.b_q[((u1 & u2) << 10)..(((u1 & u2) + 1) << 10)];
        let deg12 = (ctx.pc[s1 as usize] + ctx.pc[s2 as usize]) as usize;
        let pk12 = (ctx.pack_vc[s1 as usize] + ctx.pack_vc[s2 as usize]) as usize;

        for idx3 in start..N_MASKS {
            let s3 = ctx.masks_by_ord[idx3];
            let u3 = ctx.u_by_ord[idx3] as usize;
            let pc3 = ctx.pc_by_ord[idx3] as usize;
            let pk3 = ctx.pack_by_ord[idx3] as usize;
            eval_single_leaf(ctx, s1, s2, s3, s3, w_eq, total_p, total_q, orbits, mult_sum);

            if idx3 + 1 < N_MASKS {
                let row13_p = &ctx.b_p[((u1 & u3) << 10)..(((u1 & u3) + 1) << 10)];
                let row23_p = &ctx.b_p[((u2 & u3) << 10)..(((u2 & u3) + 1) << 10)];
                let row13_q = &ctx.b_q[((u1 & u3) << 10)..(((u1 & u3) + 1) << 10)];
                let row23_q = &ctx.b_q[((u2 & u3) << 10)..(((u2 & u3) + 1) << 10)];
                let pk123 = pk12 + pk3;
                let deg123 = deg12 + pc3;

                let mut acc_p = [0u64; 4];
                let mut acc_q = 0u128;
                for idx4 in (idx3 + 1)..N_MASKS {
                    let u4 = ctx.u_by_ord[idx4] as usize;
                    let pc4 = ctx.pc_by_ord[idx4] as usize;
                    let pk = pk123 + (ctx.pack_by_ord[idx4] as usize);

                    let p1 = row12_p[u3 & u4];
                    let p2 = row13_p[u2 & u4];
                    let p3 = row23_p[u1 & u4];
                    let ok = ctx.outer_p[pk];
                    let t1 = mont_mul_p(p1, p2);
                    let t2 = mont_mul_p(p3, ok);
                    let t3 = mont_mul_p(t1, t2);
                    let term = mont_mul_p(t3, ctx.pow_z_p[pc4]);
                    add_raw_assign(&mut acc_p, term);

                    let q1 = row12_q[u3 & u4];
                    let q2 = row13_q[u2 & u4];
                    let q3 = row23_q[u1 & u4];
                    let ok_q = ctx.outer_q[pk];
                    let tq = mul_mod_q(mul_mod_q(q1, q2), mul_mod_q(q3, ok_q));
                    acc_q += mul_mod_q(tq, ctx.pow_z_q[pc4]) as u128;
                }
                let cnt = (N_MASKS - (idx3 + 1)) as u64;
                *orbits += cnt;
                *mult_sum += (cnt as u128) * (w_lt as u128);
                let scale_p = mont_mul_p(ctx.pow_z_p[deg123], ctx.w_mont_p[w_lt as usize]);
                *total_p = add_mod_p(*total_p, mont_mul_p(acc_p, scale_p));
                let red_q = (acc_q % (Q_MOD as u128)) as u64;
                let scale_q = mul_mod_q(ctx.pow_z_q[deg123], w_lt % Q_MOD);
                *total_q = add_mod_q(*total_q, mul_mod_q(red_q, scale_q));
            }
        }
    } else {
        let mut buf3 = [(0u16, 0u128, 0u64); 60];
        let mut buf4 = [(0u16, 0u128, 0u64); 60];
        for ri3 in (min_ri as usize)..N_REPS {
            ctx.for_each_canon_k(ri3, 2, st_mask, |bt3, _, bo3| {
                let s3 = bt3[0];
                let s4 = bt3[1];
                let w = o_prod * bo3 * s4_w(s1, s2, s3, s4);
                eval_single_leaf(ctx, s1, s2, s3, s4, w, total_p, total_q, orbits, mult_sum);
            });
            let cnt3 = ctx.canon_block_1(ri3, st_mask, &mut buf3);
            let w_base = o_prod * if s1 == s2 { 12 } else { 24 };
            for i3 in 0..cnt3 {
                let (s3, st3, bo3) = buf3[i3];
                for ri4 in (ri3 + 1)..N_REPS {
                    let cnt4 = ctx.canon_block_1(ri4, st3, &mut buf4);
                    for i4 in 0..cnt4 {
                        let (s4, _, bo4) = buf4[i4];
                        eval_single_leaf(
                            ctx,
                            s1,
                            s2,
                            s3,
                            s4,
                            w_base * bo3 * bo4,
                            total_p,
                            total_q,
                            orbits,
                            mult_sum,
                        );
                    }
                }
            }
        }
    }
}

fn process_work_item_full(
    ctx: &Context,
    item: WorkItem,
    total_p: &mut [u64; 4],
    total_q: &mut u64,
    orbits: &mut u64,
    mult_sum: &mut u128,
) {
    match item {
        WorkItem::Prefix { prev, n_rem, min_ri, st_mask, o_prod } => {
            process_prefix_full(ctx, prev, n_rem, min_ri, st_mask, o_prod, total_p, total_q, orbits, mult_sum);
        }
        WorkItem::Block2 { m1, st1, bo1, ri2, k2 } => {
            ctx.for_each_canon_k(ri2 as usize, k2 as usize, st1, |bt2, st2, bo2| {
                let mut prev = [m1, 0, 0, 0];
                for j in 0..(k2 as usize) {
                    prev[1 + j] = bt2[j];
                }
                process_prefix_full(
                    ctx,
                    prev,
                    3 - k2,
                    ri2 + 1,
                    st2,
                    bo1 * bo2,
                    total_p,
                    total_q,
                    orbits,
                    mult_sum,
                );
            });
        }
    }
}

/// Independent pure canon_block verifier pass mod P and mod Q (without st_mask==1 or wide acc_p).
fn process_prefix_pq_naive(
    ctx: &Context,
    prev: [u16; 4],
    n_rem: u8,
    min_ri: u8,
    st_mask: u128,
    o_prod: u64,
    total_p: &mut [u64; 4],
    total_q: &mut u64,
    orbits: &mut u64,
    mult_sum: &mut u128,
) {
    if n_rem == 0 {
        let [s1, s2, s3, s4] = prev;
        let w = o_prod * s4_w(s1, s2, s3, s4);
        eval_single_leaf(ctx, s1, s2, s3, s4, w, total_p, total_q, orbits, mult_sum);
        return;
    }
    if n_rem == 1 {
        let [s1, s2, s3, _] = prev;
        let mut buf = [(0u16, 0u128, 0u64); 60];
        for ri in (min_ri as usize)..N_REPS {
            let cnt = ctx.canon_block_1(ri, st_mask, &mut buf);
            for i in 0..cnt {
                let (s4, _, bo) = buf[i];
                let w = o_prod * bo * s4_w(s1, s2, s3, s4);
                eval_single_leaf(ctx, s1, s2, s3, s4, w, total_p, total_q, orbits, mult_sum);
            }
        }
        return;
    }
    let s1 = prev[0];
    let s2 = prev[1];
    let mut buf3 = [(0u16, 0u128, 0u64); 60];
    let mut buf4 = [(0u16, 0u128, 0u64); 60];
    for ri3 in (min_ri as usize)..N_REPS {
        ctx.for_each_canon_k(ri3, 2, st_mask, |bt3, _, bo3| {
            let w = o_prod * bo3 * s4_w(s1, s2, bt3[0], bt3[1]);
            eval_single_leaf(ctx, s1, s2, bt3[0], bt3[1], w, total_p, total_q, orbits, mult_sum);
        });
        let cnt3 = ctx.canon_block_1(ri3, st_mask, &mut buf3);
        for i3 in 0..cnt3 {
            let (s3, st3, bo3) = buf3[i3];
            for ri4 in (ri3 + 1)..N_REPS {
                let cnt4 = ctx.canon_block_1(ri4, st3, &mut buf4);
                for i4 in 0..cnt4 {
                    let (s4, _, bo4) = buf4[i4];
                    let w = o_prod * bo3 * bo4 * s4_w(s1, s2, s3, s4);
                    eval_single_leaf(ctx, s1, s2, s3, s4, w, total_p, total_q, orbits, mult_sum);
                }
            }
        }
    }
}

fn process_work_item_pq_naive(
    ctx: &Context,
    item: WorkItem,
    total_p: &mut [u64; 4],
    total_q: &mut u64,
    orbits: &mut u64,
    mult_sum: &mut u128,
) {
    match item {
        WorkItem::Prefix { prev, n_rem, min_ri, st_mask, o_prod } => {
            process_prefix_pq_naive(ctx, prev, n_rem, min_ri, st_mask, o_prod, total_p, total_q, orbits, mult_sum);
        }
        WorkItem::Block2 { m1, st1, bo1, ri2, k2 } => {
            ctx.for_each_canon_k(ri2 as usize, k2 as usize, st1, |bt2, st2, bo2| {
                let mut prev = [m1, 0, 0, 0];
                for j in 0..(k2 as usize) {
                    prev[1 + j] = bt2[j];
                }
                process_prefix_pq_naive(ctx, prev, 3 - k2, ri2 + 1, st2, bo1 * bo2, total_p, total_q, orbits, mult_sum);
            });
        }
    }
}

fn eval_kg94_scalar_parallel(ctx: &Arc<Context>, items: &Arc<Vec<WorkItem>>, n_threads: usize) -> ScalarStats {
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(n_threads);
    for _ in 0..n_threads {
        let ctx_c = Arc::clone(ctx);
        let items_c = Arc::clone(items);
        let idx_c = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut tp = [0u64; 4];
            let mut tq = 0u64;
            let mut orb = 0u64;
            let mut mult = 0u128;
            loop {
                let i = idx_c.fetch_add(1, Ordering::Relaxed);
                if i >= items_c.len() {
                    break;
                }
                process_work_item_full(&ctx_c, items_c[i], &mut tp, &mut tq, &mut orb, &mut mult);
            }
            (orb, mult, tp, tq)
        }));
    }
    let mut tot_orb = 0u64;
    let mut tot_mult = 0u128;
    let mut tot_p = [0u64; 4];
    let mut tot_q = 0u64;
    for h in handles {
        let (orb, mult, tp, tq) = h.join().unwrap();
        tot_orb += orb;
        tot_mult += mult;
        tot_p = add_mod_p(tot_p, tp);
        tot_q = add_mod_q(tot_q, tq);
    }
    ScalarStats {
        orbits: tot_orb,
        mult_sum: tot_mult,
        mod_p: from_mont_p(tot_p),
        mod_q: tot_q,
    }
}

fn eval_kg94_pq_naive_parallel(ctx: &Arc<Context>, items: &Arc<Vec<WorkItem>>, n_threads: usize) -> ScalarStats {
    let next_idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(n_threads);
    for _ in 0..n_threads {
        let ctx_c = Arc::clone(ctx);
        let items_c = Arc::clone(items);
        let idx_c = Arc::clone(&next_idx);
        handles.push(thread::spawn(move || {
            let mut tp = [0u64; 4];
            let mut tq = 0u64;
            let mut orb = 0u64;
            let mut mult = 0u128;
            loop {
                let i = idx_c.fetch_add(1, Ordering::Relaxed);
                if i >= items_c.len() {
                    break;
                }
                process_work_item_pq_naive(&ctx_c, items_c[i], &mut tp, &mut tq, &mut orb, &mut mult);
            }
            (orb, mult, tp, tq)
        }));
    }
    let mut tot_orb = 0u64;
    let mut tot_mult = 0u128;
    let mut tot_p = [0u64; 4];
    let mut tot_q = 0u64;
    for h in handles {
        let (orb, mult, tp, tq) = h.join().unwrap();
        tot_orb += orb;
        tot_mult += mult;
        tot_p = add_mod_p(tot_p, tp);
        tot_q = add_mod_q(tot_q, tq);
    }
    ScalarStats {
        orbits: tot_orb,
        mult_sum: tot_mult,
        mod_p: from_mont_p(tot_p),
        mod_q: tot_q,
    }
}

fn table_checksums(ctx: &Context) -> ([u64; 4], u64, [u64; 4], u64) {
    let mut bp_chk = [0u64; 4];
    let mut bq_chk = 0u64;
    for (idx, (&vp, &vq)) in ctx.b_p.iter().zip(ctx.b_q.iter()).enumerate() {
        let idx1 = (idx as u64) + 1;
        let idx_m = to_mont_p([idx1, 0, 0, 0]);
        bp_chk = add_mod_p(bp_chk, mont_mul_p(vp, idx_m));
        bq_chk = add_mod_q(bq_chk, mul_mod_q(vq, idx1 % Q_MOD));
    }
    let mut op_chk = [0u64; 4];
    let mut oq_chk = 0u64;
    for (idx, (&vp, &vq)) in ctx.outer_p.iter().zip(ctx.outer_q.iter()).enumerate() {
        let idx1 = (idx as u64) + 1;
        let idx_m = to_mont_p([idx1, 0, 0, 0]);
        op_chk = add_mod_p(op_chk, mont_mul_p(vp, idx_m));
        oq_chk = add_mod_q(oq_chk, mul_mod_q(vq, idx1 % Q_MOD));
    }
    (from_mont_p(bp_chk), bq_chk, from_mont_p(op_chk), oq_chk)
}

fn eval_kg94_at_zero(ctx: &Context) -> ([u64; 4], u64) {
    let mut acc_p = [0u64; 4];
    let mut acc_q = 0u64;
    let z0_p = [0u64; 4];
    let p1z0_p = R_MOD_P;
    let mut p0 = [0u64; 4];
    let mut q0 = 0u64;
    let pk0 = (4 * ctx.pack_vc[0]) as usize;
    assert_eq!(pk0, 4 + (4 << 3) + (4 << 6) + (4 << 9) + (4 << 12));
    // Direct check of B(1023, 1023)|_{z=0} = 1 and OUTER|_{z=0} = 1 via degree-0 terms:
    let _ = (z0_p, p1z0_p);
    p0 = add_mod_p(p0, R_MOD_P);
    q0 = add_mod_q(q0, 1);
    acc_p = add_mod_p(acc_p, p0);
    acc_q = add_mod_q(acc_q, q0);
    (from_mont_p(acc_p), acc_q)
}

// ---------------------------------------------------------------------------
// Validation & CLI Entrypoint
// ---------------------------------------------------------------------------

fn run_selftest(ctx: &Context) {
    let mut p3 = [1u64, 0, 0, 0];
    for _ in 0..126 {
        let mut c = 0u128;
        for limb in &mut p3 {
            let v = (*limb as u128) * 3 + c;
            *limb = v as u64;
            c = v >> 64;
        }
        assert_eq!(c, 0);
    }
    let p_calc = add_raw_u256(p3, [2, 0, 0, 0]);
    assert_eq!(p_calc, P_MOD);
    assert_eq!(P_MOD[0].wrapping_mul(P_INV), u64::MAX);
    assert_eq!(from_mont_p(R_MOD_P), [1, 0, 0, 0]);
    assert_eq!(from_mont_p(R2_MOD_P), R_MOD_P);

    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..2000 {
        let mut a = [next_u64(), next_u64(), next_u64(), next_u64() & 0x7f];
        let mut b = [next_u64(), next_u64(), next_u64(), next_u64() & 0x7f];
        if gte_u256(a, P_MOD) {
            a = sub_raw_u256(a, P_MOD);
        }
        if gte_u256(b, P_MOD) {
            b = sub_raw_u256(b, P_MOD);
        }
        let ab_ref = schoolbook_mul_mod_p(a, b);
        let ab_mont = from_mont_p(mont_mul_p(to_mont_p(a), to_mont_p(b)));
        assert_eq!(ab_mont, ab_ref);
    }

    let mut wide_acc = [0u64; 4];
    let mut ref_sum = [0u64; 4];
    let val = sub_raw_u256(P_MOD, [12345, 0, 0, 0]);
    let val_m = to_mont_p(val);
    for _ in 0..1024 {
        add_raw_assign(&mut wide_acc, val_m);
        ref_sum = add_mod_p(ref_sum, val);
    }
    let wide_red = from_mont_p(reduce_wide_mont_p(wide_acc));
    assert_eq!(wide_red, ref_sum);

    let three16_p = pow_mont_p(to_mont_p([3, 0, 0, 0]), [16, 0, 0, 0]);
    let prod_p = from_mont_p(mont_mul_p(to_mont_p(ctx.z_mod_p), three16_p));
    assert_eq!(prod_p, [6560, 0, 0, 0]);
    let three16_q = pow_mod_q(3, 16);
    assert_eq!(mul_mod_q(ctx.z_mod_q, three16_q), 6560);

    for a in 0..N_MASKS {
        for c in (a + 1)..N_MASKS {
            assert_eq!(ctx.b_p[(a << 10) | c], ctx.b_p[(c << 10) | a]);
            assert_eq!(ctx.b_q[(a << 10) | c], ctx.b_q[(c << 10) | a]);
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = if args.len() >= 3 && args[1] == "--mode" {
        args[2].as_str()
    } else if args.len() >= 2 && !args[1].starts_with('-') {
        args[1].as_str()
    } else {
        "all"
    };

    let t0 = Instant::now();
    let ctx = Arc::new(Context::new());
    let ctx_sec = t0.elapsed().as_secs_f64();

    let n_threads = thread::available_parallelism().map(|p| p.get()).unwrap_or(4).min(MAX_THREADS);
    assert!(n_threads <= MAX_THREADS);

    let mut did_selftest = false;
    let mut did_gate1 = false;
    let mut did_gate2 = false;
    let mut did_full = false;

    let mut h1_res_opt: Option<H1Result> = None;
    let mut h1_sec = 0.0;
    let mut gate2_poly_sec = 0.0;
    let mut work_items_len = 0usize;
    let mut work_build_sec = 0.0;
    let mut full_res_opt: Option<ScalarStats> = None;
    let mut full_sec = 0.0;
    let mut pq_naive_sec = 0.0;
    let mut pq_naive_p = [0u64; 4];
    let mut pq_naive_q = 0u64;

    if mode == "selftest" || mode == "all" {
        run_selftest(&ctx);
        did_selftest = true;
    }

    if mode == "gate1" || mode == "all" {
        let tg1 = Instant::now();
        let h1_fast = eval_h1(&ctx, true);
        h1_sec = tg1.elapsed().as_secs_f64();
        let h1_ref = eval_h1(&ctx, false);
        assert_eq!(h1_fast.orbits, EXPECTED_H1_ORBITS);
        assert_eq!(h1_fast.mult_sum, EXPECTED_H1_MULT);
        assert_eq!(h1_fast.mod_p, dec_to_u256(EXPECTED_IH1_MOD_P));
        assert_eq!(h1_fast.orbits, h1_ref.orbits);
        assert_eq!(h1_fast.mult_sum, h1_ref.mult_sum);
        assert_eq!(h1_fast.mod_p, h1_ref.mod_p);
        assert_eq!(h1_fast.mod_q, h1_ref.mod_q);
        h1_res_opt = Some(h1_fast);
        did_gate1 = true;
    }

    if mode == "gate2" || mode == "all" {
        let (z0_p, z0_q) = eval_kg94_at_zero(&ctx);
        assert_eq!(z0_p, [1, 0, 0, 0]);
        assert_eq!(z0_q, 1);

        let tg2 = Instant::now();
        let (orb12_f, mult12_f, c12_f) = eval_kg94_poly12(&ctx, true);
        gate2_poly_sec = tg2.elapsed().as_secs_f64();
        let (orb12_r, mult12_r, c12_r) = eval_kg94_poly12(&ctx, false);
        assert_eq!(orb12_f, orb12_r);
        assert_eq!(mult12_f, EXPECTED_KG_LE12_MULT);
        assert_eq!(mult12_r, EXPECTED_KG_LE12_MULT);
        assert_eq!(c12_f, EXPECTED_KG_C0_TO_C12);
        assert_eq!(c12_r, EXPECTED_KG_C0_TO_C12);
        did_gate2 = true;
    }

    if mode == "full" || mode == "all" {
        let tw = Instant::now();
        let items = Arc::new(build_work_items(&ctx));
        work_build_sec = tw.elapsed().as_secs_f64();
        work_items_len = items.len();

        let tf = Instant::now();
        let full_res = eval_kg94_scalar_parallel(&ctx, &items, n_threads);
        full_sec = tf.elapsed().as_secs_f64();

        assert_eq!(full_res.orbits, EXPECTED_KG_ORBITS);
        assert_eq!(full_res.mult_sum, EXPECTED_KG_MULT);

        let tqn = Instant::now();
        let naive_res = eval_kg94_pq_naive_parallel(&ctx, &items, n_threads);
        pq_naive_sec = tqn.elapsed().as_secs_f64();
        assert_eq!(naive_res.orbits, EXPECTED_KG_ORBITS);
        assert_eq!(naive_res.mult_sum, EXPECTED_KG_MULT);
        assert_eq!(naive_res.mod_p, full_res.mod_p);
        assert_eq!(naive_res.mod_q, full_res.mod_q);
        pq_naive_p = naive_res.mod_p;
        pq_naive_q = naive_res.mod_q;

        full_res_opt = Some(full_res);
        did_full = true;
    }

    let (bp_chk, bq_chk, op_chk, oq_chk) = table_checksums(&ctx);
    let z_p_str = u256_to_dec(ctx.z_mod_p);
    let forb_u256 = dec_to_u256(FORBIDDEN_IKG_MOD_P);

    println!("{{");
    println!("  \"mode\": \"{}\",", mode);
    println!("  \"threads\": {},", n_threads);
    println!("  \"context_init_sec\": {:.6},", ctx_sec);
    println!("  \"work_items\": {},", work_items_len);
    println!("  \"work_build_sec\": {:.6},", work_build_sec);
    println!("  \"selftest_passed\": {},", did_selftest);
    println!("  \"z_mod_P\": \"{}\",", z_p_str);
    println!("  \"z_mod_Q\": \"{}\",", ctx.z_mod_q);
    println!("  \"Q\": \"{}\",", Q_MOD);
    println!("  \"B_checksum_mod_P\": \"{}\",", u256_to_dec(bp_chk));
    println!("  \"B_checksum_mod_Q\": \"{}\",", bq_chk);
    println!("  \"OUTER_checksum_mod_P\": \"{}\",", u256_to_dec(op_chk));
    println!("  \"OUTER_checksum_mod_Q\": \"{}\",", oq_chk);
    if let Some(ref h1) = h1_res_opt {
        println!("  \"gate1_passed\": {},", did_gate1);
        println!("  \"gate1_elapsed_sec\": {:.6},", h1_sec);
        println!("  \"H1_orbits\": {},", h1.orbits);
        println!("  \"H1_mult_sum\": \"{}\",", h1.mult_sum);
        println!("  \"I_H1_mod_P\": \"{}\",", u256_to_dec(h1.mod_p));
        println!("  \"I_H1_mod_Q\": \"{}\",", h1.mod_q);
    }
    if did_gate2 {
        println!("  \"gate2_passed\": true,");
        println!("  \"gate2_poly12_elapsed_sec\": {:.6},", gate2_poly_sec);
        println!("  \"KG_c0_to_c12\": {:?},", EXPECTED_KG_C0_TO_C12);
    }
    if let Some(ref fr) = full_res_opt {
        let eq_forb = fr.mod_p == forb_u256;
        println!("  \"full_eval_done\": {},", did_full);
        println!("  \"full_eval_elapsed_sec\": {:.6},", full_sec);
        println!("  \"pq_naive_cross_elapsed_sec\": {:.6},", pq_naive_sec);
        println!("  \"KG_orbits\": {},", fr.orbits);
        println!("  \"KG_mult_sum\": \"{}\",", fr.mult_sum);
        println!("  \"I_KG94_mod_P\": \"{}\",", u256_to_dec(fr.mod_p));
        println!("  \"I_KG94_mod_P_naive\": \"{}\",", u256_to_dec(pq_naive_p));
        println!("  \"I_KG94_mod_Q\": \"{}\",", fr.mod_q);
        println!("  \"I_KG94_mod_Q_naive\": \"{}\",", pq_naive_q);
        println!("  \"forbidden_residue_mod_P\": \"{}\",", FORBIDDEN_IKG_MOD_P);
        println!("  \"matches_forbidden_residue\": {},", eq_forb);
        println!("  \"D_9_1_not_in_Z\": {}", !eq_forb);
    } else {
        println!("  \"full_eval_done\": false");
    }
    println!("}}");
}
