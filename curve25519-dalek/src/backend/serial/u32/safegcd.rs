// -*- mode: rust; -*-
//
// This file is part of curve25519-dalek.
// See LICENSE for licensing information.

//! Division steps (safegcd) for inversion and division in the field of integers modulo
//! \\(p = 2\^{255} - 19\\), on \\(32\\)-bit words.
//!
//! This is `backend::serial::u64::safegcd` on \\(32\\)-bit words, with \\(64\\)-bit
//! intermediate values only: the words are half as long, so a round has about half as many
//! steps and the operands twice as many limbs. There are \\(20\\) rounds of \\(30\\) steps,
//! in two runs of \\(15\\), \\(600\\) steps for the \\(588\\) that a \\(255\\)-bit modulus
//! needs, and the cofactors start from the constant \\(2\^{-600}\\).
//!
//! The code follows the Lean definition of `Safegcd.scaledDivR` in
//! `lean/Proofs/Helpers/Safegcd/`, function by function, at 32-bit words: its extraction by
//! Aeneas is proved equal to it.
//!
//! There is no branch on the operands: the decisions of the division steps are turned into
//! masks, the two selections outside the steps, in `freeze` and for the sign of the result, go
//! through `subtle`, and the loops have fixed lengths.

use super::constants;
use super::field::FieldElement2625;
use subtle::{Choice, ConditionallySelectable};

/// The number of division steps in a run.
const RUN: u32 = 15;

/// The number of division steps in a round, which has two runs.
const K: u32 = 2 * RUN;

/// The number of rounds: `20 * 30 = 600` division steps, for the 588 that a 255-bit modulus
/// needs.
const ROUNDS: u32 = 20;

// ---------------------------------------------------------------------------
// Words
// ---------------------------------------------------------------------------

/// `a - b - c` for a borrow `c` of `0` or `1`, as a word and a borrow of `0` or `1`: the top
/// bit of the difference computed on 64 bits.
#[inline(always)]
fn subb(a: u32, b: u32, c: u32) -> (u32, u32) {
    let z = (a as u64).wrapping_sub(b as u64).wrapping_sub(c as u64);
    (z as u32, (z >> 63) as u32)
}

/// `a * f + b * g + c` for unsigned `a`, `b` and signed `f`, `g`, `c` (in two's complement),
/// as a low word and a signed high word.
#[inline(always)]
fn smul_add2(a: u32, b: u32, f: u32, g: u32, c: u32) -> (u32, u32) {
    let fz = f as i32 as i64 as u64;
    let gz = g as i32 as i64 as u64;
    let cz = c as i32 as i64 as u64;
    let z = (a as u64)
        .wrapping_mul(fz)
        .wrapping_add((b as u64).wrapping_mul(gz))
        .wrapping_add(cz);
    (z as u32, (z >> 32) as u32)
}

/// `a * f + b * g + c` for signed `a`, `b`, `f`, `g`, `c` (in two's complement), as a low word
/// and a signed high word.
#[inline(always)]
fn ssmul_add2(a: u32, b: u32, f: u32, g: u32, c: u32) -> (u32, u32) {
    let az = a as i32 as i64 as u64;
    let bz = b as i32 as i64 as u64;
    let fz = f as i32 as i64 as u64;
    let gz = g as i32 as i64 as u64;
    let cz = c as i32 as i64 as u64;
    let z = az
        .wrapping_mul(fz)
        .wrapping_add(bz.wrapping_mul(gz))
        .wrapping_add(cz);
    (z as u32, (z >> 32) as u32)
}

// ---------------------------------------------------------------------------
// Division steps, on words
// ---------------------------------------------------------------------------

/// The state of a run of division steps: the counter `zeta`, which stands for
/// `-delta - 1/2`, the lowest word of `f` halved, as `f` is always odd, the lowest word of `g`,
/// and the two rows of the transition matrix. The entries of a row are signed and in
/// `(-2^15, 2^15]`; a row `(u, v)` is packed in one word as `u + 2^16 * v`, modulo `2^32`.
#[derive(Copy, Clone)]
struct Inner {
    /// The counter, `-delta - 1/2`.
    zeta: u32,
    /// The lowest word of `f`, halved.
    hf: u32,
    /// The lowest word of `g`.
    g: u32,
    /// The row of `f` in the transition matrix, packed.
    uv: u32,
    /// The row of `g` in the transition matrix, packed.
    qr: u32,
}

/// The transition matrix of a round, four signed words, and the counter after the round.
#[derive(Copy, Clone)]
struct Matrix {
    /// The counter after the round.
    zeta: u32,
    /// The row `(u, v)` of `f`.
    u: u32,
    v: u32,
    /// The row `(q, r)` of `g`.
    q: u32,
    r: u32,
}

/// One division step. With `delta > 0`, that is `zeta < 0`, and `g` odd, `(delta, f, g)`
/// becomes `(1 - delta, g, (g - f) / 2)`; otherwise it becomes
/// `(1 + delta, f, (g + (g mod 2) * f) / 2)`.
///
/// The two decisions are masks. With `f = 2 * hf + 1` and `g` odd, `(g - f) / 2` is
/// `g / 2 - hf` and `(g + f) / 2` is `g / 2 + hf + 1`, with `g / 2` rounded down: the new `g`
/// is `g / 2` plus, when `g` is odd, `hf + 1` or its opposite, which is the complement of `hf`
/// plus one. Halving before adding keeps the chain of operations from one step to the next
/// short. The row of `g` receives the row of `f` or its opposite in the same cases, and the
/// row of `f` is doubled instead of halving the one of `g`. The packing is linear, so that
/// these operations on packed rows act on their entries.
#[inline(always)]
fn inner_step(s: Inner) -> Inner {
    let pos = 0u32.wrapping_sub(s.zeta >> 31);
    let odd = 0u32.wrapping_sub(s.g & 1);
    let swap = pos & odd;
    let hg = s.g >> 1;
    Inner {
        zeta: (s.zeta ^ swap).wrapping_sub(1),
        hf: s.hf ^ ((s.hf ^ hg) & swap),
        g: hg.wrapping_add((s.hf ^ pos).wrapping_add(1) & odd),
        uv: (s.uv ^ ((s.uv ^ s.qr) & swap)) << 1,
        qr: s.qr.wrapping_add((s.uv ^ pos).wrapping_sub(pos) & odd),
    }
}

/// The two entries of a packed row, as signed words. After the 15 steps of a run they are in
/// `(-2^15, 2^15]`: adding `2^15 - 1` to each makes both halves nonnegative.
#[inline(always)]
fn unpack_row(uv: u32) -> (u32, u32) {
    let t = uv.wrapping_add(0x7fff7fff);
    (
        (t & 0xffff).wrapping_sub(0x7fff),
        (t >> 16).wrapping_sub(0x7fff),
    )
}

/// A run of 15 division steps from the identity matrix. The words `hf` and `g` only have to
/// be right in their low bits, and lose one of them per step.
#[inline(always)]
fn run(zeta: u32, hf: u32, g: u32) -> Inner {
    let mut s = Inner {
        zeta,
        hf,
        g,
        uv: 1,
        qr: 0x1_0000,
    };
    let mut i = 0u32;
    while i < RUN {
        s = inner_step(s);
        i += 1;
    }
    s
}

/// The division steps of a round: two runs of 15 steps on the lowest words of `f` and `g`,
/// and the product of their two matrices. After them, `u * f + v * g` and `q * f + r * g` are
/// `2^30` times the new `f` and `g`.
#[inline(always)]
fn inner(zeta: u32, f: u32, g: u32) -> Matrix {
    let s1 = run(zeta, f >> 1, g);
    let s2 = run(s1.zeta, s1.hf, s1.g);
    let (u1, v1) = unpack_row(s1.uv);
    let (q1, r1) = unpack_row(s1.qr);
    let (u2, v2) = unpack_row(s2.uv);
    let (q2, r2) = unpack_row(s2.qr);
    Matrix {
        zeta: s2.zeta,
        u: u2.wrapping_mul(u1).wrapping_add(v2.wrapping_mul(q1)),
        v: u2.wrapping_mul(v1).wrapping_add(v2.wrapping_mul(r1)),
        q: q2.wrapping_mul(u1).wrapping_add(r2.wrapping_mul(q1)),
        r: q2.wrapping_mul(v1).wrapping_add(r2.wrapping_mul(r1)),
    }
}

// ---------------------------------------------------------------------------
// Eight limbs
// ---------------------------------------------------------------------------

/// The eight low limbs of the nine-limb value `(r, c)` shifted right by `S` bits, for
/// `0 < S < 32`.
#[inline(always)]
fn shr_low<const S: u32>(r: &[u32; 8], c: u32) -> [u32; 8] {
    [
        (r[0] >> S) | (r[1] << (32 - S)),
        (r[1] >> S) | (r[2] << (32 - S)),
        (r[2] >> S) | (r[3] << (32 - S)),
        (r[3] >> S) | (r[4] << (32 - S)),
        (r[4] >> S) | (r[5] << (32 - S)),
        (r[5] >> S) | (r[6] << (32 - S)),
        (r[6] >> S) | (r[7] << (32 - S)),
        (r[7] >> S) | (c << (32 - S)),
    ]
}

/// `(a * f + b * g) / 2^K` for `a` and `b` on eight limbs in two's complement and signed words
/// `f` and `g`: the division is exact, and the result is in two's complement.
#[inline(always)]
fn apply_row(a: &[u32; 8], b: &[u32; 8], f: u32, g: u32) -> [u32; 8] {
    let (r0, c0) = smul_add2(a[0], b[0], f, g, 0);
    let (r1, c1) = smul_add2(a[1], b[1], f, g, c0);
    let (r2, c2) = smul_add2(a[2], b[2], f, g, c1);
    let (r3, c3) = smul_add2(a[3], b[3], f, g, c2);
    let (r4, c4) = smul_add2(a[4], b[4], f, g, c3);
    let (r5, c5) = smul_add2(a[5], b[5], f, g, c4);
    let (r6, c6) = smul_add2(a[6], b[6], f, g, c5);
    let (r7, c7) = ssmul_add2(a[7], b[7], f, g, c6);
    shr_low::<K>(&[r0, r1, r2, r3, r4, r5, r6, r7], c7)
}

/// `a - b` modulo `2^256`, and the borrow, `0` or `1`.
fn sub8(a: &[u32; 8], b: &[u32; 8]) -> ([u32; 8], u32) {
    let (r0, c0) = subb(a[0], b[0], 0);
    let (r1, c1) = subb(a[1], b[1], c0);
    let (r2, c2) = subb(a[2], b[2], c1);
    let (r3, c3) = subb(a[3], b[3], c2);
    let (r4, c4) = subb(a[4], b[4], c3);
    let (r5, c5) = subb(a[5], b[5], c4);
    let (r6, c6) = subb(a[6], b[6], c5);
    let (r7, c7) = subb(a[7], b[7], c6);
    ([r0, r1, r2, r3, r4, r5, r6, r7], c7)
}

// ---------------------------------------------------------------------------
// Cofactors
// ---------------------------------------------------------------------------

/// The first limb of `2^32 * p`, for limbs of 26 and 25 bits. Added to a row of cofactors, the
/// limbs of `2^32 * p` keep every limb nonnegative.
const P32_0: u64 = ((1 << 26) - 19) << 32;

/// Each of the limbs of `2^32 * p` at odd positions.
const P32_ODD: u64 = ((1 << 25) - 1) << 32;

/// Each of the limbs of `2^32 * p` at even positions, after the first one.
const P32_EVEN: u64 = ((1 << 26) - 1) << 32;

/// `c + a * f + b * g` on 64 bits, for signed words `f` and `g` (in two's complement).
#[inline(always)]
fn cof_limb(c: u64, a: u32, b: u32, f: u32, g: u32) -> u64 {
    c.wrapping_add((a as u64).wrapping_mul(f as i32 as i64 as u64))
        .wrapping_add((b as u64).wrapping_mul(g as i32 as i64 as u64))
}

/// `u * f + v * g` in the field, for signed words `f` and `g` whose absolute values add up to
/// at most `2^30`, and limbs of `u` and `v` below `2^26`. There is no division by a power of
/// two, and no decision on the cofactors: each limb is `u[i] * f + v[i] * g` plus a limb of
/// `2^32 * p`, which keeps it nonnegative, and `reduce` carries.
#[inline(always)]
fn cof_row(u: &FieldElement2625, v: &FieldElement2625, f: u32, g: u32) -> FieldElement2625 {
    debug_assert!(u.0[0] < (1 << 26));
    debug_assert!(u.0[1] < (1 << 26));
    debug_assert!(u.0[2] < (1 << 26));
    debug_assert!(u.0[3] < (1 << 26));
    debug_assert!(u.0[4] < (1 << 26));
    debug_assert!(u.0[5] < (1 << 26));
    debug_assert!(u.0[6] < (1 << 26));
    debug_assert!(u.0[7] < (1 << 26));
    debug_assert!(u.0[8] < (1 << 26));
    debug_assert!(u.0[9] < (1 << 26));
    debug_assert!(v.0[0] < (1 << 26));
    debug_assert!(v.0[1] < (1 << 26));
    debug_assert!(v.0[2] < (1 << 26));
    debug_assert!(v.0[3] < (1 << 26));
    debug_assert!(v.0[4] < (1 << 26));
    debug_assert!(v.0[5] < (1 << 26));
    debug_assert!(v.0[6] < (1 << 26));
    debug_assert!(v.0[7] < (1 << 26));
    debug_assert!(v.0[8] < (1 << 26));
    debug_assert!(v.0[9] < (1 << 26));

    FieldElement2625::reduce([
        cof_limb(P32_0, u.0[0], v.0[0], f, g),
        cof_limb(P32_ODD, u.0[1], v.0[1], f, g),
        cof_limb(P32_EVEN, u.0[2], v.0[2], f, g),
        cof_limb(P32_ODD, u.0[3], v.0[3], f, g),
        cof_limb(P32_EVEN, u.0[4], v.0[4], f, g),
        cof_limb(P32_ODD, u.0[5], v.0[5], f, g),
        cof_limb(P32_EVEN, u.0[6], v.0[6], f, g),
        cof_limb(P32_ODD, u.0[7], v.0[7], f, g),
        cof_limb(P32_EVEN, u.0[8], v.0[8], f, g),
        cof_limb(P32_ODD, u.0[9], v.0[9], f, g),
    ])
}

// ---------------------------------------------------------------------------
// Rounds
// ---------------------------------------------------------------------------

/// The state of the algorithm: the counter `zeta`, which stands for `-delta - 1/2`, the
/// operands `f`, `g` on eight limbs in two's complement, and their cofactors `d`, `e` as
/// field elements.
#[derive(Copy, Clone)]
struct State {
    /// The counter, `-delta - 1/2`.
    zeta: u32,
    /// The operand `f`, and its cofactor.
    f: [u32; 8],
    d: FieldElement2625,
    /// The operand `g`, and its cofactor.
    g: [u32; 8],
    e: FieldElement2625,
}

/// One round: the division steps run on the lowest words of the operands, and their
/// transition matrix is applied to the operands and to the cofactors.
#[inline(always)]
fn round(s: &State) -> State {
    let t = inner(s.zeta, s.f[0], s.g[0]);
    State {
        zeta: t.zeta,
        f: apply_row(&s.f, &s.g, t.u, t.v),
        d: cof_row(&s.d, &s.e, t.u, t.v),
        g: apply_row(&s.f, &s.g, t.q, t.r),
        e: cof_row(&s.d, &s.e, t.q, t.r),
    }
}

// ---------------------------------------------------------------------------
// The field of integers modulo 2^255 - 19
// ---------------------------------------------------------------------------

/// The modulus `2^255 - 19` on eight 32-bit limbs. Since `2^255 - 1` is 255 ones, `p` is that
/// minus 18 in the lowest limb.
const P: [u32; 8] = [
    u32::MAX - 18,
    u32::MAX,
    u32::MAX,
    u32::MAX,
    u32::MAX,
    u32::MAX,
    u32::MAX,
    u32::MAX >> 1,
];

/// The low 26 bits of a word: a limb of a field element at an even position.
const LOW_26_BITS: u32 = (1 << 26) - 1;

/// The low 25 bits of a word: a limb of a field element at an odd position.
const LOW_25_BITS: u32 = (1 << 25) - 1;

/// The canonical representative in `[0, p)` of a field element with limbs below `2^26` at
/// even positions and below `2^25 + 2^18` at odd ones, on eight 32-bit limbs: a carry pass, a
/// packing and one conditional subtraction.
#[inline(always)]
fn freeze(a: &FieldElement2625) -> [u32; 8] {
    debug_assert!(a.0[0] < (1 << 26));
    debug_assert!(a.0[1] < (1 << 25) + (1 << 18));
    debug_assert!(a.0[2] < (1 << 26));
    debug_assert!(a.0[3] < (1 << 25) + (1 << 18));
    debug_assert!(a.0[4] < (1 << 26));
    debug_assert!(a.0[5] < (1 << 25) + (1 << 18));
    debug_assert!(a.0[6] < (1 << 26));
    debug_assert!(a.0[7] < (1 << 25) + (1 << 18));
    debug_assert!(a.0[8] < (1 << 26));
    debug_assert!(a.0[9] < (1 << 25) + (1 << 18));

    let s0 = a.0[0];
    let s1 = a.0[1] + (s0 >> 26);
    let s2 = a.0[2] + (s1 >> 25);
    let s3 = a.0[3] + (s2 >> 26);
    let s4 = a.0[4] + (s3 >> 25);
    let s5 = a.0[5] + (s4 >> 26);
    let s6 = a.0[6] + (s5 >> 25);
    let s7 = a.0[7] + (s6 >> 26);
    let s8 = a.0[8] + (s7 >> 25);
    let s9 = a.0[9] + (s8 >> 26);
    let r0 = s0 & LOW_26_BITS;
    let r1 = s1 & LOW_25_BITS;
    let r2 = s2 & LOW_26_BITS;
    let r3 = s3 & LOW_25_BITS;
    let r4 = s4 & LOW_26_BITS;
    let r5 = s5 & LOW_25_BITS;
    let r6 = s6 & LOW_26_BITS;
    let r7 = s7 & LOW_25_BITS;
    let r8 = s8 & LOW_26_BITS;
    let r9 = s9 & LOW_25_BITS;
    let c = s9 >> 25;
    // the pieces of a word do not overlap
    let packed = [
        r0 + (r1 << 26),
        (r1 >> 6) + (r2 << 19),
        (r2 >> 13) + (r3 << 13),
        (r3 >> 19) + (r4 << 6),
        r5 + (r6 << 25),
        (r6 >> 7) + (r7 << 19),
        (r7 >> 13) + (r8 << 12),
        (r8 >> 20) + (r9 << 6) + (c << 31),
    ];
    // `packed` when the subtraction borrows, the difference otherwise
    let (r, borrow) = sub8(&packed, &P);
    <[u32; 8]>::conditional_select(&r, &packed, Choice::from(borrow as u8))
}

/// `u * 2^600 / z` in the field, and zero if `z` is zero: the division steps on the modulus
/// and the canonical representative of `z`, with the cofactor of `z` started at `u`. The limbs
/// of `z` are below `2^26` at even positions and below `2^25 + 2^18` at odd ones, those of `u`
/// and of the result are below `2^26`.
fn scaled_div(u: &FieldElement2625, z: &FieldElement2625) -> FieldElement2625 {
    let mut s = State {
        zeta: u32::MAX,
        f: P,
        d: FieldElement2625::ZERO,
        g: freeze(z),
        e: *u,
    };
    let mut i = 1u32;
    while i < ROUNDS {
        s = round(&s);
        i += 1;
    }
    // in the last round only `f` and its cofactor are needed: `f` ends on `1` or `-1` when
    // `z` is not zero, and its sign goes to the cofactor, through the row of the matrix
    let t = inner(s.zeta, s.f[0], s.g[0]);
    let f = apply_row(&s.f, &s.g, t.u, t.v);
    let neg = Choice::from((f[7] >> 31) as u8);
    let u1 = u32::conditional_select(&t.u, &0u32.wrapping_sub(t.u), neg);
    let v1 = u32::conditional_select(&t.v, &0u32.wrapping_sub(t.v), neg);
    cof_row(&s.d, &s.e, u1, v1)
}

/// The inverse of a field element modulo `2^255 - 19`; the inverse of zero is zero. The limbs
/// of the input are below `2^26` at even positions and below `2^25 + 2^18` at odd ones, those
/// of the result are below `2^26`.
#[inline(never)]
pub(crate) fn invert(z: &FieldElement2625) -> FieldElement2625 {
    scaled_div(&constants::SAFEGCD_SCALE, z)
}

/// The quotient `x / z` of two field elements modulo `2^255 - 19`; a quotient by zero is zero.
/// The limbs of `z` are below `2^26` at even positions and below `2^25 + 2^18` at odd ones,
/// those of `x` and of the result are below `2^26`. This is one run of the division steps,
/// started from `x * 2^-600`.
#[inline(never)]
pub(crate) fn divide(x: &FieldElement2625, z: &FieldElement2625) -> FieldElement2625 {
    scaled_div(&(x * &constants::SAFEGCD_SCALE), z)
}

#[cfg(test)]
mod test {
    use super::*;

    /// One division step on integers, on `(zeta, f, g)` with `zeta = -delta - 1/2`.
    fn divstep(zeta: i32, f: i64, g: i64) -> (i32, i64, i64) {
        if zeta < 0 && g & 1 == 1 {
            (-zeta - 2, g, (g - f) / 2)
        } else {
            (zeta - 1, f, (g + (g & 1) * f) / 2)
        }
    }

    /// The canonical bytes of a field element, as eight 32-bit words.
    fn canonical_words(a: &FieldElement2625) -> [u32; 8] {
        let bytes = a.to_bytes();
        core::array::from_fn(|i| (0..4).fold(0, |w, j| w | (bytes[4 * i + j] as u32) << (8 * j)))
    }

    /// The limbs of the modulus.
    const P_LIMBS: [u32; 10] = [
        (1 << 26) - 19,
        (1 << 25) - 1,
        (1 << 26) - 1,
        (1 << 25) - 1,
        (1 << 26) - 1,
        (1 << 25) - 1,
        (1 << 26) - 1,
        (1 << 25) - 1,
        (1 << 26) - 1,
        (1 << 25) - 1,
    ];

    #[test]
    fn scale_is_two_pow_minus_600() {
        let two = FieldElement2625::from_limbs([2, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let mut x = constants::SAFEGCD_SCALE;
        for _ in 0..K * ROUNDS {
            x = &x * &two;
        }
        assert_eq!(x.to_bytes(), FieldElement2625::ONE.to_bytes());
    }

    #[test]
    fn modulus_and_its_multiple() {
        // `P` is `2^255 - 19`, and the limbs added to the cofactors are those of `2^32 * p`
        assert_eq!(
            P,
            [
                0xffffffed,
                u32::MAX,
                u32::MAX,
                u32::MAX,
                u32::MAX,
                u32::MAX,
                u32::MAX,
                0x7fffffff
            ]
        );
        assert_eq!(P32_0, (P_LIMBS[0] as u64) << 32);
        assert_eq!(P32_ODD, (P_LIMBS[1] as u64) << 32);
        assert_eq!(P32_EVEN, (P_LIMBS[2] as u64) << 32);
    }

    #[test]
    fn freeze_edge_cases() {
        // zero, one, minus one, the modulus as an element, and the largest limbs allowed
        let even = (1u32 << 26) - 1;
        let odd = (1u32 << 25) + (1 << 18) - 1;
        for a in [
            FieldElement2625::ZERO,
            FieldElement2625::ONE,
            FieldElement2625::MINUS_ONE,
            FieldElement2625::from_limbs(P_LIMBS),
            FieldElement2625::from_limbs([even, odd, even, odd, even, odd, even, odd, even, odd]),
        ] {
            assert_eq!(freeze(&a), canonical_words(&a));
        }
        assert_eq!(freeze(&FieldElement2625::from_limbs(P_LIMBS)), [0; 8]);
    }

    proptest::proptest! {
        /// The matrix of a round is that of 30 division steps on integers.
        #[test]
        fn proptest_inner_matches_division_steps(
            zeta in -600i32..600,
            f in proptest::num::i32::ANY,
            g in proptest::num::i32::ANY,
        ) {
            let f = f | 1;
            let (mut z1, mut f1, mut g1) = (zeta, f as i64, g as i64);
            for _ in 0..K {
                (z1, f1, g1) = divstep(z1, f1, g1);
            }
            let t = inner(zeta as u32, f as u32, g as u32);
            let (u, v) = (t.u as i32 as i64, t.v as i32 as i64);
            let (q, r) = (t.q as i32 as i64, t.r as i32 as i64);

            proptest::prop_assert_eq!(t.zeta as i32, z1);
            proptest::prop_assert_eq!(u * f as i64 + v * g as i64, f1 << K);
            proptest::prop_assert_eq!(q * f as i64 + r * g as i64, g1 << K);
        }

        /// A row applied to operands of one limb, against the same computation on 64 bits.
        #[test]
        fn proptest_apply_row_matches_i64(
            a in proptest::num::u32::ANY,
            b in proptest::num::u32::ANY,
            f in -(1i32 << 29)..=(1 << 29),
            g in -(1i32 << 29)..=(1 << 29),
        ) {
            let z = (a as i64 * f as i64 + b as i64 * g as i64) >> K;
            let sign = (z >> 63) as u32;

            proptest::prop_assert_eq!(
                apply_row(&[a, 0, 0, 0, 0, 0, 0, 0], &[b, 0, 0, 0, 0, 0, 0, 0], f as u32, g as u32),
                [z as u32, (z >> 32) as u32, sign, sign, sign, sign, sign, sign]
            );
        }

        /// `freeze` returns the canonical value, also on limbs that are not fully reduced.
        #[test]
        fn proptest_freeze_matches_to_bytes(
            x_bytes in proptest::array::uniform32(proptest::num::u8::ANY),
            y_bytes in proptest::array::uniform32(proptest::num::u8::ANY),
        ) {
            let x = FieldElement2625::from_bytes(&x_bytes);
            let y = &x * &FieldElement2625::from_bytes(&y_bytes);

            proptest::prop_assert_eq!(freeze(&x), canonical_words(&x));
            proptest::prop_assert_eq!(freeze(&y), canonical_words(&y));
        }
    }
}
