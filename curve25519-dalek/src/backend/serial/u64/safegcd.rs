// -*- mode: rust; -*-
//
// This file is part of curve25519-dalek.
// See LICENSE for licensing information.

//! Division steps (safegcd) for inversion and division in the field of integers modulo
//! \\(p = 2\^{255} - 19\\), on \\(64\\)-bit words.
//!
//! The division steps are those of Bernstein and Yang (<https://eprint.iacr.org/2019/266>),
//! started from \\(\delta = 1/2\\): by Theorem 1 of Bernstein, Chen, Harrison, Huang, Maxwell,
//! Wang, Wuille and Yang, "Accelerating and verifying constant-time modular inversion"
//! (EUROCRYPT 2026), \\(588\\) steps bring \\(g\\) to zero for a \\(255\\)-bit modulus. Here
//! there are \\(10\\) rounds of \\(59\\) steps.
//!
//! A division step reads the sign of \\(\delta\\) and the lowest bit of \\(g\\), so the
//! \\(59\\) steps of a round run on the lowest words of \\(f\\) and \\(g\\) alone, while their
//! transition matrix is accumulated; the matrix is then applied to \\(f\\) and \\(g\\), four
//! \\(64\\)-bit limbs in two's complement, with an exact division by \\(2\^{59}\\), and to the
//! cofactors. The steps of a round are split in two runs, of \\(30\\) and \\(29\\) steps, so
//! that the two entries of a row of the matrix of a run share one word; the matrix of the
//! round is the product of those of its runs.
//!
//! The cofactors only matter modulo \\(p\\): they are field elements. A round applies a row
//! of the transition matrix to them limb by limb, with no division by \\(2\^{59}\\): over the
//! \\(590\\) steps they pick up a factor \\(2\^{590}\\), which is removed by starting from the
//! constant \\(2\^{-590}\\). A quotient \\(x / y\\) costs one multiplication more than an
//! inverse: the cofactors only go through linear combinations, so starting from
//! \\(x \cdot 2\^{-590}\\) instead of \\(2\^{-590}\\) multiplies the result by \\(x\\).
//!
//! The code follows the Lean definition of `Safegcd.scaledDivR` in
//! `lean/Proofs/Helpers/Safegcd/`, function by function, at 64-bit words: its extraction by
//! Aeneas is proved equal to it.
//!
//! There is no branch on the operands: the decisions of the division steps are turned into
//! masks, the two selections outside the steps, in `freeze` and for the sign of the result, go
//! through `subtle`, and the loops have fixed lengths.

use super::constants;
use super::field::{FieldElement51, p_times};
use subtle::{Choice, ConditionallySelectable};

/// The number of division steps in the first run of a round.
const K1: u32 = 30;

/// The number of division steps in the second run of a round.
const K2: u32 = 29;

/// The number of division steps in a round.
const K: u32 = K1 + K2;

/// The number of rounds: `10 * 59 = 590` division steps, for the 588 that a 255-bit modulus
/// needs.
const ROUNDS: u32 = 10;

// ---------------------------------------------------------------------------
// Words
// ---------------------------------------------------------------------------

/// `a - b - c` for a borrow `c` of `0` or `1`, as a word and a borrow of `0` or `1`: the top
/// bit of the difference computed on 128 bits.
#[inline(always)]
fn subb(a: u64, b: u64, c: u64) -> (u64, u64) {
    let z = (a as u128).wrapping_sub(b as u128).wrapping_sub(c as u128);
    (z as u64, (z >> 127) as u64)
}

/// `a * f + b * g + c` for unsigned `a`, `b` and signed `f`, `g`, `c` (in two's complement),
/// as a low word and a signed high word.
#[inline(always)]
fn smul_add2(a: u64, b: u64, f: u64, g: u64, c: u64) -> (u64, u64) {
    let fz = f as i64 as i128 as u128;
    let gz = g as i64 as i128 as u128;
    let cz = c as i64 as i128 as u128;
    let z = (a as u128)
        .wrapping_mul(fz)
        .wrapping_add((b as u128).wrapping_mul(gz))
        .wrapping_add(cz);
    (z as u64, (z >> 64) as u64)
}

/// `a * f + b * g + c` for signed `a`, `b`, `f`, `g`, `c` (in two's complement), as a low word
/// and a signed high word.
#[inline(always)]
fn ssmul_add2(a: u64, b: u64, f: u64, g: u64, c: u64) -> (u64, u64) {
    let az = a as i64 as i128 as u128;
    let bz = b as i64 as i128 as u128;
    let fz = f as i64 as i128 as u128;
    let gz = g as i64 as i128 as u128;
    let cz = c as i64 as i128 as u128;
    let z = az
        .wrapping_mul(fz)
        .wrapping_add(bz.wrapping_mul(gz))
        .wrapping_add(cz);
    (z as u64, (z >> 64) as u64)
}

// ---------------------------------------------------------------------------
// Division steps, on words
// ---------------------------------------------------------------------------

/// The state of a run of division steps: the counter `zeta`, which stands for
/// `-delta - 1/2`, the lowest word of `f` halved, as `f` is always odd, the lowest word of `g`,
/// and the two rows of the transition matrix. The entries of a row are signed and at most
/// `2^30` in absolute value; a row `(u, v)` is packed in one word as `u + 2^32 * v`, modulo
/// `2^64`.
#[derive(Copy, Clone)]
struct Inner {
    /// The counter, `-delta - 1/2`.
    zeta: u64,
    /// The lowest word of `f`, halved.
    hf: u64,
    /// The lowest word of `g`.
    g: u64,
    /// The row of `f` in the transition matrix, packed.
    uv: u64,
    /// The row of `g` in the transition matrix, packed.
    qr: u64,
}

/// The transition matrix of a round, four signed words, and the counter after the round.
#[derive(Copy, Clone)]
struct Matrix {
    /// The counter after the round.
    zeta: u64,
    /// The row `(u, v)` of `f`.
    u: u64,
    v: u64,
    /// The row `(q, r)` of `g`.
    q: u64,
    r: u64,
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
    let pos = 0u64.wrapping_sub(s.zeta >> 63);
    let odd = 0u64.wrapping_sub(s.g & 1);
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

/// The two entries of a packed row, as signed words. After at most 30 steps they are in
/// `[-2^30, 2^30]`: adding `2^31 - 1` to each makes both halves nonnegative.
#[inline(always)]
fn unpack_row(uv: u64) -> (u64, u64) {
    let t = uv.wrapping_add(0x7fffffff7fffffff);
    (
        (t & 0xffffffff).wrapping_sub(0x7fffffff),
        (t >> 32).wrapping_sub(0x7fffffff),
    )
}

/// A run of `N` division steps, for `N <= 30`, from the identity matrix. The words `hf` and
/// `g` only have to be right in their low bits, and lose one of them per step.
#[inline(always)]
fn run<const N: u32>(zeta: u64, hf: u64, g: u64) -> Inner {
    let mut s = Inner {
        zeta,
        hf,
        g,
        uv: 1,
        qr: 0x1_0000_0000,
    };
    let mut i = 0u32;
    while i < N {
        s = inner_step(s);
        i += 1;
    }
    s
}

/// The division steps of a round: a run of 30 steps and a run of 29 steps on the lowest
/// words of `f` and `g`, and the product of their two matrices. After them, `u * f + v * g`
/// and `q * f + r * g` are `2^59` times the new `f` and `g`.
#[inline(always)]
fn inner(zeta: u64, f: u64, g: u64) -> Matrix {
    let s1 = run::<K1>(zeta, f >> 1, g);
    let s2 = run::<K2>(s1.zeta, s1.hf, s1.g);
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
// Four limbs
// ---------------------------------------------------------------------------

/// The four low limbs of the five-limb value `(r, c)` shifted right by `S` bits, for
/// `0 < S < 64`.
#[inline(always)]
fn shr_low<const S: u32>(r: &[u64; 4], c: u64) -> [u64; 4] {
    [
        (r[0] >> S) | (r[1] << (64 - S)),
        (r[1] >> S) | (r[2] << (64 - S)),
        (r[2] >> S) | (r[3] << (64 - S)),
        (r[3] >> S) | (c << (64 - S)),
    ]
}

/// `(a * f + b * g) / 2^K` for `a` and `b` on four limbs in two's complement and signed words
/// `f` and `g`: the division is exact, and the result is in two's complement.
#[inline(always)]
fn apply_row(a: &[u64; 4], b: &[u64; 4], f: u64, g: u64) -> [u64; 4] {
    let (r0, c0) = smul_add2(a[0], b[0], f, g, 0);
    let (r1, c1) = smul_add2(a[1], b[1], f, g, c0);
    let (r2, c2) = smul_add2(a[2], b[2], f, g, c1);
    let (r3, c3) = ssmul_add2(a[3], b[3], f, g, c2);
    shr_low::<K>(&[r0, r1, r2, r3], c3)
}

/// `a - b` modulo `2^256`, and the borrow, `0` or `1`.
fn sub4(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], u64) {
    let (r0, c0) = subb(a[0], b[0], 0);
    let (r1, c1) = subb(a[1], b[1], c0);
    let (r2, c2) = subb(a[2], b[2], c1);
    let (r3, c3) = subb(a[3], b[3], c2);
    ([r0, r1, r2, r3], c3)
}

// ---------------------------------------------------------------------------
// Cofactors
// ---------------------------------------------------------------------------

/// The low 51 bits of a word: a limb of a field element.
const LOW_51_BIT_MASK: u64 = (1u64 << 51) - 1;

/// The first limb of `2^61 * p` in radix `2^51`. Added to a row of cofactors, the limbs of
/// `2^61 * p` keep every limb nonnegative.
const P61_0: u128 = (p_times(1)[0] as u128) << 61;

/// Each of the four other limbs of `2^61 * p` in radix `2^51`.
const P61_I: u128 = (p_times(1)[1] as u128) << 61;

/// `c + a * f + b * g` on 128 bits, for signed words `f` and `g` (in two's complement).
#[inline(always)]
fn cof_limb(c: u128, a: u64, b: u64, f: u64, g: u64) -> u128 {
    c.wrapping_add((a as u128).wrapping_mul(f as i64 as i128 as u128))
        .wrapping_add((b as u128).wrapping_mul(g as i64 as i128 as u128))
}

/// The field element with limbs `c0, ..., c4` in radix `2^51`, each below `2^113`: the carry
/// chain that ends a field multiplication, with the last carry on 62 bits. The limbs of the
/// result are below `2^52`.
#[inline(always)]
fn carry_wide(c0: u128, c1: u128, c2: u128, c3: u128, c4: u128) -> FieldElement51 {
    let c1 = c1 + (((c0 >> 51) as u64) as u128);
    let c2 = c2 + (((c1 >> 51) as u64) as u128);
    let c3 = c3 + (((c2 >> 51) as u64) as u128);
    let c4 = c4 + (((c3 >> 51) as u64) as u128);
    let carry = (c4 >> 51) as u64;
    let r0 = (((c0 as u64) & LOW_51_BIT_MASK) as u128) + (carry as u128) * 19;
    FieldElement51([
        (r0 as u64) & LOW_51_BIT_MASK,
        ((c1 as u64) & LOW_51_BIT_MASK) + ((r0 >> 51) as u64),
        (c2 as u64) & LOW_51_BIT_MASK,
        (c3 as u64) & LOW_51_BIT_MASK,
        (c4 as u64) & LOW_51_BIT_MASK,
    ])
}

/// `u * f + v * g` in the field, for signed words `f` and `g` whose absolute values add up to
/// at most `2^59`, and limbs of `u` and `v` below `2^52`. There is no division by a power of
/// two, and no decision on the cofactors: each limb is `u[i] * f + v[i] * g` plus a limb of
/// `2^61 * p`, which keeps it nonnegative.
#[inline(always)]
fn cof_row(u: &FieldElement51, v: &FieldElement51, f: u64, g: u64) -> FieldElement51 {
    debug_assert!(u.0[0] < (1 << 52));
    debug_assert!(u.0[1] < (1 << 52));
    debug_assert!(u.0[2] < (1 << 52));
    debug_assert!(u.0[3] < (1 << 52));
    debug_assert!(u.0[4] < (1 << 52));
    debug_assert!(v.0[0] < (1 << 52));
    debug_assert!(v.0[1] < (1 << 52));
    debug_assert!(v.0[2] < (1 << 52));
    debug_assert!(v.0[3] < (1 << 52));
    debug_assert!(v.0[4] < (1 << 52));

    carry_wide(
        cof_limb(P61_0, u.0[0], v.0[0], f, g),
        cof_limb(P61_I, u.0[1], v.0[1], f, g),
        cof_limb(P61_I, u.0[2], v.0[2], f, g),
        cof_limb(P61_I, u.0[3], v.0[3], f, g),
        cof_limb(P61_I, u.0[4], v.0[4], f, g),
    )
}

// ---------------------------------------------------------------------------
// Rounds
// ---------------------------------------------------------------------------

/// The state of the algorithm: the counter `zeta`, which stands for `-delta - 1/2`, the
/// operands `f`, `g` on four limbs in two's complement, and their cofactors `d`, `e` as
/// field elements.
#[derive(Copy, Clone)]
struct State {
    /// The counter, `-delta - 1/2`.
    zeta: u64,
    /// The operand `f`, and its cofactor.
    f: [u64; 4],
    d: FieldElement51,
    /// The operand `g`, and its cofactor.
    g: [u64; 4],
    e: FieldElement51,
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

/// The modulus `2^255 - 19` on four 64-bit limbs. Since `2^255 - 1` is 255 ones, `p` is that
/// minus 18 in the lowest limb.
const P: [u64; 4] = [u64::MAX - 18, u64::MAX, u64::MAX, u64::MAX >> 1];

/// The canonical representative in `[0, p)` of a field element with limbs of at most
/// `2^51 + 2^23`, on four 64-bit limbs: a carry pass, a packing and one conditional subtraction.
#[inline(always)]
fn freeze(a: &FieldElement51) -> [u64; 4] {
    debug_assert!(a.0[0] <= (1 << 51) + (1 << 23));
    debug_assert!(a.0[1] <= (1 << 51) + (1 << 23));
    debug_assert!(a.0[2] <= (1 << 51) + (1 << 23));
    debug_assert!(a.0[3] <= (1 << 51) + (1 << 23));
    debug_assert!(a.0[4] <= (1 << 51) + (1 << 23));

    let s0 = a.0[0];
    let s1 = a.0[1] + (s0 >> 51);
    let s2 = a.0[2] + (s1 >> 51);
    let s3 = a.0[3] + (s2 >> 51);
    let s4 = a.0[4] + (s3 >> 51);
    let r0 = s0 & LOW_51_BIT_MASK;
    let r1 = s1 & LOW_51_BIT_MASK;
    let r2 = s2 & LOW_51_BIT_MASK;
    let r3 = s3 & LOW_51_BIT_MASK;
    let r4 = s4 & LOW_51_BIT_MASK;
    let c = s4 >> 51;
    // the pieces of a word do not overlap
    let packed = [
        r0 + (r1 << 51),
        (r1 >> 13) + (r2 << 38),
        (r2 >> 26) + (r3 << 25),
        (r3 >> 39) + (r4 << 12) + (c << 63),
    ];
    // `packed` when the subtraction borrows, the difference otherwise
    let (r, borrow) = sub4(&packed, &P);
    <[u64; 4]>::conditional_select(&r, &packed, Choice::from(borrow as u8))
}

/// `u * 2^590 / z` in the field, and zero if `z` is zero: the division steps on the modulus
/// and the canonical representative of `z`, with the cofactor of `z` started at `u`. The limbs
/// of `z` are at most `2^51 + 2^23`, those of `u` and of the result are below `2^52`.
fn scaled_div(u: &FieldElement51, z: &FieldElement51) -> FieldElement51 {
    let mut s = State {
        zeta: u64::MAX,
        f: P,
        d: FieldElement51::ZERO,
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
    let neg = Choice::from((f[3] >> 63) as u8);
    let u1 = u64::conditional_select(&t.u, &0u64.wrapping_sub(t.u), neg);
    let v1 = u64::conditional_select(&t.v, &0u64.wrapping_sub(t.v), neg);
    cof_row(&s.d, &s.e, u1, v1)
}

/// The inverse of a field element modulo `2^255 - 19`; the inverse of zero is zero. The limbs
/// of the input are at most `2^51 + 2^23`, those of the result are below `2^52`.
#[inline(never)]
pub(crate) fn invert(z: &FieldElement51) -> FieldElement51 {
    scaled_div(&constants::SAFEGCD_SCALE, z)
}

/// The quotient `x / z` of two field elements modulo `2^255 - 19`; a quotient by zero is zero.
/// The limbs of `z` are at most `2^51 + 2^23`, those of `x` are below `2^54`, and those of the
/// result are below `2^52`. This is one run of the division steps, started from `x * 2^-590`.
#[inline(never)]
pub(crate) fn divide(x: &FieldElement51, z: &FieldElement51) -> FieldElement51 {
    scaled_div(&(x * &constants::SAFEGCD_SCALE), z)
}

#[cfg(test)]
mod test {
    use super::*;

    /// One division step on integers, on `(zeta, f, g)` with `zeta = -delta - 1/2`.
    fn divstep(zeta: i64, f: i128, g: i128) -> (i64, i128, i128) {
        if zeta < 0 && g & 1 == 1 {
            (-zeta - 2, g, (g - f) / 2)
        } else {
            (zeta - 1, f, (g + (g & 1) * f) / 2)
        }
    }

    /// The canonical bytes of a field element, as four 64-bit words.
    fn canonical_words(a: &FieldElement51) -> [u64; 4] {
        let bytes = a.to_bytes();
        core::array::from_fn(|i| (0..8).fold(0, |w, j| w | (bytes[8 * i + j] as u64) << (8 * j)))
    }

    #[test]
    fn scale_is_two_pow_minus_590() {
        let two = FieldElement51::from_limbs([2, 0, 0, 0, 0]);
        let mut x = constants::SAFEGCD_SCALE;
        for _ in 0..K * ROUNDS {
            x = &x * &two;
        }
        assert_eq!(x.to_bytes(), FieldElement51::ONE.to_bytes());
    }

    #[test]
    fn modulus_and_its_multiple() {
        // `P` is `2^255 - 19`, and the limbs added to the cofactors are those of `2^61 * p`
        assert_eq!(
            P,
            [0xffffffffffffffed, u64::MAX, u64::MAX, 0x7fffffffffffffff]
        );
        assert_eq!(P61_0, 0xfffffffffffda000000000000000);
        assert_eq!(P61_I, 0xffffffffffffe000000000000000);
    }

    #[test]
    fn freeze_edge_cases() {
        // zero, one, minus one, the modulus as an element, and the largest limbs allowed
        let top = (1u64 << 51) + (1 << 23);
        for a in [
            FieldElement51::ZERO,
            FieldElement51::ONE,
            FieldElement51::MINUS_ONE,
            FieldElement51::from_limbs(p_times(1)),
            FieldElement51::from_limbs([top; 5]),
        ] {
            assert_eq!(freeze(&a), canonical_words(&a));
        }
        assert_eq!(freeze(&FieldElement51::from_limbs(p_times(1))), [0; 4]);
    }

    proptest::proptest! {
        /// The matrix of a round is that of 59 division steps on integers.
        #[test]
        fn proptest_inner_matches_division_steps(
            zeta in -600i64..600,
            f in proptest::num::i64::ANY,
            g in proptest::num::i64::ANY,
        ) {
            let f = f | 1;
            let (mut z1, mut f1, mut g1) = (zeta, f as i128, g as i128);
            for _ in 0..K {
                (z1, f1, g1) = divstep(z1, f1, g1);
            }
            let t = inner(zeta as u64, f as u64, g as u64);
            let (u, v) = (t.u as i64 as i128, t.v as i64 as i128);
            let (q, r) = (t.q as i64 as i128, t.r as i64 as i128);

            proptest::prop_assert_eq!(t.zeta as i64, z1);
            proptest::prop_assert_eq!(u * f as i128 + v * g as i128, f1 << K);
            proptest::prop_assert_eq!(q * f as i128 + r * g as i128, g1 << K);
        }

        /// A row applied to operands of one limb, against the same computation on 128 bits.
        #[test]
        fn proptest_apply_row_matches_i128(
            a in proptest::num::u64::ANY,
            b in proptest::num::u64::ANY,
            f in -(1i64 << 58)..=(1 << 58),
            g in -(1i64 << 58)..=(1 << 58),
        ) {
            let z = (a as i128 * f as i128 + b as i128 * g as i128) >> K;
            let sign = (z >> 127) as u64;

            proptest::prop_assert_eq!(
                apply_row(&[a, 0, 0, 0], &[b, 0, 0, 0], f as u64, g as u64),
                [z as u64, (z >> 64) as u64, sign, sign]
            );
        }

        /// `freeze` returns the canonical value, also on limbs that are not fully reduced.
        #[test]
        fn proptest_freeze_matches_to_bytes(
            x_bytes in proptest::array::uniform32(proptest::num::u8::ANY),
            y_bytes in proptest::array::uniform32(proptest::num::u8::ANY),
        ) {
            let x = FieldElement51::from_bytes(&x_bytes);
            let y = &x * &FieldElement51::from_bytes(&y_bytes);

            proptest::prop_assert_eq!(freeze(&x), canonical_words(&x));
            proptest::prop_assert_eq!(freeze(&y), canonical_words(&y));
        }
    }
}
