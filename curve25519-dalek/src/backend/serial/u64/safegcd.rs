//! Division steps (safegcd) for inversion and division in the field of integers modulo
//! `2^255 - 19`.
//!
//! The division steps are those of Bernstein and Yang (<https://eprint.iacr.org/2019/266>),
//! started from `delta = 1/2`: by Theorem 1 of Bernstein, Chen, Harrison, Huang, Maxwell, Wang,
//! Wuille and Yang, "Accelerating and verifying constant-time modular inversion" (EUROCRYPT
//! 2026), 588 steps bring `g` to zero for a 255-bit modulus. Here there are 10 rounds of 59
//! steps.
//!
//! A division step reads the sign of `delta` and the lowest bit of `g`, so the 59 steps of a
//! round run on the lowest words of `f` and `g` alone, while their transition matrix is
//! accumulated; the matrix is then applied to `f` and `g`, four 64-bit limbs in two's
//! complement, with an exact division by `2^59`, and to the cofactors. The steps of a round
//! are split in two runs, of 30 and 29 steps, so that the two entries of a row of the matrix of
//! a run share one word; the matrix of the round is the product of those of its runs.
//!
//! The cofactors only matter modulo `p`: they are field elements. A round applies a row of
//! the transition matrix to them limb by limb, with no division by `2^59`: over the 590 steps
//! they pick up a factor `2^590`, which is removed by starting from the constant `2^-590`. A
//! quotient `x / y` costs one multiplication more than an inverse: the cofactors only go
//! through linear combinations, so starting from `x * 2^-590` instead of `2^-590` multiplies
//! the result by `x`.
//!
//! The code follows the Lean definition of `Safegcd.scaledDivR` in
//! `lean/Proofs/Helpers/Safegcd/`, function by function, at 64-bit words: its extraction by
//! Aeneas is proved equal to it.
//!
//! There is no branch on the operands: decisions are turned into masks, and the loops have
//! fixed lengths.

use super::field::FieldElement51;

/// The number of division steps in the two runs of a round, and in a round.
pub const K1: u32 = 30;
pub const K2: u32 = 29;
pub const K: u32 = K1 + K2;

/// The number of rounds: `10 * 59 = 590` division steps, for the 588 that a 255-bit modulus
/// needs.
pub const ROUNDS: u32 = 10;

// ---------------------------------------------------------------------------
// Words
// ---------------------------------------------------------------------------

/// `a` if `c`, `b` otherwise, without branching.
#[inline(always)]
pub fn select(c: bool, a: u64, b: u64) -> u64 {
    b ^ (0u64.wrapping_sub(c as u64) & (a ^ b))
}

/// `a - b - c`, as a word and a borrow.
#[inline(always)]
pub fn subb(a: u64, b: u64, c: bool) -> (u64, bool) {
    let z = (a as u128).wrapping_sub(b as u128).wrapping_sub(c as u128);
    (z as u64, (z >> 127) != 0)
}

/// `a * f + b * g + c` for unsigned `a`, `b` and signed `f`, `g`, `c` (in two's complement),
/// as a low word and a signed high word.
#[inline(always)]
pub fn smul_add2(a: u64, b: u64, f: u64, g: u64, c: u64) -> (u64, u64) {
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
pub fn ssmul_add2(a: u64, b: u64, f: u64, g: u64, c: u64) -> (u64, u64) {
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
#[derive(Clone, Copy)]
pub struct Inner {
    pub zeta: u64,
    pub hf: u64,
    pub g: u64,
    pub uv: u64,
    pub qr: u64,
}

/// The transition matrix of a round, four signed words, and the counter after the round.
#[derive(Clone, Copy)]
pub struct Matrix {
    pub zeta: u64,
    pub u: u64,
    pub v: u64,
    pub q: u64,
    pub r: u64,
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
pub fn inner_step(s: Inner) -> Inner {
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
pub fn unpack_row(uv: u64) -> (u64, u64) {
    let t = uv.wrapping_add(0x7FFFFFFF7FFFFFFF);
    (
        (t & 0xFFFFFFFF).wrapping_sub(0x7FFFFFFF),
        (t >> 32).wrapping_sub(0x7FFFFFFF),
    )
}

/// A run of `N` division steps, for `N <= 30`, from the identity matrix. The words `hf` and
/// `g` only have to be right in their low bits, and lose one of them per step.
#[inline(always)]
pub fn run<const N: u32>(zeta: u64, hf: u64, g: u64) -> Inner {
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
pub fn inner(zeta: u64, f: u64, g: u64) -> Matrix {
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
pub fn shr_low<const S: u32>(r: &[u64; 4], c: u64) -> [u64; 4] {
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
pub fn apply_row(a: &[u64; 4], b: &[u64; 4], f: u64, g: u64) -> [u64; 4] {
    let (r0, c0) = smul_add2(a[0], b[0], f, g, 0);
    let (r1, c1) = smul_add2(a[1], b[1], f, g, c0);
    let (r2, c2) = smul_add2(a[2], b[2], f, g, c1);
    let (r3, c3) = ssmul_add2(a[3], b[3], f, g, c2);
    shr_low::<K>(&[r0, r1, r2, r3], c3)
}

/// `a - b` modulo `2^256`, and the borrow.
pub fn sub4(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let (r0, c0) = subb(a[0], b[0], false);
    let (r1, c1) = subb(a[1], b[1], c0);
    let (r2, c2) = subb(a[2], b[2], c1);
    let (r3, c3) = subb(a[3], b[3], c2);
    ([r0, r1, r2, r3], c3)
}

/// `a` if `c`, `b` otherwise, limb by limb.
pub fn select4(c: bool, a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    [
        select(c, a[0], b[0]),
        select(c, a[1], b[1]),
        select(c, a[2], b[2]),
        select(c, a[3], b[3]),
    ]
}

// ---------------------------------------------------------------------------
// Cofactors
// ---------------------------------------------------------------------------

const MASK51: u64 = (1u64 << 51) - 1;

/// The limbs of `2^61 * p` in radix `2^51`: the first one, and the four others. Added to a
/// row of cofactors, they keep every limb nonnegative.
pub const P61_0: u128 = 0xfffffffffffda000000000000000;
pub const P61_I: u128 = 0xffffffffffffe000000000000000;

/// `c + a * f + b * g` on 128 bits, for signed words `f` and `g` (in two's complement).
#[inline(always)]
pub fn cof_limb(c: u128, a: u64, b: u64, f: u64, g: u64) -> u128 {
    c.wrapping_add((a as u128).wrapping_mul(f as i64 as i128 as u128))
        .wrapping_add((b as u128).wrapping_mul(g as i64 as i128 as u128))
}

/// The field element with limbs `c0, ..., c4` in radix `2^51`, each below `2^113`: the carry
/// chain that ends a field multiplication, with the last carry on 62 bits. The limbs of the
/// result are below `2^52`.
#[inline(always)]
pub fn carry_wide(c0: u128, c1: u128, c2: u128, c3: u128, c4: u128) -> FieldElement51 {
    let c1 = c1 + (((c0 >> 51) as u64) as u128);
    let c2 = c2 + (((c1 >> 51) as u64) as u128);
    let c3 = c3 + (((c2 >> 51) as u64) as u128);
    let c4 = c4 + (((c3 >> 51) as u64) as u128);
    let carry = (c4 >> 51) as u64;
    let r0 = (((c0 as u64) & MASK51) as u128) + (carry as u128) * 19;
    FieldElement51([
        (r0 as u64) & MASK51,
        ((c1 as u64) & MASK51) + ((r0 >> 51) as u64),
        (c2 as u64) & MASK51,
        (c3 as u64) & MASK51,
        (c4 as u64) & MASK51,
    ])
}

/// `u * f + v * g` in the field, negated when `neg` is set, for signed words `f` and `g`
/// whose absolute values add up to at most `2^59`, and limbs of `u` and `v` below `2^52`.
/// There is no division by a power of two, and no decision on the cofactors: each limb is
/// `u[i] * f + v[i] * g` plus a limb of `2^61 * p`, which keeps it nonnegative.
#[inline(always)]
pub fn cof_row(
    u: &FieldElement51,
    v: &FieldElement51,
    f: u64,
    g: u64,
    neg: bool,
) -> FieldElement51 {
    let f = select(neg, 0u64.wrapping_sub(f), f);
    let g = select(neg, 0u64.wrapping_sub(g), g);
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
#[derive(Clone, Copy)]
pub struct State {
    pub zeta: u64,
    pub f: [u64; 4],
    pub d: FieldElement51,
    pub g: [u64; 4],
    pub e: FieldElement51,
}

/// One round: the division steps run on the lowest words of the operands, and their
/// transition matrix is applied to the operands and to the cofactors.
#[inline(always)]
pub fn round(s: &State) -> State {
    let t = inner(s.zeta, s.f[0], s.g[0]);
    State {
        zeta: t.zeta,
        f: apply_row(&s.f, &s.g, t.u, t.v),
        d: cof_row(&s.d, &s.e, t.u, t.v, false),
        g: apply_row(&s.f, &s.g, t.q, t.r),
        e: cof_row(&s.d, &s.e, t.q, t.r, false),
    }
}

// ---------------------------------------------------------------------------
// The field of integers modulo 2^255 - 19
// ---------------------------------------------------------------------------

/// The modulus `2^255 - 19`.
pub const P: [u64; 4] = [
    0xFFFFFFFFFFFFFFED,
    0xFFFFFFFFFFFFFFFF,
    0xFFFFFFFFFFFFFFFF,
    0x7FFFFFFFFFFFFFFF,
];

/// The canonical representative in `[0, p)` of a field element given by five limbs of at most
/// `2^51 + 2^23`, on four 64-bit limbs: a carry pass, a packing and one conditional subtraction.
pub fn freeze(a: &[u64; 5]) -> [u64; 4] {
    let s0 = a[0];
    let s1 = a[1].wrapping_add(s0 >> 51);
    let s2 = a[2].wrapping_add(s1 >> 51);
    let s3 = a[3].wrapping_add(s2 >> 51);
    let s4 = a[4].wrapping_add(s3 >> 51);
    let r0 = s0 & MASK51;
    let r1 = s1 & MASK51;
    let r2 = s2 & MASK51;
    let r3 = s3 & MASK51;
    let r4 = s4 & MASK51;
    let c = s4 >> 51;
    let packed = [
        r0.wrapping_add(r1 << 51),
        (r1 >> 13).wrapping_add(r2 << 38),
        (r2 >> 26).wrapping_add(r3 << 25),
        (r3 >> 39).wrapping_add(r4 << 12).wrapping_add(c << 63),
    ];
    let (r, borrow) = sub4(&packed, &P);
    select4(borrow, &packed, &r)
}

/// `2^-590` in the field: the cofactors pick up a factor `2^K` in every round,
/// `2^(K * ROUNDS) = 2^590` in all.
pub const SCALE: FieldElement51 = FieldElement51([
    0x19e2375022099,
    0x7e3a264b2b41f,
    0x6b1490aa31a3c,
    0x30ab636449c02,
    0x276508b241770,
]);

/// `u * 2^590 / z` in the field, and zero if `z` is zero: the division steps on the modulus
/// and the canonical representative of `z`, with the cofactor of `z` started at `u`. The limbs
/// of `z` are at most `2^51 + 2^23`, those of `u` and of the result are below `2^52`.
pub fn scaled_div(u: &FieldElement51, z: &[u64; 5]) -> FieldElement51 {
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
    // `z` is not zero, and its sign goes to the cofactor
    let t = inner(s.zeta, s.f[0], s.g[0]);
    let f = apply_row(&s.f, &s.g, t.u, t.v);
    cof_row(&s.d, &s.e, t.u, t.v, (f[3] >> 63) == 1)
}

/// The inverse of a field element modulo `2^255 - 19`; the inverse of zero is zero. The limbs
/// of the input are at most `2^51 + 2^23`, those of the result are below `2^52`.
#[inline(never)]
pub fn invert(z: &[u64; 5]) -> FieldElement51 {
    scaled_div(&SCALE, z)
}

/// The quotient `x / z` of two field elements modulo `2^255 - 19`; a quotient by zero is zero.
/// The limbs of `z` are at most `2^51 + 2^23`, those of `x` are below `2^54`, and those of the
/// result are below `2^52`. This is one run of the division steps, started from `x * 2^-590`.
#[inline(never)]
pub fn divide(x: &FieldElement51, z: &[u64; 5]) -> FieldElement51 {
    scaled_div(&(x * &SCALE), z)
}
