//! Division steps (safegcd) for inversion and division in the field of integers modulo
//! `2^255 - 19`.
//!
//! This is `backend::serial::u64::safegcd` on 32-bit words, with 64-bit intermediate values
//! only: the words are half as long, so a round has about half as many steps and the operands
//! twice as many limbs. There are 20 rounds of 30 steps, in two runs of 15, 600 steps for the
//! 588 that a 255-bit modulus needs, and the cofactors start from the constant `2^-600`.
//!
//! The code follows the Lean definition of `Safegcd.scaledDivR` in
//! `lean/Proofs/Helpers/Safegcd/`, function by function, at 32-bit words: its extraction by
//! Aeneas is proved equal to it.
//!
//! There is no branch on the operands: decisions are turned into masks, and the loops have
//! fixed lengths.

use super::field::FieldElement2625;

/// The number of division steps in a run, and in a round, which has two runs.
pub const RUN: u32 = 15;
pub const K: u32 = 2 * RUN;

/// The number of rounds: `20 * 30 = 600` division steps, for the 588 that a 255-bit modulus
/// needs.
pub const ROUNDS: u32 = 20;

// ---------------------------------------------------------------------------
// Words
// ---------------------------------------------------------------------------

/// `a` if `c`, `b` otherwise, without branching.
#[inline(always)]
pub fn select(c: bool, a: u32, b: u32) -> u32 {
    b ^ (0u32.wrapping_sub(c as u32) & (a ^ b))
}

/// `a - b - c`, as a word and a borrow: the top bit of the difference computed on 64 bits.
#[inline(always)]
pub fn subb(a: u32, b: u32, c: bool) -> (u32, bool) {
    let z = (a as u64).wrapping_sub(b as u64).wrapping_sub(c as u64);
    (z as u32, (z >> 63) != 0)
}

/// `a * f + b * g + c` for unsigned `a`, `b` and signed `f`, `g`, `c` (in two's complement),
/// as a low word and a signed high word.
#[inline(always)]
pub fn smul_add2(a: u32, b: u32, f: u32, g: u32, c: u32) -> (u32, u32) {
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
pub fn ssmul_add2(a: u32, b: u32, f: u32, g: u32, c: u32) -> (u32, u32) {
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
#[derive(Clone, Copy)]
pub struct Inner {
    pub zeta: u32,
    pub hf: u32,
    pub g: u32,
    pub uv: u32,
    pub qr: u32,
}

/// The transition matrix of a round, four signed words, and the counter after the round.
#[derive(Clone, Copy)]
pub struct Matrix {
    pub zeta: u32,
    pub u: u32,
    pub v: u32,
    pub q: u32,
    pub r: u32,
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
pub fn unpack_row(uv: u32) -> (u32, u32) {
    let t = uv.wrapping_add(0x7FFF7FFF);
    (
        (t & 0xFFFF).wrapping_sub(0x7FFF),
        (t >> 16).wrapping_sub(0x7FFF),
    )
}

/// A run of 15 division steps from the identity matrix. The words `hf` and `g` only have to
/// be right in their low bits, and lose one of them per step.
#[inline(always)]
pub fn run(zeta: u32, hf: u32, g: u32) -> Inner {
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
pub fn inner(zeta: u32, f: u32, g: u32) -> Matrix {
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
pub fn shr_low<const S: u32>(r: &[u32; 8], c: u32) -> [u32; 8] {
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
pub fn apply_row(a: &[u32; 8], b: &[u32; 8], f: u32, g: u32) -> [u32; 8] {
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

/// `a - b` modulo `2^256`, and the borrow.
pub fn sub8(a: &[u32; 8], b: &[u32; 8]) -> ([u32; 8], bool) {
    let (r0, c0) = subb(a[0], b[0], false);
    let (r1, c1) = subb(a[1], b[1], c0);
    let (r2, c2) = subb(a[2], b[2], c1);
    let (r3, c3) = subb(a[3], b[3], c2);
    let (r4, c4) = subb(a[4], b[4], c3);
    let (r5, c5) = subb(a[5], b[5], c4);
    let (r6, c6) = subb(a[6], b[6], c5);
    let (r7, c7) = subb(a[7], b[7], c6);
    ([r0, r1, r2, r3, r4, r5, r6, r7], c7)
}

/// `a` if `c`, `b` otherwise, limb by limb.
pub fn select8(c: bool, a: &[u32; 8], b: &[u32; 8]) -> [u32; 8] {
    [
        select(c, a[0], b[0]),
        select(c, a[1], b[1]),
        select(c, a[2], b[2]),
        select(c, a[3], b[3]),
        select(c, a[4], b[4]),
        select(c, a[5], b[5]),
        select(c, a[6], b[6]),
        select(c, a[7], b[7]),
    ]
}

// ---------------------------------------------------------------------------
// Cofactors
// ---------------------------------------------------------------------------

/// The limbs of `2^32 * p` for the limbs of 26 and 25 bits: the first one, those at odd
/// positions, and the others at even positions. Added to a row of cofactors, they keep every
/// limb nonnegative.
pub const P32_0: u64 = 0x3ffffed00000000;
pub const P32_ODD: u64 = 0x1ffffff00000000;
pub const P32_EVEN: u64 = 0x3ffffff00000000;

/// `c + a * f + b * g` on 64 bits, for signed words `f` and `g` (in two's complement).
#[inline(always)]
pub fn cof_limb(c: u64, a: u32, b: u32, f: u32, g: u32) -> u64 {
    c.wrapping_add((a as u64).wrapping_mul(f as i32 as i64 as u64))
        .wrapping_add((b as u64).wrapping_mul(g as i32 as i64 as u64))
}

/// `u * f + v * g` in the field, negated when `neg` is set, for signed words `f` and `g`
/// whose absolute values add up to at most `2^30`, and limbs of `u` and `v` below `2^26`.
/// There is no division by a power of two, and no decision on the cofactors: each limb is
/// `u[i] * f + v[i] * g` plus a limb of `2^32 * p`, which keeps it nonnegative, and `reduce`
/// carries.
#[inline(always)]
pub fn cof_row(
    u: &FieldElement2625,
    v: &FieldElement2625,
    f: u32,
    g: u32,
    neg: bool,
) -> FieldElement2625 {
    let f = select(neg, 0u32.wrapping_sub(f), f);
    let g = select(neg, 0u32.wrapping_sub(g), g);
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
#[derive(Clone, Copy)]
pub struct State {
    pub zeta: u32,
    pub f: [u32; 8],
    pub d: FieldElement2625,
    pub g: [u32; 8],
    pub e: FieldElement2625,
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
pub const P: [u32; 8] = [
    0xFFFFFFED, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF,
];

const MASK26: u32 = (1u32 << 26) - 1;

const MASK25: u32 = (1u32 << 25) - 1;

/// The canonical representative in `[0, p)` of a field element given by ten limbs, below
/// `2^26` at even positions and below `2^25 + 2^18` at odd ones, on eight 32-bit limbs: a
/// carry pass, a packing and one conditional subtraction.
pub fn freeze(a: &[u32; 10]) -> [u32; 8] {
    let s0 = a[0];
    let s1 = a[1].wrapping_add(s0 >> 26);
    let s2 = a[2].wrapping_add(s1 >> 25);
    let s3 = a[3].wrapping_add(s2 >> 26);
    let s4 = a[4].wrapping_add(s3 >> 25);
    let s5 = a[5].wrapping_add(s4 >> 26);
    let s6 = a[6].wrapping_add(s5 >> 25);
    let s7 = a[7].wrapping_add(s6 >> 26);
    let s8 = a[8].wrapping_add(s7 >> 25);
    let s9 = a[9].wrapping_add(s8 >> 26);
    let r0 = s0 & MASK26;
    let r1 = s1 & MASK25;
    let r2 = s2 & MASK26;
    let r3 = s3 & MASK25;
    let r4 = s4 & MASK26;
    let r5 = s5 & MASK25;
    let r6 = s6 & MASK26;
    let r7 = s7 & MASK25;
    let r8 = s8 & MASK26;
    let r9 = s9 & MASK25;
    let c = s9 >> 25;
    let packed = [
        r0.wrapping_add(r1 << 26),
        (r1 >> 6).wrapping_add(r2 << 19),
        (r2 >> 13).wrapping_add(r3 << 13),
        (r3 >> 19).wrapping_add(r4 << 6),
        r5.wrapping_add(r6 << 25),
        (r6 >> 7).wrapping_add(r7 << 19),
        (r7 >> 13).wrapping_add(r8 << 12),
        (r8 >> 20).wrapping_add(r9 << 6).wrapping_add(c << 31),
    ];
    let (r, borrow) = sub8(&packed, &P);
    select8(borrow, &packed, &r)
}

/// `2^-600` in the field: the cofactors pick up a factor `2^K` in every round,
/// `2^(K * ROUNDS) = 2^600` in all.
pub const SCALE: FieldElement2625 = FieldElement2625([
    0xdd407e, 0xf99e2, 0x992cad, 0x11e7e3a, 0x242a8c6, 0x16b14, 0x18d9127, 0x1b830ab, 0x22c905,
    0x111a765,
]);

/// `u * 2^600 / z` in the field, and zero if `z` is zero: the division steps on the modulus
/// and the canonical representative of `z`, with the cofactor of `z` started at `u`. The limbs
/// of `z` are below `2^26` at even positions and below `2^25 + 2^18` at odd ones, those of `u`
/// and of the result are below `2^26`.
pub fn scaled_div(u: &FieldElement2625, z: &[u32; 10]) -> FieldElement2625 {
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
    // `z` is not zero, and its sign goes to the cofactor
    let t = inner(s.zeta, s.f[0], s.g[0]);
    let f = apply_row(&s.f, &s.g, t.u, t.v);
    cof_row(&s.d, &s.e, t.u, t.v, (f[7] >> 31) == 1)
}

/// The inverse of a field element modulo `2^255 - 19`; the inverse of zero is zero. The limbs
/// of the input are below `2^26` at even positions and below `2^25 + 2^18` at odd ones, those
/// of the result are below `2^26`.
#[inline(never)]
pub fn invert(z: &[u32; 10]) -> FieldElement2625 {
    scaled_div(&SCALE, z)
}

/// The quotient `x / z` of two field elements modulo `2^255 - 19`; a quotient by zero is zero.
/// The limbs of `z` are below `2^26` at even positions and below `2^25 + 2^18` at odd ones,
/// those of `x` and of the result are below `2^26`. This is one run of the division steps,
/// started from `x * 2^-600`.
#[inline(never)]
pub fn divide(x: &FieldElement2625, z: &[u32; 10]) -> FieldElement2625 {
    scaled_div(&(x * &SCALE), z)
}
