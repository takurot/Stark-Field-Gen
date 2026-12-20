// Boundary and differential tests of `mul` (SPEC §7(1), §7(2)), against a u128 reference on
// canonical values. A stored value s represents the canonical value s·R⁻¹ mod p, R = 2^32.

use super::{mul, MODULUS};

const P: u128 = MODULUS as u128;
const R: u128 = 1 << 32;

const fn pow_mod(base: u128, mut exp: u128) -> u128 {
    let (mut acc, mut base) = (1, base % P);
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc * base % P;
        }
        base = base * base % P;
        exp >>= 1;
    }
    acc
}

// p is prime (proved in Lean), so R^(p-2) is R⁻¹ by Fermat's little theorem.
pub(super) const R_INV: u128 = pow_mod(R, P - 2);

fn stored(x: u128) -> u32 {
    (x % P * R % P) as u32
}

fn canonical(s: u32) -> u128 {
    s as u128 * R_INV % P
}

fn check(a: u32, b: u32) {
    let out = mul(a, b);
    assert!(
        out < MODULUS,
        "mul({:#x}, {:#x}) = {:#x} is not below p",
        a,
        b,
        out
    );
    assert_eq!(
        canonical(out),
        canonical(a) * canonical(b) % P,
        "mul({a:#x}, {b:#x}) = {out:#x}"
    );
}

#[test]
fn r_inv_inverts_r() {
    assert_eq!(R * R_INV % P, 1);
    assert_eq!(canonical(stored(5)), 5);
}

// __sfg_upstream_begin
/// Products computed outside this crate as a·b·2⁻³² mod p, so a shared mistake in `canonical`
/// and `mul` cannot hide. 0xffffffe is R mod p, the stored form of 1.
#[test]
fn fixed_vectors() {
    let vectors: [(u32, u32, u32); 10] = [
        (0x0, 0x0, 0x0),
        (0x0, 0x78000000, 0x0),
        (0x1, 0x1, 0x38400000),
        (0x1, 0x78000000, 0x3fc00001),
        (0x2, 0x3, 0x617ffffe),
        (0x78000000, 0x78000000, 0x38400000),
        (0xffffffe, 0xffffffe, 0xffffffe),
        (0xffffffe, 0x12345678, 0x12345678),
        (0x12345678, 0x6789abcd, 0x1a2a4129),
        (0x77ffffff, 0x78000000, 0x70800000),
    ];
    for (a, b, expected) in vectors {
        assert_eq!(mul(a, b), expected, "mul({a:#x}, {b:#x})");
    }
}

// __sfg_upstream_end
#[test]
fn boundary_pairs() {
    let p = MODULUS;
    let boundary = [
        0,
        1,
        2,
        p - 2,
        p - 1,
        stored(0),
        stored(1),
        stored(2),
        stored(P - 1),
    ];
    for &a in &boundary {
        for &b in &boundary {
            check(a, b);
        }
    }
}

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

#[test]
fn random_pairs_match_the_u128_reference() {
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    for _ in 0..200_000 {
        let x = rng.next() as u128 % P;
        let y = rng.next() as u128 % P;
        let out = mul(stored(x), stored(y));
        assert!(out < MODULUS);
        assert_eq!(canonical(out), x * y % P, "x = {x:#x}, y = {y:#x}");
    }
}
