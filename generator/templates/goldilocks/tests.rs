extern crate std;

use self::std::hash::DefaultHasher;
use super::packing::Goldilocks;
use super::*;
use core::hash::{Hash, Hasher};

#[test]
fn fixed_vectors() {
    let max = u64::MAX;
    assert_eq!(as_canonical_u64(add(max, max)), 0x1fffffffc);
    assert_eq!(as_canonical_u64(sub(0, max)), 0xfffffffe00000003);
    assert_eq!(as_canonical_u64(mul(max, max)), 0xfffffffc00000004);
    assert_eq!(as_canonical_u64(add(0, MODULUS)), 0);
}

#[test]
fn noncanonical_zero_and_other_equivalent_words() {
    let hash = |word| {
        let mut h = DefaultHasher::new();
        Goldilocks::from_raw(word).hash(&mut h);
        h.finish()
    };
    for (a, b) in [
        (0, MODULUS),
        (1, MODULUS + 1),
        (u64::MAX % MODULUS, u64::MAX),
    ] {
        let (a_value, b_value) = (Goldilocks::from_raw(a), Goldilocks::from_raw(b));
        assert!(a_value == b_value);
        assert_eq!(a_value.cmp(&b_value), core::cmp::Ordering::Equal);
        assert_eq!(hash(a), hash(b));
    }
    assert_eq!(try_inverse(0), None);
    assert_eq!(try_inverse(MODULUS), None);
}

fn check_pair(a: u64, b: u64) {
    let p = u128::from(MODULUS);
    let x = u128::from(a) % p;
    let y = u128::from(b) % p;
    let canonical = |word| u128::from(as_canonical_u64(word));
    assert_eq!(canonical(add(a, b)), (x + y) % p);
    assert_eq!(canonical(sub(a, b)), (x + p - y) % p);
    assert_eq!(canonical(mul(a, b)), x * y % p);
    assert_eq!(canonical(neg(a)), (p - x) % p);
    assert_eq!(canonical(double(a)), 2 * x % p);
    assert_eq!(canonical(square(a)), x * x % p);
    assert_eq!(canonical(halve(a)), (x + (x % 2) * p) / 2);
}

#[test]
fn arithmetic_at_storage_boundaries_and_random_words() {
    let edges = [
        0,
        1,
        2,
        MODULUS - 2,
        MODULUS - 1,
        MODULUS,
        u64::from(u32::MAX),
        1 << 32,
        u64::MAX - 1,
        u64::MAX,
    ];
    for a in edges {
        for b in edges {
            check_pair(a, b);
        }
        if as_canonical_u64(a) != 0 {
            assert_eq!(as_canonical_u64(mul(a, try_inverse(a).unwrap())), 1);
        }
    }
    let mut word = 0x5e91_2df3_891a_5457u64;
    let mut sample = || {
        word ^= word << 13;
        word ^= word >> 7;
        word ^= word << 17;
        word
    };
    for _ in 0..4096 {
        check_pair(sample(), sample());
    }
}

#[test]
fn checked_and_unchecked_conversion_boundaries() {
    let p = u128::from(MODULUS);
    let half = i128::from(MODULUS / 2);
    assert_eq!(from_u128_checked(p - 1), Some(MODULUS - 1));
    assert_eq!(from_u128_checked(p), None);
    assert_eq!(from_u64_checked(MODULUS), None);
    assert_eq!(from_u32_checked(u32::MAX), Some(u64::from(u32::MAX)));
    assert_eq!(from_i128_checked(-half - 1), None);
    assert_eq!(from_i128_checked(-half), Some(MODULUS - half as u64));
    assert_eq!(from_i128_checked(half), Some(half as u64));
    assert_eq!(from_i128_checked(half + 1), None);
    assert_eq!(from_u128(u128::MAX), (u128::MAX % p) as u64);
    assert_eq!(from_i128(i128::MIN), i128::MIN.rem_euclid(p as i128) as u64);
    // SAFETY: Both values are in the documented unchecked interval.
    unsafe {
        assert_eq!(
            from_u128_unchecked(u128::from(u64::MAX)),
            u64::MAX % MODULUS
        );
        assert_eq!(from_u64_unchecked(u64::MAX), u64::MAX % MODULUS);
        assert_eq!(
            from_i64_unchecked(i64::MIN),
            from_i128(i128::from(i64::MIN))
        );
        assert_eq!(from_i128_unchecked(-(p as i128)), 0);
    }
}

#[test]
fn two_adic_roots_have_the_required_orders() {
    assert_eq!(TWO_ADICITY, 32);
    assert_eq!(TWO_ADIC_GENERATORS[0], 1);
    for (k, root) in TWO_ADIC_GENERATORS.iter().copied().enumerate().skip(1) {
        assert_eq!(as_canonical_u64(exp_u64(root, 1u64 << (k - 1))), NEG_ONE);
        assert_eq!(as_canonical_u64(square(root)), TWO_ADIC_GENERATORS[k - 1]);
    }
}
