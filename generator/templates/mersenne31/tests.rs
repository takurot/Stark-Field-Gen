extern crate std;

use self::std::collections::{BTreeSet, HashSet};
use self::std::hash::DefaultHasher;
use core::hash::{Hash, Hasher};
use super::packing::Mersenne31;
use super::*;

#[test]
fn zero_representations_agree_for_comparison_hash_and_inverse() {
    let zero = Mersenne31::from_raw(0).unwrap();
    let modulus = Mersenne31::from_raw(MODULUS).unwrap();
    assert_eq!(zero.to_raw(), 0);
    assert_eq!(modulus.to_raw(), MODULUS);
    assert_eq!(zero, modulus);
    assert_eq!(zero.cmp(&modulus), core::cmp::Ordering::Equal);
    let hash = |value: Mersenne31| {
        let mut hasher = DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    };
    assert_eq!(hash(zero), hash(modulus));
    assert_eq!([zero, modulus].iter().copied().collect::<HashSet<_>>().len(), 1);
    assert_eq!([zero, modulus].iter().copied().collect::<BTreeSet<_>>().len(), 1);
    assert_eq!(try_inverse(0), None);
    assert_eq!(try_inverse(MODULUS), None);
    assert_eq!(Mersenne31::from_raw(MODULUS + 1), None);
}

#[test]
fn storage_boundary_arithmetic() {
    super::packing::assert_test_backend();
    assert_eq!(add(1, MODULUS - 1), MODULUS);
    assert_eq!(add(MODULUS, MODULUS), MODULUS);
    let p = u128::from(MODULUS);
    let words = [0, 1, 2, MODULUS - 2, MODULUS - 1, MODULUS];
    let canonical = |word| u128::from(as_canonical_u32(word));
    for a in words {
        let x = u128::from(a) % p;
        assert_eq!(canonical(a), x);
        assert_eq!(u128::from(as_canonical_u64(a)), x);
        assert_eq!(canonical(neg(a)), (p - x) % p);
        assert_eq!(canonical(double(a)), 2 * x % p);
        assert_eq!(canonical(square(a)), x * x % p);
        assert_eq!(canonical(halve(a)), (x + (x % 2) * p) / 2);
        for b in words {
            let y = u128::from(b) % p;
            assert_eq!(canonical(add(a, b)), (x + y) % p);
            assert_eq!(canonical(sub(a, b)), (x + p - y) % p);
            assert_eq!(canonical(mul(a, b)), x * y % p);
        }
        if x != 0 {
            assert_eq!(canonical(mul(a, try_inverse(a).unwrap())), 1);
        }
    }
}

#[test]
fn integer_conversion_boundaries() {
    let p = u128::from(MODULUS);
    let half = i128::from(MODULUS / 2);
    assert_eq!(from_u128_checked(p - 1), Some(MODULUS - 1));
    assert_eq!(from_u128_checked(p), None);
    assert_eq!(from_i128_checked(-half), Some(MODULUS - half as u32));
    assert_eq!(from_i128_checked(half), Some(half as u32));
    assert_eq!(from_i128_checked(-half - 1), None);
    assert_eq!(from_i128_checked(half + 1), None);
    assert_eq!(from_i128(i128::MIN), i128::MIN.rem_euclid(p as i128) as u32);
    assert_eq!(from_u128(u128::MAX), (u128::MAX % p) as u32);
}
