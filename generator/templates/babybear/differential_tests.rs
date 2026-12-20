use crate::*;
use proptest::prelude::*;

const P: u128 = MODULUS as u128;
use crate::tests::R_INV as MONTGOMERY_INVERSE;

fn decode(word: u32) -> u128 {
    u128::from(word) * MONTGOMERY_INVERSE % P
}

fn scalar_results(a: u32, b: u32) -> [u32; 7] {
    [
        add(a, b),
        sub(a, b),
        mul(a, b),
        neg(a),
        double(a),
        square(a),
        halve(a),
    ]
}

fn canonical_results(a: u128, b: u128) -> [u128; 7] {
    [
        (a + b) % P,
        (a + P - b) % P,
        a * b % P,
        (P - a) % P,
        2 * a % P,
        a * a % P,
        (a + (a % 2) * P) / 2,
    ]
}

fn check_scalar(a: u32, b: u32) {
    let results = scalar_results(a, b);
    assert!(results.iter().all(|&result| result < MODULUS));
    let expected = canonical_results(decode(a), decode(b));
    assert_eq!(results.map(decode), expected);
    assert_eq!(
        results.map(|word| u128::from(as_canonical_u32(word))),
        expected
    );
    assert_eq!(
        results.map(|word| u128::from(as_canonical_u64(word))),
        expected
    );
}

#[cfg(feature = "plonky3")]
fn check_packing(a: &[u32], b: &[u32]) {
    use super::{BabyBear, Packing};
// __sfg_upstream_begin
    use p3_baby_bear::BabyBear as Upstream;
    use p3_field::PrimeField32;
// __sfg_upstream_end
    use p3_field::{PackedValue, PrimeCharacteristicRing};

    let pack = |words: &[u32]| Packing::from_fn(|i| BabyBear::from_montgomery(words[i]).unwrap());
    let x = pack(a);
    let y = pack(b);
    let results = [x + y, x - y, x * y, -x, x.double(), x.square(), x.halve()];
    for lane in 0..Packing::WIDTH {
        let packed = results.map(|value| value.as_slice()[lane].to_montgomery());
// __sfg_upstream_begin
        let x = Upstream::from_u32(decode(a[lane]) as u32);
        let y = Upstream::from_u32(decode(b[lane]) as u32);
        let upstream = [x + y, x - y, x * y, -x, x.double(), x.square(), x.halve()];
// __sfg_upstream_end
        assert_eq!(packed, scalar_results(a[lane], b[lane]));
        assert_eq!(
            packed.map(decode),
            canonical_results(decode(a[lane]), decode(b[lane]))
        );
// __sfg_upstream_begin
        assert_eq!(
            packed.map(|word| decode(word) as u32),
            upstream.map(|value| value.as_canonical_u32())
        );
// __sfg_upstream_end
    }
}

#[test]
fn storage_acceptance() {
    use super::BabyBear;

    for word in [
        0,
        1,
        2,
        MODULUS - 2,
        MODULUS - 1,
        ONE,
        from_u32(2),
        from_i32(-1),
    ] {
        assert_eq!(
            BabyBear::from_montgomery(word).unwrap().to_montgomery(),
            word
        );
    }
    for word in [MODULUS, MODULUS + 1, u32::MAX] {
        assert_eq!(BabyBear::from_montgomery(word), None);
    }
}

#[test]
fn montgomery_boundary_arithmetic() {
    #[cfg(feature = "plonky3")]
    super::assert_test_backend();

    let words = [
        0,
        1,
        2,
        MODULUS - 2,
        MODULUS - 1,
        ONE,
        from_u32(2),
        from_i32(-1),
    ];
    for &a in &words {
        for &b in &words {
            check_scalar(a, b);
        }
    }
    #[cfg(feature = "plonky3")]
    for offset in 0..words.len() {
        let rotated = |start| {
            core::array::from_fn::<_, { super::PACKING_WIDTH }, _>(|lane| {
                words[(start + lane) % words.len()]
            })
        };
        for start in 0..words.len() {
            check_packing(&rotated(start), &rotated(start + offset));
        }
    }
}

#[test]
fn fixed_canonical_vectors() {
    assert_eq!(
        as_canonical_u32(add(from_i32(-1), from_i32(-1))),
        MODULUS - 2
    );
    assert_eq!(as_canonical_u32(sub(0, from_u32(2))), MODULUS - 2);
    assert_eq!(as_canonical_u32(mul(from_i32(-1), from_i32(-1))), 1);
    assert_eq!(as_canonical_u32(square(from_u32(12345))), 152_399_025);
    assert_eq!(as_canonical_u32(halve(ONE)), MODULUS.div_ceil(2));
}

#[test]
fn integer_conversion_boundaries() {
    macro_rules! check {
        ($t:ty, $wide:ty, $convert:ident, $checked:ident, $unchecked:ident,
         $lower:expr, $upper:expr, $unchecked_min:expr, $unchecked_max:expr) => {{
            let min = <$wide>::from($lower);
            let max = <$wide>::from($upper);
            for value in [
                min,
                max,
                min.saturating_sub(1),
                max + 1,
                <$t>::MIN as $wide,
                <$t>::MAX as $wide,
            ] {
                let input = value as $t;
                if input as $wide == value {
                    let expected = (min..=max).contains(&value).then(|| $convert(input));
                    assert_eq!(
                        $checked(input),
                        expected,
                        "{} input {}",
                        stringify!($t),
                        value
                    );
                }
            }
            for value in [$unchecked_min, $unchecked_max] {
                // SAFETY: These are the documented endpoints of the unchecked input range.
                assert_eq!(unsafe { $unchecked(value) }, $convert(value));
            }
        }};
    }

    let half = i128::from(MODULUS / 2);
    check!(
        i8,
        i128,
        from_i8,
        from_i8_checked,
        from_i8_unchecked,
        -half,
        half,
        i8::MIN,
        i8::MAX
    );
    check!(
        i16,
        i128,
        from_i16,
        from_i16_checked,
        from_i16_unchecked,
        -half,
        half,
        i16::MIN,
        i16::MAX
    );
    check!(
        i32,
        i128,
        from_i32,
        from_i32_checked,
        from_i32_unchecked,
        -half,
        half,
        i32::MIN,
        i32::MAX
    );
    check!(
        i64,
        i128,
        from_i64,
        from_i64_checked,
        from_i64_unchecked,
        -half,
        half,
        i64::MIN,
        i64::MAX
    );
    check!(
        i128,
        i128,
        from_i128,
        from_i128_checked,
        from_i128_unchecked,
        -half,
        half,
        i64::MIN as i128,
        i64::MAX as i128
    );
    check!(
        isize,
        i128,
        from_isize,
        from_isize_checked,
        from_isize_unchecked,
        -half,
        half,
        isize::MIN,
        isize::MAX
    );
    check!(
        u8,
        u128,
        from_u8,
        from_u8_checked,
        from_u8_unchecked,
        0u32,
        P - 1,
        0,
        u8::MAX
    );
    check!(
        u16,
        u128,
        from_u16,
        from_u16_checked,
        from_u16_unchecked,
        0u32,
        P - 1,
        0,
        u16::MAX
    );
    check!(
        u32,
        u128,
        from_u32,
        from_u32_checked,
        from_u32_unchecked,
        0u32,
        P - 1,
        0,
        u32::MAX
    );
    check!(
        u64,
        u128,
        from_u64,
        from_u64_checked,
        from_u64_unchecked,
        0u32,
        P - 1,
        0,
        u64::MAX
    );
    check!(
        u128,
        u128,
        from_u128,
        from_u128_checked,
        from_u128_unchecked,
        0u32,
        P - 1,
        0,
        u64::MAX as u128
    );
    check!(
        usize,
        u128,
        from_usize,
        from_usize_checked,
        from_usize_unchecked,
        0u32,
        P - 1,
        0,
        usize::MAX
    );
}

#[test]
#[should_panic(expected = "zero has no multiplicative inverse")]
fn inverse_of_zero_panics() {
    assert_eq!(try_inverse(0), None);
    inverse(0);
}

proptest! {
    #[test]
    fn scalar_field_axioms_and_differential(a in 0..MODULUS, b in 0..MODULUS, c in 0..MODULUS) {
        check_scalar(a, b);
        prop_assert_eq!(add(add(a, b), c), add(a, add(b, c)));
        prop_assert_eq!(mul(mul(a, b), c), mul(a, mul(b, c)));
        prop_assert_eq!(add(a, b), add(b, a));
        prop_assert_eq!(mul(a, b), mul(b, a));
        prop_assert_eq!(mul(a, add(b, c)), add(mul(a, b), mul(a, c)));
        prop_assert_eq!(add(a, 0), a);
        prop_assert_eq!(mul(a, ONE), a);
        prop_assert_eq!(add(a, neg(a)), 0);
        if a != 0 {
            prop_assert_eq!(mul(a, inverse(a)), ONE);
        }
    }

    #[cfg(feature = "plonky3")]
    #[test]
    fn packed_differential(
        a in prop::collection::vec(0..MODULUS, super::PACKING_WIDTH),
        b in prop::collection::vec(0..MODULUS, super::PACKING_WIDTH),
    ) {
        super::assert_test_backend();
        check_packing(&a, &b);
    }
}
