use p3_field::{
    Field, PackedFieldPow2, PrimeCharacteristicRing, PrimeField32, RawDataSerializable,
};
use p3_mersenne_31::Mersenne31 as Upstream;

use super::{Mersenne31, Packing};

fn accepts_pinned_traits<F: PrimeField32>()
where
    F::Packing: PackedFieldPow2,
{
}

#[test]
fn pinned_field_and_packed_traits_compile() {
    accepts_pinned_traits::<Mersenne31>();
    let x = Mersenne31::from_u32(17);
    assert_eq!(x.as_canonical_u32(), 17);
    assert_eq!((x * x.inverse()).as_canonical_u32(), 1);
    let packed: <Mersenne31 as Field>::Packing = x.into();
    assert_eq!(packed, Packing::from(x));
}

#[test]
fn serde_and_raw_bytes_match_pinned_upstream() {
    super::assert_test_backend();
    for input in [0, 1, 2, crate::MODULUS / 2, crate::MODULUS - 1] {
        let ours = Mersenne31::from_u32(input);
        let theirs = Upstream::from_u32(input);
        let ours_json = serde_json::to_string(&ours).unwrap();
        let upstream_json = serde_json::to_string(&theirs).unwrap();
        assert_eq!(ours_json, upstream_json);
        assert_eq!(
            serde_json::from_str::<Mersenne31>(&upstream_json).unwrap(),
            ours
        );
        assert_eq!(
            serde_json::from_str::<Upstream>(&ours_json).unwrap(),
            theirs
        );

        let ours_binary = bincode::serialize(&ours).unwrap();
        let upstream_binary = bincode::serialize(&theirs).unwrap();
        assert_eq!(ours_binary, upstream_binary);
        assert_eq!(ours_binary, ours.as_canonical_u32().to_le_bytes());
        assert_eq!(
            bincode::deserialize::<Mersenne31>(&upstream_binary).unwrap(),
            ours
        );
        assert_eq!(
            bincode::deserialize::<Upstream>(&ours_binary).unwrap(),
            theirs
        );
        assert!(IntoIterator::into_iter(ours.into_bytes()).eq(theirs.into_bytes()));
    }
    let alternative_zero = Mersenne31::from_raw(crate::MODULUS).unwrap();
    assert_eq!(serde_json::to_string(&alternative_zero).unwrap(), "0");
    assert_eq!(bincode::serialize(&alternative_zero).unwrap(), [0; 4]);
    let outside = serde_json::Value::from(crate::MODULUS);
    assert!(serde_json::from_value::<Mersenne31>(outside.clone()).is_err());
    assert!(serde_json::from_value::<Upstream>(outside).is_err());
    assert!(bincode::deserialize::<Mersenne31>(&crate::MODULUS.to_le_bytes()).is_err());
    assert!(bincode::deserialize::<Upstream>(&crate::MODULUS.to_le_bytes()).is_err());
}

mod suite {
    use super::Mersenne31;
    use p3_field::PrimeCharacteristicRing;

    const ZEROS: [Mersenne31; 1] = [Mersenne31::ZERO];
    const ONES: [Mersenne31; 1] = [Mersenne31::ONE];

    p3_field_testing::test_field!(
        crate::packing::Mersenne31,
        &super::ZEROS,
        &super::ONES,
        &[
            (num_bigint::BigUint::from(2u32), 1),
            (num_bigint::BigUint::from(3u32), 2),
            (num_bigint::BigUint::from(7u32), 1),
            (num_bigint::BigUint::from(11u32), 1),
            (num_bigint::BigUint::from(31u32), 1),
            (num_bigint::BigUint::from(151u32), 1),
            (num_bigint::BigUint::from(331u32), 1),
        ]
    );
    p3_field_testing::test_prime_field!(crate::packing::Mersenne31);
}

#[test]
fn packed_arithmetic_matches_upstream() {
    use p3_field::PackedValue;

    super::assert_test_backend();
    type UpstreamPacking = <Upstream as Field>::Packing;
    let check = |ours: Mersenne31, theirs: Upstream| {
        assert!(ours.to_raw() <= crate::MODULUS);
        assert_eq!(ours.as_canonical_u32(), theirs.as_canonical_u32());
    };
    let edges = [
        0,
        1,
        2,
        crate::MODULUS / 2,
        crate::MODULUS - 2,
        crate::MODULUS - 1,
    ];
    for offset in 0..edges.len() {
        let input_a = |i| edges[i % edges.len()];
        let input_b = |i| edges[(i + offset) % edges.len()];
        let a = Packing::from_fn(|i| Mersenne31::from_u32(input_a(i)));
        let b = Packing::from_fn(|i| Mersenne31::from_u32(input_b(i)));
        let sum = a + b;
        let diff = a - b;
        let product = a * b;
        let square = a.square();
        let neg = -a;
        let half = a.halve();
        for i in 0..Packing::WIDTH {
            let x = Upstream::from_u32(input_a(i));
            let y = Upstream::from_u32(input_b(i));
            check(sum.as_slice()[i], x + y);
            check(diff.as_slice()[i], x - y);
            check(product.as_slice()[i], x * y);
            check(square.as_slice()[i], x.square());
            check(neg.as_slice()[i], -x);
            check(half.as_slice()[i], x.halve());
        }
        if Packing::WIDTH == UpstreamPacking::WIDTH {
            let u = UpstreamPacking::from_fn(|i| Upstream::from_u32(input_a(i)));
            let v = UpstreamPacking::from_fn(|i| Upstream::from_u32(input_b(i)));
            let expected_sum = u + v;
            let expected_diff = u - v;
            let expected_product = u * v;
            let expected_square = u.square();
            let expected_neg = -u;
            let expected_half = u.halve();
            for i in 0..Packing::WIDTH {
                check(sum.as_slice()[i], expected_sum.as_slice()[i]);
                check(diff.as_slice()[i], expected_diff.as_slice()[i]);
                check(product.as_slice()[i], expected_product.as_slice()[i]);
                check(square.as_slice()[i], expected_square.as_slice()[i]);
                check(neg.as_slice()[i], expected_neg.as_slice()[i]);
                check(half.as_slice()[i], expected_half.as_slice()[i]);
            }
        }
    }
}

#[test]
fn raw_data_streams_match_upstream() {
    super::assert_test_backend();
    let inputs = [0, 1, 7, crate::MODULUS / 2, crate::MODULUS - 1];
    let ours = inputs.map(Mersenne31::from_u32);
    let theirs = inputs.map(Upstream::from_u32);
    assert!(Mersenne31::into_byte_stream(ours)
        .into_iter()
        .eq(Upstream::into_byte_stream(theirs)));
    assert!(Mersenne31::into_u32_stream(ours)
        .into_iter()
        .eq(Upstream::into_u32_stream(theirs)));
    assert!(Mersenne31::into_u64_stream(ours)
        .into_iter()
        .eq(Upstream::into_u64_stream(theirs)));
    assert!(
        Mersenne31::into_parallel_byte_streams([[ours[0], ours[1]], [ours[2], ours[3]]])
            .into_iter()
            .eq(Upstream::into_parallel_byte_streams([
                [theirs[0], theirs[1]],
                [theirs[2], theirs[3]]
            ]))
    );
}

#[test]
fn pinned_quotient_map_boundaries() {
    use p3_field::integers::QuotientMap;
    let half = crate::MODULUS / 2;
    macro_rules! check {
        ($ty:ty, [$($value:expr),+ $(,)?], [$($unchecked:expr),+ $(,)?]) => {{
            for value in [$($value as $ty),+] {
                let ours = <Mersenne31 as QuotientMap<$ty>>::from_int(value);
                let upstream = <Upstream as QuotientMap<$ty>>::from_int(value);
                assert_eq!(ours.as_canonical_u32(), upstream.as_canonical_u32());
                let ours = <Mersenne31 as QuotientMap<$ty>>::from_canonical_checked(value);
                let upstream = <Upstream as QuotientMap<$ty>>::from_canonical_checked(value);
                assert_eq!(ours.map(|f| f.as_canonical_u32()), upstream.map(|f| f.as_canonical_u32()));
            }
            for value in [$($unchecked as $ty),+] {
                // SAFETY: Each fixture is within the input range of both pinned adapters.
                let ours = unsafe { <Mersenne31 as QuotientMap<$ty>>::from_canonical_unchecked(value) };
                let upstream = unsafe { <Upstream as QuotientMap<$ty>>::from_canonical_unchecked(value) };
                assert_eq!(ours.as_canonical_u32(), upstream.as_canonical_u32());
            }
        }};
    }
    check!(i8, [i8::MIN, i8::MAX], [i8::MIN, i8::MAX]);
    check!(u8, [0, u8::MAX], [0, u8::MAX]);
    check!(i16, [i16::MIN, i16::MAX], [i16::MIN, i16::MAX]);
    check!(u16, [0, u16::MAX], [0, u16::MAX]);
    macro_rules! signed {
        ($ty:ty) => {
            check!(
                $ty,
                [
                    <$ty>::MIN,
                    -(half as $ty) - 1,
                    -(half as $ty),
                    half,
                    half + 1,
                    <$ty>::MAX
                ],
                [-(crate::MODULUS as $ty), crate::MODULUS]
            )
        };
    }
    macro_rules! unsigned {
        ($ty:ty) => {
            check!(
                $ty,
                [0, crate::MODULUS - 1, crate::MODULUS, <$ty>::MAX],
                [0, crate::MODULUS - 1]
            )
        };
    }
    signed!(i32);
    unsigned!(u32);
    signed!(i64);
    unsigned!(u64);
    signed!(i128);
    unsigned!(u128);
}
