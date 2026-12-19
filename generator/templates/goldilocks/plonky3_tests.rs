use p3_field::{
    Field, PackedFieldPow2, PrimeCharacteristicRing, PrimeField64, RawDataSerializable,
    TwoAdicField,
};
use p3_goldilocks::Goldilocks as Upstream;

use super::{Goldilocks, Packing};

fn accepts_pinned_traits<F: PrimeField64 + TwoAdicField>()
where
    F::Packing: PackedFieldPow2,
{
}

#[test]
fn pinned_field_and_packed_traits_compile() {
    accepts_pinned_traits::<Goldilocks>();
    let x = Goldilocks::from_u64(17);
    assert_eq!(x.as_canonical_u64(), 17);
    assert_eq!((x * x.inverse()).as_canonical_u64(), 1);
    let packed: <Goldilocks as Field>::Packing = x.into();
    assert_eq!(packed, Packing::from(x));
    assert_eq!(Goldilocks::two_adic_generator(0), Goldilocks::ONE);
}

#[test]
fn serde_and_raw_bytes_match_pinned_upstream() {
    super::assert_test_backend();
    for input in [
        0,
        1,
        2,
        crate::MODULUS / 2,
        crate::MODULUS - 1,
        crate::MODULUS,
        u64::MAX,
    ] {
        let ours = Goldilocks::from_u64(input);
        let theirs = Upstream::from_u64(input);
        let ours_json = serde_json::to_string(&ours).unwrap();
        let upstream_json = serde_json::to_string(&theirs).unwrap();
        assert_eq!(ours_json, upstream_json);
        assert_eq!(
            serde_json::from_str::<Goldilocks>(&upstream_json).unwrap(),
            ours
        );
        assert_eq!(
            serde_json::from_str::<Upstream>(&ours_json).unwrap(),
            theirs
        );

        let ours_binary = bincode::serialize(&ours).unwrap();
        let upstream_binary = bincode::serialize(&theirs).unwrap();
        assert_eq!(ours_binary, upstream_binary);
        assert_eq!(ours_binary, ours.as_canonical_u64().to_le_bytes());
        assert_eq!(
            bincode::deserialize::<Goldilocks>(&upstream_binary).unwrap(),
            ours
        );
        assert_eq!(
            bincode::deserialize::<Upstream>(&ours_binary).unwrap(),
            theirs
        );
        assert!(IntoIterator::into_iter(ours.into_bytes()).eq(theirs.into_bytes()));
    }
    let outside = serde_json::Value::from(crate::MODULUS);
    assert!(serde_json::from_value::<Goldilocks>(outside.clone()).is_err());
    assert!(serde_json::from_value::<Upstream>(outside).is_err());
    assert!(bincode::deserialize::<Goldilocks>(&crate::MODULUS.to_le_bytes()).is_err());
    assert!(bincode::deserialize::<Upstream>(&crate::MODULUS.to_le_bytes()).is_err());
}

mod suite {
    use super::Goldilocks;
    use p3_field::PrimeCharacteristicRing;

    const ZEROS: [Goldilocks; 1] = [Goldilocks::ZERO];
    const ONES: [Goldilocks; 1] = [Goldilocks::ONE];

    p3_field_testing::test_field!(
        crate::packing::Goldilocks,
        &super::ZEROS,
        &super::ONES,
        &[
            (num_bigint::BigUint::from(2u32), 32),
            (num_bigint::BigUint::from(3u32), 1),
            (num_bigint::BigUint::from(5u32), 1),
            (num_bigint::BigUint::from(17u32), 1),
            (num_bigint::BigUint::from(257u32), 1),
            (num_bigint::BigUint::from(65537u32), 1),
        ]
    );
    p3_field_testing::test_prime_field!(crate::packing::Goldilocks);
    p3_field_testing::test_prime_field_64!(crate::packing::Goldilocks, &super::ZEROS, &super::ONES);
    p3_field_testing::test_two_adic_field!(crate::packing::Goldilocks);
}

#[test]
fn packed_arithmetic_matches_upstream() {
    use p3_field::PackedValue;

    super::assert_test_backend();
    type UpstreamPacking = <Upstream as Field>::Packing;
    let check = |ours: Goldilocks, theirs: Upstream| {
        assert_eq!(ours.as_canonical_u64(), theirs.as_canonical_u64());
    };
    let edges = [
        0,
        1,
        2,
        crate::MODULUS / 2,
        crate::MODULUS - 2,
        crate::MODULUS - 1,
        crate::MODULUS,
        u64::MAX,
    ];
    for offset in 0..edges.len() {
        let input_a = |i| edges[i % edges.len()];
        let input_b = |i| edges[(i + offset) % edges.len()];
        let a = Packing::from_fn(|i| Goldilocks::from_u64(input_a(i)));
        let b = Packing::from_fn(|i| Goldilocks::from_u64(input_b(i)));
        let sum = a + b;
        let diff = a - b;
        let product = a * b;
        let square = a.square();
        let neg = -a;
        let half = a.halve();
        for i in 0..Packing::WIDTH {
            let x = Upstream::from_u64(input_a(i));
            let y = Upstream::from_u64(input_b(i));
            check(sum.as_slice()[i], x + y);
            check(diff.as_slice()[i], x - y);
            check(product.as_slice()[i], x * y);
            check(square.as_slice()[i], x.square());
            check(neg.as_slice()[i], -x);
            check(half.as_slice()[i], x.halve());
        }
        if Packing::WIDTH == UpstreamPacking::WIDTH {
            let u = UpstreamPacking::from_fn(|i| Upstream::from_u64(input_a(i)));
            let v = UpstreamPacking::from_fn(|i| Upstream::from_u64(input_b(i)));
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
    let ours = inputs.map(Goldilocks::from_u64);
    let theirs = inputs.map(Upstream::from_u64);
    assert!(Goldilocks::into_byte_stream(ours)
        .into_iter()
        .eq(Upstream::into_byte_stream(theirs)));
    assert!(Goldilocks::into_u32_stream(ours)
        .into_iter()
        .eq(Upstream::into_u32_stream(theirs)));
    assert!(Goldilocks::into_u64_stream(ours)
        .into_iter()
        .eq(Upstream::into_u64_stream(theirs)));
    assert!(
        Goldilocks::into_parallel_byte_streams([[ours[0], ours[1]], [ours[2], ours[3]]])
            .into_iter()
            .eq(Upstream::into_parallel_byte_streams([
                [theirs[0], theirs[1]],
                [theirs[2], theirs[3]]
            ]))
    );
}

#[test]
fn unchecked_u64_and_plain_data_preserve_every_storage_word() {
    use p3_field::integers::QuotientMap;

    for word in [0, 1, crate::MODULUS - 1, crate::MODULUS, u64::MAX] {
        // SAFETY: The pinned u64 conversion accepts all bit patterns.
        let value = unsafe { <Goldilocks as QuotientMap<u64>>::from_canonical_unchecked(word) };
        assert_eq!(value.to_raw(), word);
        assert_eq!(
            value.as_canonical_u64(),
            Upstream::from_u64(word).as_canonical_u64()
        );
        #[cfg(feature = "bytemuck")]
        {
            let bits: Goldilocks = bytemuck::cast(word);
            assert_eq!(bits, value);
            assert_eq!(bytemuck::cast::<Goldilocks, u64>(bits), word);
        }
    }
}
