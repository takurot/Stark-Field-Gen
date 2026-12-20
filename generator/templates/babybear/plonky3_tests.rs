// __sfg_upstream_begin
use p3_baby_bear::BabyBear as Upstream;
// __sfg_upstream_end
use p3_field::{
    Field, PackedFieldPow2, PrimeCharacteristicRing, PrimeField32, TwoAdicField,
};

use super::{BabyBear, Packing};

fn accepts_pinned_traits<F: PrimeField32 + TwoAdicField>()
where
    F::Packing: PackedFieldPow2,
{
}

#[test]
fn pinned_field_and_packed_traits_compile() {
    accepts_pinned_traits::<BabyBear>();
    let x = BabyBear::from_u32(17);
    assert_eq!(x.as_canonical_u32(), 17);
    assert_eq!((x * x.inverse()).as_canonical_u32(), 1);
    let packed: <BabyBear as Field>::Packing = x.into();
    assert_eq!(packed, Packing::from(x));
    assert_eq!(BabyBear::two_adic_generator(0), BabyBear::ONE);
}

// __sfg_upstream_begin
#[test]
fn serde_and_raw_bytes_match_pinned_upstream() {
    super::assert_test_backend();
    for input in [0, 1, 2, crate::MODULUS / 2, crate::MODULUS - 1] {
        let ours = BabyBear::from_u32(input);
        let theirs = Upstream::from_u32(input);
        let ours_json = serde_json::to_string(&ours).unwrap();
        let upstream_json = serde_json::to_string(&theirs).unwrap();
        assert_eq!(ours_json, upstream_json);
        assert_eq!(
            serde_json::from_str::<BabyBear>(&upstream_json).unwrap(),
            ours
        );
        assert_eq!(
            serde_json::from_str::<Upstream>(&ours_json).unwrap(),
            theirs
        );

        let ours_binary = bincode::serialize(&ours).unwrap();
        let upstream_binary = bincode::serialize(&theirs).unwrap();
        assert_eq!(ours_binary, upstream_binary);
        assert_eq!(ours_binary, ours.to_montgomery().to_le_bytes());
        assert_eq!(
            bincode::deserialize::<BabyBear>(&upstream_binary).unwrap(),
            ours
        );
        assert_eq!(
            bincode::deserialize::<Upstream>(&ours_binary).unwrap(),
            theirs
        );
        assert!(IntoIterator::into_iter(ours.into_bytes()).eq(theirs.into_bytes()));
    }
    let outside = serde_json::Value::from(crate::MODULUS);
    assert!(serde_json::from_value::<BabyBear>(outside.clone()).is_err());
    assert!(serde_json::from_value::<Upstream>(outside).is_err());
    assert!(bincode::deserialize::<BabyBear>(&crate::MODULUS.to_le_bytes()).is_err());
    assert!(bincode::deserialize::<Upstream>(&crate::MODULUS.to_le_bytes()).is_err());
}

// __sfg_upstream_end
mod suite {
    use super::BabyBear;
    use p3_field::PrimeCharacteristicRing;

    const ZEROS: [BabyBear; 1] = [BabyBear::ZERO];
    const ONES: [BabyBear; 1] = [BabyBear::ONE];

    p3_field_testing::test_field!(
        crate::packing::BabyBear,
        &super::ZEROS,
        &super::ONES,
        &[
            (num_bigint::BigUint::from(2u32), 27),
            (num_bigint::BigUint::from(3u32), 1),
            (num_bigint::BigUint::from(5u32), 1),
        ]
    );
    p3_field_testing::test_prime_field!(crate::packing::BabyBear);
}

// __sfg_upstream_begin
use p3_field::RawDataSerializable;

#[test]
fn packed_arithmetic_matches_upstream() {
    use p3_field::PackedValue;

    super::assert_test_backend();
    type UpstreamPacking = <Upstream as Field>::Packing;
    let check = |ours: BabyBear, theirs: Upstream| {
        assert!(ours.to_montgomery() < crate::MODULUS);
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
        let a = Packing::from_fn(|i| BabyBear::from_u32(input_a(i)));
        let b = Packing::from_fn(|i| BabyBear::from_u32(input_b(i)));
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
    let ours = inputs.map(BabyBear::from_u32);
    let theirs = inputs.map(Upstream::from_u32);
    assert!(BabyBear::into_byte_stream(ours)
        .into_iter()
        .eq(Upstream::into_byte_stream(theirs)));
    assert!(BabyBear::into_u32_stream(ours)
        .into_iter()
        .eq(Upstream::into_u32_stream(theirs)));
    assert!(BabyBear::into_u64_stream(ours)
        .into_iter()
        .eq(Upstream::into_u64_stream(theirs)));
    assert!(
        BabyBear::into_parallel_byte_streams([[ours[0], ours[1]], [ours[2], ours[3]]])
            .into_iter()
            .eq(Upstream::into_parallel_byte_streams([
                [theirs[0], theirs[1]],
                [theirs[2], theirs[3]]
            ]))
    );
}
// __sfg_upstream_end
