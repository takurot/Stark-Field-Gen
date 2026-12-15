use p3_baby_bear::BabyBear as Upstream;
use p3_field::{
    Field, PackedFieldPow2, PrimeCharacteristicRing, PrimeField32, RawDataSerializable,
    TwoAdicField,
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

#[test]
fn serde_and_raw_bytes_match_pinned_upstream() {
    for input in [0, 1, 2, crate::MODULUS / 2, crate::MODULUS - 1] {
        let ours = BabyBear::from_u32(input);
        let theirs = Upstream::from_u32(input);
        let wire = serde_json::to_string(&ours).unwrap();
        assert_eq!(wire, serde_json::to_string(&theirs).unwrap());
        assert_eq!(serde_json::from_str::<BabyBear>(&wire).unwrap(), ours);
        assert!(ours.into_bytes().into_iter().eq(theirs.into_bytes()));
    }
    let outside = serde_json::Value::from(crate::MODULUS);
    assert!(serde_json::from_value::<BabyBear>(outside.clone()).is_err());
    assert!(serde_json::from_value::<Upstream>(outside).is_err());
}
