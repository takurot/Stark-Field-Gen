extern crate p3_baby_bear;
extern crate p3_field;
extern crate serde_json;

use self::p3_baby_bear::BabyBear;
use self::p3_field::{Field, PrimeCharacteristicRing, TwoAdicField};

use super::{GENERATOR, NEG_ONE, ONE, TWO, TWO_ADICITY, TWO_ADIC_GENERATORS, ZERO};

fn stored(value: BabyBear) -> u32 {
    serde_json::from_value(serde_json::to_value(value).unwrap()).unwrap()
}

#[test]
fn constants_match_plonky3() {
    for (actual, upstream) in [
        (ZERO, BabyBear::ZERO),
        (ONE, BabyBear::ONE),
        (TWO, BabyBear::TWO),
        (NEG_ONE, BabyBear::NEG_ONE),
        (GENERATOR, BabyBear::GENERATOR),
    ] {
        assert_eq!(actual, stored(upstream));
    }

    assert_eq!(TWO_ADICITY, BabyBear::TWO_ADICITY);
    for (bits, actual) in TWO_ADIC_GENERATORS.iter().copied().enumerate() {
        assert_eq!(
            actual,
            stored(BabyBear::two_adic_generator(bits)),
            "bits = {bits}"
        );
    }
}
