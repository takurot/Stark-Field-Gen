use super::{GENERATOR, MODULUS, NEG_ONE, ONE, TWO, TWO_ADICITY, TWO_ADIC_GENERATORS, ZERO};

fn decode(word: u32) -> u128 {
    u128::from(word) * super::tests::R_INV % u128::from(MODULUS)
}

#[test]
fn montgomery_constants_and_two_adic_orders() {
    let p = u128::from(MODULUS);
    assert_eq!([ZERO, ONE, TWO, NEG_ONE].map(decode), [0, 1, 2, p - 1]);
    assert_eq!(TWO_ADICITY, (MODULUS - 1).trailing_zeros() as usize);
    assert_eq!(TWO_ADIC_GENERATORS[0], ONE);
    assert_ne!(decode(GENERATOR), 0);
    for (bits, &root) in TWO_ADIC_GENERATORS.iter().enumerate().skip(1) {
        let mut power = decode(root);
        for _ in 1..bits {
            power = power * power % p;
        }
        assert_eq!(power, p - 1);
        assert_eq!(decode(root) * decode(root) % p, decode(TWO_ADIC_GENERATORS[bits - 1]));
    }
}
