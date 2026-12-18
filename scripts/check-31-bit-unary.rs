// Kept in the generator repository and linked against the selected verified CI artifact.
use std::time::Instant;
use verified_field as field;

const P: u64 = field::MODULUS as u64;
const MERSENNE: bool = P == (1 << 31) - 1;
const STORAGE_END: u64 = P + MERSENNE as u64;

const fn pow_mod(mut base: u64, mut exponent: u64) -> u64 {
    let mut acc = 1;
    while exponent > 0 {
        if exponent & 1 == 1 {
            acc = acc * base % P;
        }
        base = base * base % P;
        exponent >>= 1;
    }
    acc
}

const R_INVERSE: u64 = if MERSENNE {
    1
} else {
    pow_mod((1 << 32) % P, P - 2)
};

fn decoded(word: u32) -> u64 {
    assert!(u64::from(word) < STORAGE_END, "storage range at {word}");
    u64::from(word) * R_INVERSE % P
}

fn check_word(word: u32) {
    let canonical = decoded(word);
    assert_eq!(
        field::as_canonical_u32(word),
        canonical as u32,
        "canonical u32 at {word}"
    );
    assert_eq!(
        field::as_canonical_u64(word),
        canonical,
        "canonical u64 at {word}"
    );
    let roundtrip = field::from_u32(canonical as u32);
    if MERSENNE {
        assert_eq!(
            decoded(roundtrip),
            canonical,
            "canonical round trip at {word}"
        );
    } else {
        assert_eq!(roundtrip, word, "canonical round trip at {word}");
    }
    assert_eq!(
        decoded(field::neg(word)),
        (P - canonical) % P,
        "neg at {word}"
    );
    assert_eq!(
        decoded(field::double(word)),
        2 * canonical % P,
        "double at {word}"
    );
    assert_eq!(
        decoded(field::halve(word)),
        (canonical + (canonical % 2) * P) / 2,
        "halve at {word}"
    );
    assert_eq!(
        decoded(field::square(word)),
        canonical * canonical % P,
        "square at {word}"
    );

    if canonical == 0 {
        assert_eq!(field::try_inverse(word), None);
        assert!(std::panic::catch_unwind(|| field::inverse(word)).is_err());
    } else {
        let inverse = field::try_inverse(word).expect("nonzero word has an inverse");
        assert_eq!(canonical * decoded(inverse) % P, 1, "try_inverse at {word}");
        assert_eq!(
            decoded(field::inverse(word)),
            decoded(inverse),
            "inverse at {word}"
        );
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let field = args.next().expect("field label");
    assert_eq!(
        P,
        match field.as_str() {
            "babybear" => 0x7800_0001,
            "koalabear" => 0x7f00_0001,
            "mersenne31" => 0x7fff_ffff,
            _ => panic!("unknown field {field}"),
        }
    );
    let shard: u64 = args
        .next()
        .expect("shard index")
        .parse()
        .expect("invalid shard index");
    let count: u64 = args
        .next()
        .expect("shard count")
        .parse()
        .expect("invalid shard count");
    assert!(args.next().is_none() && shard < count && count <= STORAGE_END);
    let start = STORAGE_END * shard / count;
    let end = STORAGE_END * (shard + 1) / count;
    let started = Instant::now();
    for word in start..end {
        check_word(word as u32);
    }
    println!(
        "{field} shard {}/{}: {} words in [{}..{}), elapsed {:.3} seconds",
        shard + 1,
        count,
        end - start,
        start,
        end,
        started.elapsed().as_secs_f64()
    );
}
