// Kept in the generator repository and linked against the verified CI artifact.
use std::time::Instant;
use verified_babybear as bb;

const P: u64 = bb::MODULUS as u64;
const R_INVERSE: u64 = 943_718_400;

fn check_word(word: u32) {
    let input = u64::from(word);
    let canonical = (input * R_INVERSE % P) as u32;
    assert_eq!(
        bb::as_canonical_u32(word),
        canonical,
        "canonical u32 at {word}"
    );
    assert_eq!(
        bb::as_canonical_u64(word),
        u64::from(canonical),
        "canonical u64 at {word}"
    );
    assert_eq!(
        bb::from_u32(canonical),
        word,
        "canonical round trip at {word}"
    );
    assert_eq!(u64::from(bb::neg(word)), (P - input) % P, "neg at {word}");
    assert_eq!(
        u64::from(bb::double(word)),
        2 * input % P,
        "double at {word}"
    );
    assert_eq!(
        u64::from(bb::halve(word)),
        (input + (input % 2) * P) / 2,
        "halve at {word}"
    );
    assert_eq!(
        u64::from(bb::square(word)),
        input * input % P * R_INVERSE % P,
        "square at {word}"
    );

    if word == 0 {
        assert_eq!(bb::try_inverse(0), None);
        assert!(std::panic::catch_unwind(|| bb::inverse(0)).is_err());
    } else {
        let inverse = bb::try_inverse(word).expect("nonzero word has an inverse");
        assert!(u64::from(inverse) < P, "inverse storage range at {word}");
        let r = (1u64 << 32) % P;
        assert_eq!(
            input * u64::from(inverse) % P,
            r * r % P,
            "try_inverse at {word}"
        );
        assert_eq!(bb::inverse(word), inverse, "inverse at {word}");
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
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
    assert!(args.next().is_none() && shard < count && count <= P);
    let start = P * shard / count;
    let end = P * (shard + 1) / count;
    let started = Instant::now();
    for word in start..end {
        check_word(word as u32);
    }
    println!(
        "BabyBear shard {}/{}: {} words in [{}..{}), elapsed {:.3} seconds",
        shard + 1,
        count,
        end - start,
        start,
        end,
        started.elapsed().as_secs_f64()
    );
}
