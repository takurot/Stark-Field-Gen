use std::collections::BTreeSet;
use std::fmt::Write;

const TEMPLATE: &str = include_str!("../templates/custom_prime/CustomField.lean");

/// Factor p − 1 for a validated 31-bit custom prime.
pub fn factor_prime_minus_one(modulus: u64) -> Vec<(u64, u32)> {
    let mut remaining = modulus - 1;
    let mut factors = Vec::new();
    for divisor in 2.. {
        if divisor * divisor > remaining {
            break;
        }
        let mut count = 0;
        while remaining.is_multiple_of(divisor) {
            remaining /= divisor;
            count += 1;
        }
        if count != 0 {
            factors.push((divisor, count));
        }
    }
    if remaining != 1 {
        factors.push((remaining, 1));
    }
    factors
}

fn pow_mod(mut base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let mut result = 1;
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    result
}

fn write_witness(p: u64, seen: &mut BTreeSet<u64>, source: &mut String) {
    if !seen.insert(p) {
        return;
    }
    if p <= 31 {
        writeln!(source, "theorem prime_{p} : Nat.Prime {p} := by decide").unwrap();
        return;
    }
    let factors = factor_prime_minus_one(p);
    for &(q, _) in &factors {
        write_witness(q, seen, source);
    }
    let generator = (2..p)
        .find(|&g| {
            factors
                .iter()
                .all(|&(q, _)| pow_mod(g, (p - 1) / q, p) != 1)
        })
        .expect("validated primes have a multiplicative generator");
    let expanded: Vec<_> = factors
        .iter()
        .flat_map(|&(q, count)| std::iter::repeat_n(q, count as usize))
        .collect();
    writeln!(
        source,
        "\ndef generator_{p} : Nat := {generator}\n\
         def witness_{p} : CustomPrime.Witness {p} generator_{p} where\n\
         \x20 factors := {expanded:?}\n\
         \x20 product := by decide\n\
         \x20 fullPower := by decide\n\
         \x20 checks :="
    )
    .unwrap();
    let (last, prefix) = expanded.split_last().expect("p − 1 has a prime factor");
    for q in prefix {
        writeln!(source, "    ⟨⟨prime_{q}, by decide⟩,").unwrap();
    }
    write!(source, "    ⟨prime_{last}, by decide⟩").unwrap();
    for _ in prefix {
        source.push('⟩');
    }
    writeln!(
        source,
        "\ntheorem prime_{p} : Nat.Prime {p} := CustomPrime.prime witness_{p} (by decide)"
    )
    .unwrap();
}

/// Render a concrete certificate registry. Only integers derived from the validated modulus
/// enter the Lean source.
pub fn proof_source(p: u64) -> String {
    let mut witness = String::new();
    write_witness(p, &mut BTreeSet::new(), &mut witness);

    let p32 = u32::try_from(p).expect("custom modulus fits in u32");
    let mut mu = 1u32;
    for _ in 0..5 {
        mu = mu.wrapping_mul(2u32.wrapping_sub(p32.wrapping_mul(mu)));
    }

    TEMPLATE
        .replace("@WITNESS@", &witness)
        .replace("@P@", &p.to_string())
        .replace("@MU@", &mu.to_string())
        .replace("@ADICITY@", &(p - 1).trailing_zeros().to_string())
        .replace(
            "@ODD_PART@",
            &((p - 1) >> (p - 1).trailing_zeros()).to_string(),
        )
}
