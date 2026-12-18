macro_rules! packed_binary {
    ($name:ident, $impl:ident) => {
        #[inline]
        pub fn $name(a: Packed, b: Packed) -> Packed {
            // SAFETY: This module is built only for the verified target and required CPU features.
            let result = unsafe { $impl(a.to_register(), b.to_register()) };
            Packed::from_register(result)
        }
    };
}

macro_rules! packed_unary {
    ($name:ident, $impl:ident) => {
        #[inline]
        pub fn $name(a: Packed) -> Packed {
            // SAFETY: This module is built only for the verified target and required CPU features.
            let result = unsafe { $impl(a.to_register()) };
            Packed::from_register(result)
        }
    };
}

packed_binary!(add, add_impl);
packed_binary!(sub, sub_impl);
packed_binary!(mul, mul_impl);
packed_unary!(neg, neg_impl);
packed_unary!(halve, halve_impl);

#[inline]
pub fn square(a: Packed) -> Packed {
    mul(a, a)
}

pub fn interleave(a: Packed, b: Packed, block: usize) -> (Packed, Packed) {
    // SAFETY: This module is built only for the verified target and required CPU features.
    let (a, b) = unsafe { interleave_impl(a.to_register(), b.to_register(), block) };
    (Packed::from_register(a), Packed::from_register(b))
}
