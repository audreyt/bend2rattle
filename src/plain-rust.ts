// Turn a generated kernel into ordinary Rust, to run it without Rattle. Drop
// the contracts and models, and stand in for the parts of Rattle's library
// that Rust does not have. Rust's `f32` already behaves like a MaybeNan<f32>.
const CASTS = `trait FloatCast<T> { fn cast(self) -> T; }
impl FloatCast<f32> for u32 { fn cast(self) -> f32 { self as f32 } }
impl FloatCast<f32> for u64 { fn cast(self) -> f32 { self as f32 } }
impl FloatCast<u32> for f32 { fn cast(self) -> u32 { self as u32 } }
impl FloatCast<f32> for f64 { fn cast(self) -> f32 { self as f32 } }
`;

export function plainRust(kernel: string): string {
  return kernel
    .replace(/^#!\[dialect\(Rust\)\]\n/, "")
    .replace(/^use core::convert::Infallible;\n/m, "use ::core::convert::Infallible;\n")
    .replace(/^use core::marker::Model;\n/m, "")
    .replace(/^use core::num::MaybeNan;\nuse core::num::casts::FloatCast;\n/m, CASTS)
    .replace(/\bMaybeNan::<f(?:32|64)>::new\(/g, "(")
    .replace(/\bMaybeNan::<f64>::from\(/g, "f64::from(")
    .replace(/\bMaybeNan<f32>/g, "f32")
    .replace(/^impl Model for \w+ \{\n(?:    ghost .*\n)+\}\n/gm, "")
    .replace(/^    ghost .+\n/gm, "")
    .replace(/^ *#\[total\]\n/gm, "")
    .replace(/^#\[derive\(Clone, Drop\)\]$/gm, "#[derive(Clone)]")
    .replace(/^#\[derive\(Drop\)\]\n/gm, "")
    .replace(/^    (?:requires|ensures)(?: \w+)? \{ .+ \}\n/gm, "");
}
