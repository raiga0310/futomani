#[cfg(feature = "extra")]
pub mod gated;

pub fn is_a(t: gated::Tok) -> bool {
    match t {
        gated::Tok::A => true,
        gated::Tok::B => false,
    }
}
