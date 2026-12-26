//! Pure-`std` numerical simulation suite evaluating dark matter as 2D collapsed substrate.
//!
//! Compares two candidate realizations—compact collisionless 2D-collapsed horizon pockets
//! (Regime A) and extended 2D-pinned logarithmic flux transition (Regime B)—plus a Hybrid A+B
//! model honestly against Newtonian baryons and 3D NFW CDM.

pub mod bullet_cluster;
pub mod external_field_effect;
pub mod horizon_hybrid;
pub mod kill_battery;
pub mod lensing;
pub mod oscillator_fold;
pub mod partial_alignment;
pub mod pinned_flux;
pub mod substrate_phase;
pub mod svg_plots;

/// Gravitational constant in SI units (`m^3 kg^-1 s^-2`).
pub const G_SI: f64 = 6.674_30e-11;
/// Speed of light in vacuum (`m s^-1`).
pub const C_LIGHT: f64 = 2.997_924_58e8;
/// One kiloparsec in metres.
pub const KPC_M: f64 = 3.085_677_581e19;
/// One astronomical unit in metres.
pub const AU_M: f64 = 1.495_978_707e11;
/// Solar mass in kilograms.
pub const M_SUN_KG: f64 = 1.988_47e30;
/// Empirical acceleration scale (`m s^-2`) for 2D-pinned flux transition tests.
pub const A0_SI: f64 = 1.2e-10;
/// Arcseconds per radian.
pub const ARCSEC_PER_RAD: f64 = 206_264.806_247;
/// Reference Planck-era dark-to-visible matter ratio (`Omega_c / Omega_b`).
pub const PLANCK_DARK_RATIO: f64 = 0.264 / 0.049;

/// Escape a JSON string safely without external crates.
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
