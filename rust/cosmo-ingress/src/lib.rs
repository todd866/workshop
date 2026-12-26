//! Pure-`std` utilities and cosmological constants for `cosmo-ingress` (Pass 20).

pub mod horizon_eos;
pub mod living_ingress;
pub mod redshift_rar_drift;
pub mod svg_plots;

pub const C_LIGHT: f64 = 2.997_924_58e8; // m/s
pub const H0_KMS_MPC: f64 = 67.4;
pub const MPC_M: f64 = 3.085_677_581e22;
pub const H0_SI: f64 = H0_KMS_MPC * 1000.0 / MPC_M;
pub const OM: f64 = 0.315;
pub const OL: f64 = 0.685;
pub const W0_DESI: f64 = -0.82;
pub const WA_DESI: f64 = -0.75;

pub fn h_ratio_lcdm(z: f64) -> f64 {
    (OM * (1.0 + z).powi(3) + OL).sqrt()
}

pub fn rho_de_w0wa(z: f64) -> f64 {
    let opz = 1.0 + z;
    opz.powf(3.0 * (1.0 + W0_DESI + WA_DESI)) * (-3.0 * WA_DESI * z / opz).exp()
}

pub fn h_ratio_w0wa(z: f64) -> f64 {
    (OM * (1.0 + z).powi(3) + OL * rho_de_w0wa(z)).sqrt()
}

pub fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
