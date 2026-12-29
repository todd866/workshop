//! Pure-`std` multi-architecture dark-matter and patch-topology discovery engine.
//!
//! Directly tests four open scientific problems with zero hand-coded scorecards:
//! 1. Off-prime `ln(6 + delta)` transient correlation dimension & harmonic locking (`transient_dim`)
//! 2. 8-mechanism scaling tournament for `alpha_DM = 1 - 1/D` vs SPARC (`scaling_tournament`)
//! 3. 6-architecture Bullet Cluster lensing-mass & offset tournament (`bullet_architectures`)
//! 4. 5-mechanism 3D patch orientation & round-halo phase diagram (`patch_alignment`)

pub mod bullet_architectures;
pub mod bullet_reckoning;
pub mod highz_btfr;
pub mod highz_per_galaxy;
pub mod mw_gaia_rc;
pub mod wide_binaries;
pub mod patch_alignment;
pub mod patch_halo_3d;
pub mod patch_merger_2048;
pub mod scaling_tournament;
pub mod shell_lensing_2d;
pub mod sparc_btfr_lelli2019;
pub mod sparc_cv_ml;
pub mod sparc_efe_udg;
pub mod sparc_galaxy_radial;
pub mod sparc_matched_controls;
pub mod sparc_matched_sb;
pub mod sparc_rar_full;
pub mod sparc_real_test;
pub mod sparc_sb_profile;
pub mod svg_plots;
pub mod transient_dim;

/// Gravitational constant in SI units (`m^3 kg^-1 s^-2`).
pub const G_SI: f64 = 6.674_30e-11;
/// Solar mass in kilograms.
pub const M_SUN_KG: f64 = 1.988_47e30;
/// One kiloparsec in metres.
pub const KPC_M: f64 = 3.085_677_581e19;
/// Parameter-free cosmic horizon acceleration `a_H(0) = c H_0 / (2 pi)` (`m s^-2`).
pub const A_H0_SI: f64 = 1.042e-10;

/// Empirical benchmarks from the 149-galaxy Hetzner SPARC fit.
pub const SPARC_ALPHA: f64 = 0.520;
pub const SPARC_ALPHA_ERR: f64 = 0.012;
pub const SPARC_D_SPIN: f64 = 2.04;
pub const SPARC_D_SPIN_ERR: f64 = 0.06;
pub const SPARC_D_RAD: f64 = 1.95;
pub const SPARC_D_RAD_ERR: f64 = 0.03;

/// Empirical Bullet Cluster (Clowe/Bradac) benchmark bounds.
pub const BULLET_LENS_GAS_MIN: f64 = 5.0;
pub const BULLET_LENS_GAS_MAX: f64 = 7.5;
pub const BULLET_OFFSET_MIN_KPC: f64 = 120.0;

/// Deterministic Xorshift64 PRNG (zero external crates).
#[derive(Debug, Clone)]
pub struct Xorshift64 {
    state: u64,
}

impl Xorshift64 {
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }

    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1.0e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (std::f64::consts::TAU * u2).cos()
    }
}

/// Ordinary least-squares `(slope, intercept, r2)`.
pub fn ols_fit(xs: &[f64], ys: &[f64]) -> (f64, f64, f64) {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let (mut sxx, mut sxy, mut syy) = (0.0, 0.0, 0.0);
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        sxx += dx * dx;
        sxy += dx * dy;
        syy += dy * dy;
    }
    let slope = if sxx > 0.0 { sxy / sxx } else { 0.0 };
    let intercept = my - slope * mx;
    let r2 = if sxx > 0.0 && syy > 0.0 {
        (sxy * sxy) / (sxx * syy)
    } else {
        0.0
    };
    (slope, intercept, r2)
}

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
