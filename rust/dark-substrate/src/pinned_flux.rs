//! Experiment 1: Galaxy rotation curves, Baryonic Tully-Fisher Relation (BTFR),
//! and Radial Acceleration Relation (RAR) across four gravity/halo models.

use crate::{A0_SI, G_SI, KPC_M, M_SUN_KG, PLANCK_DARK_RATIO};

/// Benchmark galaxy parameters for rotation curve comparisons.
#[derive(Debug, Clone)]
pub struct GalaxySpec {
    pub name: &'static str,
    pub m_baryon_msun: f64,
    pub r_scale_kpc: f64,
    pub m200_nfw_msun: f64,
    pub c_nfw: f64,
    pub r200_kpc: f64,
}

/// Circular velocities (`km/s`) and accelerations (`m/s^2`) at one radius.
#[derive(Debug, Clone)]
pub struct CurvePoint {
    pub r_kpc: f64,
    pub v_newton_kms: f64,
    pub v_nfw_kms: f64,
    pub v_pinned_2d_kms: f64,
    pub v_pockets_2d_kms: f64,
    pub g_newton_si: f64,
    pub g_pinned_2d_si: f64,
}

/// Summary metrics for a single galaxy across all four models.
#[derive(Debug, Clone)]
pub struct GalaxyCurveResult {
    pub name: &'static str,
    pub m_baryon_msun: f64,
    pub points: Vec<CurvePoint>,
    pub slope_newton_20_40: f64,
    pub slope_nfw_20_40: f64,
    pub slope_pinned_2d_20_40: f64,
    pub slope_pockets_2d_20_40: f64,
    pub v_flat_pinned_2d_kms: f64,
    pub v_flat_analytic_btfr_kms: f64,
}

/// One sample point on the BTFR mass sweep.
#[derive(Debug, Clone)]
pub struct BtfrPoint {
    pub m_baryon_msun: f64,
    pub v_newton_40_kms: f64,
    pub v_nfw_40_kms: f64,
    pub v_pinned_2d_40_kms: f64,
    pub v_pockets_2d_40_kms: f64,
    pub v_analytic_btfr_kms: f64,
}

/// Complete output of Experiment 1.
#[derive(Debug, Clone)]
pub struct PinnedFluxReport {
    pub galaxies: Vec<GalaxyCurveResult>,
    pub btfr: Vec<BtfrPoint>,
    pub btfr_slope_newton: f64,
    pub btfr_slope_nfw: f64,
    pub btfr_slope_pinned_2d: f64,
    pub btfr_slope_pockets_2d: f64,
    pub btfr_r2_pinned_2d: f64,
}

/// Benchmark galaxies (Dwarf, Milky Way-like, Giant spiral).
pub fn benchmark_galaxies() -> Vec<GalaxySpec> {
    vec![
        GalaxySpec {
            name: "Dwarf (DDO-154-like)",
            m_baryon_msun: 3.0e8,
            r_scale_kpc: 1.2,
            m200_nfw_msun: 2.5e10,
            c_nfw: 12.0,
            r200_kpc: 60.0,
        },
        GalaxySpec {
            name: "Milky Way-like",
            m_baryon_msun: 5.0e10,
            r_scale_kpc: 3.0,
            m200_nfw_msun: 1.0e12,
            c_nfw: 10.0,
            r200_kpc: 206.0,
        },
        GalaxySpec {
            name: "Giant Spiral (UGC-2885-like)",
            m_baryon_msun: 3.5e11,
            r_scale_kpc: 6.5,
            m200_nfw_msun: 5.5e12,
            c_nfw: 9.0,
            r200_kpc: 360.0,
        },
    ]
}

/// Hernquist-like enclosed baryonic mass at radius `r_kpc`.
pub fn enclosed_baryon_mass_msun(spec: &GalaxySpec, r_kpc: f64) -> f64 {
    let x = r_kpc / (r_kpc + spec.r_scale_kpc);
    spec.m_baryon_msun * x * x
}

/// NFW helper `f(x) = ln(1 + x) - x / (1 + x)`.
pub fn nfw_f(x: f64) -> f64 {
    (1.0 + x).ln() - x / (1.0 + x)
}

/// Enclosed NFW dark-matter mass at radius `r_kpc`.
pub fn enclosed_nfw_mass_msun(spec: &GalaxySpec, r_kpc: f64) -> f64 {
    let r_s = spec.r200_kpc / spec.c_nfw;
    spec.m200_nfw_msun * nfw_f(r_kpc / r_s) / nfw_f(spec.c_nfw)
}

/// Enclosed mass of a cored pseudo-isothermal 2D-collapsed pocket halo (Regime A).
/// Normalized so that at `r = 25 kpc` its mass equals `PLANCK_DARK_RATIO * M_b`.
pub fn enclosed_pockets_mass_msun(spec: &GalaxySpec, r_kpc: f64) -> f64 {
    let r_c = 1.5 * spec.r_scale_kpc;
    let prof = |r: f64| {
        let x = r / r_c;
        x - x.atan()
    };
    let m_ref = PLANCK_DARK_RATIO * spec.m_baryon_msun;
    m_ref * prof(r_kpc) / prof(25.0)
}

/// Screened 2D-pinned flux acceleration (`m/s^2`): reduces to `sqrt(g_N * a0)` for `g_N << a0`
/// and exponentially suppresses anomalies for `g_N >> a0`.
pub fn screened_pinned_2d_accel(g_n: f64, a0: f64) -> f64 {
    if g_n <= 0.0 {
        return 0.0;
    }
    let root = (g_n / a0).sqrt();
    if root > 50.0 {
        return g_n;
    }
    let denom = 1.0 - (-root).exp();
    if denom <= 0.0 {
        (g_n * a0).sqrt()
    } else {
        g_n / denom
    }
}

/// Newtonian acceleration (`m/s^2`) from enclosed mass in solar masses at `r_kpc`.
pub fn newton_accel_si(m_msun: f64, r_kpc: f64) -> f64 {
    let r_m = r_kpc * KPC_M;
    G_SI * (m_msun * M_SUN_KG) / (r_m * r_m)
}

/// Circular speed (`km/s`) from radial acceleration (`m/s^2`) and radius (`kpc`).
pub fn accel_to_vkms(g_si: f64, r_kpc: f64) -> f64 {
    (g_si * r_kpc * KPC_M).sqrt() * 1.0e-3
}

/// Analytic asymptotic BTFR speed (`km/s`): `(G M_b a0)^(1/4)`.
pub fn analytic_btfr_vkms(m_baryon_msun: f64) -> f64 {
    (G_SI * (m_baryon_msun * M_SUN_KG) * A0_SI).powf(0.25) * 1.0e-3
}

/// Ordinary least squares slope and `R^2` for `(x, y)` pairs.
fn ols_slope_r2(xs: &[f64], ys: &[f64]) -> (f64, f64) {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        sxx += dx * dx;
        sxy += dx * dy;
        syy += dy * dy;
    }
    let slope = if sxx > 0.0 { sxy / sxx } else { 0.0 };
    let r2 = if sxx > 0.0 && syy > 0.0 {
        (sxy * sxy) / (sxx * syy)
    } else {
        0.0
    };
    (slope, r2)
}

/// Outer log-log slope `d ln v / d ln r` between `r_min` and `r_max` (`kpc`).
fn outer_slope(points: &[CurvePoint], r_min: f64, r_max: f64, f: impl Fn(&CurvePoint) -> f64) -> f64 {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for p in points {
        if p.r_kpc >= r_min && p.r_kpc <= r_max {
            let v = f(p);
            if v > 0.0 {
                xs.push(p.r_kpc.ln());
                ys.push(v.ln());
            }
        }
    }
    ols_slope_r2(&xs, &ys).0
}

/// Evaluate a single galaxy curve over 40 log-spaced radii from `0.5 kpc` to `50 kpc`.
pub fn evaluate_galaxy(spec: &GalaxySpec) -> GalaxyCurveResult {
    let n = 40usize;
    let r_lo = 0.5_f64.ln();
    let r_hi = 50.0_f64.ln();
    let mut points = Vec::with_capacity(n);
    for i in 0..n {
        let frac = (i as f64) / ((n - 1) as f64);
        let r_kpc = (r_lo + frac * (r_hi - r_lo)).exp();
        let m_b = enclosed_baryon_mass_msun(spec, r_kpc);
        let m_nfw = enclosed_nfw_mass_msun(spec, r_kpc);
        let m_pkt = enclosed_pockets_mass_msun(spec, r_kpc);

        let g_n = newton_accel_si(m_b, r_kpc);
        let g_nfw = newton_accel_si(m_b + m_nfw, r_kpc);
        let g_pin = screened_pinned_2d_accel(g_n, A0_SI);
        let g_pkt = newton_accel_si(m_b + m_pkt, r_kpc);

        points.push(CurvePoint {
            r_kpc,
            v_newton_kms: accel_to_vkms(g_n, r_kpc),
            v_nfw_kms: accel_to_vkms(g_nfw, r_kpc),
            v_pinned_2d_kms: accel_to_vkms(g_pin, r_kpc),
            v_pockets_2d_kms: accel_to_vkms(g_pkt, r_kpc),
            g_newton_si: g_n,
            g_pinned_2d_si: g_pin,
        });
    }

    let slope_newton_20_40 = outer_slope(&points, 20.0, 40.0, |p| p.v_newton_kms);
    let slope_nfw_20_40 = outer_slope(&points, 20.0, 40.0, |p| p.v_nfw_kms);
    let slope_pinned_2d_20_40 = outer_slope(&points, 20.0, 40.0, |p| p.v_pinned_2d_kms);
    let slope_pockets_2d_20_40 = outer_slope(&points, 20.0, 40.0, |p| p.v_pockets_2d_kms);
    let v_flat_pinned_2d_kms = points.last().map(|p| p.v_pinned_2d_kms).unwrap_or(0.0);

    GalaxyCurveResult {
        name: spec.name,
        m_baryon_msun: spec.m_baryon_msun,
        points,
        slope_newton_20_40,
        slope_nfw_20_40,
        slope_pinned_2d_20_40,
        slope_pockets_2d_20_40,
        v_flat_pinned_2d_kms,
        v_flat_analytic_btfr_kms: analytic_btfr_vkms(spec.m_baryon_msun),
    }
}

/// Run the full Experiment 1 suite (3 benchmark galaxies + 16-point BTFR sweep `1e8..1e12 M_sun`).
pub fn run() -> PinnedFluxReport {
    let galaxies: Vec<GalaxyCurveResult> = benchmark_galaxies()
        .iter()
        .map(evaluate_galaxy)
        .collect();

    let n_btfr = 16usize;
    let m_lo = 8.0_f64;
    let m_hi = 12.0_f64;
    let mut btfr = Vec::with_capacity(n_btfr);
    let mut lx = Vec::with_capacity(n_btfr);
    let mut ly_n = Vec::with_capacity(n_btfr);
    let mut ly_nfw = Vec::with_capacity(n_btfr);
    let mut ly_pin = Vec::with_capacity(n_btfr);
    let mut ly_pkt = Vec::with_capacity(n_btfr);

    for i in 0..n_btfr {
        let log_m = m_lo + (m_hi - m_lo) * (i as f64) / ((n_btfr - 1) as f64);
        let m_b = 10.0_f64.powf(log_m);
        // Empirical disk scale length & abundance-matching-like halo mass scaling.
        let r_d = 3.0 * (m_b / 5.0e10).powf(0.28);
        let m200 = 1.0e12 * (m_b / 5.0e10).powf(0.75);
        let r200 = 206.0 * (m200 / 1.0e12).powf(1.0 / 3.0);
        let c = (10.0 * (m200 / 1.0e12).powf(-0.08)).clamp(6.0, 16.0);
        let spec = GalaxySpec {
            name: "sweep",
            m_baryon_msun: m_b,
            r_scale_kpc: r_d,
            m200_nfw_msun: m200,
            c_nfw: c,
            r200_kpc: r200,
        };
        let r_eval = 40.0;
        let mb_enc = enclosed_baryon_mass_msun(&spec, r_eval);
        let g_n = newton_accel_si(mb_enc, r_eval);
        let g_nfw = newton_accel_si(mb_enc + enclosed_nfw_mass_msun(&spec, r_eval), r_eval);
        let g_pin = screened_pinned_2d_accel(g_n, A0_SI);
        let g_pkt = newton_accel_si(mb_enc + enclosed_pockets_mass_msun(&spec, r_eval), r_eval);

        let vn = accel_to_vkms(g_n, r_eval);
        let vnfw = accel_to_vkms(g_nfw, r_eval);
        let vpin = accel_to_vkms(g_pin, r_eval);
        let vpkt = accel_to_vkms(g_pkt, r_eval);

        lx.push(log_m);
        ly_n.push(vn.log10());
        ly_nfw.push(vnfw.log10());
        ly_pin.push(vpin.log10());
        ly_pkt.push(vpkt.log10());

        btfr.push(BtfrPoint {
            m_baryon_msun: m_b,
            v_newton_40_kms: vn,
            v_nfw_40_kms: vnfw,
            v_pinned_2d_40_kms: vpin,
            v_pockets_2d_40_kms: vpkt,
            v_analytic_btfr_kms: analytic_btfr_vkms(m_b),
        });
    }

    let (btfr_slope_newton, _) = ols_slope_r2(&lx, &ly_n);
    let (btfr_slope_nfw, _) = ols_slope_r2(&lx, &ly_nfw);
    let (btfr_slope_pinned_2d, btfr_r2_pinned_2d) = ols_slope_r2(&lx, &ly_pin);
    let (btfr_slope_pockets_2d, _) = ols_slope_r2(&lx, &ly_pkt);

    PinnedFluxReport {
        galaxies,
        btfr,
        btfr_slope_newton,
        btfr_slope_nfw,
        btfr_slope_pinned_2d,
        btfr_slope_pockets_2d,
        btfr_r2_pinned_2d,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn newton_decays_and_pinned_2d_flattens() {
        let rep = run();
        let mw = &rep.galaxies[1];
        assert!(
            mw.slope_newton_20_40 < -0.30,
            "expected Keplerian falloff, got {}",
            mw.slope_newton_20_40
        );
        assert!(
            mw.slope_pinned_2d_20_40.abs() < 0.08,
            "expected near-flat 2D pinned curve, got {}",
            mw.slope_pinned_2d_20_40
        );
    }

    #[test]
    fn btfr_slope_matches_quarter_for_pinned_2d() {
        let rep = run();
        assert!(
            (rep.btfr_slope_pinned_2d - 0.25).abs() < 0.03,
            "expected BTFR slope ~0.25, got {}",
            rep.btfr_slope_pinned_2d
        );
        assert!(
            rep.btfr_r2_pinned_2d > 0.99,
            "expected tight BTFR R^2, got {}",
            rep.btfr_r2_pinned_2d
        );
        // Pockets with fixed PLANCK_DARK_RATIO * M_b scale like M_b^0.5 (Newtonian mass scaling).
        assert!(
            rep.btfr_slope_pockets_2d > 0.40,
            "expected steeper mass-scaling slope for fixed-ratio pockets, got {}",
            rep.btfr_slope_pockets_2d
        );
    }

    #[test]
    fn screening_recovers_both_limits() {
        let high = 1.0e-3;
        let obs_high = screened_pinned_2d_accel(high, A0_SI);
        assert!(((obs_high - high) / high).abs() < 1.0e-12);

        let low = 1.0e-14;
        let obs_low = screened_pinned_2d_accel(low, A0_SI);
        let expected = (low * A0_SI).sqrt();
        assert!(((obs_low - expected) / expected).abs() < 0.02);
    }
}
