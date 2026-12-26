//! Experiment 9: External Field Effect (EFE) on Ultra-Diffuse Galaxies (DF2, DF4, Dragonfly 44).
//!
//! Tests the parameter-free horizon-fold scale `a_H(0) = c H_0 / (2 pi)` under the isotropic
//! total-field replacement `g_tot = g_int + g_ext`, contrasting embedded group UDGs against an
//! isolated DF2 twin and surfacing Dragonfly 44 honestly as a live tension probe.

use crate::horizon_hybrid::a_horizon_si;
use crate::{G_SI, KPC_M, M_SUN_KG};
use std::f64::consts::PI;

/// Simple 2D-pinned boost factor `g_eff / g = (1 + sqrt(1 + 4 a_H / g)) / 2`.
pub fn boost_factor(a_h: f64, g: f64) -> f64 {
    0.5 * (1.0 + (1.0 + 4.0 * a_h / g).sqrt())
}

/// Plummer luminosity-weighted 1D Newtonian line-of-sight velocity dispersion (km/s).
pub fn sigma_newton_kms(m_msun: f64, r_eff_kpc: f64) -> f64 {
    let m_kg = m_msun * M_SUN_KG;
    let r_m = r_eff_kpc * KPC_M;
    let var = (3.0 * PI / 64.0) * G_SI * m_kg / r_m;
    var.sqrt() / 1000.0
}

/// Internal Plummer gravitational acceleration at the 2D half-light radius `R_eff` (`m s^-2`).
pub fn g_internal_si(m_msun: f64, r_eff_kpc: f64) -> f64 {
    let m_kg = m_msun * M_SUN_KG;
    let r_m = r_eff_kpc * KPC_M;
    G_SI * m_kg / (2.0 * 2.0_f64.sqrt() * r_m * r_m)
}

/// External gravitational field from a point-mass host at distance `d_host_kpc` (`m s^-2`).
pub fn g_external_si(m_host_msun: f64, d_host_kpc: f64) -> f64 {
    if m_host_msun <= 0.0 || d_host_kpc <= 0.0 {
        return 0.0;
    }
    let m_kg = m_host_msun * M_SUN_KG;
    let d_m = d_host_kpc * KPC_M;
    G_SI * m_kg / (d_m * d_m)
}

/// Benchmark UDG evaluation row.
#[derive(Debug, Clone)]
pub struct UdgResult {
    pub name: &'static str,
    pub m_star_msun: f64,
    pub r_eff_kpc: f64,
    pub g_int_si: f64,
    pub g_ext_si: f64,
    pub g_ext_over_ah: f64,
    pub sigma_newton: f64,
    pub sigma_iso: f64,
    pub sigma_hyb50: f64,
    pub sigma_efe: f64,
    pub sigma_obs: f64,
    pub sigma_obs_err: f64,
    pub has_obs: bool,
    pub status: &'static str,
}

/// Single point on the DF2-twin external-field sweep.
#[derive(Debug, Clone)]
pub struct EfeSweepPoint {
    pub log10_gext_over_ah: f64,
    pub g_ext_si: f64,
    pub sigma_newton: f64,
    pub sigma_efe: f64,
    pub sigma_hyb50: f64,
    pub sigma_iso: f64,
}

/// Full report for Experiment 9.
#[derive(Debug, Clone)]
pub struct EfeReport {
    pub a_h0_si: f64,
    pub udgs: Vec<UdgResult>,
    pub sweep: Vec<EfeSweepPoint>,
}

fn eval_udg(
    name: &'static str,
    m_star: f64,
    r_eff: f64,
    m_host: f64,
    d_host: f64,
    sigma_obs: f64,
    sigma_obs_err: f64,
    has_obs: bool,
    a_h0: f64,
) -> UdgResult {
    let g_int = g_internal_si(m_star, r_eff);
    let g_ext = g_external_si(m_host, d_host);
    let sigma_n = sigma_newton_kms(m_star, r_eff);
    let b_iso = boost_factor(a_h0, g_int);
    let b_efe = boost_factor(a_h0, g_int + g_ext);
    let sigma_iso = sigma_n * b_iso.sqrt();
    let sigma_efe = sigma_n * b_efe.sqrt();
    let sigma_hyb50 = (0.5 * sigma_efe * sigma_efe + 0.5 * sigma_iso * sigma_iso).sqrt();

    let status = if !has_obs {
        "Prediction (isolated)"
    } else if (sigma_efe - sigma_obs).abs() <= 2.0 * sigma_obs_err {
        "Consistent (<=2 sigma)"
    } else {
        "TENSION (>2 sigma)"
    };

    UdgResult {
        name,
        m_star_msun: m_star,
        r_eff_kpc: r_eff,
        g_int_si: g_int,
        g_ext_si: g_ext,
        g_ext_over_ah: g_ext / a_h0,
        sigma_newton: sigma_n,
        sigma_iso,
        sigma_hyb50,
        sigma_efe,
        sigma_obs,
        sigma_obs_err,
        has_obs,
        status,
    }
}

/// Run Experiment 9: External Field Effect across 4 benchmark UDGs and a 31-point `g_ext` sweep.
pub fn run() -> EfeReport {
    let a_h0 = a_horizon_si(0.0);

    let udgs = vec![
        eval_udg("NGC 1052-DF2", 2.0e8, 2.2, 2.0e11, 80.0, 8.5, 2.3, true, a_h0),
        eval_udg("NGC 1052-DF4", 1.5e8, 1.6, 2.0e11, 165.0, 4.2, 4.4, true, a_h0),
        eval_udg("Dragonfly 44", 3.0e8, 4.6, 1.0e14, 1800.0, 33.0, 3.0, true, a_h0),
        eval_udg("Isolated DF2-Twin", 2.0e8, 2.2, 0.0, 0.0, 0.0, 0.0, false, a_h0),
    ];

    let df2_m = 2.0e8_f64;
    let df2_r = 2.2_f64;
    let g_int = g_internal_si(df2_m, df2_r);
    let sigma_n = sigma_newton_kms(df2_m, df2_r);
    let sigma_iso = sigma_n * boost_factor(a_h0, g_int).sqrt();

    let n_pts = 31usize;
    let mut sweep = Vec::with_capacity(n_pts);
    for i in 0..n_pts {
        let lx = -3.0 + 5.0 * (i as f64) / ((n_pts - 1) as f64);
        let g_ext = a_h0 * 10.0_f64.powf(lx);
        let sigma_efe = sigma_n * boost_factor(a_h0, g_int + g_ext).sqrt();
        let sigma_hyb50 = (0.5 * sigma_efe * sigma_efe + 0.5 * sigma_iso * sigma_iso).sqrt();
        sweep.push(EfeSweepPoint {
            log10_gext_over_ah: lx,
            g_ext_si: g_ext,
            sigma_newton: sigma_n,
            sigma_efe,
            sigma_hyb50,
            sigma_iso,
        });
    }

    EfeReport {
        a_h0_si: a_h0,
        udgs,
        sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn efe_suppresses_df2_toward_newtonian() {
        let rep = run();
        let df2 = &rep.udgs[0];
        assert!(
            df2.sigma_efe < df2.sigma_iso - 4.0,
            "EFE={}, ISO={}",
            df2.sigma_efe,
            df2.sigma_iso
        );
        assert!(df2.sigma_efe < 17.0, "DF2 sigma_efe = {}", df2.sigma_efe);
        assert!(df2.sigma_newton < df2.sigma_efe);
    }

    #[test]
    fn sweep_monotone_and_recovers_newton() {
        let rep = run();
        for w in rep.sweep.windows(2) {
            assert!(w[1].sigma_efe < w[0].sigma_efe);
        }
        for p in &rep.sweep {
            assert!(p.sigma_efe < p.sigma_hyb50 && p.sigma_hyb50 < p.sigma_iso);
        }
        let hi = rep.sweep.last().expect("sweep non-empty");
        assert!(
            (hi.sigma_efe / hi.sigma_newton - 1.0).abs() < 0.01,
            "hi ratio = {}",
            hi.sigma_efe / hi.sigma_newton
        );
    }

    #[test]
    fn isolated_twin_exceeds_embedded_df2() {
        let rep = run();
        let df2 = &rep.udgs[0];
        let twin = &rep.udgs[3];
        assert!(
            twin.sigma_efe > df2.sigma_efe + 4.0,
            "twin={}, df2={}",
            twin.sigma_efe,
            df2.sigma_efe
        );
    }
}
