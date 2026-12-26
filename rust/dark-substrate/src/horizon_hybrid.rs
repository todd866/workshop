//! Experiment 7: Parameter-free cosmic-horizon pinning scale `a_H(z) = c H(z) / (2 pi)`
//! and falsifiable high-redshift BTFR velocity evolution `v_flat(z) ~ H(z)^(1/4)`.

use crate::bullet_cluster::BulletClusterReport;
use crate::kill_battery::CASSINI_BOUND;
use crate::pinned_flux::{
    accel_to_vkms, benchmark_galaxies, enclosed_baryon_mass_msun, newton_accel_si,
    screened_pinned_2d_accel, GalaxySpec,
};
use crate::{A0_SI, AU_M, C_LIGHT, G_SI, M_SUN_KG};
use std::f64::consts::PI;

pub const H0_KMS_MPC: f64 = 67.4;
pub const OMEGA_M: f64 = 0.315;
pub const OMEGA_L: f64 = 0.685;
pub const MPC_M: f64 = 3.085_677_581e22;

/// One point on the falsifiable redshift evolution curve.
#[derive(Debug, Clone)]
pub struct RedshiftPoint {
    pub z: f64,
    pub h_over_h0: f64,
    pub a_horizon_si: f64,
    pub v_flat_ratio_horizon: f64,
    pub delta_dex_vs_fixed_mond: f64,
}

/// Milky Way rotation-curve comparison sample between `a_H(0)` and Milgrom `a_0`.
#[derive(Debug, Clone)]
pub struct HorizonCurvePoint {
    pub r_kpc: f64,
    pub v_newton_kms: f64,
    pub v_a0_milgrom_kms: f64,
    pub v_ah_horizon_kms: f64,
}

/// Full output of Experiment 7.
#[derive(Debug, Clone)]
pub struct HorizonHybridReport {
    pub a_h0_si: f64,
    pub a_h0_ratio_to_milgrom: f64,
    pub mw_outer_slope_ah0: f64,
    pub btfr_slope_ah0: f64,
    pub btfr_r2_ah0: f64,
    pub saturn_anomaly_ah0: f64,
    pub saturn_passes_cassini: bool,
    pub bullet_offset_hybrid_kpc: f64,
    pub hybrid_passes_all_four: bool,
    pub mw_curve: Vec<HorizonCurvePoint>,
    pub redshift_table: Vec<RedshiftPoint>,
}

/// Hubble expansion rate `H(z)` in `s^-1` for flat Lambda-CDM background.
pub fn hubble_si(z: f64) -> f64 {
    let h0_si = (H0_KMS_MPC * 1.0e3) / MPC_M;
    let ez = (OMEGA_M * (1.0 + z).powi(3) + OMEGA_L).sqrt();
    h0_si * ez
}

/// Cosmic-horizon characteristic acceleration `a_H(z) = c H(z) / (2 pi)` in `m s^-2`.
pub fn a_horizon_si(z: f64) -> f64 {
    C_LIGHT * hubble_si(z) / (2.0 * PI)
}

fn ols_slope_r2(xs: &[f64], ys: &[f64]) -> (f64, f64) {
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
    let r2 = if sxx > 0.0 && syy > 0.0 {
        (sxy * sxy) / (sxx * syy)
    } else {
        0.0
    };
    (slope, r2)
}

/// Run Experiment 7 using parameter-free `a_H(0) = c H_0 / (2 pi)`.
pub fn run(bullet: &BulletClusterReport) -> HorizonHybridReport {
    let a_h0 = a_horizon_si(0.0);
    let mw = benchmark_galaxies()[1].clone();

    let n = 40usize;
    let r_lo = 0.5_f64.ln();
    let r_hi = 50.0_f64.ln();
    let mut mw_curve = Vec::with_capacity(n);
    let mut sx = Vec::new();
    let mut sy = Vec::new();

    for i in 0..n {
        let r_kpc = (r_lo + (r_hi - r_lo) * (i as f64) / ((n - 1) as f64)).exp();
        let gn = newton_accel_si(enclosed_baryon_mass_msun(&mw, r_kpc), r_kpc);
        let v_n = accel_to_vkms(gn, r_kpc);
        let v_a0 = accel_to_vkms(screened_pinned_2d_accel(gn, A0_SI), r_kpc);
        let v_ah = accel_to_vkms(screened_pinned_2d_accel(gn, a_h0), r_kpc);
        if (20.0..=40.0).contains(&r_kpc) {
            sx.push(r_kpc.ln());
            sy.push(v_ah.ln());
        }
        mw_curve.push(HorizonCurvePoint {
            r_kpc,
            v_newton_kms: v_n,
            v_a0_milgrom_kms: v_a0,
            v_ah_horizon_kms: v_ah,
        });
    }
    let mw_outer_slope_ah0 = ols_slope_r2(&sx, &sy).0;

    // 16-point BTFR sweep using parameter-free a_H(0).
    let n_btfr = 16usize;
    let mut lx = Vec::with_capacity(n_btfr);
    let mut ly = Vec::with_capacity(n_btfr);
    for i in 0..n_btfr {
        let log_m = 8.0 + 4.0 * (i as f64) / ((n_btfr - 1) as f64);
        let m_b = 10.0_f64.powf(log_m);
        let r_d = 3.0 * (m_b / 5.0e10).powf(0.28);
        let spec = GalaxySpec {
            name: "btfr",
            m_baryon_msun: m_b,
            r_scale_kpc: r_d,
            m200_nfw_msun: 0.0,
            c_nfw: 10.0,
            r200_kpc: 200.0,
        };
        let r_eval = 40.0;
        let gn = newton_accel_si(enclosed_baryon_mass_msun(&spec, r_eval), r_eval);
        let v_ah = accel_to_vkms(screened_pinned_2d_accel(gn, a_h0), r_eval);
        lx.push(log_m);
        ly.push(v_ah.log10());
    }
    let (btfr_slope_ah0, btfr_r2_ah0) = ols_slope_r2(&lx, &ly);

    // Saturn Cassini screening with a_H(0).
    let r_saturn = 9.58 * AU_M;
    let g_saturn = G_SI * M_SUN_KG / (r_saturn * r_saturn);
    let g_obs_saturn = screened_pinned_2d_accel(g_saturn, a_h0);
    let saturn_anomaly_ah0 = (g_obs_saturn - g_saturn).abs() / g_saturn;
    let saturn_passes_cassini = saturn_anomaly_ah0 < CASSINI_BOUND;

    // Falsifiable redshift prediction: v_flat(z) / v_flat(0) = (H(z) / H(0))^(1/4).
    let h0 = hubble_si(0.0);
    let zs = [0.0_f64, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0];
    let redshift_table: Vec<RedshiftPoint> = zs
        .iter()
        .map(|&z| {
            let hz = hubble_si(z);
            let ratio_h = hz / h0;
            let v_ratio = ratio_h.powf(0.25);
            RedshiftPoint {
                z,
                h_over_h0: ratio_h,
                a_horizon_si: a_horizon_si(z),
                v_flat_ratio_horizon: v_ratio,
                delta_dex_vs_fixed_mond: v_ratio.log10(),
            }
        })
        .collect();

    let hybrid_passes_all_four = (btfr_slope_ah0 - 0.25).abs() < 0.03
        && bullet.peak_offset_regime_a_kpc > 100.0
        && saturn_passes_cassini
        && mw_outer_slope_ah0.abs() < 0.08;

    HorizonHybridReport {
        a_h0_si: a_h0,
        a_h0_ratio_to_milgrom: a_h0 / A0_SI,
        mw_outer_slope_ah0,
        btfr_slope_ah0,
        btfr_r2_ah0,
        saturn_anomaly_ah0,
        saturn_passes_cassini,
        bullet_offset_hybrid_kpc: bullet.peak_offset_regime_a_kpc,
        hybrid_passes_all_four,
        mw_curve,
        redshift_table,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bullet_cluster;

    #[test]
    fn parameter_free_horizon_scale_matches_a0_order_of_magnitude() {
        let a_h0 = a_horizon_si(0.0);
        assert!(
            a_h0 > 0.95e-10 && a_h0 < 1.15e-10,
            "expected a_H(0) near 1.04e-10, got {:.3e}",
            a_h0
        );
    }

    #[test]
    fn hybrid_passes_btfr_bullet_and_cassini_simultaneously() {
        let bullet = bullet_cluster::run();
        let rep = run(&bullet);
        assert!(
            (rep.btfr_slope_ah0 - 0.25).abs() < 0.03,
            "expected BTFR slope ~0.25, got {}",
            rep.btfr_slope_ah0
        );
        assert!(rep.btfr_r2_ah0 > 0.99);
        assert!(rep.saturn_passes_cassini);
        assert!(rep.hybrid_passes_all_four);
    }

    #[test]
    fn redshift_evolution_separates_from_fixed_mond_at_z2() {
        let bullet = bullet_cluster::run();
        let rep = run(&bullet);
        let z2 = rep
            .redshift_table
            .iter()
            .find(|p| (p.z - 2.0).abs() < 1.0e-6)
            .expect("z=2.0 present");
        assert!(
            z2.v_flat_ratio_horizon > 1.25,
            "expected >25% boost at z=2, got {}",
            z2.v_flat_ratio_horizon
        );
        assert!(z2.delta_dex_vs_fixed_mond > 0.10);
    }
}
