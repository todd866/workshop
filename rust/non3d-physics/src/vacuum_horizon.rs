//! Experiment 3: 2D horizon-capped vacuum energy (Cohen-Kaplan-Nelson) vs. 3D volumetric
//! QFT cutoff counting and the `10^122` cosmological constant discrepancy.

use std::f64::consts::PI;

const H_BAR: f64 = 1.054_571_817e-34;
const G_SI: f64 = 6.674_30e-11;
const C_LIGHT: f64 = 2.997_924_58e8;
const H0_KMS_MPC: f64 = 67.4;
const MPC_M: f64 = 3.085_677_581e22;
const OMEGA_LAMBDA: f64 = 0.685;

/// One scale sample comparing 3D volumetric vs 2D horizon-capped vacuum density.
#[derive(Debug, Clone)]
pub struct VacuumScalePoint {
    pub log10_r_over_lp: f64,
    pub log10_rho3d_over_rhop: f64,
    pub log10_rho2d_over_rhop: f64,
}

/// Complete output of Experiment 3.
#[derive(Debug, Clone)]
pub struct VacuumHorizonReport {
    pub l_planck_m: f64,
    pub r_horizon_m: f64,
    pub rh_over_lp: f64,
    pub n_modes_3d_log10: f64,
    pub n_modes_2d_log10: f64,
    pub rho_planck_si: f64,
    pub rho_2d_cap_si: f64,
    pub rho_lambda_obs_si: f64,
    pub log10_gap_3d: f64,
    pub log10_gap_2d_cap: f64,
    pub ratio_2d_cap_to_obs: f64,
    pub scale_sweep: Vec<VacuumScalePoint>,
}

/// Run Experiment 3 across `R / l_P` from `10^0` to `R_H / l_P`.
pub fn run() -> VacuumHorizonReport {
    let l_p = (H_BAR * G_SI / C_LIGHT.powi(3)).sqrt();
    let rho_p = C_LIGHT.powi(5) / (H_BAR * G_SI * G_SI);
    let h0_si = (H0_KMS_MPC * 1.0e3) / MPC_M;
    let r_h = C_LIGHT / h0_si;
    let ratio_r = r_h / l_p;

    let rho_crit = 3.0 * h0_si * h0_si / (8.0 * PI * G_SI);
    let rho_obs = OMEGA_LAMBDA * rho_crit;
    // 2D horizon-capped density: rho_2D(R) = 3 c^2 / (8 pi G R^2) = (3 / 8 pi) * rho_P * (l_P / R)^2.
    let rho_2d_cap = 3.0 * C_LIGHT * C_LIGHT / (8.0 * PI * G_SI * r_h * r_h);

    let log10_gap_3d = (rho_p / rho_obs).log10();
    let log10_gap_2d_cap = (rho_2d_cap / rho_obs).log10();
    let n_3d_log10 = 3.0 * ratio_r.log10();
    let n_2d_log10 = PI.log10() + 2.0 * ratio_r.log10();

    let n = 41usize;
    let max_log_r = ratio_r.log10();
    let scale_sweep: Vec<VacuumScalePoint> = (0..n)
        .map(|i| {
            let log_r = max_log_r * (i as f64) / ((n - 1) as f64);
            let log_rho2d = (3.0 / (8.0 * PI)).log10() - 2.0 * log_r;
            VacuumScalePoint {
                log10_r_over_lp: log_r,
                log10_rho3d_over_rhop: 0.0,
                log10_rho2d_over_rhop: log_rho2d,
            }
        })
        .collect();

    VacuumHorizonReport {
        l_planck_m: l_p,
        r_horizon_m: r_h,
        rh_over_lp: ratio_r,
        n_modes_3d_log10: n_3d_log10,
        n_modes_2d_log10: n_2d_log10,
        rho_planck_si: rho_p,
        rho_2d_cap_si: rho_2d_cap,
        rho_lambda_obs_si: rho_obs,
        log10_gap_3d,
        log10_gap_2d_cap,
        ratio_2d_cap_to_obs: rho_2d_cap / rho_obs,
        scale_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn horizon_area_cap_collapses_122_order_gap() {
        let rep = run();
        assert!(
            rep.log10_gap_3d > 122.0 && rep.log10_gap_3d < 124.0,
            "expected ~123 order 3D gap, got {}",
            rep.log10_gap_3d
        );
        assert!(
            rep.ratio_2d_cap_to_obs > 1.0 && rep.ratio_2d_cap_to_obs < 2.0,
            "expected 2D cap within factor 2, got {}",
            rep.ratio_2d_cap_to_obs
        );
    }
}
