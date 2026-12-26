//! Pass 38: Bullet Cluster (`1E 0657-558`, `z = 0.296`) quantitative aperture reckoning.
//!
//! Compares zero-parameter predictions against published primary-source aperture masses:
//! - Bradač et al. (2006), ApJ 652, 937 (`astro-ph/0608408`), elliptical-aperture gas &
//!   strong+weak lensing total masses at the four cluster/subcluster peaks plus full ACS field.
//! - Clowe et al. (2006), ApJL 648, L109 (`astro-ph/0608407`), Table 2, `100 kpc` circular
//!   apertures giving `M_X`, `M_*`, and convergence `κ̄` (used for measured `M_*/M_X` ratios).
//!
//! Zero free parameters in the core framework (`a_H(z) = c H(z) / (2π)`) and MOND benchmark
//! (`a_0 = 1.20e-10 m s^-2`). Also evaluates two explicitly labelled framework extensions:
//! 1. **Pre-merger lag memory** (1 structural choice): substrate retains pre-shock gas mass
//!    alongside the collisionless BCGs (fixes peak offset, tests whether amplitude still fails).
//! 2. **Line-of-sight sheet projection** (1 free parameter `f_proj = 2.0`, plus reports exact
//!    required projection factor `f_need` at each peak).

use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, G_SI, KPC_M, M_SUN_KG};

pub const BULLET_Z: f64 = 0.296;
pub const OMEGA_M: f64 = 0.30;
pub const OMEGA_L: f64 = 0.70;
pub const MOND_A0_SI: f64 = 1.20e-10;
pub const PROJ_BOOST_PARAM: f64 = 2.0;

#[derive(Debug, Clone, Copy)]
pub struct BradacAperture {
    pub name: &'static str,
    pub is_bcg: bool,
    pub is_full_field: bool,
    pub r_a_kpc: f64,
    pub r_b_kpc: f64,
    pub m_gas_1e13: f64,
    pub e_m_gas_1e13: f64,
    pub m_tot_1e13: f64,
    pub e_m_tot_1e13: f64,
    /// Measured `M_* / M_X` ratio from Clowe et al. (2006) Table 2 at the matching component.
    pub star_to_gas: f64,
    /// Pre-merger paired gas mass (`10^13 M_sun`) assigned to BCG peak in the lag extension.
    pub paired_gas_1e13: f64,
}

/// Bradač et al. (2006), `astro-ph/0608408`, `tab:massgas` + Clowe et al. (2006) `M_*/M_X`.
pub const BRADAC_APERTURES: [BradacAperture; 5] = [
    BradacAperture {
        name: "Main (S cD)",
        is_bcg: true,
        is_full_field: false,
        r_a_kpc: 125.0,
        r_b_kpc: 250.0,
        m_gas_1e13: 1.4,
        e_m_gas_1e13: 0.1,
        m_tot_1e13: 16.3,
        e_m_tot_1e13: 0.9,
        star_to_gas: 0.54 / 5.5, // Clowe 2006 Table 2: Main BCG
        paired_gas_1e13: 2.0,
    },
    BradacAperture {
        name: "Main (gas peak)",
        is_bcg: false,
        is_full_field: false,
        r_a_kpc: 125.0,
        r_b_kpc: 250.0,
        m_gas_1e13: 2.0,
        e_m_gas_1e13: 0.2,
        m_tot_1e13: 10.8,
        e_m_tot_1e13: 0.6,
        star_to_gas: 0.23 / 6.6, // Clowe 2006 Table 2: Main plasma
        paired_gas_1e13: 0.0,
    },
    BradacAperture {
        name: "Sub (BCG)",
        is_bcg: true,
        is_full_field: false,
        r_a_kpc: 80.0,
        r_b_kpc: 80.0,
        m_gas_1e13: 0.18,
        e_m_gas_1e13: 0.02,
        m_tot_1e13: 4.3,
        e_m_tot_1e13: 0.2,
        star_to_gas: 0.58 / 2.7, // Clowe 2006 Table 2: Sub BCG
        paired_gas_1e13: 0.42,
    },
    BradacAperture {
        name: "Sub (gas peak)",
        is_bcg: false,
        is_full_field: false,
        r_a_kpc: 80.0,
        r_b_kpc: 80.0,
        m_gas_1e13: 0.42,
        e_m_gas_1e13: 0.04,
        m_tot_1e13: 2.1,
        e_m_tot_1e13: 0.2,
        star_to_gas: 0.12 / 5.8, // Clowe 2006 Table 2: Sub plasma
        paired_gas_1e13: 0.0,
    },
    BradacAperture {
        name: "ACS field (total)",
        is_bcg: false,
        is_full_field: true,
        r_a_kpc: 650.0,
        r_b_kpc: 415.0,
        m_gas_1e13: 13.0,
        e_m_gas_1e13: 1.0,
        m_tot_1e13: 91.0,
        e_m_tot_1e13: 10.0,
        star_to_gas: 0.10, // approximate stellar fraction across cluster core
        paired_gas_1e13: 0.0,
    },
];

/// Clowe et al. (2006), `astro-ph/0608407`, Table 2 (`100 kpc` circular apertures, verbatim).
#[derive(Debug, Clone, Copy)]
pub struct ClowePeak {
    pub name: &'static str,
    pub m_x_1e12: f64,
    pub e_m_x: f64,
    pub m_star_1e12: f64,
    pub e_m_star: f64,
    pub kappa_bar: f64,
    pub e_kappa_bar: f64,
}

pub const CLOWE_TABLE2: [ClowePeak; 4] = [
    ClowePeak { name: "Main cluster BCG", m_x_1e12: 5.5, e_m_x: 0.6, m_star_1e12: 0.54, e_m_star: 0.08, kappa_bar: 0.36, e_kappa_bar: 0.06 },
    ClowePeak { name: "Main cluster plasma", m_x_1e12: 6.6, e_m_x: 0.7, m_star_1e12: 0.23, e_m_star: 0.02, kappa_bar: 0.05, e_kappa_bar: 0.06 },
    ClowePeak { name: "Subcluster BCG", m_x_1e12: 2.7, e_m_x: 0.3, m_star_1e12: 0.58, e_m_star: 0.09, kappa_bar: 0.20, e_kappa_bar: 0.05 },
    ClowePeak { name: "Subcluster plasma", m_x_1e12: 5.8, e_m_x: 0.6, m_star_1e12: 0.12, e_m_star: 0.01, kappa_bar: 0.02, e_kappa_bar: 0.06 },
];

#[derive(Debug, Clone)]
pub struct ApertureEval {
    pub name: &'static str,
    pub is_full_field: bool,
    pub r_eff_kpc: f64,
    pub m_b_1e13: f64,
    pub m_obs_1e13: f64,
    pub e_m_obs_1e13: f64,
    pub g_bar_si: f64,
    pub m_pred_ahz: f64,
    pub ratio_ahz: f64,
    pub sigma_ahz: f64,
    pub m_pred_mond: f64,
    pub ratio_mond: f64,
    pub m_pred_lag: f64,
    pub ratio_lag: f64,
    pub m_pred_proj2: f64,
    pub ratio_proj2: f64,
    pub proj_needed: f64,
}

#[derive(Debug, Clone)]
pub struct BulletReckoningReport {
    pub z: f64,
    pub e_z: f64,
    pub a_hz_si: f64,
    pub a_mond_si: f64,
    pub proj_param: f64,
    pub apertures: Vec<ApertureEval>,
    pub core_ratio_min: f64,
    pub core_ratio_max: f64,
    pub acs_mond_ratio: f64,
    pub zero_param_passes_all_4_1sigma: bool,
}

pub fn h_ratio_lcdm(z: f64) -> f64 {
    let zp1 = 1.0 + z;
    (OMEGA_M * zp1 * zp1 * zp1 + OMEGA_L).sqrt()
}

fn predict_mass_1e13(m_b_1e13: f64, r_eff_kpc: f64, a_scale: f64) -> (f64, f64) {
    let m_kg = m_b_1e13 * 1.0e13 * M_SUN_KG;
    let r_m = r_eff_kpc * KPC_M;
    let g_bar = (G_SI * m_kg) / (r_m * r_m);
    let d_fac = rar_d_pred(g_bar, a_scale);
    (g_bar, m_b_1e13 * d_fac)
}

pub fn run() -> BulletReckoningReport {
    let e_z = h_ratio_lcdm(BULLET_Z);
    let a_hz_si = A_H0_SI * e_z;

    let mut apertures = Vec::with_capacity(BRADAC_APERTURES.len());
    let mut core_ratio_min = f64::INFINITY;
    let mut core_ratio_max = 0.0_f64;
    let mut acs_mond_ratio = 0.0_f64;
    let mut passes_all = true;

    for ap in &BRADAC_APERTURES {
        let r_eff_kpc = if ap.is_full_field {
            // Bradač+ 2006 last row specifies the full 1300 x 830 kpc rectangle.
            ((2.0 * ap.r_a_kpc) * (2.0 * ap.r_b_kpc) / std::f64::consts::PI).sqrt()
        } else {
            (ap.r_a_kpc * ap.r_b_kpc).sqrt()
        };
        let m_b_1e13 = ap.m_gas_1e13 * (1.0 + ap.star_to_gas);
        let (g_bar_si, m_pred_ahz) = predict_mass_1e13(m_b_1e13, r_eff_kpc, a_hz_si);
        let (_, m_pred_mond) = predict_mass_1e13(m_b_1e13, r_eff_kpc, MOND_A0_SI);

        // Extension 1 (lag memory, 1 structural choice): retain paired gas mass on BCG peak.
        let m_b_lag = if ap.is_bcg {
            m_b_1e13 + ap.paired_gas_1e13
        } else {
            m_b_1e13
        };
        let (_, m_pred_lag) = predict_mass_1e13(m_b_lag, r_eff_kpc, a_hz_si);

        // Extension 2 (line-of-sight sheet projection, 1 parameter f_proj = 2.0).
        let m_pred_proj2 = m_pred_ahz * PROJ_BOOST_PARAM;
        let ratio_ahz = ap.m_tot_1e13 / m_pred_ahz;
        let sigma_ahz = (ap.m_tot_1e13 - m_pred_ahz) / ap.e_m_tot_1e13;
        let ratio_mond = ap.m_tot_1e13 / m_pred_mond;
        let ratio_lag = ap.m_tot_1e13 / m_pred_lag;
        let ratio_proj2 = ap.m_tot_1e13 / m_pred_proj2;

        if ap.is_full_field {
            acs_mond_ratio = ratio_mond;
        } else {
            core_ratio_min = core_ratio_min.min(ratio_ahz);
            core_ratio_max = core_ratio_max.max(ratio_ahz);
            if sigma_ahz.abs() > 1.0 {
                passes_all = false;
            }
        }

        apertures.push(ApertureEval {
            name: ap.name,
            is_full_field: ap.is_full_field,
            r_eff_kpc,
            m_b_1e13,
            m_obs_1e13: ap.m_tot_1e13,
            e_m_obs_1e13: ap.e_m_tot_1e13,
            g_bar_si,
            m_pred_ahz,
            ratio_ahz,
            sigma_ahz,
            m_pred_mond,
            ratio_mond,
            m_pred_lag,
            ratio_lag,
            m_pred_proj2,
            ratio_proj2,
            proj_needed: ratio_ahz,
        });
    }

    BulletReckoningReport {
        z: BULLET_Z,
        e_z,
        a_hz_si,
        a_mond_si: MOND_A0_SI,
        proj_param: PROJ_BOOST_PARAM,
        apertures,
        core_ratio_min,
        core_ratio_max,
        acs_mond_ratio,
        zero_param_passes_all_4_1sigma: passes_all,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mond_benchmark_reproduces_known_factor_of_two_to_three_cluster_shortfall() {
        let rep = run();
        // Full 1300x830 kpc ACS rectangle (R_eff=586 kpc, g_bar ~ 0.5 a_0) gives ~3.2x.
        // Illustrative scaling check (uses ACS-field M_obs, not a 1 Mpc mass measurement):
        // at R=1 Mpc the same M_b yields ~2.1x, illustrating how g_bar shifts the ratio.
        assert!(
            rep.acs_mond_ratio >= 1.5 && rep.acs_mond_ratio <= 3.6,
            "ACS MOND ratio out of [1.5, 3.6]: {}",
            rep.acs_mond_ratio
        );
        let (_, m_1mpc) = predict_mass_1e13(14.3, 1000.0, MOND_A0_SI);
        let r_1mpc = 91.0 / m_1mpc;
        assert!(r_1mpc >= 1.8 && r_1mpc <= 2.4, "illustrative 1 Mpc scaling ratio: {r_1mpc}");
    }

    #[test]
    fn all_aperture_predictions_are_positive_and_finite() {
        let rep = run();
        assert_eq!(rep.apertures.len(), 5);
        for a in &rep.apertures {
            assert!(a.m_pred_ahz.is_finite() && a.m_pred_ahz > 0.0);
            assert!(a.m_pred_mond.is_finite() && a.m_pred_mond > 0.0);
            assert!(a.m_pred_lag.is_finite() && a.m_pred_lag > 0.0);
            assert!(a.m_pred_proj2.is_finite() && a.m_pred_proj2 > 0.0);
            assert!(a.ratio_ahz.is_finite() && a.ratio_ahz > 0.0);
        }
    }
}
