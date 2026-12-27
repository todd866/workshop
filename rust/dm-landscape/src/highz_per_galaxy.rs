//! Pass 42: Real per-galaxy high-redshift rotation-curve test (`z = 0.81 - 4.77`, 25 galaxies).
//!
//! Primary sources (arXiv LaTeX tables):
//! - Di Teodoro, Fraternali & Miller 2016 (`arXiv:1602.04942`, A&A 594, A77) Table 1:
//!   18 flat-curve disks at `z = 0.81 - 1.00` (3D-Barolo beam-smearing corrected).
//!   Also quotes `M_gas ~ 0.5 - 0.6 M_*` at `z ~ 1`; we evaluate BOTH `f_gas = 0` (stellar floor)
//!   and `M_gas = 0.55 M_*` (with `+/- 0.20 dex` gas/IMF bracket).
//! - Rizzo et al. 2021 (`arXiv:2102.05671`, MNRAS 507, 3952) Tables 1, 5, 8:
//!   5 dynamically cold (`V/sigma = 7 - 15`) ALMA disks at `z = 4.23 - 4.77`.
//! - Rizzo et al. 2020 (`arXiv:2009.01251`, Nature 584, 201) Extended Data Tables:
//!   `SPT0418-47` (`z = 4.23`, `M_bar = 2.5e10 M_sun`, `R_e,bar = 0.75 kpc`, `V_flat = 259 +/- 1`).
//! - Lelli et al. 2021 (`arXiv:2102.05957`, Science 371, 713) Table 2 + Rizzo+ 2021 Table 7:
//!   `ALESS 073.1` (`z = 4.75`, `M_bar = 5.2e10 M_sun`, `R_e,bar ~ 0.80 kpc`, `V_flat = 309 +47/-66`).
//!
//! Strictly separates two distinct tests:
//! 1. **Asymptotic BTFR floor test** (`V_floor = (G M_bar a)^(1/4)`): holds for ANY mass profile.
//! 2. **Finite-radius compact-disk RAR test** at `R = 2.2 R_bar` and `R = 3.0 R_bar` for the 7
//!    `z ~ 4.5` ALMA disks, keeping baryon-dominated cores (`g_bar >> a_H(z)`) clearly labeled.

use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, G_SI, KPC_M, M_SUN_KG};
use std::f64::consts::PI;

/// Speed of light (`m/s`).
pub const C_SI: f64 = 299_792_458.0;
/// Planck 2018 cosmology (`H_0 = 67.4 km/s/Mpc`, `Omega_m = 0.315`, `Omega_L = 0.685`).
pub const H0_SI: f64 = 67.4e3 / (1.0e3 * KPC_M);
pub const OMEGA_M: f64 = 0.315;
pub const OMEGA_L: f64 = 0.685;

/// Evolving Hubble-horizon acceleration `a_H(z) = c H(z) / (2 pi)` (`m/s^2`).
pub fn a_h_of_z(z: f64) -> f64 {
    let e_z = (OMEGA_M * (1.0 + z).powi(3) + OMEGA_L).sqrt();
    C_SI * H0_SI * e_z / (2.0 * PI)
}

/// Fixed de Sitter event-horizon acceleration `a_Lambda = c H_0 sqrt(Omega_L) / (2 pi)` (`m/s^2`).
pub fn a_lambda_si() -> f64 {
    C_SI * H0_SI * OMEGA_L.sqrt() / (2.0 * PI)
}

/// Asymptotic BTFR floor velocity `V_floor = (G M_bar a)^(1/4)` (`km/s`).
pub fn v_btfr_floor_kms(m_bar_msun: f64, a_si: f64) -> f64 {
    (G_SI * (m_bar_msun * M_SUN_KG) * a_si).powf(0.25) / 1.0e3
}

/// Finite-radius RAR circular velocity (`km/s`) from a spherical/effective `g_bar = G M / R^2`.
pub fn v_rar_kms(m_bar_msun: f64, r_kpc: f64, a_si: f64) -> f64 {
    let r_m = r_kpc * KPC_M;
    let g_bar = G_SI * (m_bar_msun * M_SUN_KG) / (r_m * r_m);
    let g_tot = g_bar * rar_d_pred(g_bar, a_si);
    (g_tot * r_m).sqrt() / 1.0e3
}

#[derive(Debug, Clone)]
pub struct Edt2016Galaxy {
    pub name: &'static str,
    pub z: f64,
    pub log_mstar: f64,
    pub e_log_mstar: f64,
    pub sfr: f64,
    pub inc_deg: f64,
    pub v_flat: f64,
    pub e_v_plus: f64,
    pub e_v_minus: f64,
    pub sigma: f64,
}

#[derive(Debug, Clone)]
pub struct AlmaHighzGalaxy {
    pub name: &'static str,
    pub ref_id: &'static str,
    pub z: f64,
    pub m_bar_1e10: f64,
    pub e_m_bar_1e10: f64,
    pub r_bar_kpc: f64,
    pub v_flat: f64,
    pub e_v_plus: f64,
    pub e_v_minus: f64,
    pub sigma_ext: f64,
}

/// All 18 `z = 0.81 - 1.00` galaxies from Di Teodoro+ (2016, `arXiv:1602.04942`) Table 1.
pub const EDT2016_GALAXIES: &[Edt2016Galaxy] = &[
    Edt2016Galaxy { name: "gs3_22005",   z: 0.954, log_mstar: 10.72, e_log_mstar: 0.12, sfr: 33.4, inc_deg: 47.0, v_flat: 215.0, e_v_plus: 30.0, e_v_minus: 16.0, sigma: 30.0 },
    Edt2016Galaxy { name: "hiz_z1_195",  z: 0.856, log_mstar:  9.75, e_log_mstar: 0.09, sfr:  8.0, inc_deg: 49.0, v_flat: 117.0, e_v_plus: 16.0, e_v_minus: 15.0, sigma: 26.0 },
    Edt2016Galaxy { name: "hiz_z1_258",  z: 0.838, log_mstar: 10.41, e_log_mstar: 0.11, sfr:  1.6, inc_deg: 54.0, v_flat: 173.0, e_v_plus: 20.0, e_v_minus: 18.0, sigma: 19.0 },
    Edt2016Galaxy { name: "u3_5138",     z: 0.809, log_mstar:  9.74, e_log_mstar: 0.12, sfr:  3.3, inc_deg: 62.0, v_flat: 128.0, e_v_plus: 14.0, e_v_minus: 14.0, sigma: 26.0 },
    Edt2016Galaxy { name: "u3_14150",    z: 0.896, log_mstar: 10.11, e_log_mstar: 0.14, sfr: 21.8, inc_deg: 50.0, v_flat: 144.0, e_v_plus: 15.0, e_v_minus: 15.0, sigma: 27.0 },
    Edt2016Galaxy { name: "u3_25160",    z: 0.897, log_mstar: 10.05, e_log_mstar: 0.15, sfr:  9.3, inc_deg: 53.0, v_flat: 133.0, e_v_plus: 13.0, e_v_minus: 13.0, sigma: 23.0 },
    Edt2016Galaxy { name: "zcos_z1_192", z: 0.917, log_mstar: 10.17, e_log_mstar: 0.05, sfr:  5.3, inc_deg: 45.0, v_flat: 147.0, e_v_plus: 27.0, e_v_minus: 15.0, sigma: 35.0 },
    Edt2016Galaxy { name: "zcos_z1_202", z: 0.841, log_mstar: 10.54, e_log_mstar: 0.06, sfr:  8.2, inc_deg: 45.0, v_flat: 188.0, e_v_plus: 17.0, e_v_minus: 13.0, sigma: 39.0 },
    Edt2016Galaxy { name: "zcos_z1_690", z: 0.927, log_mstar: 10.59, e_log_mstar: 0.25, sfr: 45.6, inc_deg: 50.0, v_flat: 208.0, e_v_plus: 26.0, e_v_minus: 16.0, sigma: 38.0 },
    Edt2016Galaxy { name: "zcos_z1_692", z: 0.930, log_mstar: 10.61, e_log_mstar: 0.18, sfr: 58.4, inc_deg: 42.0, v_flat: 190.0, e_v_plus: 38.0, e_v_minus: 25.0, sigma: 22.0 },
    Edt2016Galaxy { name: "zmus_z1_21",  z: 0.839, log_mstar: 10.40, e_log_mstar: 0.14, sfr: 23.8, inc_deg: 32.0, v_flat: 157.0, e_v_plus: 46.0, e_v_minus: 31.0, sigma: 25.0 },
    Edt2016Galaxy { name: "zmus_z1_86",  z: 0.841, log_mstar:  9.55, e_log_mstar: 0.08, sfr: 10.3, inc_deg: 51.0, v_flat: 109.0, e_v_plus: 13.0, e_v_minus: 11.0, sigma: 24.0 },
    Edt2016Galaxy { name: "zmus_z1_119", z: 0.840, log_mstar: 10.34, e_log_mstar: 0.07, sfr: 30.3, inc_deg: 62.0, v_flat: 179.0, e_v_plus: 15.0, e_v_minus: 15.0, sigma: 31.0 },
    Edt2016Galaxy { name: "zmus_z1_125", z: 0.998, log_mstar:  9.95, e_log_mstar: 0.06, sfr: 17.8, inc_deg: 58.0, v_flat: 141.0, e_v_plus: 14.0, e_v_minus: 14.0, sigma: 36.0 },
    Edt2016Galaxy { name: "zmus_z1_129", z: 0.995, log_mstar:  9.83, e_log_mstar: 0.07, sfr: 14.2, inc_deg: 34.0, v_flat: 122.0, e_v_plus: 26.0, e_v_minus: 23.0, sigma: 38.0 },
    Edt2016Galaxy { name: "zmus_z1_166", z: 0.975, log_mstar: 10.11, e_log_mstar: 0.15, sfr: 36.9, inc_deg: 51.0, v_flat: 148.0, e_v_plus: 14.0, e_v_minus: 14.0, sigma: 39.0 },
    Edt2016Galaxy { name: "zmus_z1_217", z: 0.895, log_mstar: 10.02, e_log_mstar: 0.08, sfr: 17.9, inc_deg: 70.0, v_flat: 146.0, e_v_plus: 12.0, e_v_minus: 12.0, sigma: 21.0 },
    Edt2016Galaxy { name: "zmvvd_z1_87", z: 0.896, log_mstar:  9.52, e_log_mstar: 0.08, sfr:  5.6, inc_deg: 52.0, v_flat:  96.0, e_v_plus: 11.0, e_v_minus: 10.0, sigma: 24.0 },
];

/// All 7 dynamically cold `z = 4.23 - 4.77` ALMA disks from Rizzo+ (2020, 2021) & Lelli+ (2021).
pub const ALMA_HIGHZ_GALAXIES: &[AlmaHighzGalaxy] = &[
    AlmaHighzGalaxy { name: "SPT0113-46", ref_id: "2102.05671", z: 4.23, m_bar_1e10: 11.0, e_m_bar_1e10: 1.0, r_bar_kpc: 2.20, v_flat: 358.0, e_v_plus:  3.0, e_v_minus:  3.0, sigma_ext: 27.0 },
    AlmaHighzGalaxy { name: "SPT0345-47", ref_id: "2102.05671", z: 4.29, m_bar_1e10:  4.0, e_m_bar_1e10: 0.3, r_bar_kpc: 0.64, v_flat: 280.0, e_v_plus: 25.0, e_v_minus: 25.0, sigma_ext: 40.0 },
    AlmaHighzGalaxy { name: "SPT0441-46", ref_id: "2102.05671", z: 4.48, m_bar_1e10:  3.2, e_m_bar_1e10: 0.2, r_bar_kpc: 0.35, v_flat: 342.0, e_v_plus:  4.0, e_v_minus:  4.0, sigma_ext: 23.0 },
    AlmaHighzGalaxy { name: "SPT2146-55", ref_id: "2102.05671", z: 4.57, m_bar_1e10:  2.2, e_m_bar_1e10: 0.2, r_bar_kpc: 1.30, v_flat: 194.0, e_v_plus:  7.0, e_v_minus:  7.0, sigma_ext: 20.0 },
    AlmaHighzGalaxy { name: "SPT2132-58", ref_id: "2102.05671", z: 4.77, m_bar_1e10:  3.9, e_m_bar_1e10: 0.35, r_bar_kpc: 2.50, v_flat: 196.0, e_v_plus: 14.0, e_v_minus: 14.0, sigma_ext: 16.0 },
    AlmaHighzGalaxy { name: "SPT0418-47", ref_id: "2009.01251", z: 4.23, m_bar_1e10:  2.5, e_m_bar_1e10: 0.15, r_bar_kpc: 0.75, v_flat: 259.0, e_v_plus:  1.0, e_v_minus:  1.0, sigma_ext: 18.0 },
    // ALESS 073.1: R_d = 0.70 kpc (R_e,disk = 1.678*0.70 = 1.18 kpc), M_bul/M_bar = 0.44 (bulge ~0.3 kpc) => R_e,bar ~ 0.79 kpc.
    AlmaHighzGalaxy { name: "ALESS073.1", ref_id: "2102.05957", z: 4.75, m_bar_1e10:  5.2, e_m_bar_1e10: 1.2, r_bar_kpc: 0.79, v_flat: 309.0, e_v_plus: 47.0, e_v_minus: 66.0, sigma_ext: 32.0 },
];

#[derive(Debug, Clone)]
pub struct FloorModelStats {
    pub sample_label: &'static str,
    pub model_name: &'static str,
    pub n_gal: usize,
    pub mean_dlog_v: f64,
    pub rms_dlog_v: f64,
    pub chi2_dof: f64,
    pub n_viol_1sig: usize,
    pub n_viol_2sig: usize,
}

#[derive(Debug, Clone)]
pub struct AlmaDiskRow {
    pub name: &'static str,
    pub z: f64,
    pub log_mbar: f64,
    pub r_bar_kpc: f64,
    pub v_obs: f64,
    pub e_v_sym: f64,
    pub v_floor_ahz: f64,
    pub v_floor_ah0: f64,
    pub v_floor_alam: f64,
    pub g_bar_over_ahz_22: f64,
    pub v_newt_22: f64,
    pub v_rar_ahz_22: f64,
    pub v_rar_ah0_22: f64,
    pub v_rar_ahz_30: f64,
    pub viol_ahz_sigma: f64,
    pub baryon_dominated: bool,
}

#[derive(Debug, Clone)]
pub struct GalaxyPlotPt {
    pub name: &'static str,
    pub z: f64,
    pub log_mbar: f64,
    pub v_flat: f64,
    pub e_v_sym: f64,
    pub is_alma: bool,
}

#[derive(Debug, Clone)]
pub struct HighzPerGalaxyReport {
    pub n_edt: usize,
    pub n_alma: usize,
    pub a_h0: f64,
    pub a_lambda: f64,
    pub floor_stats: Vec<FloorModelStats>,
    pub alma_rows: Vec<AlmaDiskRow>,
    pub plot_pts: Vec<GalaxyPlotPt>,
    pub med_ratio_z09_star: f64,
    pub med_ratio_z09_gas: f64,
    pub med_ratio_z45: f64,
    pub pred_ratio_z09: f64,
    pub pred_ratio_z45: f64,
    pub verdict: &'static str,
}

fn eval_floor_group<T>(
    sample_label: &'static str,
    model_name: &'static str,
    items: &[T],
    extract: impl Fn(&T) -> (f64, f64, f64, f64, f64, f64), // (z, m_bar, e_m_frac, v_obs, e_v_plus, e_v_minus)
    a_fn: impl Fn(f64) -> f64,
) -> FloorModelStats {
    let mut sum_w = 0.0;
    let mut sum_wd = 0.0;
    let mut sum_d2 = 0.0;
    let mut chi2 = 0.0;
    let (mut v1, mut v2) = (0usize, 0usize);
    for it in items {
        let (z, m_bar, e_m_frac, v_obs, e_vp, e_vm) = extract(it);
        let a = a_fn(z);
        let vf = v_btfr_floor_kms(m_bar, a);
        let d = (v_obs / vf).log10();
        let e_v_sym = 0.5 * (e_vp + e_vm);
        let e_vf = 0.25 * e_m_frac * vf;
        let sig_v = (e_vp * e_vp + e_vf * e_vf).sqrt(); // upper side for floor violation
        let sig_log = ((e_v_sym / (v_obs * 10.0_f64.ln())).powi(2)
            + (0.25 * e_m_frac / 10.0_f64.ln()).powi(2))
        .sqrt()
        .max(1.0e-3);
        let w = 1.0 / (sig_log * sig_log);
        sum_w += w;
        sum_wd += w * d;
        sum_d2 += d * d;
        chi2 += w * d * d;
        if v_obs + sig_v < vf {
            v1 += 1;
        }
        if v_obs + 2.0 * sig_v < vf {
            v2 += 1;
        }
    }
    let n = items.len();
    FloorModelStats {
        sample_label,
        model_name,
        n_gal: n,
        mean_dlog_v: if sum_w > 0.0 { sum_wd / sum_w } else { 0.0 },
        rms_dlog_v: if n > 0 { (sum_d2 / n as f64).sqrt() } else { 0.0 },
        chi2_dof: if n > 0 { chi2 / n as f64 } else { 0.0 },
        n_viol_1sig: v1,
        n_viol_2sig: v2,
    }
}

fn median(mut vals: Vec<f64>) -> f64 {
    if vals.is_empty() {
        return 1.0;
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let m = vals.len() / 2;
    if vals.len() % 2 == 1 {
        vals[m]
    } else {
        0.5 * (vals[m - 1] + vals[m])
    }
}

pub fn run() -> HighzPerGalaxyReport {
    let a_h0 = a_h_of_z(0.0);
    let a_lam = a_lambda_si();
    let ln10 = 10.0_f64.ln();

    // EdT+2016: stellar-only (M_gas = 0) and fiducial z~1 gas (M_gas = 0.55 M_*, EdT+16 text).
    let edt_star = |g: &Edt2016Galaxy| {
        let m = 10.0_f64.powf(g.log_mstar);
        (g.z, m, g.e_log_mstar * ln10, g.v_flat, g.e_v_plus, g.e_v_minus)
    };
    let edt_gas = |g: &Edt2016Galaxy| {
        let m = 1.55 * 10.0_f64.powf(g.log_mstar);
        let em = ((g.e_log_mstar * ln10).powi(2) + (0.15 * ln10).powi(2)).sqrt();
        (g.z, m, em, g.v_flat, g.e_v_plus, g.e_v_minus)
    };
    let alma_ex = |g: &AlmaHighzGalaxy| {
        let m = g.m_bar_1e10 * 1.0e10;
        let em = g.e_m_bar_1e10 / g.m_bar_1e10;
        (g.z, m, em, g.v_flat, g.e_v_plus, g.e_v_minus)
    };

    let floor_stats = vec![
        eval_floor_group("z~0.9 (M* only, n=18)", "a_H(z)", EDT2016_GALAXIES, edt_star, a_h_of_z),
        eval_floor_group("z~0.9 (M* only, n=18)", "a_H(0)", EDT2016_GALAXIES, edt_star, |_| a_h0),
        eval_floor_group("z~0.9 (M* only, n=18)", "a_Lambda", EDT2016_GALAXIES, edt_star, |_| a_lam),
        eval_floor_group("z~0.9 (M*+0.55M* gas)", "a_H(z)", EDT2016_GALAXIES, edt_gas, a_h_of_z),
        eval_floor_group("z~0.9 (M*+0.55M* gas)", "a_H(0)", EDT2016_GALAXIES, edt_gas, |_| a_h0),
        eval_floor_group("z~0.9 (M*+0.55M* gas)", "a_Lambda", EDT2016_GALAXIES, edt_gas, |_| a_lam),
        eval_floor_group("z~4.5 ALMA (M_bar, n=7)", "a_H(z)", ALMA_HIGHZ_GALAXIES, alma_ex, a_h_of_z),
        eval_floor_group("z~4.5 ALMA (M_bar, n=7)", "a_H(0)", ALMA_HIGHZ_GALAXIES, alma_ex, |_| a_h0),
        eval_floor_group("z~4.5 ALMA (M_bar, n=7)", "a_Lambda", ALMA_HIGHZ_GALAXIES, alma_ex, |_| a_lam),
    ];

    let mut alma_rows = Vec::with_capacity(ALMA_HIGHZ_GALAXIES.len());
    for g in ALMA_HIGHZ_GALAXIES {
        let m_msun = g.m_bar_1e10 * 1.0e10;
        let a_z = a_h_of_z(g.z);
        let vf_z = v_btfr_floor_kms(m_msun, a_z);
        let vf_0 = v_btfr_floor_kms(m_msun, a_h0);
        let vf_l = v_btfr_floor_kms(m_msun, a_lam);
        let r22 = 2.2 * g.r_bar_kpc;
        let r30 = 3.0 * g.r_bar_kpc;
        let g22 = G_SI * (m_msun * M_SUN_KG) / ((r22 * KPC_M).powi(2));
        let v_newt_22 = (g22 * r22 * KPC_M).sqrt() / 1.0e3;
        let v_rar_ahz_22 = v_rar_kms(m_msun, r22, a_z);
        let v_rar_ah0_22 = v_rar_kms(m_msun, r22, a_h0);
        let v_rar_ahz_30 = v_rar_kms(m_msun, r30, a_z);
        let sig_vf = 0.25 * (g.e_m_bar_1e10 / g.m_bar_1e10) * vf_z;
        let sig_comb = (g.e_v_plus * g.e_v_plus + sig_vf * sig_vf).sqrt();
        let viol_sigma = (g.v_flat - vf_z) / sig_comb;
        alma_rows.push(AlmaDiskRow {
            name: g.name,
            z: g.z,
            log_mbar: m_msun.log10(),
            r_bar_kpc: g.r_bar_kpc,
            v_obs: g.v_flat,
            e_v_sym: 0.5 * (g.e_v_plus + g.e_v_minus),
            v_floor_ahz: vf_z,
            v_floor_ah0: vf_0,
            v_floor_alam: vf_l,
            g_bar_over_ahz_22: g22 / a_z,
            v_newt_22,
            v_rar_ahz_22,
            v_rar_ah0_22,
            v_rar_ahz_30,
            viol_ahz_sigma: viol_sigma,
            baryon_dominated: g22 / a_z > 2.0,
        });
    }

    let mut plot_pts = Vec::with_capacity(EDT2016_GALAXIES.len() + ALMA_HIGHZ_GALAXIES.len());
    for g in EDT2016_GALAXIES {
        plot_pts.push(GalaxyPlotPt {
            name: g.name,
            z: g.z,
            log_mbar: (1.55 * 10.0_f64.powf(g.log_mstar)).log10(),
            v_flat: g.v_flat,
            e_v_sym: 0.5 * (g.e_v_plus + g.e_v_minus),
            is_alma: false,
        });
    }
    for g in ALMA_HIGHZ_GALAXIES {
        plot_pts.push(GalaxyPlotPt {
            name: g.name,
            z: g.z,
            log_mbar: (g.m_bar_1e10 * 1.0e10).log10(),
            v_flat: g.v_flat,
            e_v_sym: 0.5 * (g.e_v_plus + g.e_v_minus),
            is_alma: true,
        });
    }

    let med_ratio_z09_star = median(
        EDT2016_GALAXIES
            .iter()
            .map(|g| g.v_flat / v_btfr_floor_kms(10.0_f64.powf(g.log_mstar), a_h0))
            .collect(),
    );
    let med_ratio_z09_gas = median(
        EDT2016_GALAXIES
            .iter()
            .map(|g| g.v_flat / v_btfr_floor_kms(1.55 * 10.0_f64.powf(g.log_mstar), a_h0))
            .collect(),
    );
    let med_ratio_z45 = median(
        ALMA_HIGHZ_GALAXIES
            .iter()
            .map(|g| g.v_flat / v_btfr_floor_kms(g.m_bar_1e10 * 1.0e10, a_h0))
            .collect(),
    );
    let pred_ratio_z09 = (a_h_of_z(0.90) / a_h0).powf(0.25);
    let pred_ratio_z45 = (a_h_of_z(4.48) / a_h0).powf(0.25);

    let z45_ahz = &floor_stats[6];
    let z09_gas_ahz = &floor_stats[3];
    let z09_gas_ah0 = &floor_stats[4];
    let verdict = if z45_ahz.n_viol_2sig >= 2 || z09_gas_ahz.n_viol_2sig >= 3 {
        "a_H(z) FLOOR VIOLATED (FAVORS FIXED a_H(0)/a_Lambda OR COMPACT BARYONS)"
    } else if z09_gas_ahz.chi2_dof < z09_gas_ah0.chi2_dof {
        "a_H(z) COMPETITIVE / PREFERRED AT z~0.9 & z~4.5"
    } else {
        "FIXED a_H(0)/a_Lambda PREFERRED AT z~0.9; z~4.5 MOSTLY BARYON-DOMINATED"
    };

    // Sanity check unused constant reference
    let _ = A_H0_SI;

    HighzPerGalaxyReport {
        n_edt: EDT2016_GALAXIES.len(),
        n_alma: ALMA_HIGHZ_GALAXIES.len(),
        a_h0,
        a_lambda: a_lam,
        floor_stats,
        alma_rows,
        plot_pts,
        med_ratio_z09_star,
        med_ratio_z09_gas,
        med_ratio_z45,
        pred_ratio_z09,
        pred_ratio_z45,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn horizon_accelerations_ordered_correctly() {
        let a0 = a_h_of_z(0.0);
        let alam = a_lambda_si();
        let a09 = a_h_of_z(0.9);
        let a45 = a_h_of_z(4.5);
        assert!(alam < a0 && a0 < a09 && a09 < a45);
        assert!((a0 / 1.042e-10 - 1.0).abs() < 0.01);
        assert!((alam / 0.862e-10 - 1.0).abs() < 0.01);
        assert!((a45 / a0).powf(0.25) > 1.6);
    }

    #[test]
    fn dataset_counts_and_asymptotic_floor() {
        let rep = run();
        assert_eq!(rep.n_edt, 18);
        assert_eq!(rep.n_alma, 7);
        assert_eq!(rep.plot_pts.len(), 25);
        for g in ALMA_HIGHZ_GALAXIES {
            let m = g.m_bar_1e10 * 1.0e10;
            let a = a_h_of_z(g.z);
            let vf = v_btfr_floor_kms(m, a);
            let vr = v_rar_kms(m, 100.0 * g.r_bar_kpc, a);
            assert!(vr > vf * 0.999, "{}: vr={vr} < vf={vf}", g.name);
        }
    }

    #[test]
    fn floor_stats_all_finite_and_ordered_by_a() {
        let rep = run();
        assert_eq!(rep.floor_stats.len(), 9);
        for s in &rep.floor_stats {
            assert!(s.mean_dlog_v.is_finite() && s.rms_dlog_v.is_finite() && s.chi2_dof.is_finite());
        }
        // Higher a => higher V_floor => lower mean log10(V_obs / V_floor)
        assert!(rep.floor_stats[0].mean_dlog_v < rep.floor_stats[1].mean_dlog_v);
        assert!(rep.floor_stats[1].mean_dlog_v < rep.floor_stats[2].mean_dlog_v);
        assert!(rep.floor_stats[6].mean_dlog_v < rep.floor_stats[7].mean_dlog_v);
    }
}
