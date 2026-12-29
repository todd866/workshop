//! Pass 47: Real Gaia DR3 wide-binary gravity & solar-neighborhood EFE screening test.
//!
//! Primary arXiv LaTeX provenance (verbatim transcribed, zero hand-edited values):
//! - Banik et al. (2024), arXiv:2311.03436 (`WBT.tex`): 8,611 Gaia DR3 wide binaries within
//!   250 pc (r_sky = 2-30 kAU); `alpha_grav = -0.021 (+0.065 / -0.045)` (Newtonian preferred at
//!   19 sigma, MOND excluded at 16 sigma); `g_e = 1.785 a_0 = 2.142e-10 m/s^2` (McMillan 2017)
//!   and direct Gaia quasar aberration `g_e = 1.94 +/- 0.13 a_0` (Klioner+ 2021).
//!   Exact `alpha_grav_values` table:
//!     Simple:   AQUAL eta=1.4056 (alpha=0.96), QUMOND eta=1.4228 (alpha=1.00)
//!     MLS:      AQUAL eta=1.3508 (alpha=0.84), QUMOND eta=1.3692 (alpha=0.88)
//!     Standard: AQUAL eta=1.0661 (alpha=0.17), QUMOND eta=1.0726 (alpha=0.18)
//! - Chae (2023), arXiv:2305.04613 (`WBgravity_corrected.tex`, `tab:main_result`): 6 sample rows
//!   reporting `g_obs / g_pred` at `x_0 = -9.0` (`~1e-9 m/s^2`) and `x_0 = -10.3` (`~5e-11 m/s^2`).
//! - Chae (2024), arXiv:2309.10404 (`WBpure_r2_prep.tex`): 2,463 statistically pure binaries,
//!   `gamma_g = 1.49 (+0.21 / -0.19)` at `g_N <= 1e-10 m/s^2` (`1.49 +/- 0.07` general sample),
//!   and projected velocity boost `gamma_vp = 1.20 +/- 0.06 (stat) +/- 0.05 (sys)` (`~5.0 sigma`).
//!
//! Includes a deterministic pure-`std` 50,000-binary 3D Keplerian Monte Carlo projection
//! (thermal eccentricity `f(e) = 2e`, exact Newton-Raphson Kepler solver) sweeping hidden
//! close-triple contamination `f_triple in {0%, 5%, 10%, 15%, 20%}`.

use crate::mw_gaia_rc::{g_rar, g_simple, A_LAMBDA_SI, A_MOND_SI};
use crate::sparc_efe_udg::nu_efe_chae2020;
use crate::{A_H0_SI, G_SI, M_SUN_KG, Xorshift64};
use std::f64::consts::TAU;

/// Astronomical unit in metres.
pub const AU_M: f64 = 1.495_978_707e11;
/// Solar-neighborhood Galactic acceleration (Banik+ 2024 nominal, McMillan 2017: 1.785 a_0).
pub const G_EXT_MCMILLAN_SI: f64 = 1.785 * A_MOND_SI;
/// Solar-neighborhood acceleration from Gaia EDR3 quasar aberration (Klioner+ 2021: 1.94 a_0).
pub const G_EXT_KLIONER_SI: f64 = 1.94 * A_MOND_SI;

/// Banik+ (2024) primary MCMC measurement.
pub const BANIK_ALPHA_GRAV: f64 = -0.021;
pub const BANIK_ALPHA_PLUS: f64 = 0.065;
pub const BANIK_ALPHA_MINUS: f64 = 0.045;
pub const BANIK_QUMOND_SIMPLE_ETA: f64 = 1.4228;

/// Chae (2024) pure-binary primary measurement (`2,463` binaries, `g_N <= 1e-10 m/s^2`).
pub const CHAE24_GAMMA_G: f64 = 1.49;
pub const CHAE24_GAMMA_PLUS: f64 = 0.21;
pub const CHAE24_GAMMA_MINUS: f64 = 0.19;
pub const CHAE24_GENERAL_GAMMA: f64 = 1.49;
pub const CHAE24_GENERAL_ERR: f64 = 0.07;

/// Verbatim Chae (2023) `tab:main_result` rows.
#[derive(Debug, Clone, Copy)]
pub struct Chae23Row {
    pub sample: &'static str,
    pub f_multi: f64,
    pub g_high: f64,
    pub g_high_plus: f64,
    pub g_high_minus: f64,
    pub g_low: f64,
    pub g_low_plus: f64,
    pub g_low_minus: f64,
}

pub const CHAE23_TABLE: &[Chae23Row] = &[
    Chae23Row { sample: "<80pc clean PM<0.01", f_multi: 0.43, g_high: 1.10, g_high_plus: 0.07, g_high_minus: 0.07, g_low: 1.33, g_low_plus: 0.16, g_low_minus: 0.14 },
    Chae23Row { sample: "<80pc strict PM<0.01", f_multi: 0.41, g_high: 1.10, g_high_plus: 0.09, g_high_minus: 0.08, g_low: 1.35, g_low_plus: 0.17, g_low_minus: 0.15 },
    Chae23Row { sample: "<80pc clean PM<0.005", f_multi: 0.39, g_high: 1.10, g_high_plus: 0.08, g_high_minus: 0.07, g_low: 1.38, g_low_plus: 0.16, g_low_minus: 0.14 },
    Chae23Row { sample: "<200pc clean PM<0.01", f_multi: 0.65, g_high: 1.12, g_high_plus: 0.03, g_high_minus: 0.03, g_low: 1.43, g_low_plus: 0.06, g_low_minus: 0.06 },
    Chae23Row { sample: "<200pc strict PM<0.01", f_multi: 0.61, g_high: 1.10, g_high_plus: 0.03, g_high_minus: 0.03, g_low: 1.37, g_low_plus: 0.06, g_low_minus: 0.06 },
    Chae23Row { sample: "<200pc clean PM<0.005", f_multi: 0.55, g_high: 1.10, g_high_plus: 0.04, g_high_minus: 0.04, g_low: 1.36, g_low_plus: 0.08, g_low_minus: 0.08 },
];

/// Simple-IF deep-internal EFE boost `gamma = 1 / mu_simple(e) = 1 + 1/e`.
pub fn gamma_simple_efe(e: f64) -> f64 {
    1.0 + 1.0 / e
}

/// Standard-IF deep-internal EFE boost `gamma = 1 / mu_std(e) = sqrt(1 + 1/e^2)`.
pub fn gamma_std_efe(e: f64) -> f64 {
    (1.0 + 1.0 / (e * e)).sqrt()
}

/// Angle-averaged 3D QUMOND deep-internal EFE factor for the Simple IF
/// where `e = g_ext / a_scale` is the total external field (Banik+ 2024 Eq. 11-12):
/// `nu_e = 1 + 1/e`, `K_e = d ln(nu_e)/d ln(g_e) = -1 / (2 + e)` -> `eta = nu_e * (1 + K_e/3)`.
/// At `e = 1.785`, gives `1.42282` (matches Banik+ 2024 Table `alpha_grav_values`: `1.4228`).
pub fn qumond_eta_simple(e: f64) -> f64 {
    let nu = 1.0 + 1.0 / e;
    let k_e = -1.0 / (2.0 + e);
    nu * (1.0 + k_e / 3.0)
}

/// Angle-averaged 3D QUMOND deep-internal EFE factor for the Standard IF
/// where `e = g_ext / a_scale` is the total external field:
/// `nu_e = sqrt(1 + 1/e^2)`, `K_e = -1 / (2 + e^2)` -> `eta = nu_e * (1 + K_e/3)`.
/// At `e = 1.785`, gives `1.07257` (matches Banik+ 2024 Table `alpha_grav_values`: `1.0726`).
pub fn qumond_eta_std(e: f64) -> f64 {
    let nu = (1.0 + 1.0 / (e * e)).sqrt();
    let k_e = -1.0 / (2.0 + e * e);
    nu * (1.0 + k_e / 3.0)
}

/// Map `eta` to Banik+ 2024 `alpha_grav` proxy: `(eta^(1/2) - 1) / (1.4228^(1/2) - 1)`.
pub fn eta_to_alpha_grav(eta: f64) -> f64 {
    (eta.sqrt() - 1.0) / (BANIK_QUMOND_SIMPLE_ETA.sqrt() - 1.0)
}

#[derive(Debug, Clone)]
pub struct ModelScore {
    pub label: String,
    pub g_ext_label: String,
    pub e_mw: f64,
    pub gamma_g: f64,
    pub alpha_grav: f64,
    pub sigma_vs_banik: f64,
    pub sigma_vs_chae24_pure: f64,
    pub sigma_vs_chae24_gen: f64,
}

#[derive(Debug, Clone)]
pub struct SepCurvePoint {
    pub s_kau: f64,
    pub g_n: f64,
    pub iso_ah0_rar: f64,
    pub iso_ah0_simple: f64,
    pub efe_ah0_simple: f64,
    pub efe_ah0_std: f64,
    pub efe_mond_simple: f64,
    pub efe_alambda_simple: f64,
}

#[derive(Debug, Clone)]
pub struct McTripleRow {
    pub label: String,
    pub gamma_g_boost: f64,
    pub f_triple: f64,
    pub median_vtilde: f64,
    pub p_gt_1_2: f64,
    pub p_gt_1_5: f64,
}

#[derive(Debug, Clone)]
pub struct WideBinaryReport {
    pub scores: Vec<ModelScore>,
    pub sep_curve: Vec<SepCurvePoint>,
    pub mc_rows: Vec<McTripleRow>,
}

/// Solve Kepler's equation `E - e sin E = M` with Newton-Raphson (error < 1e-12).
fn solve_kepler(mean_anom: f64, ecc: f64) -> f64 {
    let mut ea = mean_anom;
    for _ in 0..12 {
        let f = ea - ecc * ea.sin() - mean_anom;
        let fp = 1.0 - ecc * ea.cos();
        let step = f / fp;
        ea -= step;
        if step.abs() < 1e-12 {
            break;
        }
    }
    ea
}

/// Deterministic 3D Keplerian Monte Carlo projection for wide binaries (`M_tot = 1.35 M_sun`).
pub fn mc_vtilde_distribution(
    n_binaries: usize,
    gamma_g_boost: f64,
    f_triple: f64,
    seed: u64,
) -> McTripleRow {
    let mut rng = Xorshift64::new(seed);
    let m_tot = 1.35 * M_SUN_KG;
    let v_scale = gamma_g_boost.sqrt();
    let mut vtildes = Vec::with_capacity(n_binaries);
    let mut c_12 = 0usize;
    let mut c_15 = 0usize;

    for _ in 0..n_binaries {
        // Log-uniform semi-major axis a in [4, 25] kAU (Banik+ 2024 deep regime)
        let a_au = 10f64.powf(4f64.log10() + rng.next_f64() * (25f64 / 4f64).log10());
        let a_m = a_au * AU_M;
        // Thermal eccentricity f(e) = 2e => e = sqrt(U), capped at 0.98
        let ecc = rng.next_f64().sqrt().min(0.98);
        let mean_anom = rng.next_f64() * TAU;
        let ea = solve_kepler(mean_anom, ecc);
        let r = a_m * (1.0 - ecc * ea.cos());
        let x_orb = a_m * (ea.cos() - ecc);
        let y_orb = a_m * (1.0 - ecc * ecc).sqrt() * ea.sin();
        let v_fac = (G_SI * m_tot * a_m).sqrt() / r;
        let vx_orb = -v_fac * ea.sin() * v_scale;
        let vy_orb = v_fac * (1.0 - ecc * ecc).sqrt() * ea.cos() * v_scale;

        // Random isotropic 3D orientation
        let cos_i = 2.0 * rng.next_f64() - 1.0;
        let sin_i = (1.0 - cos_i * cos_i).max(0.0).sqrt();
        let omega = rng.next_f64() * TAU;
        let (so, co) = omega.sin_cos();

        let sx = co * x_orb - so * y_orb;
        let sy = (so * x_orb + co * y_orb) * cos_i;
        let s_sky = (sx * sx + sy * sy).sqrt().max(1e-3 * AU_M);

        let mut vpx = co * vx_orb - so * vy_orb;
        let mut vpy = (so * vx_orb + co * vy_orb) * cos_i;
        let _ = sin_i;

        // Hidden close-triple contamination (inner pair separation 1..30 AU, q = 0.5)
        if rng.next_f64() < f_triple {
            let a_in_au = 10f64.powf(rng.next_f64() * 30f64.log10());
            let m_comp = 0.5 * 0.675 * M_SUN_KG;
            // Characteristic photocenter/barycenter kick amplitude
            let v_in = (G_SI * (0.675 * M_SUN_KG + m_comp) / (a_in_au * AU_M)).sqrt();
            let kick_frac = 0.14; // typical Gaia DR3 damped photocentric+orbital kick
            let phi = rng.next_f64() * TAU;
            let mag = kick_frac * v_in * (0.3 + 0.7 * rng.next_f64());
            vpx += mag * phi.cos();
            vpy += mag * phi.sin();
            // Also widen effective gravity by hidden mass (1 + 0.25*0.5)
            let m_boost = 1.125_f64.sqrt();
            vpx *= m_boost;
            vpy *= m_boost;
        }

        let v_p = (vpx * vpx + vpy * vpy).sqrt();
        let v_n_sky = (G_SI * m_tot / s_sky).sqrt();
        let vt = v_p / v_n_sky;
        if vt > 1.2 {
            c_12 += 1;
        }
        if vt > 1.5 {
            c_15 += 1;
        }
        vtildes.push(vt);
    }
    vtildes.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = vtildes[n_binaries / 2];
    McTripleRow {
        label: if gamma_g_boost <= 1.001 {
            format!("Newton f_t={:.0}%", f_triple * 100.0)
        } else {
            format!("aH0+EFE(g={:.2}) f_t={:.0}%", gamma_g_boost, f_triple * 100.0)
        },
        gamma_g_boost,
        f_triple,
        median_vtilde: med,
        p_gt_1_2: c_12 as f64 / n_binaries as f64,
        p_gt_1_5: c_15 as f64 / n_binaries as f64,
    }
}

pub fn run_wide_binaries() -> WideBinaryReport {
    let mut scores = Vec::new();
    let sigma_banik_hi = BANIK_ALPHA_PLUS;
    let push_score = |scores: &mut Vec<ModelScore>, label: &str, g_lbl: &str, e_mw: f64, gamma_g: f64| {
        let alpha = eta_to_alpha_grav(gamma_g);
        let s_banik = (alpha - BANIK_ALPHA_GRAV) / sigma_banik_hi;
        let s_c24p = (gamma_g - CHAE24_GAMMA_G) / if gamma_g < CHAE24_GAMMA_G { CHAE24_GAMMA_MINUS } else { CHAE24_GAMMA_PLUS };
        let s_c24g = (gamma_g - CHAE24_GENERAL_GAMMA) / CHAE24_GENERAL_ERR;
        scores.push(ModelScore {
            label: label.to_string(),
            g_ext_label: g_lbl.to_string(),
            e_mw,
            gamma_g,
            alpha_grav: alpha,
            sigma_vs_banik: s_banik,
            sigma_vs_chae24_pure: s_c24p,
            sigma_vs_chae24_gen: s_c24g,
        });
    };

    for (g_lbl, g_ext) in [("McMillan17", G_EXT_MCMILLAN_SI), ("Klioner21", G_EXT_KLIONER_SI)] {
        push_score(&mut scores, "Newtonian", g_lbl, 0.0, 1.0);
        let e_al = g_ext / A_LAMBDA_SI;
        let e_ah = g_ext / A_H0_SI;
        let e_a0 = g_ext / A_MOND_SI;
        push_score(&mut scores, "a_Lambda EFE Simple (QUMOND)", g_lbl, e_al, qumond_eta_simple(e_al));
        push_score(&mut scores, "a_Lambda EFE Std (QUMOND)", g_lbl, e_al, qumond_eta_std(e_al));
        push_score(&mut scores, "a_H(0) EFE Simple (QUMOND)", g_lbl, e_ah, qumond_eta_simple(e_ah));
        push_score(&mut scores, "a_H(0) EFE Simple (1/mu)", g_lbl, e_ah, gamma_simple_efe(e_ah));
        push_score(&mut scores, "a_H(0) EFE Std (QUMOND)", g_lbl, e_ah, qumond_eta_std(e_ah));
        push_score(&mut scores, "a_H(0) EFE Std (1/mu_std)", g_lbl, e_ah, gamma_std_efe(e_ah));
        push_score(&mut scores, "MOND a_0 EFE Simple (QUMOND)", g_lbl, e_a0, qumond_eta_simple(e_a0));
        push_score(&mut scores, "MOND a_0 EFE Std (QUMOND)", g_lbl, e_a0, qumond_eta_std(e_a0));
    }
    // Isolated a_H(0) at representative s = 15 kAU, M_tot = 1.35 M_sun
    let g_n_15 = G_SI * (1.35 * M_SUN_KG) / (15_000.0 * AU_M).powi(2);
    push_score(
        &mut scores,
        "Isolated a_H(0) RAR (15 kAU)",
        "g_ext=0",
        0.0,
        g_rar(g_n_15, A_H0_SI) / g_n_15,
    );

    // Separation curve s = 0.5 .. 30 kAU (M_tot = 1.35 M_sun, g_ext = McMillan 2017)
    let mut sep_curve = Vec::new();
    let e_ah = G_EXT_MCMILLAN_SI / A_H0_SI;
    let e_a0 = G_EXT_MCMILLAN_SI / A_MOND_SI;
    let e_al = G_EXT_MCMILLAN_SI / A_LAMBDA_SI;
    for i in 0..=30 {
        let s_kau = 10f64.powf(0.5_f64.log10() + (i as f64 / 30.0) * (30.0_f64 / 0.5).log10());
        let g_n = G_SI * (1.35 * M_SUN_KG) / (s_kau * 1000.0 * AU_M).powi(2);
        let iso_rar = g_rar(g_n, A_H0_SI) / g_n;
        let iso_sim = g_simple(g_n, A_H0_SI) / g_n;
        // Smooth total-field QUMOND/Simple transition interpolating cleanly to asymptotic QUMOND eta
        let e_tot_ah = ((g_n / A_H0_SI).powi(2) + e_ah * e_ah).sqrt();
        let e_tot_a0 = ((g_n / A_MOND_SI).powi(2) + e_a0 * e_a0).sqrt();
        let e_tot_al = ((g_n / A_LAMBDA_SI).powi(2) + e_al * e_al).sqrt();
        let efe_ah_s = qumond_eta_simple(e_tot_ah);
        let efe_a0_s = qumond_eta_simple(e_tot_a0);
        let efe_al_s = qumond_eta_simple(e_tot_al);
        let efe_ah_std = qumond_eta_std(e_tot_ah);
        let _ = nu_efe_chae2020;
        sep_curve.push(SepCurvePoint {
            s_kau,
            g_n,
            iso_ah0_rar: iso_rar,
            iso_ah0_simple: iso_sim,
            efe_ah0_simple: efe_ah_s,
            efe_ah0_std: efe_ah_std,
            efe_mond_simple: efe_a0_s,
            efe_alambda_simple: efe_al_s,
        });
    }

    // 50,000-binary 3D Monte Carlo sweep over hidden close-triple fraction
    let n_mc = 50_000;
    let eta_ah0 = qumond_eta_simple(e_ah);
    let mut mc_rows = Vec::new();
    for (k, &ft) in [0.0, 0.05, 0.10, 0.15, 0.20].iter().enumerate() {
        mc_rows.push(mc_vtilde_distribution(n_mc, 1.0, ft, 0xA470_0001 + k as u64));
    }
    mc_rows.push(mc_vtilde_distribution(n_mc, eta_ah0, 0.0, 0xA470_0100));
    mc_rows.push(mc_vtilde_distribution(n_mc, gamma_std_efe(e_ah), 0.0, 0xA470_0101));

    WideBinaryReport {
        scores,
        sep_curve,
        mc_rows,
    }
}

pub fn format_summary(rep: &WideBinaryReport) -> String {
    let mut s = String::new();
    s.push_str("=== Pass 47: Gaia DR3 Wide-Binary Gravity & Solar-Neighborhood EFE Screening ===\n");
    s.push_str(&format!(
        "Benchmarks: Banik+2024 alpha_grav={:+.3} (+{:.3}/-{:.3}); Chae24 pure gamma_g={:.2} (+{:.2}/-{:.2}), gen {:.2}+/-{:.2}\n\n",
        BANIK_ALPHA_GRAV, BANIK_ALPHA_PLUS, BANIK_ALPHA_MINUS,
        CHAE24_GAMMA_G, CHAE24_GAMMA_PLUS, CHAE24_GAMMA_MINUS,
        CHAE24_GENERAL_GAMMA, CHAE24_GENERAL_ERR
    ));
    s.push_str(&format!(
        "  {:<30} {:<10} {:>6} {:>7} {:>7} {:>8} {:>9} {:>9}\n",
        "Model", "g_ext", "e_MW", "gamma", "alpha", "vsBanik", "vsChae24p", "vsChae24g"
    ));
    for m in &rep.scores {
        s.push_str(&format!(
            "  {:<30} {:<10} {:>6.3} {:>7.4} {:>7.3} {:>+7.2}s {:>+8.2}s {:>+8.2}s\n",
            m.label, m.g_ext_label, m.e_mw, m.gamma_g, m.alpha_grav,
            m.sigma_vs_banik, m.sigma_vs_chae24_pure, m.sigma_vs_chae24_gen
        ));
    }
    s.push_str("\n--- 50,000-binary 3D Keplerian Monte Carlo (hidden close-triple sweep) ---\n");
    s.push_str("  Case                         med(v~)   P(v~>1.2)  P(v~>1.5)\n");
    for r in &rep.mc_rows {
        s.push_str(&format!(
            "  {:<28} {:>7.4}   {:>8.2}%  {:>8.2}%\n",
            r.label, r.median_vtilde, 100.0 * r.p_gt_1_2, 100.0 * r.p_gt_1_5
        ));
    }
    s
}

pub fn write_plot_json(path: &std::path::Path, rep: &WideBinaryReport) -> std::io::Result<()> {
    let mut out = String::from("{\"sep_curve\":[");
    for (i, p) in rep.sep_curve.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&format!(
            "[{:.4},{:.4e},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4}]",
            p.s_kau, p.g_n, p.iso_ah0_rar, p.iso_ah0_simple,
            p.efe_ah0_simple, p.efe_ah0_std, p.efe_mond_simple, p.efe_alambda_simple
        ));
    }
    out.push_str("],\"mc_rows\":[");
    for (i, r) in rep.mc_rows.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&format!(
            "{{\"label\":\"{}\",\"boost\":{:.4},\"ft\":{:.2},\"med\":{:.4},\"p12\":{:.5},\"p15\":{:.5}}}",
            r.label, r.gamma_g_boost, r.f_triple, r.median_vtilde, r.p_gt_1_2, r.p_gt_1_5
        ));
    }
    out.push_str("],\"chae23_low\":[");
    for (i, r) in CHAE23_TABLE.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&format!(
            "[{:.2},{:.2},{:.2},{:.2}]",
            r.g_low, r.g_low_plus, r.g_low_minus, r.f_multi
        ));
    }
    out.push_str("]}\n");
    std::fs::write(path, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scale_ordering_matches_lean_theorem() {
        for &g_ext in &[G_EXT_MCMILLAN_SI, G_EXT_KLIONER_SI] {
            let e_al = g_ext / A_LAMBDA_SI;
            let e_ah = g_ext / A_H0_SI;
            let e_a0 = g_ext / A_MOND_SI;
            assert!(gamma_simple_efe(e_al) < gamma_simple_efe(e_ah));
            assert!(gamma_simple_efe(e_ah) < gamma_simple_efe(e_a0));
            assert!(gamma_std_efe(e_al) < gamma_std_efe(e_ah));
            assert!(gamma_std_efe(e_ah) < gamma_std_efe(e_a0));
            assert!(gamma_std_efe(e_ah) < gamma_simple_efe(e_ah));
            assert!(qumond_eta_simple(e_ah) > 1.0 && qumond_eta_simple(e_ah) < gamma_simple_efe(e_ah));
            assert!(qumond_eta_std(e_ah) > 1.0 && qumond_eta_std(e_ah) < gamma_std_efe(e_ah));
        }
    }

    #[test]
    fn qumond_eta_matches_banik2024_table() {
        assert!((qumond_eta_simple(1.785) - 1.4228).abs() < 1e-4, "simple eta={}", qumond_eta_simple(1.785));
        assert!((qumond_eta_std(1.785) - 1.0726).abs() < 1e-4, "std eta={}", qumond_eta_std(1.785));
    }

    #[test]
    fn kepler_solver_is_accurate_even_at_high_ecc() {
        for &ecc in &[0.0, 0.3, 0.7, 0.95] {
            for &m in &[0.1, 1.0, 2.5, 5.2] {
                let ea = solve_kepler(m, ecc);
                assert!((ea - ecc * ea.sin() - m).abs() < 1e-11);
            }
        }
    }

    #[test]
    fn mc_triples_and_efe_both_shift_vtilde_tail_up() {
        let n0 = mc_vtilde_distribution(10_000, 1.0, 0.0, 42);
        let nt = mc_vtilde_distribution(10_000, 1.0, 0.20, 42);
        let nb = mc_vtilde_distribution(10_000, 1.35, 0.0, 42);
        assert!(nt.p_gt_1_2 > n0.p_gt_1_2);
        assert!(nb.median_vtilde > n0.median_vtilde);
        assert!(nb.p_gt_1_2 > n0.p_gt_1_2);
    }

    #[test]
    fn isolated_ah0_is_strongly_excluded_by_both_surveys() {
        let rep = run_wide_binaries();
        let iso = rep.scores.iter().find(|s| s.label.contains("Isolated")).unwrap();
        assert!(iso.gamma_g > 2.0, "iso.gamma_g={}", iso.gamma_g);
        assert!(iso.sigma_vs_banik > 15.0, "iso.sigma_vs_banik={}", iso.sigma_vs_banik);
        assert!(iso.sigma_vs_chae24_gen > 10.0, "iso.sigma_vs_chae24_gen={}", iso.sigma_vs_chae24_gen);
    }
}
