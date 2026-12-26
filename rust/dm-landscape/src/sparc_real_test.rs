//! Discovery 5: Real SPARC 175-galaxy morphology split & 4-model BTFR comparison.
//!
//! Parses Lelli, McGaugh & Schombert (2016) `SPARC_Lelli2016c.mrt` fixed-width table format when
//! `--sparc-mrt PATH` is supplied, falling back cleanly to a deterministic 48-galaxy synthetic
//! catalog for unit tests (always explicitly labeled).

use crate::{ols_fit, A_H0_SI, G_SI, KPC_M, M_SUN_KG, Xorshift64};
use std::fs;
use std::path::Path;

/// Parsed galaxy row from SPARC Table 1.
#[derive(Debug, Clone)]
pub struct SparcGalaxy {
    pub name: String,
    pub hubble_t: i32,
    pub l_36_1e9: f64,
    pub r_eff_kpc: f64,
    pub r_disk_kpc: f64,
    pub m_hi_1e9: f64,
    pub r_hi_kpc: f64,
    pub v_flat_kms: f64,
    pub e_vflat_kms: f64,
    pub q_flag: u8,
    pub m_b_msun: f64,
    pub r_eval_kpc: f64,
    pub m_dm_msun: f64,
}

/// Bootstrap summary for a galaxy subset.
#[derive(Debug, Clone)]
pub struct SubsetFit {
    pub label: &'static str,
    pub count: usize,
    pub beta_btfr: f64,
    pub beta_err: f64,
    pub d_btfr: f64,
    pub d_btfr_err: f64,
    pub alpha_dm: f64,
    pub d_dm: f64,
    pub rms_dex: f64,
}

/// Two-group morphology/symmetry comparison row.
#[derive(Debug, Clone)]
pub struct SplitTestResult {
    pub split_name: &'static str,
    pub settled: SubsetFit,
    pub disturbed: SubsetFit,
    pub delta_d: f64,
    pub z_score: f64,
    pub verdict: &'static str,
}

/// One competing model fitted to `V_flat` across the SPARC sample.
#[derive(Debug, Clone)]
pub struct ModelFitResult {
    pub name: &'static str,
    pub n_params: usize,
    pub params_desc: String,
    pub rms_dex: f64,
    pub mean_bias_dex: f64,
}

/// Full report for Discovery 5.
#[derive(Debug, Clone)]
pub struct SparcRealReport {
    pub source_label: String,
    pub n_total_parsed: usize,
    pub n_vflat_kept: usize,
    pub all_fit: SubsetFit,
    pub morph_split: SplitTestResult,
    pub quality_split: SplitTestResult,
    pub model_fits: Vec<ModelFitResult>,
    pub galaxies: Vec<SparcGalaxy>,
}

/// Parse Lelli+ (2016) `SPARC_Lelli2016c.mrt` text contents.
pub fn parse_sparc_mrt(contents: &str) -> Vec<SparcGalaxy> {
    let mut out = Vec::new();
    for line in contents.lines() {
        if line.len() < 98 {
            continue;
        }
        // Skip header, ruler, note, and description lines.
        let name_part = line[..11].trim();
        if name_part.is_empty()
            || name_part.starts_with('-')
            || name_part.starts_with('=')
            || name_part.starts_with("Title")
            || name_part.starts_with("Authors")
            || name_part.starts_with("Table")
            || name_part.starts_with("Note")
            || name_part.starts_with("Bytes")
            || name_part.contains("Galaxy")
        {
            continue;
        }
        let rest = &line[11..];
        let cols: Vec<&str> = rest.split_whitespace().collect();
        if cols.len() < 17 {
            continue;
        }
        let Ok(hubble_t) = cols[0].parse::<i32>() else { continue };
        let Ok(l_36) = cols[6].parse::<f64>() else { continue };
        let Ok(r_eff) = cols[8].parse::<f64>() else { continue };
        let Ok(r_disk) = cols[10].parse::<f64>() else { continue };
        let Ok(m_hi) = cols[12].parse::<f64>() else { continue };
        let Ok(r_hi) = cols[13].parse::<f64>() else { continue };
        let Ok(v_flat) = cols[14].parse::<f64>() else { continue };
        let Ok(e_vflat) = cols[15].parse::<f64>() else { continue };
        let Ok(q_flag) = cols[16].parse::<u8>() else { continue };

        if v_flat <= 0.0 || l_36 <= 0.0 {
            continue;
        }
        let m_b_msun = (0.5 * l_36 + 1.33 * m_hi.max(0.0)) * 1.0e9;
        let r_eval_kpc = if r_hi > 0.5 {
            r_hi
        } else {
            (4.0 * r_disk).max(2.0 * r_eff).max(3.0)
        };
        let v_ms = v_flat * 1000.0;
        let r_m = r_eval_kpc * KPC_M;
        let m_dyn = (v_ms * v_ms * r_m / G_SI) / M_SUN_KG;
        let m_dm_msun = (m_dyn - m_b_msun).max(0.05 * m_b_msun);

        out.push(SparcGalaxy {
            name: name_part.to_string(),
            hubble_t,
            l_36_1e9: l_36,
            r_eff_kpc: r_eff,
            r_disk_kpc: r_disk,
            m_hi_1e9: m_hi,
            r_hi_kpc: r_hi,
            v_flat_kms: v_flat,
            e_vflat_kms: e_vflat,
            q_flag,
            m_b_msun,
            r_eval_kpc,
            m_dm_msun,
        });
    }
    out
}

/// Deterministic 48-galaxy synthetic fallback used strictly when `--sparc-mrt` is omitted.
pub fn synthetic_fallback_catalog() -> Vec<SparcGalaxy> {
    let mut rng = Xorshift64::new(0x59A4_C0DE_2026);
    let mut out = Vec::with_capacity(48);
    for i in 0..48 {
        let log_mb = 7.8 + 3.6 * (i as f64) / 47.0;
        let m_b = 10.0_f64.powf(log_mb);
        let hubble_t = if i < 22 { 9 } else if i < 32 { 6 } else { 3 };
        let q_flag = if i % 3 == 0 { 2 } else { 1 };
        let d_true = if hubble_t >= 8 { 2.08 } else { 2.01 };
        let beta_true = 1.0 / (2.0 * d_true);
        let scatter = 0.045 * rng.next_normal();
        let v_flat = 10.0_f64.powf(beta_true * (log_mb - 10.0) + 2.08 + scatter);
        let r_eval = 4.0 + 18.0 * (m_b / 1.0e10).powf(0.32);
        let m_dyn = ((v_flat * 1000.0).powi(2) * (r_eval * KPC_M) / G_SI) / M_SUN_KG;
        let m_dm = (m_dyn - m_b).max(0.05 * m_b);
        out.push(SparcGalaxy {
            name: format!("SYN-{:02}", i + 1),
            hubble_t,
            l_36_1e9: (m_b / 1.0e9) * 0.7,
            r_eff_kpc: r_eval * 0.35,
            r_disk_kpc: r_eval * 0.25,
            m_hi_1e9: (m_b / 1.0e9) * 0.3,
            r_hi_kpc: r_eval,
            v_flat_kms: v_flat,
            e_vflat_kms: 3.5,
            q_flag,
            m_b_msun: m_b,
            r_eval_kpc: r_eval,
            m_dm_msun: m_dm,
        });
    }
    out
}

fn fit_subset(label: &'static str, gals: &[&SparcGalaxy], seed: u64) -> SubsetFit {
    let n = gals.len();
    if n < 3 {
        return SubsetFit {
            label,
            count: n,
            beta_btfr: 0.0,
            beta_err: 0.0,
            d_btfr: 0.0,
            d_btfr_err: 0.0,
            alpha_dm: 0.0,
            d_dm: 0.0,
            rms_dex: 0.0,
        };
    }
    let xs: Vec<f64> = gals.iter().map(|g| g.m_b_msun.log10()).collect();
    let ys: Vec<f64> = gals.iter().map(|g| g.v_flat_kms.log10()).collect();
    let dm_ys: Vec<f64> = gals.iter().map(|g| g.m_dm_msun.log10()).collect();

    let (beta_btfr, intercept, _) = ols_fit(&xs, &ys);
    let alpha_dm = ols_fit(&xs, &dm_ys).0;
    let d_btfr = if beta_btfr > 0.0 { 1.0 / (2.0 * beta_btfr) } else { 0.0 };
    let d_dm = if alpha_dm < 1.0 { 1.0 / (1.0 - alpha_dm) } else { 0.0 };

    let mut sq = 0.0_f64;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let r = y - (beta_btfr * x + intercept);
        sq += r * r;
    }
    let rms_dex = (sq / (n as f64)).sqrt();

    // 1,000-resample deterministic bootstrap.
    let n_boot = 1000usize;
    let mut rng = Xorshift64::new(seed);
    let mut bx = vec![0.0_f64; n];
    let mut by = vec![0.0_f64; n];
    let mut betas = Vec::with_capacity(n_boot);
    let mut dims = Vec::with_capacity(n_boot);
    for _ in 0..n_boot {
        for k in 0..n {
            let idx = (rng.next_u64() as usize) % n;
            bx[k] = xs[idx];
            by[k] = ys[idx];
        }
        let b = ols_fit(&bx, &by).0;
        if b > 0.05 {
            betas.push(b);
            dims.push(1.0 / (2.0 * b));
        }
    }
    let mean_b = betas.iter().sum::<f64>() / (betas.len() as f64);
    let var_b = betas.iter().map(|v| (v - mean_b).powi(2)).sum::<f64>() / (betas.len() as f64);
    let mean_d = dims.iter().sum::<f64>() / (dims.len() as f64);
    let var_d = dims.iter().map(|v| (v - mean_d).powi(2)).sum::<f64>() / (dims.len() as f64);

    SubsetFit {
        label,
        count: n,
        beta_btfr,
        beta_err: var_b.sqrt(),
        d_btfr,
        d_btfr_err: var_d.sqrt(),
        alpha_dm,
        d_dm,
        rms_dex,
    }
}

fn grade_split(split_name: &'static str, settled: SubsetFit, disturbed: SubsetFit) -> SplitTestResult {
    let delta_d = disturbed.d_btfr - settled.d_btfr;
    let denom = (settled.d_btfr_err.powi(2) + disturbed.d_btfr_err.powi(2)).sqrt().max(1.0e-6);
    let z_score = delta_d / denom;
    let verdict = if z_score > 2.0 {
        "CONFIRMS (>2 sigma)"
    } else if z_score < -2.0 {
        "OPPOSITE (<-2 sigma)"
    } else {
        "NULL (|z| <= 2)"
    };
    SplitTestResult {
        split_name,
        settled,
        disturbed,
        delta_d,
        z_score,
        verdict,
    }
}

fn pred_screened_vkms(m_b_msun: f64, r_kpc: f64, a_scale: f64, f_bulk: f64) -> f64 {
    let m_kg = m_b_msun * M_SUN_KG;
    let r_m = r_kpc * KPC_M;
    let g_n = G_SI * m_kg / (r_m * r_m);
    let g_obs = g_n / (1.0 - (-(g_n / a_scale).sqrt()).exp());
    let g_tot = g_obs + f_bulk * g_n;
    (g_tot * r_m).sqrt() / 1000.0
}

fn eval_model_rms(gals: &[SparcGalaxy], pred_fn: impl Fn(&SparcGalaxy) -> f64) -> (f64, f64) {
    let mut sum = 0.0_f64;
    let mut sq = 0.0_f64;
    for g in gals {
        let vp = pred_fn(g).max(1.0);
        let r = g.v_flat_kms.log10() - vp.log10();
        sum += r;
        sq += r * r;
    }
    let n = gals.len().max(1) as f64;
    ((sq / n).sqrt(), sum / n)
}

/// Run Discovery 5 on an optional SPARC MRT path (falling back to synthetic if `None`).
pub fn run(sparc_mrt_path: Option<&Path>) -> SparcRealReport {
    let (source_label, galaxies) = match sparc_mrt_path {
        Some(path) => match fs::read_to_string(path) {
            Ok(txt) => {
                let parsed = parse_sparc_mrt(&txt);
                if parsed.len() >= 20 {
                    ("REAL SPARC (Lelli+ 2016)".to_string(), parsed)
                } else {
                    ("synthetic-fallback (parse < 20)".to_string(), synthetic_fallback_catalog())
                }
            }
            Err(_) => ("synthetic-fallback (unreadable)".to_string(), synthetic_fallback_catalog()),
        },
        None => ("synthetic-fallback".to_string(), synthetic_fallback_catalog()),
    };

    let all_refs: Vec<&SparcGalaxy> = galaxies.iter().collect();
    let all_fit = fit_subset("All Vflat>0", &all_refs, 0xB007_0001);

    let settled_t: Vec<&SparcGalaxy> = galaxies.iter().filter(|g| g.hubble_t <= 5).collect();
    let disturbed_t: Vec<&SparcGalaxy> = galaxies.iter().filter(|g| g.hubble_t >= 8).collect();
    let morph_split = grade_split(
        "Morphology (T<=5 vs T>=8)",
        fit_subset("Settled spirals (T<=5)", &settled_t, 0xB007_0002),
        fit_subset("Irregular/dwarf (T>=8)", &disturbed_t, 0xB007_0003),
    );

    let sym_q: Vec<&SparcGalaxy> = galaxies.iter().filter(|g| g.q_flag == 1).collect();
    let asym_q: Vec<&SparcGalaxy> = galaxies.iter().filter(|g| g.q_flag >= 2).collect();
    let quality_split = grade_split(
        "Quality/symmetry (Q=1 vs Q>=2)",
        fit_subset("Symmetric (Q=1)", &sym_q, 0xB007_0004),
        fit_subset("Asymmetric/disturbed (Q>=2)", &asym_q, 0xB007_0005),
    );

    // Model 1: Parameter-free a_H(0) = 1.042e-10 m/s^2 (0 free params).
    let (rms_ah0, bias_ah0) = eval_model_rms(&galaxies, |g| pred_screened_vkms(g.m_b_msun, g.r_eval_kpc, A_H0_SI, 0.0));

    // Model 2: Detached S^2 Horizon Shell (1 fitted acceleration scale a_shell).
    let mut best_a = A_H0_SI;
    let mut best_rms2 = f64::INFINITY;
    let mut best_bias2 = 0.0_f64;
    for k in 0..81 {
        let a = 0.3e-10 * (10.0_f64).powf(1.2 * (k as f64) / 80.0);
        let (rms, bias) = eval_model_rms(&galaxies, |g| pred_screened_vkms(g.m_b_msun, g.r_eval_kpc, a, 0.0));
        if rms < best_rms2 {
            best_rms2 = rms;
            best_bias2 = bias;
            best_a = a;
        }
    }

    // Model 3: Two-component Fold + Sterile Bulk (2 fitted params: a_fold, f_bulk).
    let mut best_a3 = A_H0_SI;
    let mut best_f3 = 0.0_f64;
    let mut best_rms3 = f64::INFINITY;
    let mut best_bias3 = 0.0_f64;
    for ka in 0..31 {
        let a = 0.4e-10 * (10.0_f64).powf(1.0 * (ka as f64) / 30.0);
        for kf in 0..21 {
            let f_bulk = 0.25 * (kf as f64);
            let (rms, bias) = eval_model_rms(&galaxies, |g| pred_screened_vkms(g.m_b_msun, g.r_eval_kpc, a, f_bulk));
            if rms < best_rms3 {
                best_rms3 = rms;
                best_bias3 = bias;
                best_a3 = a;
                best_f3 = f_bulk;
            }
        }
    }

    // Model 4: Pure linear 3D bulk control (1 fitted constant f_DM = M_DM / M_b).
    let mut best_fdm = 5.0_f64;
    let mut best_rms4 = f64::INFINITY;
    let mut best_bias4 = 0.0_f64;
    for k in 0..61 {
        let f_dm = 0.5 + 0.5 * (k as f64);
        let (rms, bias) = eval_model_rms(&galaxies, |g| {
            let m_tot = (1.0 + f_dm) * g.m_b_msun * M_SUN_KG;
            (G_SI * m_tot / (g.r_eval_kpc * KPC_M)).sqrt() / 1000.0
        });
        if rms < best_rms4 {
            best_rms4 = rms;
            best_bias4 = bias;
            best_fdm = f_dm;
        }
    }

    let model_fits = vec![
        ModelFitResult {
            name: "Horizon-Fold a_H(0) (fixed)",
            n_params: 0,
            params_desc: format!("a_H = {:.3e} m/s^2", A_H0_SI),
            rms_dex: rms_ah0,
            mean_bias_dex: bias_ah0,
        },
        ModelFitResult {
            name: "Detached S2 Shell (1-param)",
            n_params: 1,
            params_desc: format!("a_shell = {:.3e} m/s^2", best_a),
            rms_dex: best_rms2,
            mean_bias_dex: best_bias2,
        },
        ModelFitResult {
            name: "Fold + Sterile Bulk (2-param)",
            n_params: 2,
            params_desc: format!("a = {:.2e}, f_bulk = {:.2}", best_a3, best_f3),
            rms_dex: best_rms3,
            mean_bias_dex: best_bias3,
        },
        ModelFitResult {
            name: "Pure Linear 3D Bulk (control)",
            n_params: 1,
            params_desc: format!("f_DM = {:.2}", best_fdm),
            rms_dex: best_rms4,
            mean_bias_dex: best_bias4,
        },
    ];

    SparcRealReport {
        source_label,
        n_total_parsed: galaxies.len(),
        n_vflat_kept: galaxies.len(),
        all_fit,
        morph_split,
        quality_split,
        model_fits,
        galaxies,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_real_sparc_mrt_rows_cleanly() {
        let sample = concat!(
            "   UGC12632  9   9.77  2.93  1 46.0  3.0   1.301   0.030  3.94    13.09  2.42    66.81   1.744 12.60  71.7   2.8   1      Sw09,Sw02\n",
            "   UGC12732  9  13.20  4.00  1 39.0  6.0   1.667   0.048  3.12    26.84  1.98   120.46   3.660 17.41   0.0   0.0   1      Sw09,Sw02\n",
            "    UGCA442  9   4.35  0.22  2 64.0  7.0   0.140   0.005  1.71     7.60  1.18   116.10   0.263  4.37  56.4   2.1   1           Co00\n",
            "    UGCA444 10   0.98  0.05  2 78.0  4.0   0.012   0.000  0.41    11.94  0.83    22.74   0.067  2.08  37.0   4.8   2           Ke07\n",
        );
        let gals = parse_sparc_mrt(sample);
        assert_eq!(gals.len(), 3); // UGC12732 skipped because Vflat=0.0
        assert_eq!(gals[0].name, "UGC12632");
        assert!((gals[0].v_flat_kms - 71.7).abs() < 1.0e-6);
        assert_eq!(gals[2].q_flag, 2);
    }

    #[test]
    fn synthetic_fallback_bootstrap_and_2d_beats_linear_bulk() {
        let rep = run(None);
        assert_eq!(rep.source_label, "synthetic-fallback");
        assert!(rep.all_fit.d_btfr_err > 0.01);
        let rms_s2 = rep.model_fits[1].rms_dex;
        let rms_lin = rep.model_fits[3].rms_dex;
        assert!(rms_s2 < rms_lin, "S2 rms={rms_s2}, linear={rms_lin}");
    }
}
