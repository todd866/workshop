//! Discovery 8: Full 3,391-point real SPARC Radial Acceleration Relation (RAR).
//!
//! Parses Lelli, McGaugh & Schombert (2016) `MassModels_Lelli2016c.mrt` (`--mass-models PATH`) and
//! tests whether the `f_bulk = 0.50` sterile-bulk fraction seen on `V_flat` survives when confronted
//! with thousands of inner high-`g` and outer deep-2D radial data points!

use crate::sparc_real_test::SparcGalaxy;
use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::HashMap;
use std::fs;
use std::path::Path;

/// Single quality-cut radial acceleration point.
#[derive(Debug, Clone)]
pub struct RarPoint {
    pub galaxy: String,
    pub r_kpc: f64,
    pub g_bar_si: f64,
    pub g_obs_si: f64,
    pub hubble_t: Option<i32>,
}

/// Model evaluation row across the full RAR dataset.
#[derive(Debug, Clone)]
pub struct RarModelResult {
    pub name: &'static str,
    pub n_params: usize,
    pub params_desc: String,
    pub rms_dex: f64,
    pub rms_high_g: f64,
    pub rms_low_g: f64,
    pub bias_dex: f64,
}

/// Full report for Discovery 8.
#[derive(Debug, Clone)]
pub struct SparcRarReport {
    pub source_label: String,
    pub n_points_kept: usize,
    pub n_high_g: usize,
    pub n_low_g: usize,
    pub best_g_dag_si: f64,
    pub best_f_bulk: f64,
    pub rms_settled_t5: f64,
    pub n_settled_pts: usize,
    pub rms_irreg_t8: f64,
    pub n_irreg_pts: usize,
    pub models: Vec<RarModelResult>,
    pub points: Vec<RarPoint>,
}

#[inline]
pub fn rar_pred(g_bar: f64, g_dag: f64) -> f64 {
    let u = (g_bar / g_dag).max(1.0e-12).sqrt();
    let denom = 1.0 - (-u).exp();
    g_bar / denom.max(1.0e-12)
}

/// Parse Lelli+ (2016) `MassModels_Lelli2016c.mrt` text contents.
pub fn parse_mass_models_mrt(contents: &str, hubble_map: &HashMap<String, i32>) -> Vec<RarPoint> {
    let mut out = Vec::new();
    for line in contents.lines() {
        let trimmed = line.trim_end_matches('\r');
        if trimmed.len() < 60 {
            continue;
        }
        let id = trimmed[..11].trim();
        if id.is_empty()
            || id.starts_with('-')
            || id.starts_with('=')
            || id.starts_with("Title")
            || id.starts_with("Authors")
            || id.starts_with("Table")
            || id.starts_with("Note")
            || id.starts_with("Bytes")
            || id.starts_with("It ")
            || id.contains("ID")
        {
            continue;
        }
        let cols: Vec<&str> = trimmed[11..].split_whitespace().collect();
        if cols.len() < 7 {
            continue;
        }
        let Ok(r_kpc) = cols[1].parse::<f64>() else { continue };
        let Ok(v_obs) = cols[2].parse::<f64>() else { continue };
        let Ok(e_vobs) = cols[3].parse::<f64>() else { continue };
        let Ok(v_gas) = cols[4].parse::<f64>() else { continue };
        let Ok(v_disk) = cols[5].parse::<f64>() else { continue };
        let Ok(v_bul) = cols[6].parse::<f64>() else { continue };

        if r_kpc <= 0.05 || v_obs <= 5.0 || e_vobs / v_obs > 0.15 {
            continue;
        }
        let v_bar_sq = v_gas * v_gas.abs() + 0.5 * v_disk * v_disk.abs() + 0.7 * v_bul * v_bul.abs();
        if v_bar_sq <= 0.0 {
            continue;
        }
        let r_m = r_kpc * KPC_M;
        let g_obs_si = (v_obs * 1000.0).powi(2) / r_m;
        let g_bar_si = (v_bar_sq * 1.0e6) / r_m;
        if g_obs_si <= 0.0 || g_bar_si <= 0.0 {
            continue;
        }
        out.push(RarPoint {
            galaxy: id.to_string(),
            r_kpc,
            g_bar_si,
            g_obs_si,
            hubble_t: hubble_map.get(id).copied(),
        });
    }
    out
}

/// Deterministic 180-point synthetic fallback used when `--mass-models` is omitted.
pub fn synthetic_fallback_rar() -> Vec<RarPoint> {
    let mut rng = Xorshift64::new(0x2A2_175_2026);
    let mut out = Vec::with_capacity(180);
    for i in 0..180 {
        let log_gb = -12.6 + 3.4 * (i as f64) / 179.0;
        let g_bar = 10.0_f64.powf(log_gb);
        let g_true = rar_pred(g_bar, 1.2e-10);
        let scatter = 0.095 * rng.next_normal();
        let g_obs = g_true * 10.0_f64.powf(scatter);
        out.push(RarPoint {
            galaxy: format!("SYN-{:02}", i % 24),
            r_kpc: 1.0 + 25.0 * rng.next_f64(),
            g_bar_si: g_bar,
            g_obs_si: g_obs,
            hubble_t: Some(if i % 2 == 0 { 3 } else { 9 }),
        });
    }
    out
}

fn eval_rar_model(
    points: &[RarPoint],
    pred_fn: impl Fn(f64) -> f64,
) -> (f64, f64, f64, f64) {
    let mut sq = 0.0_f64;
    let mut bias = 0.0_f64;
    let mut sq_hi = 0.0_f64;
    let mut n_hi = 0usize;
    let mut sq_lo = 0.0_f64;
    let mut n_lo = 0usize;

    for p in points {
        let gp = pred_fn(p.g_bar_si).max(1.0e-18);
        let r = p.g_obs_si.log10() - gp.log10();
        sq += r * r;
        bias += r;
        if p.g_bar_si > A_H0_SI {
            sq_hi += r * r;
            n_hi += 1;
        } else if p.g_bar_si < 0.2 * A_H0_SI {
            sq_lo += r * r;
            n_lo += 1;
        }
    }
    let n = points.len().max(1) as f64;
    let rms = (sq / n).sqrt();
    let rms_hi = (sq_hi / (n_hi.max(1) as f64)).sqrt();
    let rms_lo = (sq_lo / (n_lo.max(1) as f64)).sqrt();
    (rms, rms_hi, rms_lo, bias / n)
}

/// Run Discovery 8 on optional `MassModels_Lelli2016c.mrt`, cross-joining `hubble_t` when present.
pub fn run(mass_models_path: Option<&Path>, sparc_galaxies: &[SparcGalaxy]) -> SparcRarReport {
    let hubble_map: HashMap<String, i32> = sparc_galaxies
        .iter()
        .map(|g| (g.name.clone(), g.hubble_t))
        .collect();

    let (source_label, points) = match mass_models_path {
        Some(path) => match fs::read_to_string(path) {
            Ok(txt) => {
                let parsed = parse_mass_models_mrt(&txt, &hubble_map);
                if parsed.len() >= 100 {
                    ("REAL SPARC MassModels (Lelli+ 2016)".to_string(), parsed)
                } else {
                    ("synthetic-fallback (parse < 100)".to_string(), synthetic_fallback_rar())
                }
            }
            Err(_) => ("synthetic-fallback (unreadable)".to_string(), synthetic_fallback_rar()),
        },
        None => ("synthetic-fallback".to_string(), synthetic_fallback_rar()),
    };

    let n_high_g = points.iter().filter(|p| p.g_bar_si > A_H0_SI).count();
    let n_low_g = points.iter().filter(|p| p.g_bar_si < 0.2 * A_H0_SI).count();

    // 1. Parameter-free Horizon-Fold a_H(0) = 1.042e-10 m/s^2.
    let (rms1, hi1, lo1, b1) = eval_rar_model(&points, |gb| rar_pred(gb, A_H0_SI));

    // 2. 1-parameter RAR / S^2 Shell (g_dag grid over [0.3e-10, 3.0e-10]).
    let mut best_g_dag = A_H0_SI;
    let mut best2 = (f64::INFINITY, 0.0, 0.0, 0.0);
    for k in 0..121 {
        let g_dag = 0.3e-10 * (10.0_f64).powf(1.0 * (k as f64) / 120.0);
        let res = eval_rar_model(&points, |gb| rar_pred(gb, g_dag));
        if res.0 < best2.0 {
            best2 = res;
            best_g_dag = g_dag;
        }
    }

    // 3. 2-parameter Fold + Sterile Bulk (checks whether inner high-g points force f_bulk -> 0).
    let mut best_a3 = A_H0_SI;
    let mut best_f_bulk = 0.0_f64;
    let mut best3 = (f64::INFINITY, 0.0, 0.0, 0.0);
    for ka in 0..41 {
        let a = 0.4e-10 * (5.0_f64).powf((ka as f64) / 40.0);
        for kf in 0..41 {
            let f_b = 0.05 * (kf as f64); // 0.00..2.00
            let res = eval_rar_model(&points, |gb| rar_pred(gb, a) + f_b * gb);
            if res.0 < best3.0 {
                best3 = res;
                best_a3 = a;
                best_f_bulk = f_b;
            }
        }
    }

    // 4. Pure linear 3D bulk control: (1 + f_DM) * g_bar.
    let mut best_fdm = 2.0_f64;
    let mut best4 = (f64::INFINITY, 0.0, 0.0, 0.0);
    for k in 0..81 {
        let f_dm = 0.25 * (k as f64);
        let res = eval_rar_model(&points, |gb| (1.0 + f_dm) * gb);
        if res.0 < best4.0 {
            best4 = res;
            best_fdm = f_dm;
        }
    }

    // Cross-joined morphology scatter around the parameter-free a_H(0) RAR curve.
    let (mut sq_s, mut n_s, mut sq_i, mut n_i) = (0.0_f64, 0usize, 0.0_f64, 0usize);
    for p in &points {
        if let Some(t) = p.hubble_t {
            let r = p.g_obs_si.log10() - rar_pred(p.g_bar_si, A_H0_SI).log10();
            if t <= 5 {
                sq_s += r * r;
                n_s += 1;
            } else if t >= 8 {
                sq_i += r * r;
                n_i += 1;
            }
        }
    }

    let models = vec![
        RarModelResult {
            name: "Horizon-Fold a_H(0) (0-param)",
            n_params: 0,
            params_desc: format!("a_H = {:.3e}", A_H0_SI),
            rms_dex: rms1,
            rms_high_g: hi1,
            rms_low_g: lo1,
            bias_dex: b1,
        },
        RarModelResult {
            name: "RAR / S2 Shell (1-param)",
            n_params: 1,
            params_desc: format!("g_dag = {:.3e}", best_g_dag),
            rms_dex: best2.0,
            rms_high_g: best2.1,
            rms_low_g: best2.2,
            bias_dex: best2.3,
        },
        RarModelResult {
            name: "Fold + Sterile Bulk (2-param)",
            n_params: 2,
            params_desc: format!("a = {:.2e}, f_bulk = {:.2}", best_a3, best_f_bulk),
            rms_dex: best3.0,
            rms_high_g: best3.1,
            rms_low_g: best3.2,
            bias_dex: best3.3,
        },
        RarModelResult {
            name: "Pure Linear 3D Bulk (control)",
            n_params: 1,
            params_desc: format!("f_DM = {:.2}", best_fdm),
            rms_dex: best4.0,
            rms_high_g: best4.1,
            rms_low_g: best4.2,
            bias_dex: best4.3,
        },
    ];

    SparcRarReport {
        source_label,
        n_points_kept: points.len(),
        n_high_g,
        n_low_g,
        best_g_dag_si: best_g_dag,
        best_f_bulk,
        rms_settled_t5: (sq_s / (n_s.max(1) as f64)).sqrt(),
        n_settled_pts: n_s,
        rms_irreg_t8: (sq_i / (n_i.max(1) as f64)).sqrt(),
        n_irreg_pts: n_i,
        models,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_mass_models_mrt_rows_cleanly() {
        let sample = concat!(
            "CamB          3.36   0.16   1.99  1.50   1.86   3.75   0.00   30.32     0.00 \n",
            "D512-2       15.2    0.96  22.90  2.71   4.08  14.85   0.00   16.45     0.00 \n",
            "D512-2       15.2    1.92  33.50  2.71   6.24  21.20   0.00    7.40     0.00 \n",
            "UGCA444       0.98   2.33  36.10  5.47  15.64   5.39   0.00    0.21     0.00 \n",
        );
        let map = HashMap::new();
        let pts = parse_mass_models_mrt(sample, &map);
        // CamB (v_obs=1.99 <= 5) and UGCA444 (e_vobs/v_obs = 5.47/36.10 = 0.1515 > 0.15) filtered out!
        assert_eq!(pts.len(), 2);
        assert_eq!(pts[0].galaxy, "D512-2");
        assert!(pts[0].g_obs_si > pts[0].g_bar_si);
    }

    #[test]
    fn synthetic_rar_beats_linear_bulk_and_suppresses_fbulk() {
        let rep = run(None, &[]);
        assert!(rep.models[1].rms_dex < rep.models[3].rms_dex - 0.15);
        assert!(rep.best_f_bulk <= 0.15, "best_f_bulk = {}", rep.best_f_bulk);
    }
}
