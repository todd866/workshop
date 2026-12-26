//! Discovery 11: Real Lelli+ (2019) 7-velocity-definition BTFR dimensionality test.
//!
//! Parses `BTFR_Lelli2019.mrt` when `--btfr-2019 PATH` is supplied, comparing forward OLS,
//! inverse OLS, and Deming-orthogonal slopes (plus bootstrap `D_eff = β / (β - 2)`) across
//! `Vf`, `Vmax`, `V2eff`, `V2exp`, `Wp20/2`, `Wm50/2`, and `Wm50c/2`.

use crate::{ols_fit, A_H0_SI, G_SI, M_SUN_KG, Xorshift64};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct Lelli2019Galaxy {
    pub name: String,
    pub log_mb: f64,
    pub e_log_mb: f64,
    pub vel_kms: [f64; 7],
    pub e_vel_kms: [f64; 7],
}

pub const VEL_LABELS: [&str; 7] = ["Vf", "Vmax", "V2eff", "V2exp", "Wp20/2", "Wm50/2", "Wm50c/2"];

#[derive(Debug, Clone)]
pub struct VelDefFit {
    pub label: &'static str,
    pub n_gal: usize,
    pub beta_fwd: f64,
    pub beta_inv: f64,
    pub beta_orth: f64,
    pub beta_orth_err: f64,
    pub d_eff: f64,
    pub d_eff_err: f64,
    pub rms_orth_dex: f64,
    pub rms_ah0_dex: f64,
}

#[derive(Debug, Clone)]
pub struct Btfr2019Report {
    pub source_label: String,
    pub n_total_parsed: usize,
    pub fits: Vec<VelDefFit>,
}

/// Parse Lelli, McGaugh, Schombert, Desmond & Katz (2019) `BTFR_Lelli2019.mrt`.
pub fn parse_btfr_2019_mrt(contents: &str) -> Vec<Lelli2019Galaxy> {
    let mut out = Vec::new();
    for line in contents.lines() {
        let trimmed = line.trim_end_matches('\r');
        if trimmed.len() < 100 {
            continue;
        }
        let name = trimmed[..12].trim();
        if name.is_empty()
            || name.starts_with('-')
            || name.starts_with('=')
            || name.starts_with("Title")
            || name.starts_with("Authors")
            || name.starts_with("Note")
            || name.starts_with("Bytes")
            || name.contains("Name")
        {
            continue;
        }
        let cols: Vec<&str> = trimmed[12..].split_whitespace().collect();
        if cols.len() < 18 {
            continue;
        }
        let Ok(log_mb) = cols[0].parse::<f64>() else { continue };
        let Ok(e_log_mb) = cols[1].parse::<f64>() else { continue };
        let mut p = [0.0_f64; 14];
        let mut ok = true;
        for (i, slot) in p.iter_mut().enumerate() {
            match cols[4 + i].parse::<f64>() {
                Ok(v) => *slot = v,
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        // Columns: Vf, V2exp, V2eff, Vmax, Wp20, Wm50, Wm50c.
        // Reorder to: Vf, Vmax, V2eff, V2exp, Wp20/2, Wm50/2, Wm50c/2.
        let vel_kms = [
            p[0],
            p[6],
            p[4],
            p[2],
            p[8] * 0.5,
            p[10] * 0.5,
            p[12] * 0.5,
        ];
        let e_vel_kms = [
            p[1],
            p[7],
            p[5],
            p[3],
            p[9] * 0.5,
            p[11] * 0.5,
            p[13] * 0.5,
        ];
        out.push(Lelli2019Galaxy {
            name: name.to_string(),
            log_mb,
            e_log_mb: e_log_mb.max(0.02),
            vel_kms,
            e_vel_kms,
        });
    }
    out
}

/// Optimal weighted intercept `b` for fixed Deming slope `beta`.
fn best_orth_intercept(pts: &[(f64, f64, f64, f64)], beta: f64) -> (f64, f64) {
    let mut wsum = 0.0;
    let mut wy = 0.0;
    for &(x, y, sx, sy) in pts {
        let w = 1.0 / (sy * sy + beta * beta * sx * sx).max(1e-10);
        wsum += w;
        wy += w * (y - beta * x);
    }
    let b = wy / wsum.max(1e-12);
    let mut chi2 = 0.0;
    for &(x, y, sx, sy) in pts {
        let r = y - (beta * x + b);
        let v = (sy * sy + beta * beta * sx * sx).max(1e-10);
        chi2 += (r * r) / v;
    }
    (b, chi2)
}

/// Find Deming-orthogonal slope `beta ∈ [2.2, 5.5]` via coarse-to-fine grid search.
fn fit_deming(pts: &[(f64, f64, f64, f64)]) -> (f64, f64) {
    let mut best_beta = 4.0;
    let mut best_chi2 = f64::INFINITY;
    for i in 0..=132 {
        let beta = 2.2 + 3.3 * (i as f64) / 132.0;
        let (_, c2) = best_orth_intercept(pts, beta);
        if c2 < best_chi2 {
            best_chi2 = c2;
            best_beta = beta;
        }
    }
    let lo = (best_beta - 0.05).max(2.1);
    let hi = (best_beta + 0.05).min(5.8);
    let mut fine_beta = best_beta;
    let mut fine_chi2 = best_chi2;
    for i in 0..=80 {
        let beta = lo + (hi - lo) * (i as f64) / 80.0;
        let (_, c2) = best_orth_intercept(pts, beta);
        if c2 < fine_chi2 {
            fine_chi2 = c2;
            fine_beta = beta;
        }
    }
    let (b, _) = best_orth_intercept(pts, fine_beta);
    (fine_beta, b)
}

fn eval_velocity_def(
    label: &'static str,
    gals: &[Lelli2019Galaxy],
    idx: usize,
    seed: u64,
) -> VelDefFit {
    let ln10 = std::f64::consts::LN_10;
    let mut pts = Vec::new();
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    let mut sse_ah0 = 0.0;

    for g in gals {
        let v = g.vel_kms[idx];
        let ev = g.e_vel_kms[idx];
        if v <= 5.0 || ev <= 0.0 {
            continue;
        }
        let x = v.log10();
        let y = g.log_mb;
        let sx = (ev / (v * ln10)).max(0.005);
        let sy = g.e_log_mb.max(0.02);
        pts.push((x, y, sx, sy));
        xs.push(x);
        ys.push(y);

        let v_ms = v * 1000.0;
        let m_pred_msun = v_ms.powi(4) / (G_SI * A_H0_SI * M_SUN_KG);
        let res_ah0 = y - m_pred_msun.log10();
        sse_ah0 += res_ah0 * res_ah0;
    }

    let n_gal = pts.len();
    if n_gal < 8 {
        return VelDefFit {
            label,
            n_gal,
            beta_fwd: 0.0,
            beta_inv: 0.0,
            beta_orth: 0.0,
            beta_orth_err: 0.0,
            d_eff: 0.0,
            d_eff_err: 0.0,
            rms_orth_dex: 0.0,
            rms_ah0_dex: 0.0,
        };
    }

    let (beta_fwd, _, _) = ols_fit(&xs, &ys);
    let (inv_s, _, _) = ols_fit(&ys, &xs);
    let beta_inv = if inv_s.abs() > 1e-9 { 1.0 / inv_s } else { 0.0 };
    let (beta_orth, b_orth) = fit_deming(&pts);
    let d_eff = beta_orth / (beta_orth - 2.0);

    let sse_orth: f64 = pts
        .iter()
        .map(|&(x, y, _, _)| (y - (beta_orth * x + b_orth)).powi(2))
        .sum();
    let rms_orth_dex = (sse_orth / (n_gal as f64)).sqrt();
    let rms_ah0_dex = (sse_ah0 / (n_gal as f64)).sqrt();

    // Deterministic 150-resample bootstrap for slope & implied D_eff uncertainty
    let mut rng = Xorshift64::new(seed);
    let n_boot = 150usize;
    let mut b_samples = Vec::with_capacity(n_boot);
    let mut d_samples = Vec::with_capacity(n_boot);
    let mut buf = Vec::with_capacity(n_gal);
    for _ in 0..n_boot {
        buf.clear();
        for _ in 0..n_gal {
            let k = (rng.next_u64() as usize) % n_gal;
            buf.push(pts[k]);
        }
        let (bb, _) = fit_deming(&buf);
        b_samples.push(bb);
        if bb > 2.05 {
            d_samples.push(bb / (bb - 2.0));
        }
    }
    let bm = b_samples.iter().sum::<f64>() / (b_samples.len() as f64);
    let bv = b_samples.iter().map(|v| (v - bm).powi(2)).sum::<f64>()
        / ((b_samples.len().saturating_sub(1)).max(1) as f64);
    let dm = d_samples.iter().sum::<f64>() / (d_samples.len().max(1) as f64);
    let dv = d_samples.iter().map(|v| (v - dm).powi(2)).sum::<f64>()
        / ((d_samples.len().saturating_sub(1)).max(1) as f64);

    VelDefFit {
        label,
        n_gal,
        beta_fwd,
        beta_inv,
        beta_orth,
        beta_orth_err: bv.sqrt(),
        d_eff,
        d_eff_err: dv.sqrt(),
        rms_orth_dex,
        rms_ah0_dex,
    }
}

fn synthetic_btfr_2019() -> Vec<Lelli2019Galaxy> {
    let mut rng = Xorshift64::new(0xB7F8_2019_2026);
    let mut out = Vec::with_capacity(80);
    for i in 0..80usize {
        let log_mb = 8.0 + 3.2 * (i as f64) / 79.0;
        let mb = 10.0_f64.powf(log_mb) * M_SUN_KG;
        let vf = (mb * G_SI * A_H0_SI).powf(0.25) / 1000.0 * 10.0_f64.powf(0.025 * rng.next_normal());
        let vmax = vf * 1.04;
        let v2eff = vf * (0.78 + 0.14 * (log_mb - 8.0) / 3.2);
        let v2exp = vf * (0.68 + 0.22 * (log_mb - 8.0) / 3.2);
        let wp20 = vf * 2.15;
        let wm50 = vf * 1.98;
        let wm50c = vf * 1.95;
        out.push(Lelli2019Galaxy {
            name: format!("SYN-{i:02}"),
            log_mb,
            e_log_mb: 0.08,
            vel_kms: [vf, vmax, v2eff, v2exp, wp20 * 0.5, wm50 * 0.5, wm50c * 0.5],
            e_vel_kms: [vf * 0.05, vmax * 0.05, v2eff * 0.06, v2exp * 0.07, wp20 * 0.03, wm50 * 0.03, wm50c * 0.03],
        });
    }
    out
}

pub fn run(btfr_path: Option<&Path>) -> Btfr2019Report {
    let (source_label, gals) = match btfr_path {
        Some(p) if p.exists() => {
            let txt = fs::read_to_string(p).expect("read BTFR_Lelli2019.mrt");
            ("BTFR Lelli+ 2019 (real)".to_string(), parse_btfr_2019_mrt(&txt))
        }
        _ => ("synthetic fallback (80 gal)".to_string(), synthetic_btfr_2019()),
    };

    let n_total_parsed = gals.len();
    let mut fits = Vec::with_capacity(7);
    for (idx, &label) in VEL_LABELS.iter().enumerate() {
        fits.push(eval_velocity_def(label, &gals, idx, 0x2019_0000 ^ (idx as u64)));
    }

    Btfr2019Report {
        source_label,
        n_total_parsed,
        fits,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_lelli2019_mrt_row_and_halves_linewidths() {
        let row = concat!(
            "     DDO154  8.59  0.06 64.00  3.00  47.0   1.7  18.9   0.9  26.2   1.0  48.2   1.4 114.6   5.0  97.4   8.4  95.1   8.4\n"
        );
        let parsed = parse_btfr_2019_mrt(row);
        assert_eq!(parsed.len(), 1);
        assert_eq!(parsed[0].name, "DDO154");
        assert!((parsed[0].log_mb - 8.59).abs() < 1e-6);
        assert!((parsed[0].vel_kms[0] - 47.0).abs() < 1e-6); // Vf
        assert!((parsed[0].vel_kms[1] - 48.2).abs() < 1e-6); // Vmax
        assert!((parsed[0].vel_kms[4] - 57.3).abs() < 1e-6); // Wp20/2
    }

    #[test]
    fn synthetic_vf_hits_d2_while_inner_v2exp_shallows() {
        let rep = run(None);
        let vf = &rep.fits[0];
        let v2exp = &rep.fits[3];
        assert!(vf.beta_orth > 3.7 && vf.beta_orth < 4.3, "beta_vf={}", vf.beta_orth);
        assert!(vf.d_eff > 1.8 && vf.d_eff < 2.2, "d_vf={}", vf.d_eff);
        assert!(v2exp.d_eff > vf.d_eff + 0.15, "inner v2exp {} should sit above Vf {}", v2exp.d_eff, vf.d_eff);
    }
}
