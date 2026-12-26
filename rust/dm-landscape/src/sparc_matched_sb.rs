//! Pass 34: Matched-acceleration HSB vs. LSB invariance test on real SPARC data.
//!
//! Closes Pass 27's regime-separation confound (`n_LSB = 0` above `g_bar / a_H(0) = 1.0`)
//! by restricting both HSB and LSB galaxies (split at full-sample median `SBeff`) into
//! identical deep-low-`g` acceleration windows:
//! - Window 1: `g_bar / a_H(0) < 0.30`
//! - Window 2: `0.03 <= g_bar / a_H(0) <= 0.30`

use crate::sparc_cv_ml::{parse_raw_mass_models, parse_sparc_hubble_all};
use crate::sparc_sb_profile::{parse_sparc_sb_meta, rar_d_pred};
use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct MatchedWindowStats {
    pub label: String,
    pub g_lo_ratio: f64,
    pub g_hi_ratio: f64,
    pub n_hsb_pts: usize,
    pub n_lsb_pts: usize,
    pub n_hsb_gal: usize,
    pub n_lsb_gal: usize,
    pub mean_log_gbar_hsb: f64,
    pub mean_log_gbar_lsb: f64,
    pub hsb_mean_resid: f64,
    pub lsb_mean_resid: f64,
    pub delta_hsb_minus_lsb: f64,
    pub welch_z: f64,
    pub boot_ci_low: f64,
    pub boot_ci_high: f64,
    pub ci_crosses_zero: bool,
    pub rms_hsb: f64,
    pub rms_lsb: f64,
    pub scatter_ratio_hsb_lsb: f64,
    pub s_rar_hsb: f64,
    pub s_rar_lsb: f64,
}

#[derive(Debug, Clone)]
pub struct MatchedSbReport {
    pub source_label: String,
    pub median_sb_eff: f64,
    pub windows: Vec<MatchedWindowStats>,
    pub scatter_w2: Vec<(f64, f64, bool)>, // (log_gbar, resid_dex, is_hsb)
}

fn median(vals: &mut [f64]) -> f64 {
    if vals.is_empty() {
        return f64::NAN;
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let n = vals.len();
    if n % 2 == 1 {
        vals[n / 2]
    } else {
        0.5 * (vals[n / 2 - 1] + vals[n / 2])
    }
}

fn ols_slope(xs: &[f64], ys: &[f64]) -> f64 {
    if xs.len() < 3 {
        return f64::NAN;
    }
    let n = xs.len() as f64;
    let xm = xs.iter().sum::<f64>() / n;
    let ym = ys.iter().sum::<f64>() / n;
    let sxx: f64 = xs.iter().map(|x| (x - xm).powi(2)).sum();
    if sxx <= 1e-12 {
        return f64::NAN;
    }
    let sxy: f64 = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum();
    sxy / sxx
}

fn eval_window(
    label: &str,
    g_lo_ratio: f64,
    g_hi_ratio: f64,
    pts: &[(String, f64, f64, bool)], // (gal, g_bar, g_obs, is_hsb)
    seed: u64,
) -> (MatchedWindowStats, Vec<(f64, f64, bool)>) {
    let mut gal_resids: BTreeMap<&str, (bool, Vec<f64>)> = BTreeMap::new();
    let mut xg_h = Vec::new();
    let mut yg_h = Vec::new();
    let mut xg_l = Vec::new();
    let mut yg_l = Vec::new();
    let mut sq_h = 0.0_f64;
    let mut sq_l = 0.0_f64;
    let mut scatter = Vec::new();

    for (gal, gb, go, is_hsb) in pts {
        let ratio = *gb / A_H0_SI;
        if ratio < g_lo_ratio || ratio > g_hi_ratio {
            continue;
        }
        let log_gb = gb.log10();
        let log_go = go.log10();
        let d_obs = *go / *gb;
        let d_pred = rar_d_pred(*gb, A_H0_SI);
        let resid = d_obs.log10() - d_pred.log10();
        gal_resids
            .entry(gal.as_str())
            .or_insert((*is_hsb, Vec::new()))
            .1
            .push(resid);
        if *is_hsb {
            xg_h.push(log_gb);
            yg_h.push(log_go);
            sq_h += resid * resid;
        } else {
            xg_l.push(log_gb);
            yg_l.push(log_go);
            sq_l += resid * resid;
        }
        scatter.push((log_gb, resid, *is_hsb));
    }

    let n_hsb_pts = xg_h.len();
    let n_lsb_pts = xg_l.len();
    let rms_hsb = (sq_h / (n_hsb_pts.max(1) as f64)).sqrt();
    let rms_lsb = (sq_l / (n_lsb_pts.max(1) as f64)).sqrt();
    let scatter_ratio_hsb_lsb = if rms_lsb > 1e-12 { rms_hsb / rms_lsb } else { 0.0 };
    let mean = |v: &[f64]| v.iter().sum::<f64>() / (v.len().max(1) as f64);
    let var = |v: &[f64], m: f64| {
        if v.len() < 2 {
            0.0
        } else {
            v.iter().map(|x| (x - m).powi(2)).sum::<f64>() / ((v.len() - 1) as f64)
        }
    };

    let mut hsb_gals = Vec::new();
    let mut lsb_gals = Vec::new();
    for (_g, (is_hsb, rs)) in &gal_resids {
        let m = mean(rs);
        if *is_hsb {
            hsb_gals.push(m);
        } else {
            lsb_gals.push(m);
        }
    }
    let n_hsb_gal = hsb_gals.len();
    let n_lsb_gal = lsb_gals.len();
    let hsb_mean_resid = mean(&hsb_gals);
    let lsb_mean_resid = mean(&lsb_gals);
    let delta_hsb_minus_lsb = hsb_mean_resid - lsb_mean_resid;
    let se_diff = (var(&hsb_gals, hsb_mean_resid) / (n_hsb_gal.max(1) as f64)
        + var(&lsb_gals, lsb_mean_resid) / (n_lsb_gal.max(1) as f64))
        .sqrt();
    let welch_z = if se_diff > 1e-12 {
        delta_hsb_minus_lsb / se_diff
    } else {
        0.0
    };

    let mut rng = Xorshift64::new(seed);
    let mut boots = Vec::with_capacity(300);
    if n_hsb_gal > 0 && n_lsb_gal > 0 {
        for _ in 0..300 {
            let mut sh = 0.0;
            for _ in 0..n_hsb_gal {
                sh += hsb_gals[(rng.next_u64() as usize) % n_hsb_gal];
            }
            let mut sl = 0.0;
            for _ in 0..n_lsb_gal {
                sl += lsb_gals[(rng.next_u64() as usize) % n_lsb_gal];
            }
            boots.push(sh / (n_hsb_gal as f64) - sl / (n_lsb_gal as f64));
        }
    } else {
        boots.push(delta_hsb_minus_lsb);
    }
    boots.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let boot_ci_low = boots[(boots.len() * 25) / 1000];
    let boot_ci_high = boots[((boots.len() * 975) / 1000).min(boots.len() - 1)];
    let ci_crosses_zero = boot_ci_low <= 0.0 && 0.0 <= boot_ci_high;

    let stats = MatchedWindowStats {
        label: label.to_string(),
        g_lo_ratio,
        g_hi_ratio,
        n_hsb_pts,
        n_lsb_pts,
        n_hsb_gal,
        n_lsb_gal,
        mean_log_gbar_hsb: mean(&xg_h),
        mean_log_gbar_lsb: mean(&xg_l),
        hsb_mean_resid,
        lsb_mean_resid,
        delta_hsb_minus_lsb,
        welch_z,
        boot_ci_low,
        boot_ci_high,
        ci_crosses_zero,
        rms_hsb,
        rms_lsb,
        scatter_ratio_hsb_lsb,
        s_rar_hsb: ols_slope(&xg_h, &yg_h),
        s_rar_lsb: ols_slope(&xg_l, &yg_l),
    };
    (stats, scatter)
}

pub fn analyze_matched_points(
    source_label: &str,
    raw_pts: Vec<(String, f64, f64, f64)>, // (gal, g_bar, g_obs, sb_eff)
) -> MatchedSbReport {
    let mut gal_sb: BTreeMap<String, f64> = BTreeMap::new();
    for (g, _, _, sb) in &raw_pts {
        gal_sb.entry(g.clone()).or_insert(*sb);
    }
    let mut sb_vals: Vec<f64> = gal_sb.values().copied().collect();
    let median_sb_eff = median(&mut sb_vals);

    let pts: Vec<(String, f64, f64, bool)> = raw_pts
        .into_iter()
        .filter(|&(_, gb, go, _)| gb > 0.0 && go > 0.0)
        .map(|(g, gb, go, sb)| (g, gb, go, sb >= median_sb_eff))
        .collect();

    let (w1, _) = eval_window("g_bar/a_H(0) < 0.30", 0.0, 0.30, &pts, 0x34A1_0001);
    let (w2, scatter_w2) = eval_window("0.03 <= g_bar/a_H(0) <= 0.30", 0.03, 0.30, &pts, 0x34A2_0002);

    MatchedSbReport {
        source_label: source_label.to_string(),
        median_sb_eff,
        windows: vec![w1, w2],
        scatter_w2,
    }
}

fn synthetic_fallback() -> MatchedSbReport {
    let mut rng = Xorshift64::new(0x0034_5BAC);
    let mut raw = Vec::new();
    for gi in 0..48usize {
        let gname = format!("MSYN{:02}", gi);
        let is_hsb = gi >= 24;
        let sb = if is_hsb { 320.0 + (gi as f64) * 5.0 } else { 30.0 + (gi as f64) * 2.0 };
        // Deliberately overlap [0.03, 0.30] a_H(0) while also giving HSB extra high-g points
        let g_lo_log = (0.03 * A_H0_SI).log10();
        let g_hi_log = if is_hsb { (2.50 * A_H0_SI).log10() } else { (0.30 * A_H0_SI).log10() };
        for pi in 0..20usize {
            let f = (pi as f64) / 19.0;
            let gb = 10.0_f64.powf(g_lo_log + f * (g_hi_log - g_lo_log));
            let noise = rng.next_normal() * 0.05;
            let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(noise);
            raw.push((gname.clone(), gb, go, sb));
        }
    }
    analyze_matched_points("synthetic_fallback", raw)
}

pub fn run(sparc_mrt: Option<&Path>, mass_models: Option<&Path>) -> MatchedSbReport {
    let (Some(sp_path), Some(mm_path)) = (sparc_mrt, mass_models) else {
        return synthetic_fallback();
    };
    let (Ok(sp_txt), Ok(mm_txt)) = (fs::read_to_string(sp_path), fs::read_to_string(mm_path)) else {
        return synthetic_fallback();
    };
    let sb_map = parse_sparc_sb_meta(&sp_txt);
    let hubble_map = parse_sparc_hubble_all(&sp_txt);
    let rows = parse_raw_mass_models(&mm_txt, &hubble_map);

    let mut joined = Vec::with_capacity(rows.len());
    for r in rows {
        let Some(meta) = sb_map.get(&r.galaxy) else {
            continue;
        };
        if r.r_kpc <= 0.0 || r.v_obs <= 0.0 {
            continue;
        }
        let v_bar2 = r.v_gas * r.v_gas.abs()
            + 0.50 * r.v_disk * r.v_disk.abs()
            + 0.70 * r.v_bul * r.v_bul.abs();
        if v_bar2 <= 0.0 {
            continue;
        }
        let r_m = r.r_kpc * KPC_M;
        let g_bar = (v_bar2 * 1.0e6) / r_m;
        let g_obs = (r.v_obs * r.v_obs * 1.0e6) / r_m;
        joined.push((r.galaxy, g_bar, g_obs, meta.sb_eff));
    }
    if joined.len() < 100 {
        return synthetic_fallback();
    }
    analyze_matched_points("SPARC_Lelli2016c+MassModels", joined)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matched_window_eliminates_gbar_asymmetry_and_preserves_zero_offset() {
        let rep = synthetic_fallback();
        let w2 = &rep.windows[1];
        assert!(w2.n_hsb_pts > 40 && w2.n_lsb_pts > 100);
        assert!(
            (w2.mean_log_gbar_hsb - w2.mean_log_gbar_lsb).abs() < 0.15,
            "mean log_gbar mismatch: {} vs {}",
            w2.mean_log_gbar_hsb,
            w2.mean_log_gbar_lsb
        );
        assert!(w2.delta_hsb_minus_lsb.abs() < 0.05, "delta={}", w2.delta_hsb_minus_lsb);
        assert!(w2.ci_crosses_zero, "expected CI [{}, {}] to cross zero", w2.boot_ci_low, w2.boot_ci_high);
    }

    #[test]
    fn matched_window_slopes_agree_between_hsb_and_lsb() {
        let mut raw = Vec::new();
        for gi in 0..20usize {
            let gname = format!("DET{:02}", gi);
            let is_hsb = gi >= 10;
            let sb = if is_hsb { 500.0 } else { 40.0 };
            for pi in 0..16usize {
                let ratio = 0.03 + (pi as f64) * (0.27 / 15.0);
                let gb = ratio * A_H0_SI;
                let go = gb * rar_d_pred(gb, A_H0_SI);
                raw.push((gname.clone(), gb, go, sb));
            }
        }
        let rep = analyze_matched_points("deterministic", raw);
        let w2 = &rep.windows[1];
        assert!(w2.delta_hsb_minus_lsb.abs() < 1e-12);
        assert!(w2.boot_ci_low.abs() < 1e-12 && w2.boot_ci_high.abs() < 1e-12);
        assert!((w2.s_rar_hsb - w2.s_rar_lsb).abs() < 1e-10);
        assert!(w2.s_rar_hsb > 0.50 && w2.s_rar_hsb < 0.72, "s_rar={}", w2.s_rar_hsb);
    }
}
