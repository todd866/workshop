//! Pass 27: Real SPARC HSB vs. LSB surface-brightness split and binned MDAR slope profile.
//!
//! Tests whether high-surface-brightness (HSB) and low-surface-brightness (LSB) galaxies lie on
//! the same zero-parameter horizon RAR curve (`a_H(0) = c H_0 / (2π) = 1.042e-10 m/s²`), and
//! measures the local RAR slope `s_RAR = d log10(g_obs) / d log10(g_bar)` climbing from the
//! deep-2D pinned regime (`s ≈ 0.50`) to the 3D Newtonian core (`s ≈ 1.00`).

use crate::sparc_cv_ml::{parse_raw_mass_models, parse_sparc_hubble_all};
use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub const MCGAUGH_A0_SI: f64 = 1.20e-10;

#[derive(Debug, Clone)]
pub struct SbMeta {
    pub r_eff_kpc: f64,
    pub sb_eff: f64,
}

#[derive(Debug, Clone)]
pub struct MdarPoint {
    pub galaxy: String,
    pub log_gbar: f64,
    pub log_gobs: f64,
    pub log_mdar: f64,
    pub sb_eff: f64,
    pub is_hsb: bool,
}

#[derive(Debug, Clone)]
pub struct MdarBin {
    pub label: String,
    pub n_pts: usize,
    pub n_hsb: usize,
    pub n_lsb: usize,
    pub med_log_gbar: f64,
    pub med_log_mdar: f64,
    pub med_mdar_hsb: f64,
    pub med_mdar_lsb: f64,
    pub s_rar: f64,
    pub s_mdar: f64,
}

#[derive(Debug, Clone)]
pub struct SparcSbMdarReport {
    pub source_label: String,
    pub n_galaxies: usize,
    pub n_hsb_gal: usize,
    pub n_lsb_gal: usize,
    pub n_points: usize,
    pub median_sb_eff: f64,
    pub rms_ah0_dex: f64,
    pub rms_mcgaugh_a0_dex: f64,
    pub hsb_mean_resid: f64,
    pub lsb_mean_resid: f64,
    pub delta_hsb_minus_lsb: f64,
    pub welch_z: f64,
    pub boot_ci_low: f64,
    pub boot_ci_high: f64,
    pub ci_crosses_zero: bool,
    pub bins: Vec<MdarBin>,
    pub scatter: Vec<(f64, f64, bool)>, // (log_gbar, log_mdar, is_hsb)
}

#[inline]
pub fn rar_d_pred(g_bar: f64, a_scale: f64) -> f64 {
    let u = (g_bar / a_scale).max(1.0e-12).sqrt();
    1.0 / (1.0 - (-u).exp()).max(1.0e-12)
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

/// Parse `Reff` (col 8) and `SBeff` (col 9) after the 11-byte galaxy name in `SPARC_Lelli2016c.mrt`.
pub fn parse_sparc_sb_meta(contents: &str) -> BTreeMap<String, SbMeta> {
    let mut map = BTreeMap::new();
    for line in contents.lines() {
        if line.len() < 60 {
            continue;
        }
        let name = line[..11].trim();
        if name.is_empty()
            || name.starts_with('-')
            || name.starts_with('=')
            || name.starts_with("Title")
            || name.starts_with("Authors")
            || name.starts_with("Table")
            || name.starts_with("Note")
            || name.starts_with("Bytes")
            || name.contains("Galaxy")
        {
            continue;
        }
        let cols: Vec<&str> = line[11..].split_whitespace().collect();
        if cols.len() < 10 {
            continue;
        }
        if let (Ok(r_eff), Ok(sb_eff)) = (cols[8].parse::<f64>(), cols[9].parse::<f64>()) {
            if sb_eff > 0.0 {
                map.insert(name.to_string(), SbMeta { r_eff_kpc: r_eff, sb_eff });
            }
        }
    }
    map
}

pub fn analyze_points(source_label: &str, raw_pts: Vec<(String, f64, f64, f64)>) -> SparcSbMdarReport {
    // Group SBeff per galaxy to find sample median SBeff
    let mut gal_sb: BTreeMap<String, f64> = BTreeMap::new();
    for (g, _, _, sb) in &raw_pts {
        gal_sb.entry(g.clone()).or_insert(*sb);
    }
    let mut sb_vals: Vec<f64> = gal_sb.values().copied().collect();
    let median_sb_eff = median(&mut sb_vals);

    let mut pts = Vec::with_capacity(raw_pts.len());
    let mut sum_sq_ah0 = 0.0_f64;
    let mut sum_sq_mc = 0.0_f64;
    let mut gal_resids: BTreeMap<String, (bool, Vec<f64>)> = BTreeMap::new();

    for (g, g_bar, g_obs, sb) in raw_pts {
        if g_bar <= 0.0 || g_obs <= 0.0 {
            continue;
        }
        let is_hsb = sb >= median_sb_eff;
        let d_obs = g_obs / g_bar;
        let d_ah0 = rar_d_pred(g_bar, A_H0_SI);
        let d_mc = rar_d_pred(g_bar, MCGAUGH_A0_SI);
        let r_ah0 = d_obs.log10() - d_ah0.log10();
        let r_mc = d_obs.log10() - d_mc.log10();
        sum_sq_ah0 += r_ah0 * r_ah0;
        sum_sq_mc += r_mc * r_mc;

        gal_resids.entry(g.clone()).or_insert((is_hsb, Vec::new())).1.push(r_ah0);
        pts.push(MdarPoint {
            galaxy: g,
            log_gbar: g_bar.log10(),
            log_gobs: g_obs.log10(),
            log_mdar: d_obs.log10(),
            sb_eff: sb,
            is_hsb,
        });
    }

    let n_points = pts.len().max(1);
    let rms_ah0_dex = (sum_sq_ah0 / (n_points as f64)).sqrt();
    let rms_mcgaugh_a0_dex = (sum_sq_mc / (n_points as f64)).sqrt();

    let mut hsb_gals = Vec::new();
    let mut lsb_gals = Vec::new();
    for (_g, (is_hsb, rs)) in &gal_resids {
        let m = rs.iter().sum::<f64>() / (rs.len().max(1) as f64);
        if *is_hsb {
            hsb_gals.push(m);
        } else {
            lsb_gals.push(m);
        }
    }
    let n_hsb_gal = hsb_gals.len();
    let n_lsb_gal = lsb_gals.len();
    let n_galaxies = n_hsb_gal + n_lsb_gal;

    let mean = |v: &[f64]| v.iter().sum::<f64>() / (v.len().max(1) as f64);
    let var = |v: &[f64], m: f64| {
        if v.len() < 2 {
            0.0
        } else {
            v.iter().map(|x| (x - m).powi(2)).sum::<f64>() / ((v.len() - 1) as f64)
        }
    };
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

    // Deterministic 300-resample bootstrap 95% CI on Δ(HSB - LSB)
    let mut rng = Xorshift64::new(0x5B27_2026_1226);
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

    // 6 log-spaced g_bar / a_H(0) bins
    let edges: [(f64, f64, &str); 6] = [
        (0.0, 0.1, "<0.1"),
        (0.1, 0.3, "0.1-0.3"),
        (0.3, 1.0, "0.3-1.0"),
        (1.0, 3.0, "1.0-3.0"),
        (3.0, 10.0, "3.0-10"),
        (10.0, 1e9, ">10"),
    ];
    let mut bins = Vec::with_capacity(6);
    for (lo, hi, lbl) in edges {
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        let mut ms = Vec::new();
        let mut ms_h = Vec::new();
        let mut ms_l = Vec::new();
        for p in &pts {
            let ratio = 10.0_f64.powf(p.log_gbar) / A_H0_SI;
            if ratio >= lo && ratio < hi {
                xs.push(p.log_gbar);
                ys.push(p.log_gobs);
                ms.push(p.log_mdar);
                if p.is_hsb {
                    ms_h.push(p.log_mdar);
                } else {
                    ms_l.push(p.log_mdar);
                }
            }
        }
        let s_rar = ols_slope(&xs, &ys);
        let s_mdar = if s_rar.is_finite() { s_rar - 1.0 } else { f64::NAN };
        let med_log_gbar = median(&mut xs);
        let med_log_mdar = median(&mut ms);
        let med_mdar_hsb = median(&mut ms_h);
        let med_mdar_lsb = median(&mut ms_l);
        bins.push(MdarBin {
            label: lbl.to_string(),
            n_pts: xs.len(),
            n_hsb: ms_h.len(),
            n_lsb: ms_l.len(),
            med_log_gbar,
            med_log_mdar,
            med_mdar_hsb,
            med_mdar_lsb,
            s_rar,
            s_mdar,
        });
    }

    // Downsample scatter cleanly for SVG (up to ~600 points)
    let stride = (pts.len() / 600).max(1);
    let scatter: Vec<(f64, f64, bool)> = pts
        .iter()
        .enumerate()
        .filter(|(i, _)| i % stride == 0)
        .map(|(_, p)| (p.log_gbar, p.log_mdar, p.is_hsb))
        .collect();

    SparcSbMdarReport {
        source_label: source_label.to_string(),
        n_galaxies,
        n_hsb_gal,
        n_lsb_gal,
        n_points: pts.len(),
        median_sb_eff,
        rms_ah0_dex,
        rms_mcgaugh_a0_dex,
        hsb_mean_resid,
        lsb_mean_resid,
        delta_hsb_minus_lsb,
        welch_z,
        boot_ci_low,
        boot_ci_high,
        ci_crosses_zero,
        bins,
        scatter,
    }
}

fn synthetic_fallback() -> SparcSbMdarReport {
    let mut rng = Xorshift64::new(0x0027_5BAC);
    let mut raw = Vec::new();
    for gi in 0..40usize {
        let gname = format!("SYN{:02}", gi);
        let is_hsb = gi >= 20;
        let sb = if is_hsb { 400.0 + (gi as f64) * 5.0 } else { 40.0 + (gi as f64) * 2.0 };
        let g_lo = if is_hsb { -10.5 } else { -11.9 };
        let g_hi = if is_hsb { -8.6 } else { -9.7 };
        for pi in 0..15usize {
            let f = (pi as f64) / 14.0;
            let gb = 10.0_f64.powf(g_lo + f * (g_hi - g_lo));
            let noise = ((rng.next_f64() - 0.5) * 0.08).powi(1);
            let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(noise);
            raw.push((gname.clone(), gb, go, sb));
        }
    }
    analyze_points("synthetic_fallback", raw)
}

pub fn run(sparc_mrt: Option<&Path>, mass_models: Option<&Path>) -> SparcSbMdarReport {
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
    analyze_points("SPARC_Lelli2016c+MassModels", joined)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mdar_profile_transitions_from_half_to_unity_slope() {
        let mut raw = Vec::new();
        for gi in 0..10usize {
            let name = format!("G{gi}");
            let sb = if gi < 5 { 50.0 } else { 500.0 };
            for pi in 0..48usize {
                let lg = -12.3 + (pi as f64) * 0.085;
                let gb = 10.0_f64.powf(lg);
                let go = gb * rar_d_pred(gb, A_H0_SI);
                raw.push((name.clone(), gb, go, sb));
            }
        }
        let rep = analyze_points("test", raw);
        let s_low = rep.bins[0].s_rar;
        let s_high = rep.bins[5].s_rar;
        assert!(s_low > 0.45 && s_low < 0.62, "s_low = {s_low}");
        assert!(s_high > 0.90 && s_high < 1.05, "s_high = {s_high}");
    }

    #[test]
    fn hsb_lsb_split_detects_zero_offset_on_universal_curve() {
        let rep = synthetic_fallback();
        assert!(rep.n_hsb_gal == 20 && rep.n_lsb_gal == 20);
        assert!(
            rep.delta_hsb_minus_lsb.abs() < 0.05,
            "delta = {}",
            rep.delta_hsb_minus_lsb
        );
        assert!(rep.ci_crosses_zero, "expected CI to cross zero on universal curve");
    }
}
