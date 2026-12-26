//! Pass 30: Within-galaxy radial mass discrepancy and bridge-galaxy RAR slope transition.
//!
//! Tests directly inside individual SPARC galaxies whether:
//! 1. `log10(g_obs / g_bar)` rises from the inner half to the outer half of the disk,
//! 2. the zero-parameter `a_H(0)` residual exhibits any systematic radial tilt `r_out - r_in`, and
//! 3. "bridge galaxies" spanning both `g_bar < 0.7 a_H(0)` and `g_bar > 1.3 a_H(0)` exhibit a
//!    steeper local RAR slope `s_RAR` in their inner 3D core than in their outer 2D disk.

use crate::sparc_cv_ml::{parse_raw_mass_models, parse_sparc_hubble_all};
use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct BridgeSlopePair {
    pub galaxy: String,
    pub s_outer: f64,
    pub s_inner: f64,
    pub delta_s: f64,
}

#[derive(Debug, Clone)]
pub struct GalaxyRadialReport {
    pub source_label: String,
    pub n_qualifying: usize,
    pub frac_delta_d_pos: f64,
    pub mean_delta_log_d: f64,
    pub delta_d_ci_low: f64,
    pub delta_d_ci_high: f64,
    pub mean_tilt_ah0: f64,
    pub tilt_z: f64,
    pub tilt_ci_low: f64,
    pub tilt_ci_high: f64,
    pub tilt_crosses_zero: bool,
    pub n_bridge: usize,
    pub mean_s_outer: f64,
    pub mean_s_inner: f64,
    pub mean_delta_s: f64,
    pub frac_inner_steeper: f64,
    pub delta_log_d_vals: Vec<f64>,
    pub tilt_vals: Vec<f64>,
    pub bridge_pairs: Vec<BridgeSlopePair>,
}

fn ols_slope(xs: &[f64], ys: &[f64]) -> Option<f64> {
    if xs.len() < 3 {
        return None;
    }
    let n = xs.len() as f64;
    let xm = xs.iter().sum::<f64>() / n;
    let ym = ys.iter().sum::<f64>() / n;
    let sxx: f64 = xs.iter().map(|x| (x - xm).powi(2)).sum();
    if sxx <= 1e-6 {
        return None;
    }
    let sxy: f64 = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum();
    Some(sxy / sxx)
}

fn boot_mean_ci(vals: &[f64], seed: u64) -> (f64, f64, f64) {
    if vals.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    let n = vals.len();
    let mean = vals.iter().sum::<f64>() / (n as f64);
    let mut rng = Xorshift64::new(seed);
    let mut boots = Vec::with_capacity(300);
    for _ in 0..300 {
        let mut s = 0.0;
        for _ in 0..n {
            s += vals[(rng.next_u64() as usize) % n];
        }
        boots.push(s / (n as f64));
    }
    boots.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let lo = boots[(boots.len() * 25) / 1000];
    let hi = boots[((boots.len() * 975) / 1000).min(boots.len() - 1)];
    (mean, lo, hi)
}

pub fn analyze_galaxies(
    source_label: &str,
    mut grouped: BTreeMap<String, Vec<(f64, f64, f64)>>, // (r_kpc, g_bar, g_obs)
) -> GalaxyRadialReport {
    let mut delta_log_d_vals = Vec::new();
    let mut tilt_vals = Vec::new();
    let mut bridge_pairs = Vec::new();

    for (gal, pts) in grouped.iter_mut() {
        pts.retain(|&(r, gb, go)| r > 0.0 && gb > 0.0 && go > 0.0);
        if pts.len() < 8 {
            continue;
        }
        pts.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        let mid = pts.len() / 2;

        let inner = &pts[..mid];
        let outer = &pts[mid..];
        let mean_ld_in = inner.iter().map(|&(_, gb, go)| (go / gb).log10()).sum::<f64>() / (inner.len() as f64);
        let mean_ld_out = outer.iter().map(|&(_, gb, go)| (go / gb).log10()).sum::<f64>() / (outer.len() as f64);
        delta_log_d_vals.push(mean_ld_out - mean_ld_in);

        let mean_r_in = inner
            .iter()
            .map(|&(_, gb, go)| (go / gb).log10() - rar_d_pred(gb, A_H0_SI).log10())
            .sum::<f64>()
            / (inner.len() as f64);
        let mean_r_out = outer
            .iter()
            .map(|&(_, gb, go)| (go / gb).log10() - rar_d_pred(gb, A_H0_SI).log10())
            .sum::<f64>()
            / (outer.len() as f64);
        tilt_vals.push(mean_r_out - mean_r_in);

        // Bridge galaxy check: >=3 pts below 0.7 a_H(0) and >=3 pts above 1.3 a_H(0)
        let n_lo = pts.iter().filter(|&&(_, gb, _)| gb < 0.7 * A_H0_SI).count();
        let n_hi = pts.iter().filter(|&&(_, gb, _)| gb > 1.3 * A_H0_SI).count();
        if n_lo >= 3 && n_hi >= 3 {
            let mut xo = Vec::new();
            let mut yo = Vec::new();
            let mut xi = Vec::new();
            let mut yi = Vec::new();
            for &(_, gb, go) in pts.iter() {
                if gb < A_H0_SI {
                    xo.push(gb.log10());
                    yo.push(go.log10());
                } else {
                    xi.push(gb.log10());
                    yi.push(go.log10());
                }
            }
            if let (Some(so), Some(si)) = (ols_slope(&xo, &yo), ols_slope(&xi, &yi)) {
                if so.is_finite() && si.is_finite() && so.abs() < 3.0 && si.abs() < 3.0 {
                    bridge_pairs.push(BridgeSlopePair {
                        galaxy: gal.clone(),
                        s_outer: so,
                        s_inner: si,
                        delta_s: si - so,
                    });
                }
            }
        }
    }

    let n_qualifying = delta_log_d_vals.len();
    let frac_delta_d_pos = if n_qualifying > 0 {
        (delta_log_d_vals.iter().filter(|&&d| d > 0.0).count() as f64) / (n_qualifying as f64)
    } else {
        0.0
    };
    let (mean_delta_log_d, delta_d_ci_low, delta_d_ci_high) =
        boot_mean_ci(&delta_log_d_vals, 0x30A1_2026_1226);
    let (mean_tilt_ah0, tilt_ci_low, tilt_ci_high) =
        boot_mean_ci(&tilt_vals, 0x30B2_2026_1226);

    let tilt_var = if tilt_vals.len() >= 2 {
        tilt_vals
            .iter()
            .map(|x| (x - mean_tilt_ah0).powi(2))
            .sum::<f64>()
            / ((tilt_vals.len() - 1) as f64)
    } else {
        0.0
    };
    let tilt_se = (tilt_var / (tilt_vals.len().max(1) as f64)).sqrt();
    let tilt_z = if tilt_se > 1e-12 {
        mean_tilt_ah0 / tilt_se
    } else {
        0.0
    };
    let tilt_crosses_zero = tilt_ci_low <= 0.0 && 0.0 <= tilt_ci_high;

    let n_bridge = bridge_pairs.len();
    let mean_s_outer = if n_bridge > 0 {
        bridge_pairs.iter().map(|b| b.s_outer).sum::<f64>() / (n_bridge as f64)
    } else {
        0.0
    };
    let mean_s_inner = if n_bridge > 0 {
        bridge_pairs.iter().map(|b| b.s_inner).sum::<f64>() / (n_bridge as f64)
    } else {
        0.0
    };
    let mean_delta_s = mean_s_inner - mean_s_outer;
    let frac_inner_steeper = if n_bridge > 0 {
        (bridge_pairs.iter().filter(|b| b.s_inner > b.s_outer).count() as f64) / (n_bridge as f64)
    } else {
        0.0
    };

    GalaxyRadialReport {
        source_label: source_label.to_string(),
        n_qualifying,
        frac_delta_d_pos,
        mean_delta_log_d,
        delta_d_ci_low,
        delta_d_ci_high,
        mean_tilt_ah0,
        tilt_z,
        tilt_ci_low,
        tilt_ci_high,
        tilt_crosses_zero,
        n_bridge,
        mean_s_outer,
        mean_s_inner,
        mean_delta_s,
        frac_inner_steeper,
        delta_log_d_vals,
        tilt_vals,
        bridge_pairs,
    }
}

fn synthetic_fallback() -> GalaxyRadialReport {
    let mut rng = Xorshift64::new(0x0030_6A1A);
    let mut grouped: BTreeMap<String, Vec<(f64, f64, f64)>> = BTreeMap::new();
    for gi in 0..24usize {
        let name = format!("SYN_B{gi:02}");
        let mut pts = Vec::new();
        for pi in 0..16usize {
            let r = 0.5 + (pi as f64) * 1.2;
            let gb = A_H0_SI * 10.0_f64.powf(1.2 - (pi as f64) * 0.16);
            let noise = (rng.next_f64() - 0.5) * 0.06;
            let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(noise);
            pts.push((r, gb, go));
        }
        grouped.insert(name, pts);
    }
    analyze_galaxies("synthetic_fallback", grouped)
}

pub fn run(sparc_mrt: Option<&Path>, mass_models: Option<&Path>) -> GalaxyRadialReport {
    let (Some(sp_path), Some(mm_path)) = (sparc_mrt, mass_models) else {
        return synthetic_fallback();
    };
    let (Ok(sp_txt), Ok(mm_txt)) = (fs::read_to_string(sp_path), fs::read_to_string(mm_path)) else {
        return synthetic_fallback();
    };
    let hubble_map = parse_sparc_hubble_all(&sp_txt);
    let rows = parse_raw_mass_models(&mm_txt, &hubble_map);
    let mut grouped: BTreeMap<String, Vec<(f64, f64, f64)>> = BTreeMap::new();
    for r in rows {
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
        grouped.entry(r.galaxy).or_default().push((r.r_kpc, g_bar, g_obs));
    }
    if grouped.len() < 10 {
        return synthetic_fallback();
    }
    analyze_galaxies("SPARC_Lelli2016c+MassModels", grouped)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn within_galaxy_discrepancy_rises_outward_and_tilt_is_zero_on_rar() {
        let rep = synthetic_fallback();
        assert_eq!(rep.n_qualifying, 24);
        assert!(rep.frac_delta_d_pos > 0.95, "frac={}", rep.frac_delta_d_pos);
        assert!(rep.mean_delta_log_d > 0.30, "mean={}", rep.mean_delta_log_d);
        assert!(rep.mean_tilt_ah0.abs() < 0.03, "tilt={}", rep.mean_tilt_ah0);

        let mut clean: BTreeMap<String, Vec<(f64, f64, f64)>> = BTreeMap::new();
        for gi in 0..8usize {
            let mut pts = Vec::new();
            for pi in 0..12usize {
                let r = 0.5 + (pi as f64) * 1.1;
                let gb = A_H0_SI * 10.0_f64.powf(1.1 - (pi as f64) * 0.2);
                let go = gb * rar_d_pred(gb, A_H0_SI);
                pts.push((r, gb, go));
            }
            clean.insert(format!("CLEAN_{gi}"), pts);
        }
        let rep_clean = analyze_galaxies("noiseless_rar", clean);
        assert!(
            rep_clean.mean_tilt_ah0.abs() < 1e-12,
            "noiseless tilt={}",
            rep_clean.mean_tilt_ah0
        );
        assert!(
            rep_clean.tilt_ci_low.abs() < 1e-12 && rep_clean.tilt_ci_high.abs() < 1e-12,
            "noiseless CI=[{}, {}]",
            rep_clean.tilt_ci_low,
            rep_clean.tilt_ci_high
        );
    }

    #[test]
    fn bridge_galaxies_show_steeper_inner_than_outer_rar_slope() {
        let rep = synthetic_fallback();
        assert!(rep.n_bridge >= 20, "n_bridge={}", rep.n_bridge);
        assert!(
            rep.mean_s_inner > rep.mean_s_outer + 0.15,
            "s_in={} vs s_out={}",
            rep.mean_s_inner,
            rep.mean_s_outer
        );
        assert!(rep.frac_inner_steeper > 0.90, "frac={}", rep.frac_inner_steeper);
    }
}
