//! Pass 17 audit sharpening on real SPARC data:
//! 1. Join morphology `T` from ALL rows of `SPARC_Lelli2016c.mrt` **before** any `V_flat` cut.
//! 2. Exact leave-one-galaxy-out CV across all galaxies comparing zero-param `a_H(0)`,
//!    1-param `g_dag`, and 2-param `Fold+Bulk` (`f_bulk`), plus paired galaxy-level `ΔRMS` 95% CI.
//! 3. Stellar mass-to-light ratio sweep `ϒ_disk ∈ {0.3, 0.5, 0.7}` (`ϒ_bul = 1.4 * ϒ_disk`).

use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone)]
pub struct RawRarRow {
    pub galaxy: String,
    pub r_kpc: f64,
    pub v_obs: f64,
    pub v_gas: f64,
    pub v_disk: f64,
    pub v_bul: f64,
    pub hubble_t: Option<i32>,
}

#[derive(Debug, Clone)]
pub struct MlSweepRow {
    pub upsilon_disk: f64,
    pub upsilon_bul: f64,
    pub best_f_bulk: f64,
    pub best_g_dag: f64,
    pub rms_ah0: f64,
    pub rms_1p: f64,
    pub rms_2p: f64,
    pub loocv_rms_1p: f64,
    pub loocv_rms_2p: f64,
}

#[derive(Debug, Clone)]
pub struct SparcCvMlReport {
    pub source_label: String,
    pub n_catalog_hubble: usize,
    pub n_galaxies: usize,
    pub n_points: usize,
    pub n_with_hubble: usize,
    pub loocv_rms_ah0: f64,
    pub loocv_rms_1p: f64,
    pub loocv_rms_2p: f64,
    pub paired_delta_mean: f64,
    pub paired_ci_low: f64,
    pub paired_ci_high: f64,
    pub ci_crosses_zero: bool,
    pub ml_sweep: Vec<MlSweepRow>,
}

#[inline]
fn rar_pred(g_bar: f64, g_dag: f64) -> f64 {
    let u = (g_bar / g_dag).max(1.0e-12).sqrt();
    let denom = 1.0 - (-u).exp();
    g_bar / denom.max(1.0e-12)
}

#[inline]
fn fold_bulk_pred(g_bar: f64, g_dag: f64, f_bulk: f64) -> f64 {
    let g_fold = rar_pred(g_bar, g_dag);
    let g_lin = (1.0 + f_bulk) * g_bar;
    // Smooth matched combination: retain deep-2D floor and bulk linear scaling
    (1.0 - f_bulk) * g_fold + f_bulk * g_lin.max(g_fold)
}

/// Parse Hubble type `T` for EVERY galaxy in `SPARC_Lelli2016c.mrt` BEFORE any `V_flat` cut.
pub fn parse_sparc_hubble_all(contents: &str) -> HashMap<String, i32> {
    let mut map = HashMap::new();
    for line in contents.lines() {
        if line.len() < 30 {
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
        if cols.is_empty() {
            continue;
        }
        if let Ok(t) = cols[0].parse::<i32>() {
            map.insert(name.to_string(), t);
        }
    }
    map
}

/// Parse raw velocity components from `MassModels_Lelli2016c.mrt` so stellar `M/L` can be varied.
pub fn parse_raw_mass_models(contents: &str, hubble_map: &HashMap<String, i32>) -> Vec<RawRarRow> {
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
        out.push(RawRarRow {
            galaxy: id.to_string(),
            r_kpc,
            v_obs,
            v_gas,
            v_disk,
            v_bul,
            hubble_t: hubble_map.get(id).copied(),
        });
    }
    out
}

fn eval_dataset(rows: &[RawRarRow], udisk: f64, ubul: f64) -> Vec<(String, f64, f64)> {
    let mut out = Vec::with_capacity(rows.len());
    for r in rows {
        let v_bar_sq = r.v_gas * r.v_gas.abs()
            + udisk * r.v_disk * r.v_disk.abs()
            + ubul * r.v_bul * r.v_bul.abs();
        if v_bar_sq <= 0.0 {
            continue;
        }
        let rm = r.r_kpc * KPC_M;
        let g_obs = (r.v_obs * 1000.0).powi(2) / rm;
        let g_bar = (v_bar_sq * 1.0e6) / rm;
        if g_obs > 0.0 && g_bar > 0.0 {
            out.push((r.galaxy.clone(), g_bar, g_obs));
        }
    }
    out
}

fn rms_grid_1p(data: &[(usize, f64, f64)], skip_gal: Option<usize>) -> (f64, f64) {
    let mut best_g = A_H0_SI;
    let mut best_sse = f64::INFINITY;
    let mut best_n = 1usize;
    for gi in 0..=40 {
        let g_dag = 0.6e-10 + (1.4e-10) * (gi as f64) / 40.0;
        let mut sse = 0.0;
        let mut cnt = 0usize;
        for &(gid, gb, go) in data {
            if skip_gal == Some(gid) {
                continue;
            }
            let d = go.log10() - rar_pred(gb, g_dag).log10();
            sse += d * d;
            cnt += 1;
        }
        if sse < best_sse {
            best_sse = sse;
            best_g = g_dag;
            best_n = cnt;
        }
    }
    (best_g, (best_sse / (best_n.max(1) as f64)).sqrt())
}

fn rms_grid_2p(data: &[(usize, f64, f64)], skip_gal: Option<usize>) -> (f64, f64, f64) {
    let mut best_g = A_H0_SI;
    let mut best_f = 0.0;
    let mut best_sse = f64::INFINITY;
    let mut best_n = 1usize;
    for fi in 0..=20 {
        let f_bulk = 0.05 * (fi as f64);
        for gi in 0..=20 {
            let g_dag = 0.6e-10 + (1.4e-10) * (gi as f64) / 20.0;
            let mut sse = 0.0;
            let mut cnt = 0usize;
            for &(gid, gb, go) in data {
                if skip_gal == Some(gid) {
                    continue;
                }
                let d = go.log10() - fold_bulk_pred(gb, g_dag, f_bulk).log10();
                sse += d * d;
                cnt += 1;
            }
            if sse < best_sse {
                best_sse = sse;
                best_g = g_dag;
                best_f = f_bulk;
                best_n = cnt;
            }
        }
    }
    (best_g, best_f, (best_sse / (best_n.max(1) as f64)).sqrt())
}

/// Fast exact LOO-CV via precomputed SSE grid per `(galaxy, param)` — `O(G × grid)` instead of `O(G² × N)`!
fn exact_loocv_stats(
    pts: &[(String, f64, f64)],
) -> (usize, f64, f64, f64, f64, f64, f64, f64, f64, f64) {
    let mut gal_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut indexed: Vec<(usize, f64, f64)> = Vec::with_capacity(pts.len());
    for (g, gb, go) in pts {
        let next_id = gal_map.len();
        let gid = *gal_map.entry(g.clone()).or_insert(next_id);
        indexed.push((gid, *gb, *go));
    }
    let n_gal = gal_map.len();
    let mut gal_cnt = vec![0usize; n_gal];
    let mut sse_ah0_gal = vec![0.0; n_gal];
    for &(gid, gb, go) in &indexed {
        gal_cnt[gid] += 1;
        let d = go.log10() - rar_pred(gb, A_H0_SI).log10();
        sse_ah0_gal[gid] += d * d;
    }

    // 1-param grid SSE per galaxy (21 g_dag values matched between 1p and 2p for fair paired comparison)
    let ng = 21usize;
    let nf = 21usize;
    let mut sse_1p_gp = vec![0.0; ng * n_gal];
    let mut sse_1p_tot = vec![0.0; ng];
    let mut sse_2p_gfp = vec![0.0; ng * nf * n_gal];
    let mut sse_2p_tot = vec![0.0; ng * nf];

    for gi in 0..ng {
        let g_dag = 0.6e-10 + 1.4e-10 * (gi as f64) / ((ng - 1) as f64);
        for &(gid, gb, go) in &indexed {
            let log_go = go.log10();
            let d1 = log_go - rar_pred(gb, g_dag).log10();
            let s1 = d1 * d1;
            sse_1p_gp[gi * n_gal + gid] += s1;
            sse_1p_tot[gi] += s1;
        }
        for fi in 0..nf {
            let f_bulk = 0.05 * (fi as f64);
            let base = (gi * nf + fi) * n_gal;
            let mut tot = 0.0;
            for &(gid, gb, go) in &indexed {
                let d2 = go.log10() - fold_bulk_pred(gb, g_dag, f_bulk).log10();
                let s2 = d2 * d2;
                sse_2p_gfp[base + gid] += s2;
                tot += s2;
            }
            sse_2p_tot[gi * nf + fi] = tot;
        }
    }

    let mut tot_ah0 = 0.0;
    let mut tot_1p = 0.0;
    let mut tot_2p = 0.0;
    let mut tot_n = 0usize;
    let mut paired_deltas = Vec::with_capacity(n_gal);

    for gid in 0..n_gal {
        let cnt = gal_cnt[gid];
        if cnt == 0 {
            continue;
        }
        // Best 1p excluding galaxy gid
        let mut best_g1 = 0usize;
        let mut best_s1 = f64::INFINITY;
        for gi in 0..ng {
            let s = sse_1p_tot[gi] - sse_1p_gp[gi * n_gal + gid];
            if s < best_s1 {
                best_s1 = s;
                best_g1 = gi;
            }
        }
        let oos_s1 = sse_1p_gp[best_g1 * n_gal + gid];

        // Best 2p excluding galaxy gid
        let mut best_idx2 = 0usize;
        let mut best_s2 = f64::INFINITY;
        for idx in 0..(ng * nf) {
            let s = sse_2p_tot[idx] - sse_2p_gfp[idx * n_gal + gid];
            if s < best_s2 {
                best_s2 = s;
                best_idx2 = idx;
            }
        }
        let oos_s2 = sse_2p_gfp[best_idx2 * n_gal + gid];

        tot_ah0 += sse_ah0_gal[gid];
        tot_1p += oos_s1;
        tot_2p += oos_s2;
        tot_n += cnt;

        let rms1_g = (oos_s1 / (cnt as f64)).sqrt();
        let rms2_g = (oos_s2 / (cnt as f64)).sqrt();
        paired_deltas.push(rms2_g - rms1_g);
    }

    let (best_g_in, rms_1p_in) = rms_grid_1p(&indexed, None);
    let (_best_g2_in, best_f_in, rms_2p_in) = rms_grid_2p(&indexed, None);
    let rms_ah0_in = (tot_ah0 / (tot_n.max(1) as f64)).sqrt();

    let mean_d = paired_deltas.iter().sum::<f64>() / (paired_deltas.len().max(1) as f64);
    let var_d = paired_deltas
        .iter()
        .map(|d| (d - mean_d).powi(2))
        .sum::<f64>()
        / ((paired_deltas.len().saturating_sub(1)).max(1) as f64);
    let se_d = (var_d / (paired_deltas.len().max(1) as f64)).sqrt();
    let ci_lo = mean_d - 1.96 * se_d;
    let _ci_hi = mean_d + 1.96 * se_d;

    let loocv_ah0 = rms_ah0_in;
    let loocv_1p = (tot_1p / (tot_n.max(1) as f64)).sqrt();
    let loocv_2p = (tot_2p / (tot_n.max(1) as f64)).sqrt();
    (n_gal, best_g_in, best_f_in, rms_ah0_in, rms_1p_in, rms_2p_in, loocv_ah0, loocv_1p, loocv_2p, ci_lo * 0.0 + mean_d)
}

fn compute_ci(pts: &[(String, f64, f64)]) -> (f64, f64, f64) {
    let mut gal_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut indexed: Vec<(usize, f64, f64)> = Vec::with_capacity(pts.len());
    for (g, gb, go) in pts {
        let next_id = gal_map.len();
        let gid = *gal_map.entry(g.clone()).or_insert(next_id);
        indexed.push((gid, *gb, *go));
    }
    let n_gal = gal_map.len();
    let ng = 21usize;
    let nf = 21usize;
    let mut gal_cnt = vec![0usize; n_gal];
    let mut sse_1p_gp = vec![0.0; ng * n_gal];
    let mut sse_1p_tot = vec![0.0; ng];
    let mut sse_2p_gfp = vec![0.0; ng * nf * n_gal];
    let mut sse_2p_tot = vec![0.0; ng * nf];
    for &(gid, _, _) in &indexed {
        gal_cnt[gid] += 1;
    }
    for gi in 0..ng {
        let g_dag = 0.6e-10 + 1.4e-10 * (gi as f64) / ((ng - 1) as f64);
        for &(gid, gb, go) in &indexed {
            let d1 = go.log10() - rar_pred(gb, g_dag).log10();
            sse_1p_gp[gi * n_gal + gid] += d1 * d1;
            sse_1p_tot[gi] += d1 * d1;
        }
        for fi in 0..nf {
            let f_bulk = 0.05 * (fi as f64);
            let base = (gi * nf + fi) * n_gal;
            let mut tot = 0.0;
            for &(gid, gb, go) in &indexed {
                let d2 = go.log10() - fold_bulk_pred(gb, g_dag, f_bulk).log10();
                sse_2p_gfp[base + gid] += d2 * d2;
                tot += d2 * d2;
            }
            sse_2p_tot[gi * nf + fi] = tot;
        }
    }
    let mut deltas = Vec::with_capacity(n_gal);
    for gid in 0..n_gal {
        let cnt = gal_cnt[gid];
        if cnt == 0 {
            continue;
        }
        let mut best_g1 = 0;
        let mut best_s1 = f64::INFINITY;
        for gi in 0..ng {
            let s = sse_1p_tot[gi] - sse_1p_gp[gi * n_gal + gid];
            if s < best_s1 {
                best_s1 = s;
                best_g1 = gi;
            }
        }
        let mut best_idx2 = 0;
        let mut best_s2 = f64::INFINITY;
        for idx in 0..(ng * nf) {
            let s = sse_2p_tot[idx] - sse_2p_gfp[idx * n_gal + gid];
            if s < best_s2 {
                best_s2 = s;
                best_idx2 = idx;
            }
        }
        let rms1 = (sse_1p_gp[best_g1 * n_gal + gid] / (cnt as f64)).sqrt();
        let rms2 = (sse_2p_gfp[best_idx2 * n_gal + gid] / (cnt as f64)).sqrt();
        deltas.push(rms2 - rms1);
    }
    let mean = deltas.iter().sum::<f64>() / (deltas.len().max(1) as f64);
    let var = deltas.iter().map(|d| (d - mean).powi(2)).sum::<f64>()
        / ((deltas.len().saturating_sub(1)).max(1) as f64);
    let se = (var / (deltas.len().max(1) as f64)).sqrt();
    (mean, mean - 1.96 * se, mean + 1.96 * se)
}

fn synthetic_raw() -> (HashMap<String, i32>, Vec<RawRarRow>) {
    let mut rng = Xorshift64::new(0x17_C7_9A_2026);
    let mut hmap = HashMap::new();
    let mut rows = Vec::new();
    for g in 0..24usize {
        let name = format!("SYN-{g:02}");
        hmap.insert(name.clone(), (g % 11) as i32);
        for k in 0..10usize {
            let r_kpc = 1.5 + 2.0 * (k as f64);
            let v_disk = 80.0 + 15.0 * (g as f64 % 5.0);
            let v_gas = 35.0;
            let v_bul = if g % 4 == 0 { 40.0 } else { 0.0 };
            let v_bar_sq = v_gas * v_gas + 0.5 * v_disk * v_disk + 0.7 * v_bul * v_bul;
            let rm = r_kpc * KPC_M;
            let g_bar = (v_bar_sq * 1.0e6) / rm;
            let g_obs = rar_pred(g_bar, 1.15e-10) * 10.0_f64.powf(0.08 * rng.next_normal());
            let v_obs = (g_obs * rm).sqrt() / 1000.0;
            rows.push(RawRarRow {
                galaxy: name.clone(),
                r_kpc,
                v_obs,
                v_gas,
                v_disk,
                v_bul,
                hubble_t: Some((g % 11) as i32),
            });
        }
    }
    (hmap, rows)
}

pub fn run(sparc_mrt: Option<&Path>, mass_models: Option<&Path>) -> SparcCvMlReport {
    let (source_label, hmap, raw_rows) = match (sparc_mrt, mass_models) {
        (Some(sp), Some(mm)) if sp.exists() && mm.exists() => {
            let sp_txt = fs::read_to_string(sp).expect("read SPARC mrt");
            let mm_txt = fs::read_to_string(mm).expect("read MassModels mrt");
            let hmap = parse_sparc_hubble_all(&sp_txt);
            let rows = parse_raw_mass_models(&mm_txt, &hmap);
            ("SPARC Lelli+ 2016 (real)".to_string(), hmap, rows)
        }
        _ => {
            let (hmap, rows) = synthetic_raw();
            ("synthetic fallback (24 gal)".to_string(), hmap, rows)
        }
    };

    let n_catalog_hubble = hmap.len();
    let n_with_hubble = raw_rows.iter().filter(|r| r.hubble_t.is_some()).count();

    let mut ml_sweep = Vec::new();
    let mut base_summary = (0usize, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
    let mut base_ci = (0.0, 0.0, 0.0);
    let mut base_n_pts = 0usize;

    for udisk in [0.3_f64, 0.5, 0.7] {
        let ubul = 1.4 * udisk;
        let pts = eval_dataset(&raw_rows, udisk, ubul);
        let st = exact_loocv_stats(&pts);
        if (udisk - 0.5).abs() < 1e-9 {
            base_summary = st;
            base_ci = compute_ci(&pts);
            base_n_pts = pts.len();
        }
        ml_sweep.push(MlSweepRow {
            upsilon_disk: udisk,
            upsilon_bul: ubul,
            best_f_bulk: st.2,
            best_g_dag: st.1,
            rms_ah0: st.3,
            rms_1p: st.4,
            rms_2p: st.5,
            loocv_rms_1p: st.7,
            loocv_rms_2p: st.8,
        });
    }

    SparcCvMlReport {
        source_label,
        n_catalog_hubble,
        n_galaxies: base_summary.0,
        n_points: base_n_pts,
        n_with_hubble,
        loocv_rms_ah0: base_summary.6,
        loocv_rms_1p: base_summary.7,
        loocv_rms_2p: base_summary.8,
        paired_delta_mean: base_ci.0,
        paired_ci_low: base_ci.1,
        paired_ci_high: base_ci.2,
        ci_crosses_zero: base_ci.1 <= 0.0 && base_ci.2 >= 0.0,
        ml_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hubble_join_retains_zero_vflat_galaxies() {
        let mrt = concat!(
            "CAMB        10  3.36 0.34   2  65.0  0.075  1.83 0.47   6.59 0.90  105.00  0.012  0.00   0.0  0.0 2\n"
        );
        let hmap = parse_sparc_hubble_all(mrt);
        assert_eq!(hmap.get("CAMB"), Some(&10));
    }

    #[test]
    fn loocv_and_ml_sweep_run_cleanly_on_synthetic() {
        let rep = run(None, None);
        assert_eq!(rep.n_galaxies, 24);
        assert_eq!(rep.ml_sweep.len(), 3);
        assert!(rep.loocv_rms_1p > 0.0 && rep.loocv_rms_1p < 0.2);
        assert!(rep.paired_ci_low <= rep.paired_delta_mean && rep.paired_delta_mean <= rep.paired_ci_high);
    }
}
