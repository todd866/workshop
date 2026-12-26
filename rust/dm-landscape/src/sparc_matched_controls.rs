//! Pass 37: Controls for the Pass 34 matched-window SPARC HSB vs. LSB offset.
//!
//! Tests whether the `+0.05647 dex` (`z = +2.20`) HSB-minus-LSB residual offset inside
//! W2 (`0.03 <= g_bar / a_H(0) <= 0.30`) survives:
//! - (a) 0.05-dex fine-bin matching on `log10(g_bar)` weighted by `min(n_H, n_L)`,
//! - (b) per-galaxy OLS covariate regression on `[1, is_hsb, log10(MHI/L), Inc, Q==1, f_D==1]`,
//! - (c) clean subsets (`Q==1 & Inc>=45°`, direct distances `f_D>=2`, Hubble-flow `f_D==1`),
//! - (d) disk mass-to-light sweep (`ϒ_disk = 0.30, 0.50, 0.70`, `ϒ_bul = 1.4 * ϒ_disk`).

use crate::sparc_cv_ml::{parse_raw_mass_models, parse_sparc_hubble_all, RawRarRow};
use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, KPC_M, Xorshift64};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub const W2_LO: f64 = 0.03;
pub const W2_HI: f64 = 0.30;
pub const FINE_BIN_DEX: f64 = 0.05;

#[derive(Debug, Clone)]
pub struct SparcFullMeta {
    pub sb_eff: f64,
    pub inc: f64,
    pub f_d: i32,
    pub q: i32,
    pub m_hi: f64,
    pub lum_36: f64,
}

#[derive(Debug, Clone)]
pub struct ControlRow {
    pub label: String,
    pub n_hsb_pts: usize,
    pub n_lsb_pts: usize,
    pub n_hsb_gal: usize,
    pub n_lsb_gal: usize,
    pub delta_dex: f64,
    pub se_dex: f64,
    pub z_score: f64,
    pub ci_low: f64,
    pub ci_high: f64,
    pub crosses_zero: bool,
    pub resid_gbar_shift: f64,
    pub verdict: &'static str,
}

#[derive(Debug, Clone)]
pub struct FineBinProfile {
    pub center_log_gbar: f64,
    pub n_hsb: usize,
    pub n_lsb: usize,
    pub delta_dex: f64,
    pub weight: f64,
}

#[derive(Debug, Clone)]
pub struct CovariateOls {
    pub n_gal: usize,
    pub names: [&'static str; 6],
    pub beta: [f64; 6],
    pub se: [f64; 6],
    pub z: [f64; 6],
    pub hsb_ci_low: f64,
    pub hsb_ci_high: f64,
    pub hsb_crosses_zero: bool,
    pub r2: f64,
}

#[derive(Debug, Clone)]
pub struct SparcControlsReport {
    pub source_label: String,
    pub median_sb_eff: f64,
    pub raw_w2_delta: f64,
    pub raw_w2_gbar_shift: f64,
    pub fine_bin_w2: ControlRow,
    pub ols: CovariateOls,
    pub clean_q1_inc45: ControlRow,
    pub direct_dist_fd2: ControlRow,
    pub hubble_dist_fd1: ControlRow,
    pub ml_sweep: Vec<ControlRow>, // 0.30, 0.50, 0.70
    pub bins_w2: Vec<FineBinProfile>,
}

/// Parse full SPARC Table 1 metadata (`SB_eff`, `Inc`, `f_D`, `Q`, `MHI`, `L[3.6]`).
pub fn parse_sparc_full_meta(contents: &str) -> BTreeMap<String, SparcFullMeta> {
    let mut map = BTreeMap::new();
    for line in contents.lines() {
        if line.len() < 90 {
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
        if cols.len() < 17 {
            continue;
        }
        if let (Ok(f_d), Ok(inc), Ok(lum_36), Ok(sb_eff), Ok(m_hi), Ok(q)) = (
            cols[3].parse::<i32>(),
            cols[4].parse::<f64>(),
            cols[6].parse::<f64>(),
            cols[9].parse::<f64>(),
            cols[12].parse::<f64>(),
            cols[16].parse::<i32>(),
        ) {
            if sb_eff > 0.0 {
                map.insert(
                    name.to_string(),
                    SparcFullMeta {
                        sb_eff,
                        inc,
                        f_d,
                        q,
                        m_hi,
                        lum_36,
                    },
                );
            }
        }
    }
    map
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

fn classify_verdict(delta: f64, z: f64, crosses_zero: bool) -> &'static str {
    if !crosses_zero && z.abs() >= 1.96 {
        "SURVIVES"
    } else if delta.abs() < 0.015 || (crosses_zero && z.abs() < 1.0) {
        "VANISHES"
    } else {
        "WEAKENS"
    }
}

#[derive(Debug, Clone)]
struct W2Point {
    gal: String,
    log_gbar: f64,
    resid: f64,
    is_hsb: bool,
    inc: f64,
    f_d: i32,
    q: i32,
    m_hi: f64,
    lum_36: f64,
}

fn build_w2_points(
    rows: &[RawRarRow],
    meta_map: &BTreeMap<String, SparcFullMeta>,
    median_sb: f64,
    ups_disk: f64,
) -> Vec<W2Point> {
    let ups_bul = 1.4 * ups_disk;
    let mut out = Vec::new();
    for r in rows {
        let Some(m) = meta_map.get(&r.galaxy) else {
            continue;
        };
        if r.r_kpc <= 0.0 || r.v_obs <= 0.0 {
            continue;
        }
        let v_bar2 = r.v_gas * r.v_gas.abs()
            + ups_disk * r.v_disk * r.v_disk.abs()
            + ups_bul * r.v_bul * r.v_bul.abs();
        if v_bar2 <= 0.0 {
            continue;
        }
        let r_m = r.r_kpc * KPC_M;
        let g_bar = (v_bar2 * 1.0e6) / r_m;
        let g_obs = (r.v_obs * r.v_obs * 1.0e6) / r_m;
        let ratio = g_bar / A_H0_SI;
        if ratio < W2_LO || ratio > W2_HI {
            continue;
        }
        let resid = (g_obs / g_bar).log10() - rar_d_pred(g_bar, A_H0_SI).log10();
        out.push(W2Point {
            gal: r.galaxy.clone(),
            log_gbar: g_bar.log10(),
            resid,
            is_hsb: m.sb_eff >= median_sb,
            inc: m.inc,
            f_d: m.f_d,
            q: m.q,
            m_hi: m.m_hi,
            lum_36: m.lum_36,
        });
    }
    out
}

fn fine_bin_delta(pts: &[&W2Point], g_lo_log: f64) -> (f64, f64, Vec<FineBinProfile>) {
    let mut buckets: BTreeMap<i32, (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>)> = BTreeMap::new();
    for p in pts {
        let idx = ((p.log_gbar - g_lo_log) / FINE_BIN_DEX).floor() as i32;
        let entry = buckets.entry(idx).or_default();
        if p.is_hsb {
            entry.0.push(p.resid);
            entry.2.push(p.log_gbar);
        } else {
            entry.1.push(p.resid);
            entry.3.push(p.log_gbar);
        }
    }
    let mut wsum = 0.0_f64;
    let mut dwsum = 0.0_f64;
    let mut gwsum = 0.0_f64;
    let mut profiles = Vec::new();
    for (idx, (rh, rl, gh, gl)) in buckets {
        if rh.is_empty() || rl.is_empty() {
            continue;
        }
        let mh = rh.iter().sum::<f64>() / (rh.len() as f64);
        let ml = rl.iter().sum::<f64>() / (rl.len() as f64);
        let gmh = gh.iter().sum::<f64>() / (gh.len() as f64);
        let gml = gl.iter().sum::<f64>() / (gl.len() as f64);
        let w = rh.len().min(rl.len()) as f64;
        let d = mh - ml;
        wsum += w;
        dwsum += w * d;
        gwsum += w * (gmh - gml);
        profiles.push(FineBinProfile {
            center_log_gbar: g_lo_log + (idx as f64 + 0.5) * FINE_BIN_DEX,
            n_hsb: rh.len(),
            n_lsb: rl.len(),
            delta_dex: d,
            weight: w,
        });
    }
    if wsum <= 0.0 {
        return (f64::NAN, f64::NAN, profiles);
    }
    (dwsum / wsum, gwsum / wsum, profiles)
}

fn eval_fine_bin_control(
    label: &str,
    all_pts: &[W2Point],
    pred: impl Fn(&W2Point) -> bool,
    seed: u64,
) -> (ControlRow, Vec<FineBinProfile>) {
    let g_lo_log = (W2_LO * A_H0_SI).log10();
    let kept: Vec<&W2Point> = all_pts.iter().filter(|p| pred(p)).collect();

    let mut hsb_by_gal: BTreeMap<&str, Vec<&W2Point>> = BTreeMap::new();
    let mut lsb_by_gal: BTreeMap<&str, Vec<&W2Point>> = BTreeMap::new();
    let mut n_hsb_pts = 0usize;
    let mut n_lsb_pts = 0usize;
    for &p in &kept {
        if p.is_hsb {
            n_hsb_pts += 1;
            hsb_by_gal.entry(p.gal.as_str()).or_default().push(p);
        } else {
            n_lsb_pts += 1;
            lsb_by_gal.entry(p.gal.as_str()).or_default().push(p);
        }
    }
    let hsb_groups: Vec<&Vec<&W2Point>> = hsb_by_gal.values().collect();
    let lsb_groups: Vec<&Vec<&W2Point>> = lsb_by_gal.values().collect();
    let (delta_dex, resid_gbar_shift, profiles) = fine_bin_delta(&kept, g_lo_log);

    // Galaxy-level cluster bootstrap (300 resamples) preserving bin structure
    let mut rng = Xorshift64::new(seed);
    let mut boots = Vec::with_capacity(300);
    if !hsb_groups.is_empty() && !lsb_groups.is_empty() && delta_dex.is_finite() {
        for _ in 0..300 {
            let mut sample: Vec<&W2Point> = Vec::with_capacity(kept.len());
            for _ in 0..hsb_groups.len() {
                let g = hsb_groups[(rng.next_u64() as usize) % hsb_groups.len()];
                sample.extend(g.iter().copied());
            }
            for _ in 0..lsb_groups.len() {
                let g = lsb_groups[(rng.next_u64() as usize) % lsb_groups.len()];
                sample.extend(g.iter().copied());
            }
            let (d, _, _) = fine_bin_delta(&sample, g_lo_log);
            if d.is_finite() {
                boots.push(d);
            }
        }
    }
    if boots.is_empty() {
        boots.push(if delta_dex.is_finite() { delta_dex } else { 0.0 });
    }
    boots.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let ci_low = boots[(boots.len() * 25) / 1000];
    let ci_high = boots[((boots.len() * 975) / 1000).min(boots.len() - 1)];
    let bm = boots.iter().sum::<f64>() / (boots.len() as f64);
    let se_dex = if boots.len() > 1 {
        (boots.iter().map(|v| (v - bm).powi(2)).sum::<f64>() / ((boots.len() - 1) as f64)).sqrt()
    } else {
        0.0
    };
    let z_score = if se_dex > 1e-12 { delta_dex / se_dex } else { 0.0 };
    let crosses_zero = ci_low <= 0.0 && 0.0 <= ci_high;
    let verdict = classify_verdict(delta_dex, z_score, crosses_zero);

    let row = ControlRow {
        label: label.to_string(),
        n_hsb_pts,
        n_lsb_pts,
        n_hsb_gal: hsb_groups.len(),
        n_lsb_gal: lsb_groups.len(),
        delta_dex,
        se_dex,
        z_score,
        ci_low,
        ci_high,
        crosses_zero,
        resid_gbar_shift,
        verdict,
    };
    (row, profiles)
}

/// Invert a `6x6` symmetric positive-definite matrix via Gauss–Jordan with partial pivoting.
fn invert_6x6(m: &[[f64; 6]; 6]) -> Option<[[f64; 6]; 6]> {
    let mut a = [[0.0_f64; 12]; 6];
    for i in 0..6 {
        for j in 0..6 {
            a[i][j] = m[i][j];
        }
        a[i][6 + i] = 1.0;
    }
    for col in 0..6 {
        let mut piv = col;
        let mut max_v = a[col][col].abs();
        for r in (col + 1)..6 {
            if a[r][col].abs() > max_v {
                max_v = a[r][col].abs();
                piv = r;
            }
        }
        if max_v < 1e-12 {
            return None;
        }
        if piv != col {
            a.swap(piv, col);
        }
        let diag = a[col][col];
        for j in 0..12 {
            a[col][j] /= diag;
        }
        for r in 0..6 {
            if r == col {
                continue;
            }
            let f = a[r][col];
            for j in 0..12 {
                a[r][j] -= f * a[col][j];
            }
        }
    }
    let mut inv = [[0.0_f64; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            inv[i][j] = a[i][6 + j];
        }
    }
    Some(inv)
}

fn solve_ols(xs: &[[f64; 6]], ys: &[f64]) -> Option<([f64; 6], [f64; 6], f64)> {
    let n = xs.len();
    if n <= 7 {
        return None;
    }
    let mut xtx = [[0.0_f64; 6]; 6];
    let mut xty = [0.0_f64; 6];
    for (row, &y) in xs.iter().zip(ys.iter()) {
        for i in 0..6 {
            xty[i] += row[i] * y;
            for j in 0..6 {
                xtx[i][j] += row[i] * row[j];
            }
        }
    }
    let inv = invert_6x6(&xtx)?;
    let mut beta = [0.0_f64; 6];
    for i in 0..6 {
        for j in 0..6 {
            beta[i] += inv[i][j] * xty[j];
        }
    }
    let ymean = ys.iter().sum::<f64>() / (n as f64);
    let mut rss = 0.0_f64;
    let mut tss = 0.0_f64;
    for (row, &y) in xs.iter().zip(ys.iter()) {
        let pred: f64 = (0..6).map(|j| row[j] * beta[j]).sum();
        rss += (y - pred).powi(2);
        tss += (y - ymean).powi(2);
    }
    let s2 = rss / ((n - 6) as f64);
    let mut se = [0.0_f64; 6];
    for i in 0..6 {
        se[i] = (s2 * inv[i][i]).max(0.0).sqrt();
    }
    let r2 = if tss > 1e-12 { 1.0 - rss / tss } else { 0.0 };
    Some((beta, se, r2))
}

fn run_covariate_ols(pts: &[W2Point]) -> CovariateOls {
    let names = ["intercept", "is_hsb", "log10(MHI/L)", "Inc_deg", "Q==1", "f_D==1"];
    let mut by_gal: BTreeMap<&str, (Vec<f64>, &W2Point)> = BTreeMap::new();
    for p in pts {
        by_gal
            .entry(p.gal.as_str())
            .or_insert_with(|| (Vec::new(), p))
            .0
            .push(p.resid);
    }
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for (_g, (rs, p)) in by_gal {
        if p.m_hi <= 0.0 || p.lum_36 <= 0.0 {
            continue;
        }
        let log_gf = (p.m_hi / p.lum_36).log10();
        let x = [
            1.0,
            if p.is_hsb { 1.0 } else { 0.0 },
            log_gf,
            p.inc,
            if p.q == 1 { 1.0 } else { 0.0 },
            if p.f_d == 1 { 1.0 } else { 0.0 },
        ];
        xs.push(x);
        ys.push(rs.iter().sum::<f64>() / (rs.len() as f64));
    }
    let Some((beta, se, r2)) = solve_ols(&xs, &ys) else {
        return CovariateOls {
            n_gal: xs.len(),
            names,
            beta: [0.0; 6],
            se: [0.0; 6],
            z: [0.0; 6],
            hsb_ci_low: 0.0,
            hsb_ci_high: 0.0,
            hsb_crosses_zero: true,
            r2: 0.0,
        };
    };
    let mut z = [0.0_f64; 6];
    for i in 0..6 {
        z[i] = if se[i] > 1e-12 { beta[i] / se[i] } else { 0.0 };
    }
    // Bootstrap 300 resamples for is_hsb coefficient
    let mut rng = Xorshift64::new(0x37B0_015A);
    let mut boots = Vec::with_capacity(300);
    let n = xs.len();
    for _ in 0..300 {
        let mut bx = Vec::with_capacity(n);
        let mut by = Vec::with_capacity(n);
        for _ in 0..n {
            let idx = (rng.next_u64() as usize) % n;
            bx.push(xs[idx]);
            by.push(ys[idx]);
        }
        if let Some((bb, _, _)) = solve_ols(&bx, &by) {
            boots.push(bb[1]);
        }
    }
    if boots.is_empty() {
        boots.push(beta[1]);
    }
    boots.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let hsb_ci_low = boots[(boots.len() * 25) / 1000];
    let hsb_ci_high = boots[((boots.len() * 975) / 1000).min(boots.len() - 1)];
    let hsb_crosses_zero = hsb_ci_low <= 0.0 && 0.0 <= hsb_ci_high;

    CovariateOls {
        n_gal: n,
        names,
        beta,
        se,
        z,
        hsb_ci_low,
        hsb_ci_high,
        hsb_crosses_zero,
        r2,
    }
}

pub fn analyze_controls(
    source_label: &str,
    rows: &[RawRarRow],
    meta_map: &BTreeMap<String, SparcFullMeta>,
) -> SparcControlsReport {
    // Full-sample median SBeff across galaxies appearing in MassModels
    let mut sb_by_gal: BTreeMap<&str, f64> = BTreeMap::new();
    for r in rows {
        if let Some(m) = meta_map.get(&r.galaxy) {
            sb_by_gal.entry(r.galaxy.as_str()).or_insert(m.sb_eff);
        }
    }
    let mut sb_vals: Vec<f64> = sb_by_gal.values().copied().collect();
    let median_sb_eff = median(&mut sb_vals);

    let w2_050 = build_w2_points(rows, meta_map, median_sb_eff, 0.50);
    let mut rh_raw = Vec::new();
    let mut rl_raw = Vec::new();
    let mut gh_raw = Vec::new();
    let mut gl_raw = Vec::new();
    for p in &w2_050 {
        if p.is_hsb {
            rh_raw.push(p.resid);
            gh_raw.push(p.log_gbar);
        } else {
            rl_raw.push(p.resid);
            gl_raw.push(p.log_gbar);
        }
    }
    let mean = |v: &[f64]| v.iter().sum::<f64>() / (v.len().max(1) as f64);
    let raw_w2_delta = mean(&rh_raw) - mean(&rl_raw);
    let raw_w2_gbar_shift = mean(&gh_raw) - mean(&gl_raw);

    let (fine_bin_w2, bins_w2) =
        eval_fine_bin_control("Fine-bin W2 (0.05 dex)", &w2_050, |_| true, 0x3701_0001);
    let ols = run_covariate_ols(&w2_050);
    let (clean_q1_inc45, _) = eval_fine_bin_control(
        "Q==1 & Inc>=45 deg",
        &w2_050,
        |p| p.q == 1 && p.inc >= 45.0,
        0x3702_0002,
    );
    let (direct_dist_fd2, _) = eval_fine_bin_control(
        "Direct dist (f_D>=2)",
        &w2_050,
        |p| p.f_d >= 2,
        0x3703_0003,
    );
    let (hubble_dist_fd1, _) = eval_fine_bin_control(
        "Hubble-flow (f_D==1)",
        &w2_050,
        |p| p.f_d == 1,
        0x3704_0004,
    );

    let mut ml_sweep = Vec::with_capacity(3);
    for (idx, ups) in [0.30_f64, 0.50, 0.70].iter().enumerate() {
        let pts_u = build_w2_points(rows, meta_map, median_sb_eff, *ups);
        let (row_u, _) = eval_fine_bin_control(
            &format!("Upsilon_disk = {ups:.2}"),
            &pts_u,
            |_| true,
            0x3710_0000 + idx as u64,
        );
        ml_sweep.push(row_u);
    }

    SparcControlsReport {
        source_label: source_label.to_string(),
        median_sb_eff,
        raw_w2_delta,
        raw_w2_gbar_shift,
        fine_bin_w2,
        ols,
        clean_q1_inc45,
        direct_dist_fd2,
        hubble_dist_fd1,
        ml_sweep,
        bins_w2,
    }
}

fn synthetic_fallback() -> SparcControlsReport {
    let mut rng = Xorshift64::new(0x0037_5BAC);
    let mut meta = BTreeMap::new();
    let mut rows = Vec::new();
    for gi in 0..48usize {
        let gal = format!("CSYN{:02}", gi);
        let is_hsb = gi >= 24;
        meta.insert(
            gal.clone(),
            SparcFullMeta {
                sb_eff: if is_hsb { 300.0 + gi as f64 } else { 30.0 + gi as f64 },
                inc: 40.0 + (gi % 6) as f64 * 8.0,
                f_d: if gi % 3 == 0 { 2 } else { 1 },
                q: if gi % 4 == 0 { 2 } else { 1 },
                m_hi: if is_hsb { 1.5 } else { 0.8 },
                lum_36: if is_hsb { 10.0 } else { 0.4 },
            },
        );
        let lo = if is_hsb { 0.06 } else { 0.03 };
        let hi = if is_hsb { 0.30 } else { 0.22 };
        for pi in 0..16usize {
            let f = pi as f64 / 15.0;
            let gb = (lo + f * (hi - lo)) * A_H0_SI;
            let noise = rng.next_normal() * 0.04;
            let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(noise);
            let r_kpc = 5.0;
            let v_obs = (go * r_kpc * KPC_M / 1.0e6).sqrt();
            let v_disk = ((gb * r_kpc * KPC_M / 1.0e6) / 0.50).sqrt();
            rows.push(RawRarRow {
                galaxy: gal.clone(),
                r_kpc,
                v_obs,
                v_gas: 0.0,
                v_disk,
                v_bul: 0.0,
                hubble_t: Some(5),
            });
        }
    }
    analyze_controls("synthetic_fallback", &rows, &meta)
}

pub fn run(sparc_mrt: Option<&Path>, mass_models: Option<&Path>) -> SparcControlsReport {
    let (Some(sp_path), Some(mm_path)) = (sparc_mrt, mass_models) else {
        return synthetic_fallback();
    };
    let (Ok(sp_txt), Ok(mm_txt)) = (fs::read_to_string(sp_path), fs::read_to_string(mm_path)) else {
        return synthetic_fallback();
    };
    let meta_map = parse_sparc_full_meta(&sp_txt);
    let hubble_map = parse_sparc_hubble_all(&sp_txt);
    let rows = parse_raw_mass_models(&mm_txt, &hubble_map);
    if rows.len() < 100 || meta_map.is_empty() {
        return synthetic_fallback();
    }
    analyze_controls("SPARC_Lelli2016c+MassModels", &rows, &meta_map)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fine_bin_matching_removes_pure_gbar_mismatch_artifact() {
        let mut meta = BTreeMap::new();
        let mut rows = Vec::new();
        let mid_log = (0.10 * A_H0_SI).log10();
        for gi in 0..32usize {
            let gal = format!("ART{:02}", gi);
            let is_hsb = gi >= 16;
            meta.insert(
                gal.clone(),
                SparcFullMeta {
                    sb_eff: if is_hsb { 400.0 } else { 20.0 },
                    inc: 60.0,
                    f_d: 2,
                    q: 1,
                    m_hi: 1.0,
                    lum_36: 1.0,
                },
            );
            // HSB occupies higher g_bar inside W2 while both share pure slope-in-g_bar residual
            let lo = if is_hsb { 0.08 } else { 0.03 };
            let hi = if is_hsb { 0.30 } else { 0.18 };
            for pi in 0..24usize {
                let f = pi as f64 / 23.0;
                let gb = (lo + f * (hi - lo)) * A_H0_SI;
                let artifact = 0.65 * (gb.log10() - mid_log);
                let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(artifact);
                let r_kpc = 4.0;
                let v_obs = (go * r_kpc * KPC_M / 1.0e6).sqrt();
                let v_disk = ((gb * r_kpc * KPC_M / 1.0e6) / 0.50).sqrt();
                rows.push(RawRarRow {
                    galaxy: gal.clone(),
                    r_kpc,
                    v_obs,
                    v_gas: 0.0,
                    v_disk,
                    v_bul: 0.0,
                    hubble_t: Some(5),
                });
            }
        }
        let rep = analyze_controls("artifact", &rows, &meta);
        assert!(rep.raw_w2_delta > 0.15, "expected large raw artifact, got {}", rep.raw_w2_delta);
        assert!(
            rep.fine_bin_w2.delta_dex.abs() < 0.025,
            "fine-bin failed to cancel artifact: {}",
            rep.fine_bin_w2.delta_dex
        );
    }

    #[test]
    fn fine_bin_matching_and_ols_recover_injected_true_offset() {
        let mut meta = BTreeMap::new();
        let mut rows = Vec::new();
        let injected = 0.08_f64;
        for gi in 0..40usize {
            let gal = format!("INJ{:02}", gi);
            let is_hsb = gi >= 20;
            // Full-rank covariate variation unrelated to residual
            meta.insert(
                gal.clone(),
                SparcFullMeta {
                    sb_eff: if is_hsb { 300.0 + gi as f64 } else { 20.0 + gi as f64 },
                    inc: 45.0 + (gi % 5) as f64 * 7.0,
                    f_d: if gi % 2 == 0 { 2 } else { 1 },
                    q: if gi % 3 == 0 { 2 } else { 1 },
                    m_hi: 0.5 + (gi % 7) as f64 * 0.4,
                    lum_36: 1.0 + (gi % 4) as f64 * 0.6,
                },
            );
            let shift = if is_hsb { injected } else { 0.0 };
            for pi in 0..16usize {
                let ratio = 0.03 + (pi as f64) * (0.27 / 15.0);
                let gb = ratio * A_H0_SI;
                let go = gb * rar_d_pred(gb, A_H0_SI) * 10.0_f64.powf(shift);
                let r_kpc = 5.0;
                let v_obs = (go * r_kpc * KPC_M / 1.0e6).sqrt();
                let v_disk = ((gb * r_kpc * KPC_M / 1.0e6) / 0.50).sqrt();
                rows.push(RawRarRow {
                    galaxy: gal.clone(),
                    r_kpc,
                    v_obs,
                    v_gas: 0.0,
                    v_disk,
                    v_bul: 0.0,
                    hubble_t: Some(4),
                });
            }
        }
        let rep = analyze_controls("injected", &rows, &meta);
        assert!(
            (rep.fine_bin_w2.delta_dex - injected).abs() < 1e-6,
            "fine-bin got {}",
            rep.fine_bin_w2.delta_dex
        );
        assert!(
            (rep.ols.beta[1] - injected).abs() < 1e-6,
            "ols beta[1] got {}",
            rep.ols.beta[1]
        );
    }
}
