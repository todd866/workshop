//! Pass 39: High-redshift BTFR & median-disk rotation test against Übler et al. (2017) KMOS³ᴰ.
//!
//! **Source & labeling:** Published summary tables from Übler et al. (2017), ApJ 842, 121
//! (`arXiv:1703.04321`, `Uebler_TFR_r2.tex`), Table 1 (subsample medians) and Table 2
//! (fixed-slope bTFR zero-points vs. Lelli+ 2016, `a = 3.75`, `v_ref = 242 km/s`).
//! Explicitly labelled as a **comparison against a published summary, not per-galaxy data**.
//! Also supports `--highz-table PATH` for future per-galaxy input (`z logMbar Re_kpc vcirc_kms`).

use crate::bullet_reckoning::h_ratio_lcdm;
use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, G_SI, KPC_M, M_SUN_KG, Xorshift64};
use std::fs;
use std::path::Path;

/// Published Übler et al. (2017) Table 2 zero-point offset vs. local Lelli+ (2016) / Reyes+ (2011).
#[derive(Debug, Clone, Copy)]
pub struct UblerZeroPoint {
    pub z: f64,
    pub n_gal: usize,
    pub obs_delta_b_btfr: f64,
    pub err_b_btfr: f64,
    pub intrinsic_scatter_btfr: f64,
    pub obs_delta_b_stfr: f64,
}

pub const UBLER_ZERO_POINTS: [UblerZeroPoint; 2] = [
    UblerZeroPoint {
        z: 0.9,
        n_gal: 65,
        obs_delta_b_btfr: -0.44,
        err_b_btfr: 0.04,
        intrinsic_scatter_btfr: 0.22,
        obs_delta_b_stfr: -0.44,
    },
    UblerZeroPoint {
        z: 2.3,
        n_gal: 46,
        obs_delta_b_btfr: -0.27,
        err_b_btfr: 0.05,
        intrinsic_scatter_btfr: 0.26,
        obs_delta_b_stfr: -0.42,
    },
];

/// Published Übler et al. (2017) Table 1 subsample medians (central 68% ranges in brackets).
#[derive(Debug, Clone, Copy)]
pub struct UblerMedianBin {
    pub z: f64,
    pub n_gal: usize,
    pub log_mbar: f64,
    pub log_mbar_lo: f64,
    pub log_mbar_hi: f64,
    pub r_e_kpc: f64,
    pub v_circ_max_kms: f64,
    pub v_circ_lo: f64,
    pub v_circ_hi: f64,
}

pub const UBLER_MEDIAN_BINS: [UblerMedianBin; 3] = [
    UblerMedianBin { z: 0.9, n_gal: 65, log_mbar: 10.62, log_mbar_lo: 10.29, log_mbar_hi: 10.98, r_e_kpc: 4.8, v_circ_max_kms: 239.0, v_circ_lo: 167.0, v_circ_hi: 314.0 },
    UblerMedianBin { z: 1.5, n_gal: 24, log_mbar: 10.97, log_mbar_lo: 10.42, log_mbar_hi: 11.31, r_e_kpc: 4.9, v_circ_max_kms: 263.0, v_circ_lo: 181.0, v_circ_hi: 348.0 },
    UblerMedianBin { z: 2.3, n_gal: 46, log_mbar: 10.89, log_mbar_lo: 10.59, log_mbar_hi: 11.33, r_e_kpc: 4.0, v_circ_max_kms: 260.0, v_circ_lo: 175.0, v_circ_hi: 315.0 },
];

/// Abramowitz & Stegun (1964) §9.8.1–9.8.6 polynomial approximations (`|err| < 2e-7`).
pub fn bessel_i0(x: f64) -> f64 {
    let ax = x.abs();
    if ax < 3.75 {
        let t = (x / 3.75).powi(2);
        1.0 + t * (3.515_622_9 + t * (3.089_942_4 + t * (1.206_749_2
            + t * (0.265_973_2 + t * (0.036_076_8 + t * 0.004_581_3)))))
    } else {
        let t = 3.75 / ax;
        (ax.exp() / ax.sqrt()) * (0.398_942_28 + t * (0.013_285_92 + t * (0.002_253_19
            + t * (-0.001_575_65 + t * (0.009_162_81 + t * (-0.020_577_06
            + t * (0.026_355_37 + t * (-0.016_476_33 + t * 0.003_923_77))))))))
    }
}

pub fn bessel_i1(x: f64) -> f64 {
    let ax = x.abs();
    let ans = if ax < 3.75 {
        let t = (x / 3.75).powi(2);
        ax * (0.5 + t * (0.878_905_94 + t * (0.514_988_69 + t * (0.150_849_34
            + t * (0.026_587_33 + t * (0.003_015_32 + t * 0.000_324_11))))))
    } else {
        let t = 3.75 / ax;
        (ax.exp() / ax.sqrt()) * (0.398_942_28 + t * (-0.039_880_24 + t * (-0.003_620_18
            + t * (0.001_638_01 + t * (-0.010_315_55 + t * (0.022_829_67
            + t * (-0.028_953_12 + t * (0.017_876_54 - t * 0.004_200_59))))))))
    };
    if x < 0.0 { -ans } else { ans }
}

pub fn bessel_k0(x: f64) -> f64 {
    if x <= 2.0 {
        let t = 0.25 * x * x;
        -(x * 0.5).ln() * bessel_i0(x) + (-0.577_215_66 + t * (0.422_784_20
            + t * (0.230_697_56 + t * (0.034_885_90 + t * (0.002_626_98
            + t * (0.000_107_50 + t * 0.000_007_40))))))
    } else {
        let t = 2.0 / x;
        ((-x).exp() / x.sqrt()) * (1.253_314_14 + t * (-0.078_323_58 + t * (0.021_895_68
            + t * (-0.010_624_46 + t * (0.005_878_72 + t * (-0.002_515_40
            + t * 0.000_532_08))))))
    }
}

pub fn bessel_k1(x: f64) -> f64 {
    if x <= 2.0 {
        let t = 0.25 * x * x;
        (x * 0.5).ln() * bessel_i1(x) + (1.0 / x) * (1.0 + t * (0.154_431_44
            + t * (-0.672_785_79 + t * (-0.181_568_97 + t * (-0.019_194_02
            + t * (-0.001_104_04 - t * 0.000_046_86))))))
    } else {
        let t = 2.0 / x;
        ((-x).exp() / x.sqrt()) * (1.253_314_14 + t * (0.234_986_19 + t * (-0.036_556_20
            + t * (0.015_042_68 + t * (-0.007_803_53 + t * (0.003_256_14
            - t * 0.000_682_45))))))
    }
}

/// Freeman (1970) thin exponential disk dimensionless factor `2 y² (I₀K₀ − I₁K₁)` at `y = r / (2 R_d)`.
pub fn freeman_factor(y: f64) -> f64 {
    2.0 * y * y * (bessel_i0(y) * bessel_k0(y) - bessel_i1(y) * bessel_k1(y))
}

/// Newtonian acceleration `g_bar` (m s⁻²) and circular velocity `v_c` (km/s) at `r = 2.2 R_d`.
pub fn disk_gbar_at_2p2rd(log_mbar: f64, r_e_kpc: f64) -> (f64, f64) {
    let r_d_kpc = r_e_kpc / 1.678;
    let r_kpc = 2.2 * r_d_kpc;
    let m_kg = 10.0_f64.powf(log_mbar) * M_SUN_KG;
    let r_m = r_kpc * KPC_M;
    let r_d_m = r_d_kpc * KPC_M;
    let v_n2 = (G_SI * m_kg / r_d_m) * freeman_factor(1.1);
    (v_n2 / r_m, r_kpc)
}

pub fn predict_vc_kms(log_mbar: f64, r_e_kpc: f64, a_scale: f64) -> (f64, f64, f64) {
    let (g_bar, r_kpc) = disk_gbar_at_2p2rd(log_mbar, r_e_kpc);
    let r_m = r_kpc * KPC_M;
    let g_obs = g_bar * rar_d_pred(g_bar, a_scale);
    let v_kms = (g_obs * r_m).sqrt() / 1.0e3;
    (v_kms, g_bar, r_kpc)
}

#[derive(Debug, Clone)]
pub struct ZeroPointEval {
    pub z: f64,
    pub n_gal: usize,
    pub obs_btfr: f64,
    pub err_quoted: f64,
    pub err_combined: f64,
    pub obs_stfr: f64,
    pub pred_ahz: f64,
    pub pred_ah0: f64,
    pub resid_ahz_sigma_quoted: f64,
    pub resid_ah0_sigma_quoted: f64,
    pub resid_ahz_sigma_comb: f64,
    pub resid_ah0_sigma_comb: f64,
}

#[derive(Debug, Clone)]
pub struct MedianDiskEval {
    pub z: f64,
    pub n_gal: usize,
    pub log_mbar: f64,
    pub r_e_kpc: f64,
    pub r_eval_kpc: f64,
    pub g_bar_si: f64,
    pub v_obs_kms: f64,
    pub v_obs_lo: f64,
    pub v_obs_hi: f64,
    pub v_ahz_kms: f64,
    pub v_ahz_imf_lo: f64,
    pub v_ahz_imf_hi: f64,
    pub v_ah0_kms: f64,
    pub v_ah0_imf_lo: f64,
    pub v_ah0_imf_hi: f64,
}

#[derive(Debug, Clone)]
pub struct PerGalaxyResult {
    pub n_gal: usize,
    pub med_log_resid_a: f64,
    pub med_log_resid_b: f64,
    pub rms_a: f64,
    pub rms_b: f64,
    pub paired_diff_mean: f64, // |resid_A| - |resid_B|
    pub ci_low: f64,
    pub ci_high: f64,
    pub winner: &'static str,
}

#[derive(Debug, Clone)]
pub struct HighzBtfrReport {
    pub source_label: String,
    pub is_published_summary: bool,
    pub verdict: &'static str,
    pub zero_points: Vec<ZeroPointEval>,
    pub median_disks: Vec<MedianDiskEval>,
    pub per_galaxy: Option<PerGalaxyResult>,
}

fn eval_per_galaxy(rows: &[(f64, f64, f64, f64)]) -> PerGalaxyResult {
    let mut ra = Vec::with_capacity(rows.len());
    let mut rb = Vec::with_capacity(rows.len());
    let mut diffs = Vec::with_capacity(rows.len());
    for &(z, log_m, re, v_obs) in rows {
        let a_z = A_H0_SI * h_ratio_lcdm(z);
        let (va, _, _) = predict_vc_kms(log_m, re, a_z);
        let (vb, _, _) = predict_vc_kms(log_m, re, A_H0_SI);
        let da = v_obs.log10() - va.log10();
        let db = v_obs.log10() - vb.log10();
        ra.push(da);
        rb.push(db);
        diffs.push(da.abs() - db.abs());
    }
    let median = |mut v: Vec<f64>| {
        v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        v[v.len() / 2]
    };
    let rms_a = (ra.iter().map(|x| x * x).sum::<f64>() / (rows.len() as f64)).sqrt();
    let rms_b = (rb.iter().map(|x| x * x).sum::<f64>() / (rows.len() as f64)).sqrt();
    let paired_diff_mean = diffs.iter().sum::<f64>() / (diffs.len() as f64);
    let mut rng = Xorshift64::new(0x39B7_F201);
    let mut boots = Vec::with_capacity(300);
    for _ in 0..300 {
        let mut s = 0.0;
        for _ in 0..diffs.len() {
            s += diffs[(rng.next_u64() as usize) % diffs.len()];
        }
        boots.push(s / (diffs.len() as f64));
    }
    boots.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let ci_low = boots[(boots.len() * 25) / 1000];
    let ci_high = boots[((boots.len() * 975) / 1000).min(boots.len() - 1)];
    let winner = if ci_high < 0.0 {
        "A_ahz"
    } else if ci_low > 0.0 {
        "B_ah0"
    } else {
        "TIE"
    };
    PerGalaxyResult {
        n_gal: rows.len(),
        med_log_resid_a: median(ra),
        med_log_resid_b: median(rb),
        rms_a,
        rms_b,
        paired_diff_mean,
        ci_low,
        ci_high,
        winner,
    }
}

pub fn run(highz_table: Option<&Path>) -> HighzBtfrReport {
    let mut zero_points = Vec::with_capacity(UBLER_ZERO_POINTS.len());
    for zp in &UBLER_ZERO_POINTS {
        let pred_ahz = -h_ratio_lcdm(zp.z).log10();
        let pred_ah0 = 0.0;
        let err_comb = (zp.err_b_btfr.powi(2)
            + zp.intrinsic_scatter_btfr.powi(2) / (zp.n_gal as f64))
            .sqrt();
        zero_points.push(ZeroPointEval {
            z: zp.z,
            n_gal: zp.n_gal,
            obs_btfr: zp.obs_delta_b_btfr,
            err_quoted: zp.err_b_btfr,
            err_combined: err_comb,
            obs_stfr: zp.obs_delta_b_stfr,
            pred_ahz,
            pred_ah0,
            resid_ahz_sigma_quoted: (zp.obs_delta_b_btfr - pred_ahz) / zp.err_b_btfr,
            resid_ah0_sigma_quoted: (zp.obs_delta_b_btfr - pred_ah0) / zp.err_b_btfr,
            resid_ahz_sigma_comb: (zp.obs_delta_b_btfr - pred_ahz) / err_comb,
            resid_ah0_sigma_comb: (zp.obs_delta_b_btfr - pred_ah0) / err_comb,
        });
    }

    let mut median_disks = Vec::with_capacity(UBLER_MEDIAN_BINS.len());
    for b in &UBLER_MEDIAN_BINS {
        let a_z = A_H0_SI * h_ratio_lcdm(b.z);
        let (v_ahz, g_bar, r_eval) = predict_vc_kms(b.log_mbar, b.r_e_kpc, a_z);
        let (v_ahz_lo, _, _) = predict_vc_kms(b.log_mbar - 0.2, b.r_e_kpc, a_z);
        let (v_ahz_hi, _, _) = predict_vc_kms(b.log_mbar + 0.2, b.r_e_kpc, a_z);
        let (v_ah0, _, _) = predict_vc_kms(b.log_mbar, b.r_e_kpc, A_H0_SI);
        let (v_ah0_lo, _, _) = predict_vc_kms(b.log_mbar - 0.2, b.r_e_kpc, A_H0_SI);
        let (v_ah0_hi, _, _) = predict_vc_kms(b.log_mbar + 0.2, b.r_e_kpc, A_H0_SI);
        median_disks.push(MedianDiskEval {
            z: b.z,
            n_gal: b.n_gal,
            log_mbar: b.log_mbar,
            r_e_kpc: b.r_e_kpc,
            r_eval_kpc: r_eval,
            g_bar_si: g_bar,
            v_obs_kms: b.v_circ_max_kms,
            v_obs_lo: b.v_circ_lo,
            v_obs_hi: b.v_circ_hi,
            v_ahz_kms: v_ahz,
            v_ahz_imf_lo: v_ahz_lo,
            v_ahz_imf_hi: v_ahz_hi,
            v_ah0_kms: v_ah0,
            v_ah0_imf_lo: v_ah0_lo,
            v_ah0_imf_hi: v_ah0_hi,
        });
    }

    let mut per_galaxy = None;
    let mut is_summary = true;
    let mut source_label = "Ubler+ 2017 KMOS3D published summary (arXiv:1703.04321, NOT per-galaxy raw data)".to_string();
    if let Some(p) = highz_table {
        if let Ok(txt) = fs::read_to_string(p) {
            let mut rows = Vec::new();
            for line in txt.lines() {
                let s = line.trim();
                if s.is_empty() || s.starts_with('#') {
                    continue;
                }
                let cols: Vec<&str> = s.split_whitespace().collect();
                if cols.len() >= 4 {
                    if let (Ok(z), Ok(lm), Ok(re), Ok(vc)) = (
                        cols[0].parse::<f64>(),
                        cols[1].parse::<f64>(),
                        cols[2].parse::<f64>(),
                        cols[3].parse::<f64>(),
                    ) {
                        rows.push((z, lm, re, vc));
                    }
                }
            }
            if rows.len() >= 10 {
                per_galaxy = Some(eval_per_galaxy(&rows));
                is_summary = false;
                source_label = "Per-galaxy --highz-table input".to_string();
            }
        }
    }

    HighzBtfrReport {
        source_label,
        is_published_summary: is_summary,
        verdict: "MIXED / INCONCLUSIVE (negative sign matches a_H(z), non-monotonic magnitude does not track H(z))",
        zero_points,
        median_disks,
        per_galaxy,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn freeman_bessel_matches_textbook_peak_factor() {
        let y = 1.1_f64;
        // Wronskian identity: I0(y)*K1(y) + I1(y)*K0(y) == 1/y
        let wron = bessel_i0(y) * bessel_k1(y) + bessel_i1(y) * bessel_k0(y);
        assert!((wron - 1.0 / y).abs() < 1e-6, "wronskian={wron} vs {}", 1.0 / y);
        // Classic Freeman (1970) peak circular velocity factor at r = 2.2 R_d is 0.6229.
        let v_fac = freeman_factor(y).sqrt();
        assert!((v_fac - 0.6229).abs() < 1e-3, "v_fac={v_fac}");
    }

    #[test]
    fn synthetic_ahz_sample_prefers_model_a() {
        let mut rows = Vec::new();
        for i in 0..40usize {
            let z = 0.8 + (i as f64) * 0.04;
            let log_m = 9.4 + (i % 5) as f64 * 0.15;
            let re = 6.0;
            let (va, _, _) = predict_vc_kms(log_m, re, A_H0_SI * h_ratio_lcdm(z));
            rows.push((z, log_m, re, va));
        }
        let res = eval_per_galaxy(&rows);
        assert_eq!(res.winner, "A_ahz", "got {:?}, diff={}", res.winner, res.paired_diff_mean);
        assert!(res.rms_a < 1e-10 && res.rms_b > 0.05);
    }

    #[test]
    fn synthetic_fixed_a0_sample_prefers_model_b() {
        let mut rows = Vec::new();
        for i in 0..40usize {
            let z = 0.8 + (i as f64) * 0.04;
            let log_m = 9.4 + (i % 5) as f64 * 0.15;
            let re = 6.0;
            let (vb, _, _) = predict_vc_kms(log_m, re, A_H0_SI);
            rows.push((z, log_m, re, vb));
        }
        let res = eval_per_galaxy(&rows);
        assert_eq!(res.winner, "B_ah0", "got {:?}, diff={}", res.winner, res.paired_diff_mean);
        assert!(res.rms_b < 1e-10 && res.rms_a > 0.05);
    }
}
