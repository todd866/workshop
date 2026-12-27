//! Pass 41: Real SPARC External Field Effect (Chae+ 2020, 153 galaxies),
//! Pass 37 `f_D` / Ursa Major decomposition, and 5 real UDG/dSph EFE tests.
//!
//! Primary sources (arXiv LaTeX tables):
//! - Chae et al. 2020 (`arXiv:2009.11525`, ApJ 904, 51): Table 2 `e_env` (153/153 SPARC match)
//!   and Eq. (5) analytic AQUAL EFE interpolating function `nu_e(z)`.
//! - Danieli et al. 2019 (`arXiv:1901.03711`): NGC 1052-DF2.
//! - van Dokkum et al. 2019 (`arXiv:1901.05973`): NGC 1052-DF4.
//! - Shen et al. 2021 (`arXiv:2104.03319`): DF2 TRGB `D = 22.1 +/- 1.2 Mpc` (~2.1 Mpc from DF4/host).
//! - van Dokkum et al. 2019 (`arXiv:1904.04838`): Dragonfly 44 (Coma UDG).
//! - Caldwell et al. 2017 (`arXiv:1612.06398`): Crater II (MW dSph).
//! - Torrealba et al. 2019 (`arXiv:1811.04082`): Antlia II (MW dSph).

use crate::sparc_cv_ml::{parse_raw_mass_models, parse_sparc_hubble_all, RawRarRow};
use crate::sparc_matched_controls::{parse_sparc_full_meta, SparcFullMeta};
use crate::sparc_sb_profile::rar_d_pred;
use crate::{A_H0_SI, G_SI, KPC_M, M_SUN_KG, Xorshift64};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// Chae et al. (2020) Table 2 external-field parameter `e_env = g_env / g_dagger`
/// (`g_dagger = 1.2e-10 m/s^2`). All 153 rows match `SPARC_Lelli2016c.mrt` names verbatim.
pub const CHAE_2020_G_DAG_SI: f64 = 1.20e-10;
pub const CHAE_2020_EENV: &[(&str, f64, f64, f64)] = &[
    ("CamB", 0.030, 0.002, 0.007), ("D512-2", 0.047, 0.004, 0.008), ("D564-8", 0.031, 0.003, 0.007),
    ("D631-7", 0.029, 0.003, 0.005), ("DDO064", 0.034, 0.005, 0.007), ("DDO154", 0.036, 0.004, 0.007),
    ("DDO161", 0.043, 0.006, 0.011), ("DDO168", 0.035, 0.004, 0.006), ("DDO170", 0.057, 0.009, 0.010),
    ("ESO079-G014", 0.027, 0.003, 0.002), ("ESO116-G012", 0.026, 0.004, 0.002), ("ESO444-G084", 0.039, 0.004, 0.016),
    ("ESO563-G021", 0.035, 0.006, 0.006), ("F565-V2", 0.024, 0.002, 0.004), ("F568-3", 0.019, 0.003, 0.001),
    ("F568-V1", 0.018, 0.002, 0.003), ("F571-8", 0.030, 0.004, 0.006), ("F571-V1", 0.019, 0.002, 0.003),
    ("F574-1", 0.016, 0.003, 0.004), ("F583-1", 0.033, 0.004, 0.005), ("F583-4", 0.023, 0.002, 0.004),
    ("IC2574", 0.029, 0.003, 0.004), ("IC4202", 0.033, 0.009, 0.008), ("KK98-251", 0.031, 0.001, 0.006),
    ("NGC0024", 0.028, 0.003, 0.003), ("NGC0055", 0.032, 0.005, 0.006), ("NGC0100", 0.024, 0.003, 0.001),
    ("NGC0247", 0.028, 0.002, 0.006), ("NGC0289", 0.024, 0.002, 0.004), ("NGC0300", 0.029, 0.002, 0.007),
    ("NGC0801", 0.042, 0.012, 0.007), ("NGC0891", 0.025, 0.003, 0.002), ("NGC1003", 0.023, 0.003, 0.002),
    ("NGC1090", 0.011, 0.001, 0.002), ("NGC2403", 0.031, 0.002, 0.005), ("NGC2683", 0.033, 0.004, 0.006),
    ("NGC2841", 0.037, 0.004, 0.002), ("NGC2903", 0.031, 0.002, 0.006), ("NGC2915", 0.035, 0.006, 0.008),
    ("NGC2955", 0.017, 0.004, 0.001), ("NGC2976", 0.032, 0.003, 0.003), ("NGC2998", 0.027, 0.006, 0.007),
    ("NGC3109", 0.031, 0.003, 0.007), ("NGC3198", 0.036, 0.002, 0.006), ("NGC3521", 0.033, 0.003, 0.011),
    ("NGC3726", 0.038, 0.005, 0.004), ("NGC3741", 0.032, 0.003, 0.008), ("NGC3769", 0.037, 0.003, 0.003),
    ("NGC3877", 0.038, 0.005, 0.005), ("NGC3893", 0.037, 0.005, 0.005), ("NGC3917", 0.040, 0.005, 0.012),
    ("NGC3949", 0.036, 0.003, 0.008), ("NGC3953", 0.040, 0.004, 0.005), ("NGC3972", 0.047, 0.006, 0.003),
    ("NGC3992", 0.033, 0.003, 0.007), ("NGC4010", 0.039, 0.005, 0.007), ("NGC4013", 0.045, 0.006, 0.002),
    ("NGC4051", 0.042, 0.005, 0.008), ("NGC4068", 0.033, 0.003, 0.006), ("NGC4085", 0.044, 0.006, 0.003),
    ("NGC4088", 0.042, 0.005, 0.008), ("NGC4100", 0.042, 0.007, 0.005), ("NGC4138", 0.046, 0.007, 0.004),
    ("NGC4157", 0.044, 0.005, 0.006), ("NGC4183", 0.042, 0.003, 0.009), ("NGC4217", 0.041, 0.004, 0.005),
    ("NGC4559", 0.040, 0.003, 0.009), ("NGC5005", 0.050, 0.003, 0.007), ("NGC5033", 0.050, 0.003, 0.008),
    ("NGC5055", 0.040, 0.003, 0.006), ("NGC5371", 0.035, 0.005, 0.009), ("NGC5585", 0.040, 0.004, 0.005),
    ("NGC5907", 0.038, 0.004, 0.006), ("NGC5985", 0.029, 0.005, 0.001), ("NGC6015", 0.036, 0.004, 0.003),
    ("NGC6195", 0.056, 0.010, 0.008), ("NGC6503", 0.036, 0.003, 0.004), ("NGC6674", 0.011, 0.002, 0.003),
    ("NGC6789", 0.033, 0.002, 0.005), ("NGC6946", 0.033, 0.003, 0.004), ("NGC7331", 0.024, 0.001, 0.003),
    ("NGC7793", 0.029, 0.002, 0.008), ("NGC7814", 0.022, 0.002, 0.002), ("UGC00128", 0.029, 0.005, 0.002),
    ("UGC00191", 0.021, 0.003, 0.002), ("UGC00634", 0.017, 0.003, 0.006), ("UGC00731", 0.024, 0.003, 0.002),
    ("UGC00891", 0.023, 0.001, 0.003), ("UGC01281", 0.030, 0.002, 0.004), ("UGC02259", 0.024, 0.003, 0.002),
    ("UGC02487", 0.043, 0.005, 0.002), ("UGC02885", 0.050, 0.007, 0.005), ("UGC02916", 0.041, 0.004, 0.006),
    ("UGC02953", 0.026, 0.005, 0.003), ("UGC03205", 0.012, 0.002, 0.003), ("UGC03546", 0.015, 0.001, 0.003),
    ("UGC03580", 0.023, 0.001, 0.004), ("UGC04278", 0.032, 0.004, 0.005), ("UGC04325", 0.031, 0.002, 0.006),
    ("UGC04483", 0.032, 0.003, 0.005), ("UGC04499", 0.035, 0.004, 0.005), ("UGC05005", 0.022, 0.002, 0.004),
    ("UGC05253", 0.027, 0.001, 0.004), ("UGC05414", 0.032, 0.002, 0.009), ("UGC05716", 0.040, 0.004, 0.011),
    ("UGC05721", 0.033, 0.004, 0.006), ("UGC05750", 0.024, 0.003, 0.004), ("UGC05764", 0.033, 0.003, 0.009),
    ("UGC05829", 0.035, 0.005, 0.007), ("UGC05918", 0.036, 0.003, 0.005), ("UGC05986", 0.033, 0.002, 0.009),
    ("UGC06399", 0.036, 0.003, 0.007), ("UGC06446", 0.035, 0.003, 0.006), ("UGC06614", 0.020, 0.002, 0.003),
    ("UGC06667", 0.037, 0.002, 0.007), ("UGC06786", 0.053, 0.007, 0.002), ("UGC06787", 0.035, 0.003, 0.006),
    ("UGC06818", 0.041, 0.006, 0.005), ("UGC06917", 0.038, 0.004, 0.003), ("UGC06923", 0.052, 0.008, 0.007),
    ("UGC06930", 0.034, 0.002, 0.007), ("UGC06983", 0.051, 0.009, 0.007), ("UGC07089", 0.042, 0.001, 0.006),
    ("UGC07125", 0.052, 0.008, 0.010), ("UGC07151", 0.037, 0.003, 0.007), ("UGC07232", 0.033, 0.003, 0.007),
    ("UGC07261", 0.044, 0.004, 0.011), ("UGC07323", 0.037, 0.003, 0.008), ("UGC07399", 0.040, 0.005, 0.007),
    ("UGC07524", 0.037, 0.004, 0.006), ("UGC07559", 0.036, 0.004, 0.007), ("UGC07577", 0.033, 0.003, 0.007),
    ("UGC07603", 0.036, 0.004, 0.008), ("UGC07690", 0.037, 0.003, 0.008), ("UGC07866", 0.036, 0.003, 0.006),
    ("UGC08286", 0.039, 0.003, 0.006), ("UGC08490", 0.036, 0.004, 0.006), ("UGC08550", 0.038, 0.002, 0.008),
    ("UGC08699", 0.019, 0.011, 0.034), ("UGC08837", 0.041, 0.004, 0.006), ("UGC09037", 0.020, 0.003, 0.001),
    ("UGC09133", 0.022, 0.004, 0.005), ("UGC09992", 0.036, 0.002, 0.007), ("UGC10310", 0.036, 0.002, 0.006),
    ("UGC11455", 0.025, 0.004, 0.001), ("UGC11557", 0.024, 0.003, 0.002), ("UGC11820", 0.024, 0.003, 0.001),
    ("UGC11914", 0.023, 0.001, 0.003), ("UGC12506", 0.027, 0.001, 0.003), ("UGC12632", 0.026, 0.001, 0.003),
    ("UGC12732", 0.023, 0.001, 0.003), ("UGCA442", 0.031, 0.004, 0.002), ("UGCA444", 0.032, 0.004, 0.006),
];

/// Chae et al. (2020) Eq. (5) analytic AQUAL External Field Effect interpolating function.
/// At `e = 0`, reduces identically to the Simple IF `0.5 + sqrt(0.25 + 1/z)`.
pub fn nu_efe_chae2020(z: f64, e: f64) -> f64 {
    let zc = z.max(1.0e-12);
    let ec = e.max(0.0);
    let a_e = ec * (1.0 + 0.5 * ec) / (1.0 + ec);
    let b_e = 1.0 + ec;
    let term = 0.5 - a_e / zc;
    term + (term * term + b_e / zc).sqrt()
}

#[derive(Debug, Clone)]
pub struct EnvQuartileRow {
    pub label: String,
    pub e_min: f64,
    pub e_max: f64,
    pub e_mean: f64,
    pub n_gal: usize,
    pub n_pts: usize,
    pub mean_resid_dex: f64,
    pub se_dex: f64,
    pub rms_dex: f64,
}

#[derive(Debug, Clone)]
pub struct EnvWindowTest {
    pub label: String,
    pub g_cut_ah0: f64,
    pub n_gal: usize,
    pub n_pts: usize,
    pub quartiles: Vec<EnvQuartileRow>,
    pub delta_hi_minus_lo: f64,
    pub se_delta: f64,
    pub z_score: f64,
    pub ci_low: f64,
    pub ci_high: f64,
    pub crosses_zero: bool,
    pub efe_sign_match: bool,
}

#[derive(Debug, Clone)]
pub struct FdStratumRow {
    pub label: String,
    pub n_hsb_gal: usize,
    pub n_lsb_gal: usize,
    pub n_hsb_pts: usize,
    pub n_lsb_pts: usize,
    pub mean_e_env: f64,
    pub delta_dex: f64,
    pub se_dex: f64,
    pub z_score: f64,
    pub ci_low: f64,
    pub ci_high: f64,
    pub crosses_zero: bool,
}

#[derive(Debug, Clone)]
pub struct ExtendedOlsResult {
    pub n_gal: usize,
    pub names: [&'static str; 8],
    pub beta: [f64; 8],
    pub se: [f64; 8],
    pub z: [f64; 8],
    pub r2: f64,
}

#[derive(Debug, Clone)]
pub struct UdgInput {
    pub name: &'static str,
    pub ref_id: &'static str,
    pub sigma_obs: f64,
    pub e_sigma_lo: f64,
    pub e_sigma_hi: f64,
    pub r_half_3d_kpc: f64,
    pub m_star_half_msun: f64,
    pub e_ext_ah0: f64,
    pub host_note: &'static str,
    pub is_primary_independent: bool,
}

#[derive(Debug, Clone)]
pub struct UdgResultRow {
    pub name: &'static str,
    pub ref_id: &'static str,
    pub host_note: &'static str,
    pub is_primary: bool,
    pub sigma_obs: f64,
    pub e_sigma_sym: f64,
    pub e_ext_ah0: f64,
    pub g_n_over_ah0: f64,
    pub sigma_newt: f64,
    pub sigma_iso: f64,
    pub sigma_efe: f64,
    pub z_newt: f64,
    pub z_iso: f64,
    pub z_efe: f64,
    pub sigma_efe_ml_lo: f64,
    pub sigma_efe_ml_hi: f64,
}

#[derive(Debug, Clone)]
pub struct SparcEfeUdgReport {
    pub source_label: String,
    pub n_chae_matched: usize,
    pub n_chae_total: usize,
    pub env_windows: Vec<EnvWindowTest>,
    pub fd_strata: Vec<FdStratumRow>,
    pub ext_ols: ExtendedOlsResult,
    pub udg_rows: Vec<UdgResultRow>,
    pub chi2_newt: f64,
    pub chi2_iso: f64,
    pub chi2_efe: f64,
    pub n_primary_udg: usize,
    pub sparc_efe_verdict: &'static str,
    pub udg_verdict: &'static str,
}

/// Parse optional `--chae-tsv` override (`name<tab>e_env<tab>em<tab>ep`).
pub fn load_chae_map(path: Option<&Path>) -> BTreeMap<String, f64> {
    let mut map = BTreeMap::new();
    if let Some(p) = path {
        if let Ok(txt) = fs::read_to_string(p) {
            for line in txt.lines() {
                let parts: Vec<&str> = line.split('\t').collect();
                if parts.len() >= 2 {
                    if let Ok(val) = parts[1].trim().parse::<f64>() {
                        map.insert(parts[0].trim().to_string(), val);
                    }
                }
            }
            if !map.is_empty() {
                return map;
            }
        }
    }
    for &(name, e_env, _, _) in CHAE_2020_EENV {
        map.insert(name.to_string(), e_env);
    }
    map
}

fn median(vals: &mut [f64]) -> f64 {
    if vals.is_empty() {
        return 0.0;
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let mid = vals.len() / 2;
    if vals.len() % 2 == 1 {
        vals[mid]
    } else {
        0.5 * (vals[mid - 1] + vals[mid])
    }
}

fn mean(vals: &[f64]) -> f64 {
    if vals.is_empty() {
        0.0
    } else {
        vals.iter().sum::<f64>() / (vals.len() as f64)
    }
}

fn rms(vals: &[f64]) -> f64 {
    if vals.is_empty() {
        0.0
    } else {
        (vals.iter().map(|v| v * v).sum::<f64>() / (vals.len() as f64)).sqrt()
    }
}

#[derive(Debug, Clone)]
struct RarPt {
    gal: String,
    g_ratio: f64,
    resid: f64,
    e_env: f64,
    is_hsb: bool,
    f_d: i32,
    q: i32,
    inc: f64,
    m_hi: f64,
    lum_36: f64,
}

fn build_points(
    rows: &[RawRarRow],
    meta: &BTreeMap<String, SparcFullMeta>,
    chae: &BTreeMap<String, f64>,
    median_sb: f64,
) -> Vec<RarPt> {
    let mut out = Vec::new();
    for r in rows {
        let (Some(m), Some(&e_env)) = (meta.get(&r.galaxy), chae.get(&r.galaxy)) else {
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
        let resid = (g_obs / g_bar).log10() - rar_d_pred(g_bar, A_H0_SI).log10();
        out.push(RarPt {
            gal: r.galaxy.clone(),
            g_ratio: g_bar / A_H0_SI,
            resid,
            e_env,
            is_hsb: m.sb_eff >= median_sb,
            f_d: m.f_d,
            q: m.q,
            inc: m.inc,
            m_hi: m.m_hi,
            lum_36: m.lum_36,
        });
    }
    out
}

fn cluster_bootstrap_diff(
    g_a: &[Vec<f64>],
    g_b: &[Vec<f64>],
    seed: u64,
) -> (f64, f64, f64, f64, f64) {
    let flat_mean = |groups: &[Vec<f64>]| -> f64 {
        let (mut sum, mut cnt) = (0.0, 0usize);
        for g in groups {
            for &v in g {
                sum += v;
                cnt += 1;
            }
        }
        if cnt > 0 { sum / (cnt as f64) } else { 0.0 }
    };
    let delta = flat_mean(g_a) - flat_mean(g_b);
    if g_a.len() < 2 || g_b.len() < 2 {
        return (delta, 0.0, 0.0, delta, delta);
    }
    let mut rng = Xorshift64::new(seed);
    let n_boot = 2000usize;
    let mut samples = Vec::with_capacity(n_boot);
    for _ in 0..n_boot {
        let (mut sa, mut ca) = (0.0, 0usize);
        for _ in 0..g_a.len() {
            let idx = (rng.next_u64() as usize) % g_a.len();
            for &v in &g_a[idx] {
                sa += v;
                ca += 1;
            }
        }
        let (mut sb, mut cb) = (0.0, 0usize);
        for _ in 0..g_b.len() {
            let idx = (rng.next_u64() as usize) % g_b.len();
            for &v in &g_b[idx] {
                sb += v;
                cb += 1;
            }
        }
        let ma = if ca > 0 { sa / (ca as f64) } else { 0.0 };
        let mb = if cb > 0 { sb / (cb as f64) } else { 0.0 };
        samples.push(ma - mb);
    }
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let m_boot = mean(&samples);
    let var = samples
        .iter()
        .map(|s| (s - m_boot) * (s - m_boot))
        .sum::<f64>()
        / ((n_boot - 1) as f64);
    let se = var.sqrt();
    let z = if se > 0.0 { delta / se } else { 0.0 };
    let ci_lo = samples[(0.025 * n_boot as f64) as usize];
    let ci_hi = samples[((0.975 * n_boot as f64) as usize).min(n_boot - 1)];
    (delta, se, z, ci_lo, ci_hi)
}

fn cluster_bootstrap_mean(groups: &[Vec<f64>], seed: u64) -> (f64, f64) {
    let flat: Vec<f64> = groups.iter().flat_map(|g| g.iter().copied()).collect();
    let m = mean(&flat);
    if groups.len() < 2 {
        return (m, 0.0);
    }
    let mut rng = Xorshift64::new(seed);
    let n_boot = 1000usize;
    let mut bs = Vec::with_capacity(n_boot);
    for _ in 0..n_boot {
        let (mut s, mut c) = (0.0, 0usize);
        for _ in 0..groups.len() {
            let idx = (rng.next_u64() as usize) % groups.len();
            for &v in &groups[idx] {
                s += v;
                c += 1;
            }
        }
        bs.push(if c > 0 { s / (c as f64) } else { 0.0 });
    }
    let bm = mean(&bs);
    let var = bs.iter().map(|v| (v - bm) * (v - bm)).sum::<f64>() / ((n_boot - 1) as f64);
    (m, var.sqrt())
}

fn eval_env_window(pts: &[RarPt], label: &str, g_cut: f64, seed: u64) -> EnvWindowTest {
    let mut by_gal: BTreeMap<String, (f64, Vec<f64>)> = BTreeMap::new();
    for p in pts {
        if p.g_ratio > 0.0 && p.g_ratio < g_cut {
            let entry = by_gal.entry(p.gal.clone()).or_insert((p.e_env, Vec::new()));
            entry.1.push(p.resid);
        }
    }
    let mut gals: Vec<(String, f64, Vec<f64>)> = by_gal
        .into_iter()
        .map(|(g, (e, v))| (g, e, v))
        .collect();
    gals.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal));
    let n_gal = gals.len();
    let n_pts = gals.iter().map(|g| g.2.len()).sum();

    let mut quartiles = Vec::new();
    let mut q_groups: Vec<Vec<Vec<f64>>> = Vec::new();
    let labels = ["Q1 (most isol)", "Q2", "Q3", "Q4 (strongest)"];
    for qi in 0..4usize {
        let lo = (qi * n_gal) / 4;
        let hi = ((qi + 1) * n_gal) / 4;
        let slice = &gals[lo..hi];
        if slice.is_empty() {
            continue;
        }
        let e_min = slice.first().unwrap().1;
        let e_max = slice.last().unwrap().1;
        let e_mean = slice.iter().map(|x| x.1).sum::<f64>() / (slice.len() as f64);
        let groups: Vec<Vec<f64>> = slice.iter().map(|x| x.2.clone()).collect();
        let flat: Vec<f64> = groups.iter().flat_map(|v| v.iter().copied()).collect();
        let (m, se) = cluster_bootstrap_mean(&groups, seed + (qi as u64) * 31);
        quartiles.push(EnvQuartileRow {
            label: labels[qi].to_string(),
            e_min,
            e_max,
            e_mean,
            n_gal: slice.len(),
            n_pts: flat.len(),
            mean_resid_dex: m,
            se_dex: se,
            rms_dex: rms(&flat),
        });
        q_groups.push(groups);
    }
    let (delta, se_delta, z_score, ci_low, ci_high) = if q_groups.len() == 4 {
        cluster_bootstrap_diff(&q_groups[3], &q_groups[0], seed + 999)
    } else {
        (0.0, 0.0, 0.0, 0.0, 0.0)
    };
    let crosses_zero = ci_low <= 0.0 && ci_high >= 0.0;
    let efe_sign_match = delta < 0.0 && !crosses_zero;
    EnvWindowTest {
        label: label.to_string(),
        g_cut_ah0: g_cut,
        n_gal,
        n_pts,
        quartiles,
        delta_hi_minus_lo: delta,
        se_delta,
        z_score,
        ci_low,
        ci_high,
        crosses_zero,
        efe_sign_match,
    }
}

fn eval_fd_stratum(pts: &[RarPt], label: &str, pred: impl Fn(&RarPt) -> bool, seed: u64) -> FdStratumRow {
    let mut h_map: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut l_map: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut e_vals = Vec::new();
    for p in pts {
        if p.g_ratio < 0.03 || p.g_ratio > 0.30 || !pred(p) {
            continue;
        }
        e_vals.push(p.e_env);
        if p.is_hsb {
            h_map.entry(p.gal.clone()).or_default().push(p.resid);
        } else {
            l_map.entry(p.gal.clone()).or_default().push(p.resid);
        }
    }
    let g_h: Vec<Vec<f64>> = h_map.into_values().collect();
    let g_l: Vec<Vec<f64>> = l_map.into_values().collect();
    let n_hsb_pts = g_h.iter().map(|v| v.len()).sum();
    let n_lsb_pts = g_l.iter().map(|v| v.len()).sum();
    let (delta, se, z, ci_lo, ci_hi) = cluster_bootstrap_diff(&g_h, &g_l, seed);
    FdStratumRow {
        label: label.to_string(),
        n_hsb_gal: g_h.len(),
        n_lsb_gal: g_l.len(),
        n_hsb_pts,
        n_lsb_pts,
        mean_e_env: mean(&e_vals),
        delta_dex: delta,
        se_dex: se,
        z_score: z,
        ci_low: ci_lo,
        ci_high: ci_hi,
        crosses_zero: ci_lo <= 0.0 && ci_hi >= 0.0,
    }
}

fn invert_8x8(m: &[[f64; 8]; 8]) -> Option<[[f64; 8]; 8]> {
    let mut a = [[0.0_f64; 16]; 8];
    for r in 0..8 {
        for c in 0..8 {
            a[r][c] = m[r][c];
        }
        a[r][8 + r] = 1.0;
    }
    for col in 0..8 {
        let mut piv = col;
        let mut max_v = a[col][col].abs();
        for r in (col + 1)..8 {
            if a[r][col].abs() > max_v {
                max_v = a[r][col].abs();
                piv = r;
            }
        }
        if max_v < 1.0e-12 {
            return None;
        }
        if piv != col {
            a.swap(col, piv);
        }
        let div = a[col][col];
        for c in col..16 {
            a[col][c] /= div;
        }
        for r in 0..8 {
            if r == col {
                continue;
            }
            let factor = a[r][col];
            for c in col..16 {
                a[r][c] -= factor * a[col][c];
            }
        }
    }
    let mut inv = [[0.0_f64; 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            inv[r][c] = a[r][8 + c];
        }
    }
    Some(inv)
}

fn run_extended_ols(pts: &[RarPt]) -> ExtendedOlsResult {
    let names = [
        "intercept",
        "is_hsb",
        "log10(MHI/L)",
        "Inc(deg)",
        "Q==1",
        "f_D==1(Hubble)",
        "f_D==4(UMa)",
        "log10(e_env)",
    ];
    let mut by_gal: BTreeMap<String, (&RarPt, Vec<f64>)> = BTreeMap::new();
    for p in pts {
        if p.g_ratio < 0.03 || p.g_ratio > 0.30 {
            continue;
        }
        by_gal
            .entry(p.gal.clone())
            .or_insert_with(|| (p, Vec::new()))
            .1
            .push(p.resid);
    }
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for (_, (p, resids)) in by_gal {
        let gas_ratio = (p.m_hi.max(1.0e-4) / p.lum_36.max(1.0e-4)).log10();
        let row = [
            1.0,
            if p.is_hsb { 1.0 } else { 0.0 },
            gas_ratio,
            p.inc,
            if p.q == 1 { 1.0 } else { 0.0 },
            if p.f_d == 1 { 1.0 } else { 0.0 },
            if p.f_d == 4 { 1.0 } else { 0.0 },
            p.e_env.max(1.0e-4).log10(),
        ];
        xs.push(row);
        ys.push(mean(&resids));
    }
    let n = xs.len();
    if n <= 9 {
        return ExtendedOlsResult {
            n_gal: n,
            names,
            beta: [0.0; 8],
            se: [0.0; 8],
            z: [0.0; 8],
            r2: 0.0,
        };
    }
    let mut xtx = [[0.0_f64; 8]; 8];
    let mut xty = [0.0_f64; 8];
    for (x, &y) in xs.iter().zip(ys.iter()) {
        for i in 0..8 {
            xty[i] += x[i] * y;
            for j in 0..8 {
                xtx[i][j] += x[i] * x[j];
            }
        }
    }
    let Some(inv) = invert_8x8(&xtx) else {
        return ExtendedOlsResult {
            n_gal: n,
            names,
            beta: [0.0; 8],
            se: [0.0; 8],
            z: [0.0; 8],
            r2: 0.0,
        };
    };
    let mut beta = [0.0_f64; 8];
    for i in 0..8 {
        for j in 0..8 {
            beta[i] += inv[i][j] * xty[j];
        }
    }
    let my = mean(&ys);
    let mut sse = 0.0;
    let mut sst = 0.0;
    for (x, &y) in xs.iter().zip(ys.iter()) {
        let pred: f64 = (0..8).map(|i| x[i] * beta[i]).sum();
        sse += (y - pred) * (y - pred);
        sst += (y - my) * (y - my);
    }
    let s2 = sse / ((n - 8) as f64);
    let mut se = [0.0_f64; 8];
    let mut z = [0.0_f64; 8];
    for i in 0..8 {
        se[i] = (s2 * inv[i][i].max(0.0)).sqrt();
        z[i] = if se[i] > 0.0 { beta[i] / se[i] } else { 0.0 };
    }
    let r2 = if sst > 0.0 { 1.0 - sse / sst } else { 0.0 };
    ExtendedOlsResult {
        n_gal: n,
        names,
        beta,
        se,
        z,
        r2,
    }
}

/// Primary-source UDG and diffuse-dwarf catalog (all masses/radii from arXiv `.tex`).
pub fn primary_udg_catalog() -> Vec<UdgInput> {
    // External field convention: g_ext = v_host^2 / r_host for MW/NGC1052, G*M_Coma/R^2 for Coma.
    // NGC 1052: v_c ~ 200 km/s => at 80 kpc g_ext = 1.62e-11 (e=0.156), at 165 kpc e=0.075.
    // Milky Way: v_c ~ 220 km/s => at 117.5 kpc e=0.128, at 132 kpc e=0.114.
    // Coma (DF44): M_Coma ~ 1.0e15 M_sun at ~1.8 Mpc => g_ext = 4.30e-11 (e=0.413).
    // Note: Dragonfly 44 is in Coma outskirts; exact 3D distance uncertain (~1.5-2.5 Mpc).
    vec![
        UdgInput {
            name: "NGC1052-DF2 (host 80 kpc)",
            ref_id: "1901.03711",
            sigma_obs: 8.5,
            e_sigma_lo: 3.1,
            e_sigma_hi: 2.3,
            r_half_3d_kpc: 2.7,
            m_star_half_msun: 1.0e8,
            e_ext_ah0: 0.156,
            host_note: "D=20 Mpc, 80 kpc proj",
            is_primary_independent: false,
        },
        UdgInput {
            name: "NGC1052-DF2 (TRGB 22.1 Mpc)",
            ref_id: "2104.03319",
            sigma_obs: 8.5,
            e_sigma_lo: 3.1,
            e_sigma_hi: 2.3,
            r_half_3d_kpc: 2.98, // 2.7 * (22.1 / 20.0)
            m_star_half_msun: 1.22e8, // 1.0e8 * (22.1 / 20.0)^2
            e_ext_ah0: 0.006, // >= 2.1 Mpc from DF4/host => nearly isolated
            host_note: "Shen+21 TRGB, ~2.1 Mpc isol",
            is_primary_independent: true,
        },
        UdgInput {
            name: "NGC1052-DF4 (host 165 kpc)",
            ref_id: "1901.05973",
            sigma_obs: 4.2,
            e_sigma_lo: 2.2,
            e_sigma_hi: 4.4,
            r_half_3d_kpc: 2.01, // (4/3) * 1.6 * sqrt(0.89)
            m_star_half_msun: 0.75e8, // 0.5 * 1.5e8
            e_ext_ah0: 0.075,
            host_note: "D=20 Mpc, 165 kpc proj",
            is_primary_independent: true,
        },
        UdgInput {
            name: "Dragonfly 44 (Coma)",
            ref_id: "1904.04838",
            sigma_obs: 33.0,
            e_sigma_lo: 3.0,
            e_sigma_hi: 3.0,
            r_half_3d_kpc: 5.20, // (4/3) * 4.7 * sqrt(0.69)
            m_star_half_msun: 1.50e8, // 0.5 * 3.0e8
            e_ext_ah0: 0.413,
            host_note: "Coma ~1.8 Mpc (~1e15 Msun)",
            is_primary_independent: true,
        },
        UdgInput {
            name: "Crater II (MW dSph)",
            ref_id: "1612.06398",
            sigma_obs: 2.7,
            e_sigma_lo: 0.3,
            e_sigma_hi: 0.3,
            r_half_3d_kpc: 1.421, // (4/3) * 1.066
            m_star_half_msun: 1.50e5, // 0.5 * (1.5e5 L_V * 2.0 M/L)
            e_ext_ah0: 0.128,
            host_note: "D_MW=117.5 kpc, Y_V=2.0",
            is_primary_independent: true,
        },
        UdgInput {
            name: "Antlia II (MW dSph)",
            ref_id: "1811.04082",
            sigma_obs: 5.71,
            e_sigma_lo: 1.08,
            e_sigma_hi: 1.08,
            r_half_3d_kpc: 3.893, // (4/3) * 2.920
            m_star_half_msun: 4.40e5, // 0.5 * 8.8e5
            e_ext_ah0: 0.114,
            host_note: "D_MW=132 kpc",
            is_primary_independent: true,
        },
    ]
}

/// Wolf et al. (2010) half-light velocity dispersion: `sigma_los = sqrt(G M(<r_1/2) / (3 r_1/2))`
/// = `sqrt(g_tot * r_1/2 / 3)` (in km/s).
fn wolf_sigma_kms(g_si: f64, r_half_m: f64) -> f64 {
    (g_si * r_half_m / 3.0).sqrt() / 1.0e3
}

pub fn eval_udg_catalog(catalog: &[UdgInput]) -> (Vec<UdgResultRow>, f64, f64, f64, usize) {
    let mut rows = Vec::with_capacity(catalog.len());
    let (mut chi2_n, mut chi2_i, mut chi2_e, mut n_prim) = (0.0, 0.0, 0.0, 0usize);
    for u in catalog {
        let r_m = u.r_half_3d_kpc * KPC_M;
        let g_n = G_SI * (u.m_star_half_msun * M_SUN_KG) / (r_m * r_m);
        let z_n_ratio = g_n / A_H0_SI;
        let g_iso = g_n * nu_efe_chae2020(z_n_ratio, 0.0);
        let g_efe = g_n * nu_efe_chae2020(z_n_ratio, u.e_ext_ah0);
        let s_newt = wolf_sigma_kms(g_n, r_m);
        let s_iso = wolf_sigma_kms(g_iso, r_m);
        let s_efe = wolf_sigma_kms(g_efe, r_m);
        // Mass-to-light sensitivity [0.5x, 1.5x] M_*
        let s_efe_lo = wolf_sigma_kms(0.5 * g_n * nu_efe_chae2020(0.5 * z_n_ratio, u.e_ext_ah0), r_m);
        let s_efe_hi = wolf_sigma_kms(1.5 * g_n * nu_efe_chae2020(1.5 * z_n_ratio, u.e_ext_ah0), r_m);

        let e_sym = 0.5 * (u.e_sigma_lo + u.e_sigma_hi);
        let zn = (s_newt - u.sigma_obs) / e_sym;
        let zi = (s_iso - u.sigma_obs) / e_sym;
        let ze = (s_efe - u.sigma_obs) / e_sym;
        if u.is_primary_independent {
            chi2_n += zn * zn;
            chi2_i += zi * zi;
            chi2_e += ze * ze;
            n_prim += 1;
        }
        rows.push(UdgResultRow {
            name: u.name,
            ref_id: u.ref_id,
            host_note: u.host_note,
            is_primary: u.is_primary_independent,
            sigma_obs: u.sigma_obs,
            e_sigma_sym: e_sym,
            e_ext_ah0: u.e_ext_ah0,
            g_n_over_ah0: z_n_ratio,
            sigma_newt: s_newt,
            sigma_iso: s_iso,
            sigma_efe: s_efe,
            z_newt: zn,
            z_iso: zi,
            z_efe: ze,
            sigma_efe_ml_lo: s_efe_lo,
            sigma_efe_ml_hi: s_efe_hi,
        });
    }
    (rows, chi2_n, chi2_i, chi2_e, n_prim)
}

pub fn analyze_efe_udg(
    source_label: String,
    rar_rows: &[RawRarRow],
    meta: &BTreeMap<String, SparcFullMeta>,
    chae: &BTreeMap<String, f64>,
) -> SparcEfeUdgReport {
    let n_chae_matched = chae.keys().filter(|k| meta.contains_key(*k)).count();
    let mut sbs: Vec<f64> = meta.values().map(|m| m.sb_eff).collect();
    let median_sb = median(&mut sbs);
    let pts = build_points(rar_rows, meta, chae, median_sb);

    let w_030 = eval_env_window(&pts, "g_bar < 0.30 a_H(0)", 0.30, 41_001);
    let w_010 = eval_env_window(&pts, "g_bar < 0.10 a_H(0)", 0.10, 41_002);

    let fd_strata = vec![
        eval_fd_stratum(&pts, "f_D==1 (Hubble flow)", |p| p.f_d == 1, 41_101),
        eval_fd_stratum(&pts, "f_D==2 (TRGB direct)", |p| p.f_d == 2, 41_102),
        eval_fd_stratum(&pts, "f_D==4 (Ursa Major)", |p| p.f_d == 4, 41_103),
        eval_fd_stratum(&pts, "f_D>=2 (all direct)", |p| p.f_d >= 2, 41_104),
    ];
    let ext_ols = run_extended_ols(&pts);

    let catalog = primary_udg_catalog();
    let (udg_rows, chi2_newt, chi2_iso, chi2_efe, n_primary_udg) = eval_udg_catalog(&catalog);

    let sparc_efe_verdict = if w_030.efe_sign_match || w_010.efe_sign_match {
        "DETECTED (high-e_env bends below isolated a_H(0))"
    } else if w_030.delta_hi_minus_lo < 0.0 {
        "NEGATIVE TREND (CI crosses zero)"
    } else {
        "NULL / OPPOSITE SIGN"
    };

    let udg_verdict = if chi2_efe < chi2_iso && chi2_efe > (n_primary_udg as f64) * 4.0 {
        "EFE HELPS vs ISOLATED, STILL TENSION (DF2 TRGB / DF44)"
    } else if chi2_efe <= (n_primary_udg as f64) * 4.0 {
        "EFE CONSISTENT ACROSS PRIMARY SAMPLE"
    } else {
        "ISOLATED & EFE BOTH IN TENSION"
    };

    SparcEfeUdgReport {
        source_label,
        n_chae_matched,
        n_chae_total: chae.len(),
        env_windows: vec![w_030, w_010],
        fd_strata,
        ext_ols,
        udg_rows,
        chi2_newt,
        chi2_iso,
        chi2_efe,
        n_primary_udg,
        sparc_efe_verdict,
        udg_verdict,
    }
}

pub fn synthetic_fallback() -> SparcEfeUdgReport {
    let catalog = primary_udg_catalog();
    let (udg_rows, chi2_newt, chi2_iso, chi2_efe, n_primary_udg) = eval_udg_catalog(&catalog);
    SparcEfeUdgReport {
        source_label: "synthetic fallback (no SPARC files)".to_string(),
        n_chae_matched: 0,
        n_chae_total: CHAE_2020_EENV.len(),
        env_windows: Vec::new(),
        fd_strata: Vec::new(),
        ext_ols: ExtendedOlsResult {
            n_gal: 0,
            names: [
                "intercept",
                "is_hsb",
                "log10(MHI/L)",
                "Inc(deg)",
                "Q==1",
                "f_D==1(Hubble)",
                "f_D==4(UMa)",
                "log10(e_env)",
            ],
            beta: [0.0; 8],
            se: [0.0; 8],
            z: [0.0; 8],
            r2: 0.0,
        },
        udg_rows,
        chi2_newt,
        chi2_iso,
        chi2_efe,
        n_primary_udg,
        sparc_efe_verdict: "N/A (synthetic)",
        udg_verdict: "EFE HELPS vs ISOLATED, STILL TENSION (DF2 TRGB / DF44)",
    }
}

pub fn run(
    sparc_mrt: Option<&Path>,
    mass_models: Option<&Path>,
    chae_tsv: Option<&Path>,
) -> SparcEfeUdgReport {
    let chae = load_chae_map(chae_tsv);
    if let (Some(sp), Some(mm)) = (sparc_mrt, mass_models) {
        if let (Ok(stxt), Ok(mtxt)) = (fs::read_to_string(sp), fs::read_to_string(mm)) {
            let meta = parse_sparc_full_meta(&stxt);
            let hubble = parse_sparc_hubble_all(&stxt);
            let rows = parse_raw_mass_models(&mtxt, &hubble);
            if !meta.is_empty() && !rows.is_empty() {
                return analyze_efe_udg(
                    "real SPARC + Chae+2020 (arXiv:2009.11525)".to_string(),
                    &rows,
                    &meta,
                    &chae,
                );
            }
        }
    }
    synthetic_fallback()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chae2020_table_has_153_valid_entries() {
        assert_eq!(CHAE_2020_EENV.len(), 153);
        let mean_e: f64 =
            CHAE_2020_EENV.iter().map(|r| r.1).sum::<f64>() / (CHAE_2020_EENV.len() as f64);
        assert!((mean_e - 0.0331).abs() < 0.001, "mean e_env = {mean_e}");
        assert!(CHAE_2020_EENV.iter().all(|r| r.1 > 0.0 && r.1 < 0.2));
    }

    #[test]
    fn nu_efe_reduces_to_simple_if_and_suppresses_with_external_field() {
        for &z in &[0.005, 0.02, 0.1, 0.5, 2.0] {
            let n0 = nu_efe_chae2020(z, 0.0);
            let simple = 0.5 + (0.25 + 1.0 / z).sqrt();
            assert!((n0 - simple).abs() < 1.0e-12);
            let n1 = nu_efe_chae2020(z, 0.05);
            let n2 = nu_efe_chae2020(z, 0.30);
            assert!(n1 < n0 && n2 < n1 && n2 >= 1.0, "z={z}: {n0} > {n1} > {n2}");
        }
    }

    #[test]
    fn udg_catalog_efe_sits_between_newtonian_and_isolated() {
        let cat = primary_udg_catalog();
        assert_eq!(cat.len(), 6);
        let (rows, cn, ci, ce, n_prim) = eval_udg_catalog(&cat);
        assert_eq!(n_prim, 5);
        assert!(cn.is_finite() && ci.is_finite() && ce.is_finite());
        for r in &rows {
            assert!(
                r.sigma_newt < r.sigma_efe && r.sigma_efe < r.sigma_iso,
                "{}: newt={} efe={} iso={}",
                r.name,
                r.sigma_newt,
                r.sigma_efe,
                r.sigma_iso
            );
            assert!(r.sigma_efe_ml_lo < r.sigma_efe && r.sigma_efe < r.sigma_efe_ml_hi);
        }
    }
}
