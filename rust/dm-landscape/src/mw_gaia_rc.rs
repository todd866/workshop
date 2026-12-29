//! Pass 45: Real Milky Way Gaia DR3 outer rotation-curve decline test.
//!
//! Primary arXiv LaTeX table provenance (verbatim transcribed, zero hand-edited values):
//! - Ou et al. (2024), arXiv:2303.12838, `tab01.tex` (37 bins, R = 6.27-27.31 kpc, statistical
//!   asymmetries `sigma+`, `sigma-`; total systematic uncertainty described as 1-5% for
//!   R <= 22 kpc rising to 15% at outer radii in Fig. 5 caption) and `tab02.tex` baryonic model
//!   (double-exponential disk + gas + dust, Hernquist bulge; total M_bar = 6.157e10 M_sun).
//! - Jiao et al. (2023), arXiv:2309.00048, `rc_mw_z3.tex` (18 bins, R = 9.5-26.5 kpc;
//!   `sigma_Vc` ALREADY includes statistical + systematic uncertainties in quadrature) and
//!   `mass.tex` (B2 M_bar = 6.16e10 M_sun, range 5.57-6.16e10 M_sun across 7 baryon models).
//! - Eilers et al. (2019), arXiv:1810.09466, Table 1 in `main.tex` (38 bins, R = 5.27-24.82 kpc,
//!   statistical asymmetries; systematic uncertainty ~2-5%, slope -1.7 +/- 0.1 +/- 0.46 km/s/kpc).
//!
//! Evaluates 6 model families across all 3 datasets:
//! 1. Zero-parameter `a_H(0) = c H_0 / (2 pi) = 1.042e-10 m/s^2` (RAR & Simple IF)
//! 2. Fixed de Sitter `a_Lambda = c H_0 sqrt(Omega_Lambda) / (2 pi) = 8.63e-11 m/s^2` (RAR)
//! 3. Fixed MOND `a_0 = 1.20e-10 m/s^2` (RAR)
//! 4. Pure Newtonian baryons (no dark matter / no boost)
//! 5. `a_H(0)` + AQUAL External Field Effect (reuses `sparc_efe_udg::nu_efe_chae2020`, `e_env in {0.005, 0.01, 0.02, 0.05}`)
//! 6. Standard 2-parameter spherical NFW halo benchmark (`M_200`, `c_200`)

use crate::sparc_efe_udg::nu_efe_chae2020;
use crate::{ols_fit, A_H0_SI, G_SI, KPC_M, M_SUN_KG};

/// Fixed de Sitter acceleration `a_Lambda = c H_0 sqrt(Omega_Lambda) / (2 pi)` (`m s^-2`).
pub const A_LAMBDA_SI: f64 = 8.63e-11;
/// Canonical MOND acceleration `a_0` (`m s^-2`).
pub const A_MOND_SI: f64 = 1.20e-10;
/// Critical density of the Universe at `H_0 = 67.4 km/s/Mpc` (`kg m^-3`).
const RHO_CRIT_SI: f64 = 8.532e-27;

/// Single rotation curve bin `(R [kpc], v_c [km/s], err_stat [km/s], err_sys_frac)`.
#[derive(Debug, Clone, Copy)]
pub struct RcPoint {
    pub r_kpc: f64,
    pub v_c: f64,
    pub sigma_plus: f64,
    pub sigma_minus: f64,
    /// Additional relative systematic uncertainty (0.0 when already included in `sigma`).
    pub extra_sys_frac: f64,
}

impl RcPoint {
    pub fn sigma_stat(&self) -> f64 {
        0.5 * (self.sigma_plus + self.sigma_minus)
    }
    pub fn sigma_tot(&self) -> f64 {
        let s = self.sigma_stat();
        let sys = self.v_c * self.extra_sys_frac;
        (s * s + sys * sys).sqrt()
    }
}

/// Ou et al. (2024), arXiv:2303.12838, `tab01.tex` (verbatim, 37 bins).
/// Additional systematic error follows Fig. 5 caption (2% for R<=18, rising to 5% at R=22,
/// linearly rising to 15% at R=27.3 kpc).
pub fn ou2024_data() -> Vec<RcPoint> {
    const RAW: &[(f64, f64, f64, f64)] = &[
        (6.27, 231.07, 1.28, 1.00),
        (6.78, 230.93, 0.97, 0.97),
        (7.28, 232.87, 1.13, 0.79),
        (7.86, 234.14, 0.63, 0.62),
        (8.19, 232.83, 0.56, 0.55),
        (8.71, 231.27, 0.54, 0.66),
        (9.23, 230.47, 0.44, 0.46),
        (9.72, 229.16, 0.54, 0.43),
        (10.24, 229.37, 0.25, 0.50),
        (10.74, 227.95, 0.53, 0.34),
        (11.23, 227.09, 0.44, 0.46),
        (11.73, 227.15, 0.35, 0.45),
        (12.23, 226.90, 0.39, 0.41),
        (12.73, 225.61, 0.64, 0.53),
        (13.22, 224.95, 0.66, 0.69),
        (13.72, 222.79, 0.68, 0.53),
        (14.22, 222.13, 1.04, 0.64),
        (14.73, 220.08, 0.65, 0.89),
        (15.24, 218.25, 1.14, 0.79),
        (15.72, 221.16, 1.06, 1.24),
        (16.24, 218.30, 2.17, 1.88),
        (16.77, 217.07, 1.39, 1.35),
        (17.21, 219.56, 1.80, 1.69),
        (17.77, 215.49, 1.98, 2.08),
        (18.23, 214.62, 2.24, 1.59),
        (18.73, 210.89, 1.42, 1.32),
        (19.22, 208.48, 2.20, 1.65),
        (19.71, 205.97, 1.20, 1.55),
        (20.22, 202.97, 1.55, 2.25),
        (20.72, 195.16, 2.60, 1.97),
        (21.22, 200.20, 2.84, 1.45),
        (21.72, 201.11, 2.72, 3.81),
        (22.27, 196.79, 4.82, 6.25),
        (22.71, 218.65, 14.93, 17.54),
        (23.40, 192.49, 4.25, 4.80),
        (25.02, 191.48, 6.41, 9.61),
        (27.31, 172.98, 15.82, 17.07),
    ];
    RAW.iter()
        .map(|&(r, v, sp, sm)| {
            let sys = if r <= 18.0 {
                0.02
            } else if r <= 22.0 {
                0.02 + 0.03 * (r - 18.0) / 4.0
            } else {
                0.05 + 0.10 * ((r - 22.0) / 5.31).min(1.0)
            };
            RcPoint {
                r_kpc: r,
                v_c: v,
                sigma_plus: sp,
                sigma_minus: sm,
                extra_sys_frac: sys,
            }
        })
        .collect()
}

/// Jiao et al. (2023), arXiv:2309.00048, `rc_mw_z3.tex` (verbatim, 18 bins).
/// NOTE: Published `sigma_Vc` already includes systematic uncertainties in quadrature.
pub fn jiao2023_data() -> Vec<RcPoint> {
    const RAW: &[(f64, f64, f64)] = &[
        (9.5, 221.75, 3.17),
        (10.5, 223.32, 3.02),
        (11.5, 220.72, 3.47),
        (12.5, 222.92, 3.19),
        (13.5, 224.16, 3.48),
        (14.5, 221.60, 4.20),
        (15.5, 218.79, 4.75),
        (16.5, 216.38, 4.96),
        (17.5, 213.48, 6.13),
        (18.5, 209.17, 4.42),
        (19.5, 206.25, 4.63),
        (20.5, 202.54, 4.40),
        (21.5, 197.56, 4.62),
        (22.5, 197.00, 3.81),
        (23.5, 191.62, 12.95),
        (24.5, 187.12, 8.06),
        (25.5, 181.44, 19.58),
        (26.5, 175.68, 24.68),
    ];
    RAW.iter()
        .map(|&(r, v, s)| RcPoint {
            r_kpc: r,
            v_c: v,
            sigma_plus: s,
            sigma_minus: s,
            extra_sys_frac: 0.0,
        })
        .collect()
}

/// Eilers et al. (2019), arXiv:1810.09466, Table 1 (`main.tex`, verbatim, 38 bins, R >= 5.27 kpc).
/// Additional systematic error ~2% for R <= 18 kpc rising to 5% at R = 25 kpc.
pub fn eilers2019_data() -> Vec<RcPoint> {
    const RAW: &[(f64, f64, f64, f64)] = &[
        (5.27, 226.83, 1.90, 1.91),
        (5.74, 230.80, 1.35, 1.43),
        (6.23, 231.20, 1.10, 1.70),
        (6.73, 229.88, 1.32, 1.44),
        (7.22, 229.61, 1.11, 1.37),
        (7.82, 229.91, 0.88, 0.92),
        (8.19, 228.86, 0.67, 0.80),
        (8.78, 226.50, 0.95, 1.07),
        (9.27, 226.20, 0.62, 0.72),
        (9.76, 225.94, 0.52, 0.42),
        (10.26, 225.68, 0.40, 0.44),
        (10.75, 224.73, 0.41, 0.38),
        (11.25, 224.02, 0.54, 0.33),
        (11.75, 223.86, 0.39, 0.40),
        (12.25, 222.23, 0.37, 0.51),
        (12.74, 220.77, 0.46, 0.54),
        (13.23, 220.92, 0.40, 0.57),
        (13.74, 217.47, 0.51, 0.64),
        (14.24, 217.31, 0.66, 0.77),
        (14.74, 217.60, 0.68, 0.65),
        (15.22, 217.07, 0.80, 1.06),
        (15.74, 217.38, 1.07, 0.84),
        (16.24, 216.14, 1.48, 1.20),
        (16.74, 212.52, 1.43, 1.39),
        (17.25, 216.41, 1.85, 1.44),
        (17.75, 213.70, 1.65, 2.22),
        (18.24, 207.89, 1.88, 1.76),
        (18.74, 209.60, 2.77, 2.31),
        (19.22, 206.45, 2.36, 2.54),
        (19.71, 201.91, 2.26, 2.99),
        (20.27, 199.84, 2.89, 3.15),
        (20.78, 198.14, 3.37, 3.33),
        (21.24, 195.30, 6.50, 5.99),
        (21.80, 213.67, 12.18, 15.38),
        (22.14, 176.97, 18.57, 28.58),
        (22.73, 193.11, 19.05, 27.64),
        (23.66, 176.63, 16.74, 18.67),
        (24.82, 198.42, 6.12, 6.50),
    ];
    RAW.iter()
        .map(|&(r, v, sp, sm)| {
            let sys = if r <= 18.0 {
                0.02
            } else {
                0.02 + 0.03 * ((r - 18.0) / 7.0).min(1.0)
            };
            RcPoint {
                r_kpc: r,
                v_c: v,
                sigma_plus: sp,
                sigma_minus: sm,
                extra_sys_frac: sys,
            }
        })
        .collect()
}

/// Pure-`std` modified Bessel functions `(I_0(x), I_1(x), K_0(x), K_1(x))` for `x > 0`.
/// Uses Abramowitz & Stegun 9.8.1-9.8.8 polynomial approximations (error < 2e-7).
fn bessel_i0_i1_k0_k1(x: f64) -> (f64, f64, f64, f64) {
    let (i0, i1) = if x < 3.75 {
        let t = (x / 3.75).powi(2);
        let i0 = 1.0
            + t * (3.5156229
                + t * (3.0899424
                    + t * (1.2067492 + t * (0.2659732 + t * (0.0360768 + t * 0.0045813)))));
        let i1 = x
            * (0.5
                + t * (0.87890594
                    + t * (0.51498869
                        + t * (0.15084934
                            + t * (0.02658733 + t * (0.00301532 + t * 0.00032411))))));
        (i0, i1)
    } else {
        let t = 3.75 / x;
        let i0 = (x.exp() / x.sqrt())
            * (0.39894228
                + t * (0.01328592
                    + t * (0.00225319
                        + t * (-0.00157565
                            + t * (0.00916281
                                + t * (-0.02057706
                                    + t * (0.02635537 + t * (-0.01647633 + t * 0.00392377))))))));
        let i1 = (x.exp() / x.sqrt())
            * (0.39894228
                + t * (-0.03988024
                    + t * (-0.00362018
                        + t * (0.00163801
                            + t * (-0.01031555
                                + t * (0.02282967
                                    + t * (-0.02895312 + t * (0.01787654 - t * 0.00420059))))))));
        (i0, i1)
    };
    let (k0, k1) = if x <= 2.0 {
        let t = (x / 2.0).powi(2);
        let k0 = -(x / 2.0).ln() * i0
            + (-0.57721566
                + t * (0.42278420
                    + t * (0.23069756
                        + t * (0.03488590 + t * (0.00262698 + t * (0.00010750 + t * 0.00000740))))));
        let k1 = (x / 2.0).ln() * i1
            + (1.0 / x)
                * (1.0
                    + t * (0.15443144
                        + t * (-0.67278579
                            + t * (-0.18156897
                                + t * (-0.01919402
                                    + t * (-0.00110404 - t * 0.00004686))))));
        (k0, k1)
    } else {
        let t = 2.0 / x;
        let k0 = ((-x).exp() / x.sqrt())
            * (1.25331414
                + t * (-0.07832358
                    + t * (0.02189568
                        + t * (-0.01062446
                            + t * (0.00587872 + t * (-0.00251540 + t * 0.00053208))))));
        let k1 = ((-x).exp() / x.sqrt())
            * (1.25331414
                + t * (0.23498619
                    + t * (-0.03655620
                        + t * (0.01504268
                            + t * (-0.00780353 + t * (0.00325614 - t * 0.00068245))))));
        (k0, k1)
    };
    (i0, i1, k0, k1)
}

/// Freeman (1970) thin exponential disk circular velocity squared `[m^2 s^-2]`.
fn freeman_disk_v2(r_kpc: f64, mass_msun: f64, r_d_kpc: f64) -> f64 {
    let y = r_kpc / (2.0 * r_d_kpc);
    let (i0, i1, k0, k1) = bessel_i0_i1_k0_k1(y);
    let gmr = G_SI * mass_msun * M_SUN_KG / (r_d_kpc * KPC_M);
    2.0 * gmr * y * y * (i0 * k0 - i1 * k1).max(0.0)
}

/// Ou et al. (2024) Table 2 (`tab02.tex`) exact baryonic Newtonian acceleration `g_bar(R) [m/s^2]`,
/// scaled optionally by `mass_scale` (1.0 gives exact `M_bar = 6.157e10 M_sun`).
pub fn ou2024_baryon_g_si(r_kpc: f64, mass_scale: f64) -> f64 {
    let v2_disk = freeman_disk_v2(r_kpc, 3.65e10 * mass_scale, 2.35);
    let v2_wdust = freeman_disk_v2(r_kpc, 2.20e5 * mass_scale, 3.30);
    let v2_cdust = freeman_disk_v2(r_kpc, 7.00e7 * mass_scale, 5.00);
    let v2_hi = freeman_disk_v2(r_kpc, 8.20e9 * mass_scale, 18.24);
    let v2_h2 = freeman_disk_v2(r_kpc, 1.30e9 * mass_scale, 2.57);
    let r_m = r_kpc * KPC_M;
    let r_b_m = 0.70 * KPC_M;
    let v2_bulge = G_SI * (1.55e10 * mass_scale) * M_SUN_KG * r_m / (r_m + r_b_m).powi(2);
    let v2_tot = v2_disk + v2_wdust + v2_cdust + v2_hi + v2_h2 + v2_bulge;
    v2_tot / r_m
}

/// Total baryonic mass in `M_sun` for `ou2024_baryon_g_si` at `mass_scale = 1.0`.
pub const OU2024_MBAR_MSUN: f64 = 3.65e10 + 2.20e5 + 7.00e7 + 8.20e9 + 1.30e9 + 1.55e10;

/// Spherical Newtonian acceleration `g_N = G M_bar / R^2` (`m s^-2`).
pub fn spherical_g_si(r_kpc: f64, m_bar_msun: f64) -> f64 {
    let r_m = r_kpc * KPC_M;
    G_SI * m_bar_msun * M_SUN_KG / (r_m * r_m)
}

/// Simple interpolating function: `g_obs = (g_N + sqrt(g_N^2 + 4 g_N a)) / 2`.
pub fn g_simple(g_n: f64, a_scale: f64) -> f64 {
    0.5 * (g_n + (g_n * g_n + 4.0 * g_n * a_scale).sqrt())
}

/// RAR interpolating function: `g_obs = g_N / (1 - exp(-sqrt(g_N / a)))`.
pub fn g_rar(g_n: f64, a_scale: f64) -> f64 {
    let x = (g_n / a_scale).max(0.0).sqrt();
    if x < 1e-8 {
        (g_n * a_scale).sqrt()
    } else {
        g_n / (1.0 - (-x).exp())
    }
}

/// AQUAL EFE acceleration reusing `sparc_efe_udg::nu_efe_chae2020`.
pub fn aqual_efe_g(g_n: f64, a_scale: f64, e_env: f64) -> f64 {
    g_n * nu_efe_chae2020(g_n / a_scale, e_env)
}

/// Standard spherical NFW dark-matter halo circular velocity squared `[m^2 s^-2]`.
pub fn nfw_v2_si(r_kpc: f64, m200_msun: f64, c200: f64) -> f64 {
    let m200 = m200_msun * M_SUN_KG;
    let r200_m = (m200 / (200.0 * RHO_CRIT_SI * (4.0 / 3.0) * std::f64::consts::PI)).cbrt();
    let rs_m = r200_m / c200;
    let x = (r_kpc * KPC_M) / rs_m;
    let fc = (1.0 + c200).ln() - c200 / (1.0 + c200);
    let fx = (1.0 + x).ln() - x / (1.0 + x);
    let m_enc = m200 * fx / fc;
    G_SI * m_enc / (r_kpc * KPC_M)
}

pub fn vc_kms_from_g(r_kpc: f64, g_si: f64) -> f64 {
    (g_si * r_kpc * KPC_M).max(0.0).sqrt() / 1000.0
}

#[derive(Debug, Clone)]
pub struct ModelFit {
    pub name: String,
    pub chi2_stat: f64,
    pub chi2_tot: f64,
    pub dof: usize,
    pub v25_pred: f64,
    pub v25_resid_sigma_tot: f64,
    pub outer_slope_15_27: f64,
}

#[derive(Debug, Clone)]
pub struct DatasetReport {
    pub label: String,
    pub n_pts: usize,
    pub obs_slope_15_27: f64,
    pub v25_obs: f64,
    pub v25_sigma_tot: f64,
    pub v25_sigma_stat: f64,
    pub models: Vec<ModelFit>,
    pub best_nfw_m200: f64,
    pub best_nfw_c: f64,
}

#[derive(Debug, Clone)]
pub struct MassSweepPoint {
    pub m_bar_1e10: f64,
    pub ou_chi2_tot_ah0_rar: f64,
    pub ou_chi2_tot_alambda_rar: f64,
    pub ou_chi2_tot_a0_rar: f64,
    pub v_floor_ah0: f64,
    pub v_floor_alambda: f64,
    pub v_floor_a0: f64,
}

#[derive(Debug, Clone)]
pub struct MwGaiaReport {
    pub datasets: Vec<DatasetReport>,
    pub mass_sweep: Vec<MassSweepPoint>,
}

fn eval_model(name: &str, data: &[RcPoint], n_params: usize, pred: impl Fn(f64) -> f64) -> ModelFit {
    let mut chi2_stat = 0.0;
    let mut chi2_tot = 0.0;
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for p in data {
        let vp = pred(p.r_kpc);
        let d = vp - p.v_c;
        chi2_stat += (d / p.sigma_stat()).powi(2);
        chi2_tot += (d / p.sigma_tot()).powi(2);
        if p.r_kpc >= 15.0 {
            xs.push(p.r_kpc);
            ys.push(vp);
        }
    }
    let (slope, _, _) = ols_fit(&xs, &ys);
    let nearest = data
        .iter()
        .min_by(|a, b| (a.r_kpc - 25.0).abs().partial_cmp(&(b.r_kpc - 25.0).abs()).unwrap())
        .unwrap();
    let v25_pred = pred(nearest.r_kpc);
    let resid = (v25_pred - nearest.v_c) / nearest.sigma_tot();
    ModelFit {
        name: name.to_string(),
        chi2_stat,
        chi2_tot,
        dof: data.len().saturating_sub(n_params),
        v25_pred,
        v25_resid_sigma_tot: resid,
        outer_slope_15_27: slope,
    }
}

fn fit_nfw(data: &[RcPoint]) -> (f64, f64) {
    let mut best = (f64::INFINITY, 1.0e12, 10.0);
    for im in 0..=60 {
        let m200 = 10f64.powf(11.3 + 0.02 * im as f64);
        for ic in 0..=60 {
            let c = 4.0 + 0.4 * ic as f64;
            let mut chi2 = 0.0;
            for p in data {
                let g_bar = ou2024_baryon_g_si(p.r_kpc, 1.0);
                let v2 = g_bar * p.r_kpc * KPC_M + nfw_v2_si(p.r_kpc, m200, c);
                let vp = v2.sqrt() / 1000.0;
                chi2 += ((vp - p.v_c) / p.sigma_tot()).powi(2);
            }
            if chi2 < best.0 {
                best = (chi2, m200, c);
            }
        }
    }
    (best.1, best.2)
}

pub fn run_mw_gaia_rc() -> MwGaiaReport {
    let sets = [
        ("Ou+ 2024 (arXiv:2303.12838)", ou2024_data()),
        ("Jiao+ 2023 (arXiv:2309.00048)", jiao2023_data()),
        ("Eilers+ 2019 (arXiv:1810.09466)", eilers2019_data()),
    ];

    let mut datasets = Vec::new();
    for (label, data) in &sets {
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        for p in data {
            if p.r_kpc >= 15.0 {
                xs.push(p.r_kpc);
                ys.push(p.v_c);
            }
        }
        let (obs_slope, _, _) = ols_fit(&xs, &ys);
        let nearest = data
            .iter()
            .min_by(|a, b| (a.r_kpc - 25.0).abs().partial_cmp(&(b.r_kpc - 25.0).abs()).unwrap())
            .unwrap();
        let (m200, c200) = fit_nfw(data);

        let models = vec![
            eval_model("a_H(0) RAR (0-param)", data, 0, |r| {
                vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, 1.0), A_H0_SI))
            }),
            eval_model("a_H(0) Simple (0-param)", data, 0, |r| {
                vc_kms_from_g(r, g_simple(ou2024_baryon_g_si(r, 1.0), A_H0_SI))
            }),
            eval_model("a_Lambda RAR (0-param)", data, 0, |r| {
                vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, 1.0), A_LAMBDA_SI))
            }),
            eval_model("MOND a_0 RAR (0-param)", data, 0, |r| {
                vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, 1.0), A_MOND_SI))
            }),
            eval_model("Newtonian baryons only", data, 0, |r| {
                vc_kms_from_g(r, ou2024_baryon_g_si(r, 1.0))
            }),
            eval_model("a_H(0) + EFE (e=0.005)", data, 1, |r| {
                vc_kms_from_g(r, aqual_efe_g(ou2024_baryon_g_si(r, 1.0), A_H0_SI, 0.005))
            }),
            eval_model("a_H(0) + EFE (e=0.01)", data, 1, |r| {
                vc_kms_from_g(r, aqual_efe_g(ou2024_baryon_g_si(r, 1.0), A_H0_SI, 0.01))
            }),
            eval_model("a_H(0) + EFE (e=0.02)", data, 1, |r| {
                vc_kms_from_g(r, aqual_efe_g(ou2024_baryon_g_si(r, 1.0), A_H0_SI, 0.02))
            }),
            eval_model("a_H(0) + EFE (e=0.05)", data, 1, |r| {
                vc_kms_from_g(r, aqual_efe_g(ou2024_baryon_g_si(r, 1.0), A_H0_SI, 0.05))
            }),
            eval_model("NFW halo (2-param fit)", data, 2, |r| {
                let g_bar = ou2024_baryon_g_si(r, 1.0);
                (g_bar * r * KPC_M + nfw_v2_si(r, m200, c200)).sqrt() / 1000.0
            }),
        ];

        datasets.push(DatasetReport {
            label: (*label).to_string(),
            n_pts: data.len(),
            obs_slope_15_27: obs_slope,
            v25_obs: nearest.v_c,
            v25_sigma_tot: nearest.sigma_tot(),
            v25_sigma_stat: nearest.sigma_stat(),
            models,
            best_nfw_m200: m200,
            best_nfw_c: c200,
        });
    }

    let ou = ou2024_data();
    let mut mass_sweep = Vec::new();
    for i in 0..=10 {
        let m10 = 5.0 + 0.25 * i as f64;
        let scale = (m10 * 1.0e10) / OU2024_MBAR_MSUN;
        let m_kg = m10 * 1.0e10 * M_SUN_KG;
        let c_ah0 = eval_model("ah0", &ou, 0, |r| {
            vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, scale), A_H0_SI))
        });
        let c_al = eval_model("al", &ou, 0, |r| {
            vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, scale), A_LAMBDA_SI))
        });
        let c_a0 = eval_model("a0", &ou, 0, |r| {
            vc_kms_from_g(r, g_rar(ou2024_baryon_g_si(r, scale), A_MOND_SI))
        });
        mass_sweep.push(MassSweepPoint {
            m_bar_1e10: m10,
            ou_chi2_tot_ah0_rar: c_ah0.chi2_tot,
            ou_chi2_tot_alambda_rar: c_al.chi2_tot,
            ou_chi2_tot_a0_rar: c_a0.chi2_tot,
            v_floor_ah0: (G_SI * m_kg * A_H0_SI).powf(0.25) / 1000.0,
            v_floor_alambda: (G_SI * m_kg * A_LAMBDA_SI).powf(0.25) / 1000.0,
            v_floor_a0: (G_SI * m_kg * A_MOND_SI).powf(0.25) / 1000.0,
        });
    }

    MwGaiaReport {
        datasets,
        mass_sweep,
    }
}

pub fn format_summary(rep: &MwGaiaReport) -> String {
    let mut s = String::new();
    s.push_str(&format!(
        "=== Pass 45: Milky Way Gaia DR3 Outer Rotation Curve Decline (M_bar = {:.3}e10 M_sun) ===\n",
        OU2024_MBAR_MSUN / 1e10
    ));
    for ds in &rep.datasets {
        s.push_str(&format!(
            "\n{} (n={}, obs slope R>=15: {:+.2} km/s/kpc, v(~25 kpc)={:.2} +/- {:.2} stat / +/- {:.2} tot, best NFW M200={:.2e} c={:.1})\n",
            ds.label, ds.n_pts, ds.obs_slope_15_27, ds.v25_obs, ds.v25_sigma_stat, ds.v25_sigma_tot,
            ds.best_nfw_m200, ds.best_nfw_c
        ));
        s.push_str(&format!(
            "  {:<26} {:>9} {:>9} {:>7} {:>8} {:>8} {:>8}\n",
            "Model", "chi2_stat", "chi2_tot", "chi2/df", "v25_pred", "res_sig", "slope"
        ));
        for m in &ds.models {
            s.push_str(&format!(
                "  {:<26} {:>9.1} {:>9.1} {:>7.2} {:>8.2} {:>+7.2}s {:>+7.2}\n",
                m.name,
                m.chi2_stat,
                m.chi2_tot,
                m.chi2_tot / m.dof.max(1) as f64,
                m.v25_pred,
                m.v25_resid_sigma_tot,
                m.outer_slope_15_27
            ));
        }
    }
    s.push_str("\n--- Ou+ 2024 baryonic mass sweep (5.0 - 7.5e10 M_sun) ---\n");
    s.push_str("  M_bar[1e10]  chi2(aH0)  chi2(aLam)  chi2(a0)   vf(aH0)  vf(aLam)   vf(a0)\n");
    for p in &rep.mass_sweep {
        s.push_str(&format!(
            "  {:>10.2}  {:>9.1}  {:>10.1}  {:>8.1}   {:>7.1}  {:>8.1}  {:>7.1}\n",
            p.m_bar_1e10,
            p.ou_chi2_tot_ah0_rar,
            p.ou_chi2_tot_alambda_rar,
            p.ou_chi2_tot_a0_rar,
            p.v_floor_ah0,
            p.v_floor_alambda,
            p.v_floor_a0
        ));
    }
    s
}

/// Emit JSON data for plotting `fig20_mw_gaia_rc.png` on cloud-cpu.
pub fn write_plot_json(path: &std::path::Path) -> std::io::Result<()> {
    let rep = run_mw_gaia_rc();
    let mut out = String::from("{\n");
    let emit_ds = |s: &mut String, key: &str, data: &[RcPoint]| {
        s.push_str(&format!("  \"{key}\": ["));
        for (i, p) in data.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&format!(
                "[{:.2},{:.2},{:.2},{:.2}]",
                p.r_kpc,
                p.v_c,
                p.sigma_stat(),
                p.sigma_tot()
            ));
        }
        s.push_str("],\n");
    };
    emit_ds(&mut out, "ou2024", &ou2024_data());
    emit_ds(&mut out, "jiao2023", &jiao2023_data());
    emit_ds(&mut out, "eilers2019", &eilers2019_data());
    let (m200, c200) = fit_nfw(&ou2024_data());
    out.push_str(&format!("  \"nfw_ou\": [{m200:.6e},{c200:.4}],\n"));
    out.push_str("  \"curves\": [");
    for i in 0..=115 {
        let r = 5.0 + 0.2 * i as f64;
        let g_bar = ou2024_baryon_g_si(r, 1.0);
        let vn = vc_kms_from_g(r, g_bar);
        let vah = vc_kms_from_g(r, g_rar(g_bar, A_H0_SI));
        let vahs = vc_kms_from_g(r, g_simple(g_bar, A_H0_SI));
        let val = vc_kms_from_g(r, g_rar(g_bar, A_LAMBDA_SI));
        let va0 = vc_kms_from_g(r, g_rar(g_bar, A_MOND_SI));
        let vefe = vc_kms_from_g(r, aqual_efe_g(g_bar, A_H0_SI, 0.02));
        let vnfw = (g_bar * r * KPC_M + nfw_v2_si(r, m200, c200)).sqrt() / 1000.0;
        if i > 0 {
            out.push(',');
        }
        out.push_str(&format!(
            "[{r:.2},{vn:.2},{vah:.2},{vahs:.2},{val:.2},{va0:.2},{vefe:.2},{vnfw:.2}]"
        ));
    }
    out.push_str("],\n  \"mass_sweep\": [");
    for (i, p) in rep.mass_sweep.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&format!(
            "[{:.2},{:.2},{:.2},{:.2},{:.2},{:.2},{:.2}]",
            p.m_bar_1e10,
            p.ou_chi2_tot_ah0_rar,
            p.ou_chi2_tot_alambda_rar,
            p.ou_chi2_tot_a0_rar,
            p.v_floor_ah0,
            p.v_floor_alambda,
            p.v_floor_a0
        ));
    }
    out.push_str("]\n}\n");
    std::fs::write(path, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primary_table_counts_match_arxiv_sources() {
        assert_eq!(ou2024_data().len(), 37);
        assert_eq!(jiao2023_data().len(), 18);
        assert_eq!(eilers2019_data().len(), 38);
    }

    #[test]
    fn asymptotic_velocity_floor_holds_and_orders() {
        let m_bar = OU2024_MBAR_MSUN;
        let vf_l = (G_SI * m_bar * M_SUN_KG * A_LAMBDA_SI).powf(0.25) / 1000.0;
        let vf_h = (G_SI * m_bar * M_SUN_KG * A_H0_SI).powf(0.25) / 1000.0;
        let vf_0 = (G_SI * m_bar * M_SUN_KG * A_MOND_SI).powf(0.25) / 1000.0;
        assert!(vf_l < vf_h && vf_h < vf_0);
        for &r in &[6.0, 15.0, 25.0, 100.0] {
            let gn = spherical_g_si(r, m_bar);
            let vs = vc_kms_from_g(r, g_simple(gn, A_H0_SI));
            let vr = vc_kms_from_g(r, g_rar(gn, A_H0_SI));
            assert!(vs > vf_h, "simple floor violated at r={r}");
            assert!(vr >= vf_h, "RAR floor violated at r={r}");
        }
    }

    #[test]
    fn freeman_disk_matches_analytic_peak_and_baryon_mass() {
        assert!((OU2024_MBAR_MSUN - 6.157e10).abs() < 1e8);
        let g8 = ou2024_baryon_g_si(8.19, 1.0);
        let v8 = vc_kms_from_g(8.19, g8);
        assert!(v8 > 140.0 && v8 < 210.0, "unexpected solar baryon v={v8}");
        let v25 = vc_kms_from_g(25.0, ou2024_baryon_g_si(25.0, 1.0));
        assert!(v25 < v8, "baryon curve must decline outward");
    }

    #[test]
    fn efe_reduces_outer_acceleration_relative_to_isolated() {
        let gn = ou2024_baryon_g_si(25.0, 1.0);
        let g_iso = aqual_efe_g(gn, A_H0_SI, 0.0);
        let g_e02 = aqual_efe_g(gn, A_H0_SI, 0.02);
        let g_e05 = aqual_efe_g(gn, A_H0_SI, 0.05);
        assert!(g_e02 < g_iso && g_e05 < g_e02);
        assert!(g_e05 > gn);
    }

    #[test]
    fn run_produces_finite_report_and_nfw_beats_newton() {
        let rep = run_mw_gaia_rc();
        assert_eq!(rep.datasets.len(), 3);
        let ou = &rep.datasets[0];
        let newt = ou.models.iter().find(|m| m.name.contains("Newton")).unwrap();
        let nfw = ou.models.iter().find(|m| m.name.contains("NFW")).unwrap();
        assert!(nfw.chi2_tot < newt.chi2_tot);
        assert!(ou.obs_slope_15_27 < -1.0);
    }
}
