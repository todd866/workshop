//! 3+1D continuum spherical-shell mutual information & physical thermal relative entropy (Pass 26).
//!
//! Refines radial lattice resolution `N_r ∈ {16, 24, 32, 40}` at fixed physical mass
//! `m_phys = 0.25`, fixed physical temperature `T_phys = 4.0`, and fixed physical regions
//! on `[0, 1]`:
//!   - inner ball `A = [0, 0.25)` (`0 .. N_r/4`)
//!   - buffer `[0.25, 0.375)` (`N_r/4 .. 3*N_r/8`)
//!   - outer shell `B = [0.375, 0.625)` (`3*N_r/8 .. 5*N_r/8`)
//!
//! Demonstrates that bare `S_{3D}(A)` grows quadratically (`~ (R/a)²`), whereas
//! `I_{3D}(A : B)` and `D_{3D}(ρ_{T_phys} ‖ ρ_vac)` remain UV-finite.

use crate::srednicki_sphere::build_kl;
use crate::uv_continuum_limit::submatrix_indices;
use crate::{bosonic_entropy, gaussian_entropy, jacobi_eigen, mat_mul, sym_func};

pub const M_PHYS: f64 = 0.25;
pub const T_PHYS: f64 = 4.0;

#[derive(Debug, Clone)]
pub struct Continuum3DPoint {
    pub n_r: usize,
    pub l_max: usize,
    pub s_a: f64,
    pub s_b: f64,
    pub s_ab: f64,
    pub mutual_info_3d: f64,
    pub rel_entropy_3d: f64,
}

#[derive(Debug, Clone)]
pub struct Continuum3DResult {
    pub m_phys: f64,
    pub t_phys: f64,
    pub sa_ratio_max_to_min: f64,
    pub mi_drift_24_to_40_pct: f64,
    pub rel_ent_drift_24_to_40_pct: f64,
    pub points: Vec<Continuum3DPoint>,
}

/// Transpose an `m × m` row-major matrix.
fn transpose(a: &[f64], m: usize) -> Vec<f64> {
    let mut out = vec![0.0; m * m];
    for i in 0..m {
        for j in 0..m {
            out[j * m + i] = a[i * m + j];
        }
    }
    out
}

/// Build symmetric matrices `V diag(f(λ_k)) V^T` using precomputed eigendecomposition `(evals, v)`.
fn apply_spec(evals: &[f64], v: &[f64], n: usize, f: impl Fn(f64) -> f64) -> Vec<f64> {
    let mut out = vec![0.0; n * n];
    for k in 0..n {
        let fk = f(evals[k]);
        for i in 0..n {
            let vik = v[i * n + k] * fk;
            for j in i..n {
                out[i * n + j] += vik * v[j * n + k];
            }
        }
    }
    for i in 0..n {
        for j in 0..i {
            out[i * n + j] = out[j * n + i];
        }
    }
    out
}

/// Exact Gaussian relative entropy `D(ρ_th ‖ ρ_vac) = Δ⟨K_vac⟩ - ΔS` for block-diagonal `(X, P)`.
pub(crate) fn gaussian_rel_entropy_block_diag(
    x_vac: &[f64],
    p_vac: &[f64],
    x_th: &[f64],
    p_th: &[f64],
    m: usize,
) -> f64 {
    let (s_vac, _) = gaussian_entropy(x_vac, p_vac, m);
    let (s_th, _) = gaussian_entropy(x_th, p_th, m);

    let x_half = sym_func(x_vac, m, |e| e.max(1e-18).sqrt());
    let x_mhalf = sym_func(x_vac, m, |e| 1.0 / e.max(1e-18).sqrt());
    let tmp = mat_mul(&x_half, p_vac, m);
    let mut sym = mat_mul(&tmp, &x_half, m);
    for i in 0..m {
        for j in 0..i {
            let avg = 0.5 * (sym[i * m + j] + sym[j * m + i]);
            sym[i * m + j] = avg;
            sym[j * m + i] = avg;
        }
    }
    let (evals, u) = jacobi_eigen(&sym, m);
    let ut = transpose(&u, m);

    // S = X_vac^{1/2} U diag(ν^{-1/2}); S^{-1} = diag(ν^{1/2}) U^T X_vac^{-1/2}
    let xu = mat_mul(&x_half, &u, m);
    let mut s_mat = vec![0.0; m * m];
    let mut s_inv = vec![0.0; m * m];
    let ut_xm = mat_mul(&ut, &x_mhalf, m);
    let mut nus = vec![0.0; m];
    for k in 0..m {
        let nu = evals[k].max(0.25).sqrt();
        nus[k] = nu;
        let inv_sqrt_nu = 1.0 / nu.sqrt();
        let sqrt_nu = nu.sqrt();
        for i in 0..m {
            s_mat[i * m + k] = xu[i * m + k] * inv_sqrt_nu;
            s_inv[k * m + i] = sqrt_nu * ut_xm[k * m + i];
        }
    }
    let st = transpose(&s_mat, m);
    let s_inv_t = transpose(&s_inv, m);

    let x_th_diag_m = mat_mul(&mat_mul(&s_inv, x_th, m), &s_inv_t, m);
    let p_th_diag_m = mat_mul(&mat_mul(&st, p_th, m), &s_mat, m);

    let mut delta_k = 0.0_f64;
    for k in 0..m {
        let nv = (nus[k] - 0.5).max(1e-15);
        let beta = ((nv + 1.0) / nv).ln();
        // Clamp extremely cold vacuum modes where Δ(X+P) ~ 0 to avoid Inf * 0
        if beta > 34.0 {
            continue;
        }
        let d_qp = 0.5 * (x_th_diag_m[k * m + k] + p_th_diag_m[k * m + k] - 2.0 * nus[k]);
        delta_k += beta * d_qp;
    }

    let _ = bosonic_entropy(0.0); // keep import used cleanly if needed
    (delta_k - (s_th - s_vac)).max(0.0)
}

pub fn eval_resolution(n: usize, l_max: usize) -> Continuum3DPoint {
    let mu_lat = M_PHYS / (n as f64);
    let t_lat = T_PHYS / (n as f64);

    let a_end = n / 4;
    let b_start = (3 * n) / 8;
    let b_end = (5 * n) / 8;
    let idx_a: Vec<usize> = (0..a_end).collect();
    let idx_b: Vec<usize> = (b_start..b_end).collect();
    let mut idx_ab = idx_a.clone();
    idx_ab.extend_from_slice(&idx_b);

    let mut s_a_tot = 0.0_f64;
    let mut s_b_tot = 0.0_f64;
    let mut s_ab_tot = 0.0_f64;
    let mut mi_tot = 0.0_f64;
    let mut rel_tot = 0.0_f64;

    for l in 0..=l_max {
        let mult = (2 * l + 1) as f64;
        let kl = build_kl(n, l, mu_lat);
        let (evals, v) = jacobi_eigen(&kl, n);

        let x_vac = apply_spec(&evals, &v, n, |e| 0.5 / e.max(1e-18).sqrt());
        let p_vac = apply_spec(&evals, &v, n, |e| 0.5 * e.max(1e-18).sqrt());

        let xa = submatrix_indices(&x_vac, n, &idx_a);
        let pa = submatrix_indices(&p_vac, n, &idx_a);
        let xb = submatrix_indices(&x_vac, n, &idx_b);
        let pb = submatrix_indices(&p_vac, n, &idx_b);
        let xab = submatrix_indices(&x_vac, n, &idx_ab);
        let pab = submatrix_indices(&p_vac, n, &idx_ab);

        let (sa, _) = gaussian_entropy(&xa, &pa, idx_a.len());
        let (sb, _) = gaussian_entropy(&xb, &pb, idx_b.len());
        let (sab, _) = gaussian_entropy(&xab, &pab, idx_ab.len());
        let mi_l = sa + sb - sab;
        assert!(mi_l >= -1e-7, "unexpected negative I_l={} at n={}, l={}", mi_l, n, l);

        // Thermal state at fixed physical temperature T_phys (T_lat = T_phys / N_r)
        let max_th_factor = evals
            .iter()
            .map(|&e| {
                let w = e.max(1e-18).sqrt();
                let u = w / t_lat;
                if u > 40.0 {
                    0.0
                } else {
                    2.0 / (u.exp() - 1.0)
                }
            })
            .fold(0.0_f64, f64::max);

        let rel_l = if max_th_factor > 1e-14 {
            let x_th = apply_spec(&evals, &v, n, |e| {
                let w = e.max(1e-18).sqrt();
                let u = w / t_lat;
                let coth = if u > 40.0 { 1.0 } else { 1.0 + 2.0 / (u.exp() - 1.0) };
                0.5 * coth / w
            });
            let p_th = apply_spec(&evals, &v, n, |e| {
                let w = e.max(1e-18).sqrt();
                let u = w / t_lat;
                let coth = if u > 40.0 { 1.0 } else { 1.0 + 2.0 / (u.exp() - 1.0) };
                0.5 * coth * w
            });
            let xa_th = submatrix_indices(&x_th, n, &idx_a);
            let pa_th = submatrix_indices(&p_th, n, &idx_a);
            gaussian_rel_entropy_block_diag(&xa, &pa, &xa_th, &pa_th, idx_a.len())
        } else {
            0.0
        };

        s_a_tot += mult * sa;
        s_b_tot += mult * sb;
        s_ab_tot += mult * sab;
        mi_tot += mult * mi_l.max(0.0);
        rel_tot += mult * rel_l;
    }

    Continuum3DPoint {
        n_r: n,
        l_max,
        s_a: s_a_tot,
        s_b: s_b_tot,
        s_ab: s_ab_tot,
        mutual_info_3d: mi_tot,
        rel_entropy_3d: rel_tot,
    }
}

pub fn run_3d_continuum_experiment() -> Continuum3DResult {
    let configs = [(16usize, 48usize), (24, 72), (32, 96), (40, 120)];
    let points: Vec<Continuum3DPoint> = std::thread::scope(|s| {
        let handles: Vec<_> = configs
            .iter()
            .map(|&(n, lm)| s.spawn(move || eval_resolution(n, lm)))
            .collect();
        handles.into_iter().map(|h| h.join().expect("3d cut thread")).collect()
    });

    let sa_ratio_max_to_min = points.last().unwrap().s_a / points[0].s_a.max(1e-12);
    let mi_24 = points[1].mutual_info_3d;
    let mi_40 = points.last().unwrap().mutual_info_3d;
    let mi_drift_24_to_40_pct = ((mi_40 - mi_24).abs() / mi_40.max(1e-12)) * 100.0;
    let d_24 = points[1].rel_entropy_3d;
    let d_40 = points.last().unwrap().rel_entropy_3d;
    let rel_ent_drift_24_to_40_pct = ((d_40 - d_24).abs() / d_40.max(1e-12)) * 100.0;

    Continuum3DResult {
        m_phys: M_PHYS,
        t_phys: T_PHYS,
        sa_ratio_max_to_min,
        mi_drift_24_to_40_pct,
        rel_ent_drift_24_to_40_pct,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bare_3d_entropy_grows_quadratically_while_mutual_info_stabilizes() {
        let p16 = eval_resolution(16, 32);
        let p24 = eval_resolution(24, 48);
        assert!(
            p24.s_a > 1.8 * p16.s_a,
            "expected near-quadratic S_3D growth, got {} -> {}",
            p16.s_a,
            p24.s_a
        );
        assert!(p16.mutual_info_3d > 0.0 && p24.mutual_info_3d > 0.0);
        let mi_ratio = p24.mutual_info_3d / p16.mutual_info_3d;
        assert!(
            mi_ratio < 1.35,
            "expected I_3D to grow much slower than S_3D, got ratio {}",
            mi_ratio
        );
    }

    #[test]
    fn thermal_3d_relative_entropy_positive_and_uv_bounded() {
        let p16 = eval_resolution(16, 32);
        let p24 = eval_resolution(24, 48);
        assert!(p16.rel_entropy_3d > 0.0 && p24.rel_entropy_3d > 0.0);
        let d_ratio = p24.rel_entropy_3d / p16.rel_entropy_3d;
        let s_ratio = p24.s_a / p16.s_a;
        assert!(
            d_ratio < s_ratio,
            "expected D_3D ratio ({}) < bare S_3D ratio ({})",
            d_ratio,
            s_ratio
        );
    }
}
