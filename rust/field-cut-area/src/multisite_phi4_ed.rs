//! Pass 43: Multi-site non-Gaussian interacting `λ φ⁴` periodic-chain cuts (`N = 4, 6`).
//!
//! Moves beyond Pass 33's two-oscillator exact diagonalization to periodic `N = 4` (`d_loc = 5`,
//! `dim = 625`) and `N = 6` (`d_loc = 4`, `dim = 4,096`) chains solved via matrix-free Lanczos
//! with full Gram–Schmidt re-orthogonalization (`‖H ψ - E₀ ψ‖ < 1e-10`).
//!
//! Hamiltonian (`ħ = m = 1`, periodic `x_N ≡ x_0`):
//! `H = Σ_i [ ½ p_i² + ½ ω² x_i² + (g/2)(x_i - x_{i+1})² + (λ/24) x_i⁴ ]`.
//!
//! Computes exact single-site & two-site reduced density matrices `ρ_0`, `ρ_{0,d}`, exact
//! non-Gaussian mutual information `I_exact(0:d)`, exact ground-state covariance Gaussianized
//! upper bounds `S_gauss`, `I_gauss`, self-consistent Hartree–Fock `S_hf`, `I_hf`, and excess
//! kurtosis `κ₄ = ⟨x₀⁴⟩ / (3 ⟨x₀²⟩²) - 1`.

use crate::{gaussian_entropy, jacobi_eigen, mat_mul};
use std::f64::consts::PI;

pub const OMEGA: f64 = 1.0;
pub const COUPLING_G: f64 = 1.0;
pub const LAMBDAS: [f64; 6] = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0];
const PAD_EXTRA: usize = 4;

#[derive(Debug, Clone)]
pub struct MultiSiteRow {
    pub n_sites: usize,
    pub d_loc: usize,
    pub hilbert_dim: usize,
    pub lambda: f64,
    pub e0: f64,
    pub residual: f64,
    pub m_eff_hf: f64,
    pub s1_exact: f64,
    pub s1_gauss: f64,
    pub s1_hf: f64,
    pub s2_adj_exact: f64,
    pub s2_adj_gauss: f64,
    pub s2_adj_hf: f64,
    pub mi_d1_exact: f64,
    pub mi_d1_gauss: f64,
    pub mi_d1_hf: f64,
    pub mi_d2_exact: f64,
    pub mi_d2_gauss: f64,
    pub mi_d2_hf: f64,
    pub mi_d3_exact: Option<f64>,
    pub mi_d3_gauss: Option<f64>,
    pub mi_d3_hf: Option<f64>,
    pub excess_kurtosis: f64,
    pub ext_gap_s1: f64,
}

#[derive(Debug, Clone)]
pub struct MultiSitePhi4Result {
    pub omega: f64,
    pub coupling_g: f64,
    pub rows_n4: Vec<MultiSiteRow>,
    pub rows_n6: Vec<MultiSiteRow>,
    pub max_residual: f64,
}

struct LocalOps {
    d: usize,
    x: Vec<f64>,
    x2: Vec<f64>,
    x4: Vec<f64>,
    p2: Vec<f64>,
    h1: Vec<f64>,
}

fn slice_head(a: &[f64], n_pad: usize, d: usize) -> Vec<f64> {
    let mut out = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            out[i * d + j] = a[i * n_pad + j];
        }
    }
    out
}

fn build_local_ops(d: usize, omega_basis: f64, omega: f64, g: f64, lambda: f64) -> LocalOps {
    let n_pad = d + PAD_EXTRA;
    let mut x_pad = vec![0.0; n_pad * n_pad];
    let mut ip_pad = vec![0.0; n_pad * n_pad]; // i * p (real antisymmetric)
    let sx = (1.0 / (2.0 * omega_basis)).sqrt();
    let sp = (0.5 * omega_basis).sqrt();
    for n in 0..(n_pad - 1) {
        let rt = ((n + 1) as f64).sqrt();
        x_pad[n * n_pad + (n + 1)] = sx * rt;
        x_pad[(n + 1) * n_pad + n] = sx * rt;
        // i*p = i * i * sp * (-a + a^\dagger) = sp * (a - a^\dagger)
        ip_pad[n * n_pad + (n + 1)] = sp * rt;
        ip_pad[(n + 1) * n_pad + n] = -sp * rt;
    }
    let x2_pad = mat_mul(&x_pad, &x_pad, n_pad);
    let x4_pad = mat_mul(&x2_pad, &x2_pad, n_pad);
    let ip2_pad = mat_mul(&ip_pad, &ip_pad, n_pad);
    let p2_pad: Vec<f64> = ip2_pad.iter().map(|v| -v).collect(); // -(i*p)^2 = p^2

    let x = slice_head(&x_pad, n_pad, d);
    let x2 = slice_head(&x2_pad, n_pad, d);
    let x4 = slice_head(&x4_pad, n_pad, d);
    let p2 = slice_head(&p2_pad, n_pad, d);
    let mut h1 = vec![0.0; d * d];
    let quad_coeff = 0.5 * (omega * omega + 2.0 * g);
    let quart_coeff = lambda / 24.0;
    for k in 0..(d * d) {
        h1[k] = 0.5 * p2[k] + quad_coeff * x2[k] + quart_coeff * x4[k];
    }
    // Enforce exact symmetry
    for i in 0..d {
        for j in (i + 1)..d {
            let v = 0.5 * (h1[i * d + j] + h1[j * d + i]);
            h1[i * d + j] = v;
            h1[j * d + i] = v;
        }
    }
    LocalOps { d, x, x2, x4, p2, h1 }
}

/// Self-consistent Hartree–Fock mass and Gaussian covariance matrices for periodic chain.
fn solve_hartree_fock(n: usize, omega: f64, g: f64, lambda: f64) -> (f64, Vec<f64>, Vec<f64>) {
    let mut m_eff2 = omega * omega;
    for _ in 0..200 {
        let mut x2_loc = 0.0;
        for k in 0..n {
            let s = (PI * k as f64 / n as f64).sin();
            let wk = (m_eff2 + 4.0 * g * s * s).sqrt();
            x2_loc += 1.0 / (2.0 * wk);
        }
        x2_loc /= n as f64;
        let next = omega * omega + 0.5 * lambda * x2_loc;
        let diff = (next - m_eff2).abs();
        m_eff2 = 0.5 * m_eff2 + 0.5 * next;
        if diff < 1.0e-13 {
            break;
        }
    }
    let mut cov_x = vec![0.0; n * n];
    let mut cov_p = vec![0.0; n * n];
    for i in 0..n {
        for j in 0..n {
            let dist = ((i as isize - j as isize).rem_euclid(n as isize)) as f64;
            let (mut cx, mut cp) = (0.0, 0.0);
            for k in 0..n {
                let s = (PI * k as f64 / n as f64).sin();
                let wk = (m_eff2 + 4.0 * g * s * s).sqrt();
                let phase = (2.0 * PI * k as f64 * dist / n as f64).cos();
                cx += phase / (2.0 * wk);
                cp += phase * (wk / 2.0);
            }
            cov_x[i * n + j] = cx / n as f64;
            cov_p[i * n + j] = cp / n as f64;
        }
    }
    (m_eff2.sqrt(), cov_x, cov_p)
}

fn matvec(n: usize, ops: &LocalOps, g: f64, strides: &[usize], psi: &[f64], out: &mut [f64]) {
    let d = ops.d;
    let dim = psi.len();
    out.fill(0.0);
    for idx in 0..dim {
        let psi_idx = psi[idx];
        // On-site terms h1_i
        for i in 0..n {
            let si = strides[i];
            let li = (idx / si) % d;
            let base = idx - li * si;
            let row = &ops.h1[li * d..(li + 1) * d];
            for (lj, &hval) in row.iter().enumerate() {
                if hval.abs() > 1.0e-15 {
                    out[base + lj * si] += hval * psi_idx;
                }
            }
        }
        // Nearest-neighbor periodic coupling -g x_i x_{i+1}
        for i in 0..n {
            let j = (i + 1) % n;
            let si = strides[i];
            let sj = strides[j];
            let li = (idx / si) % d;
            let lj = (idx / sj) % d;
            let base = idx - li * si - lj * sj;
            for lni in 0..d {
                let xi = ops.x[li * d + lni];
                if xi.abs() <= 1.0e-15 {
                    continue;
                }
                let coeff = -g * xi;
                let base_i = base + lni * si;
                for lnj in 0..d {
                    let xj = ops.x[lj * d + lnj];
                    if xj.abs() > 1.0e-15 {
                        out[base_i + lnj * sj] += coeff * xj * psi_idx;
                    }
                }
            }
        }
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

fn norm(a: &[f64]) -> f64 {
    dot(a, a).sqrt()
}

/// Matrix-free Lanczos with full Gram–Schmidt re-orthogonalization + outer restart.
fn lanczos_ground_state(n: usize, ops: &LocalOps, g: f64, strides: &[usize], dim: usize) -> (f64, Vec<f64>, f64) {
    let mut v0 = vec![0.0; dim];
    // Strictly positive symmetric initial guess (high overlap with even ground state)
    for (idx, val) in v0.iter_mut().enumerate() {
        let mut s = 0usize;
        for i in 0..n {
            s += (idx / strides[i]) % ops.d;
        }
        *val = if s % 2 == 0 { (-0.35 * s as f64).exp() } else { 0.0 };
    }
    let n0 = norm(&v0);
    for val in &mut v0 {
        *val /= n0;
    }

    let mut e0 = 0.0;
    let mut psi = v0.clone();
    let mut residual = f64::INFINITY;
    let m_steps = 40.min(dim);
    let mut w = vec![0.0; dim];

    for _restart in 0..3 {
        let mut q_vecs: Vec<Vec<f64>> = Vec::with_capacity(m_steps);
        let mut alphas = Vec::with_capacity(m_steps);
        let mut betas = Vec::with_capacity(m_steps);
        q_vecs.push(psi.clone());

        let mut actual_m = 0usize;
        for k in 0..m_steps {
            actual_m = k + 1;
            matvec(n, ops, g, strides, &q_vecs[k], &mut w);
            let alpha = dot(&q_vecs[k], &w);
            alphas.push(alpha);
            if k > 0 {
                let b_prev = betas[k - 1];
                for i in 0..dim {
                    w[i] -= alpha * q_vecs[k][i] + b_prev * q_vecs[k - 1][i];
                }
            } else {
                for i in 0..dim {
                    w[i] -= alpha * q_vecs[k][i];
                }
            }
            // Full re-orthogonalization (twice for machine precision)
            for _ in 0..2 {
                for q in &q_vecs {
                    let proj = dot(q, &w);
                    for i in 0..dim {
                        w[i] -= proj * q[i];
                    }
                }
            }
            let beta = norm(&w);
            if beta < 1.0e-12 || k + 1 == m_steps {
                break;
            }
            betas.push(beta);
            let q_next: Vec<f64> = w.iter().map(|v| v / beta).collect();
            q_vecs.push(q_next);
        }

        // Diagonalize tridiagonal matrix T
        let mut t_mat = vec![0.0; actual_m * actual_m];
        for i in 0..actual_m {
            t_mat[i * actual_m + i] = alphas[i];
            if i + 1 < actual_m && i < betas.len() {
                t_mat[i * actual_m + (i + 1)] = betas[i];
                t_mat[(i + 1) * actual_m + i] = betas[i];
            }
        }
        let (evals, evecs) = jacobi_eigen(&t_mat, actual_m);
        let (min_idx, &min_val) = evals
            .iter()
            .enumerate()
            .min_by(|a, b| a.1.partial_cmp(b.1).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap();
        e0 = min_val;
        psi.fill(0.0);
        for k in 0..actual_m {
            let ck = evecs[k * actual_m + min_idx];
            for i in 0..dim {
                psi[i] += ck * q_vecs[k][i];
            }
        }
        let np = norm(&psi);
        for v in &mut psi {
            *v /= np;
        }
        matvec(n, ops, g, strides, &psi, &mut w);
        let mut r2 = 0.0;
        for i in 0..dim {
            let d = w[i] - e0 * psi[i];
            r2 += d * d;
        }
        residual = r2.sqrt();
        if residual < 1.0e-10 {
            break;
        }
    }
    (e0, psi, residual)
}

fn entropy_from_rdm(rdm: &[f64], m: usize) -> f64 {
    let (evals, _) = jacobi_eigen(rdm, m);
    let mut s = 0.0;
    for &p in &evals {
        if p > 1.0e-15 {
            s -= p * p.ln();
        }
    }
    s
}

fn rdm_1site(d: usize, strides: &[usize], site: usize, psi: &[f64]) -> Vec<f64> {
    let mut rho = vec![0.0; d * d];
    let si = strides[site];
    for idx in 0..psi.len() {
        let li = (idx / si) % d;
        let base = idx - li * si;
        let p = psi[idx];
        for lj in 0..d {
            rho[li * d + lj] += p * psi[base + lj * si];
        }
    }
    rho
}

fn rdm_2site(d: usize, strides: &[usize], a: usize, b: usize, psi: &[f64]) -> Vec<f64> {
    let m = d * d;
    let mut rho = vec![0.0; m * m];
    let sa = strides[a];
    let sb = strides[b];
    for idx in 0..psi.len() {
        let ia = (idx / sa) % d;
        let ib = (idx / sb) % d;
        let row = ia * d + ib;
        let base = idx - ia * sa - ib * sb;
        let p = psi[idx];
        for ja in 0..d {
            let base_a = base + ja * sa;
            for jb in 0..d {
                let col = ja * d + jb;
                rho[row * m + col] += p * psi[base_a + jb * sb];
            }
        }
    }
    rho
}

fn expect_1site(d: usize, strides: &[usize], site: usize, op: &[f64], psi: &[f64]) -> f64 {
    let si = strides[site];
    let mut acc = 0.0;
    for idx in 0..psi.len() {
        let li = (idx / si) % d;
        let base = idx - li * si;
        let p = psi[idx];
        for lj in 0..d {
            let v = op[li * d + lj];
            if v.abs() > 1.0e-15 {
                acc += p * v * psi[base + lj * si];
            }
        }
    }
    acc
}

fn expect_2site_xx(d: usize, strides: &[usize], a: usize, b: usize, x: &[f64], psi: &[f64]) -> f64 {
    let sa = strides[a];
    let sb = strides[b];
    let mut acc = 0.0;
    for idx in 0..psi.len() {
        let ia = (idx / sa) % d;
        let ib = (idx / sb) % d;
        let base = idx - ia * sa - ib * sb;
        let p = psi[idx];
        for ja in 0..d {
            let xa = x[ia * d + ja];
            if xa.abs() <= 1.0e-15 {
                continue;
            }
            let base_a = base + ja * sa;
            for jb in 0..d {
                let xb = x[ib * d + jb];
                if xb.abs() > 1.0e-15 {
                    acc += p * xa * xb * psi[base_a + jb * sb];
                }
            }
        }
    }
    acc
}

fn sub_cov_2(cov: &[f64], n: usize, a: usize, b: usize) -> [f64; 4] {
    [cov[a * n + a], cov[a * n + b], cov[b * n + a], cov[b * n + b]]
}

fn run_chain(n: usize, d_loc: usize) -> Vec<MultiSiteRow> {
    let mut strides = vec![1usize; n];
    for i in (0..(n - 1)).rev() {
        strides[i] = strides[i + 1] * d_loc;
    }
    let dim = d_loc.pow(n as u32);
    let mut rows = Vec::with_capacity(LAMBDAS.len());

    for &lam in &LAMBDAS {
        let (m_eff_hf, cx_hf, cp_hf) = solve_hartree_fock(n, OMEGA, COUPLING_G, lam);
        let omega_basis = (m_eff_hf * m_eff_hf + 2.0 * COUPLING_G).sqrt();
        let ops = build_local_ops(d_loc, omega_basis, OMEGA, COUPLING_G, lam);
        let (e0, psi, residual) = lanczos_ground_state(n, &ops, COUPLING_G, &strides, dim);

        // Exact reduced density matrices and entropies (translation invariance => site 0)
        let rho0 = rdm_1site(d_loc, &strides, 0, &psi);
        let s1_exact = entropy_from_rdm(&rho0, d_loc);
        let rho01 = rdm_2site(d_loc, &strides, 0, 1, &psi);
        let s2_d1_exact = entropy_from_rdm(&rho01, d_loc * d_loc);
        let rho02 = rdm_2site(d_loc, &strides, 0, 2, &psi);
        let s2_d2_exact = entropy_from_rdm(&rho02, d_loc * d_loc);
        let mi_d1_exact = (2.0 * s1_exact - s2_d1_exact).max(0.0);
        let mi_d2_exact = (2.0 * s1_exact - s2_d2_exact).max(0.0);
        let mi_d3_exact = if n >= 6 {
            let rho03 = rdm_2site(d_loc, &strides, 0, 3, &psi);
            let s2_d3 = entropy_from_rdm(&rho03, d_loc * d_loc);
            Some((2.0 * s1_exact - s2_d3).max(0.0))
        } else {
            None
        };

        // Exact second and fourth moments (and exact position covariance; momentum covariance uses HF baseline for off-diag p_i p_j? No: compute exact p_0^2!)
        let m2_x = expect_1site(d_loc, &strides, 0, &ops.x2, &psi);
        let m2_p = expect_1site(d_loc, &strides, 0, &ops.p2, &psi);
        let m4_x = expect_1site(d_loc, &strides, 0, &ops.x4, &psi);
        let excess_kurtosis = m4_x / (3.0 * m2_x * m2_x) - 1.0;

        // Exact translation-invariant position covariance X_{0,d}
        let mut x_corr = vec![0.0; n];
        x_corr[0] = m2_x;
        for dist in 1..=(n / 2) {
            let v = expect_2site_xx(d_loc, &strides, 0, dist, &ops.x, &psi);
            x_corr[dist] = v;
            x_corr[n - dist] = v;
        }
        // Build exact p-covariance via real antisymmetric operator i*p: ⟨p_a p_b⟩ = -⟨(ip_a)(ip_b)⟩
        let n_pad = d_loc + PAD_EXTRA;
        let mut ip_pad = vec![0.0; n_pad * n_pad];
        let sp = (0.5 * omega_basis).sqrt();
        for k in 0..(n_pad - 1) {
            let rt = ((k + 1) as f64).sqrt();
            ip_pad[k * n_pad + (k + 1)] = sp * rt;
            ip_pad[(k + 1) * n_pad + k] = -sp * rt;
        }
        let ip = slice_head(&ip_pad, n_pad, d_loc);
        let mut p_corr = vec![0.0; n];
        p_corr[0] = m2_p;
        for dist in 1..=(n / 2) {
            let v = -expect_2site_xx(d_loc, &strides, 0, dist, &ip, &psi);
            p_corr[dist] = v;
            p_corr[n - dist] = v;
        }

        let (s1_gauss, _) = gaussian_entropy(&[m2_x], &[m2_p], 1);
        let g_pair = |dist: usize| -> (f64, f64) {
            let xa = [m2_x, x_corr[dist], x_corr[dist], m2_x];
            let pa = [m2_p, p_corr[dist], p_corr[dist], m2_p];
            let (s2, _) = gaussian_entropy(&xa, &pa, 2);
            (s2, (2.0 * s1_gauss - s2).max(0.0))
        };
        let (s2_adj_gauss, mi_d1_gauss) = g_pair(1);
        let (_, mi_d2_gauss) = g_pair(2);
        let mi_d3_gauss = if n >= 6 { Some(g_pair(3).1) } else { None };

        // Hartree–Fock Gaussian reference
        let (s1_hf, _) = gaussian_entropy(&[cx_hf[0]], &[cp_hf[0]], 1);
        let hf_pair = |dist: usize| -> (f64, f64) {
            let xa = sub_cov_2(&cx_hf, n, 0, dist);
            let pa = sub_cov_2(&cp_hf, n, 0, dist);
            let (s2, _) = gaussian_entropy(&xa, &pa, 2);
            (s2, (2.0 * s1_hf - s2).max(0.0))
        };
        let (s2_adj_hf, mi_d1_hf) = hf_pair(1);
        let (_, mi_d2_hf) = hf_pair(2);
        let mi_d3_hf = if n >= 6 { Some(hf_pair(3).1) } else { None };

        rows.push(MultiSiteRow {
            n_sites: n,
            d_loc,
            hilbert_dim: dim,
            lambda: lam,
            e0,
            residual,
            m_eff_hf,
            s1_exact,
            s1_gauss,
            s1_hf,
            s2_adj_exact: s2_d1_exact,
            s2_adj_gauss,
            s2_adj_hf,
            mi_d1_exact,
            mi_d1_gauss,
            mi_d1_hf,
            mi_d2_exact,
            mi_d2_gauss,
            mi_d2_hf,
            mi_d3_exact,
            mi_d3_gauss,
            mi_d3_hf,
            excess_kurtosis,
            ext_gap_s1: s1_gauss - s1_exact,
        });
    }
    rows
}

pub fn run_multisite_phi4_experiment() -> MultiSitePhi4Result {
    let rows_n4 = run_chain(4, 5); // dim = 625
    let rows_n6 = run_chain(6, 5); // dim = 15,625 (includes |4> needed for x^4|0>!)
    let max_residual = rows_n4
        .iter()
        .chain(rows_n6.iter())
        .map(|r| r.residual)
        .fold(0.0_f64, f64::max);
    MultiSitePhi4Result {
        omega: OMEGA,
        coupling_g: COUPLING_G,
        rows_n4,
        rows_n6,
        max_residual,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lanczos_converges_and_matches_free_gaussian_limit() {
        let rows = run_chain(4, 5);
        for r in &rows {
            assert!(r.residual < 1.0e-8, "lam={} res={}", r.lambda, r.residual);
        }
        let r0 = &rows[0];
        assert!(r0.excess_kurtosis.abs() < 5.0e-3, "k4={}", r0.excess_kurtosis);
        assert!((r0.s1_exact - r0.s1_gauss).abs() < 5.0e-3);
        assert!((r0.s1_exact - r0.s1_hf).abs() < 5.0e-3);
    }

    #[test]
    fn interacting_n4_obeys_extremality_and_negative_kurtosis() {
        let rows = run_chain(4, 5);
        for r in rows.iter().skip(1) {
            assert!(r.excess_kurtosis < -0.002, "lam={} k4={}", r.lambda, r.excess_kurtosis);
            assert!(
                r.s1_exact <= r.s1_gauss + 1.0e-6,
                "lam={}: exact={} > gauss={}",
                r.lambda,
                r.s1_exact,
                r.s1_gauss
            );
            assert!(r.ext_gap_s1 >= -1.0e-6);
            assert!(r.mi_d1_exact > r.mi_d2_exact && r.mi_d2_exact > 0.0);
        }
    }

    #[test]
    fn n6_chain_converges_and_decays_spatially() {
        let rows = run_chain(6, 5);
        assert_eq!(rows.len(), LAMBDAS.len());
        for r in &rows {
            assert!(r.residual < 1.0e-8, "N=6 lam={} res={}", r.lambda, r.residual);
            let mi3 = r.mi_d3_exact.expect("d=3 present on N=6");
            assert!(
                r.mi_d1_exact > r.mi_d2_exact && r.mi_d2_exact >= mi3 && mi3 >= 0.0,
                "lam={}: mi1={} mi2={} mi3={}",
                r.lambda,
                r.mi_d1_exact,
                r.mi_d2_exact,
                mi3
            );
        }
        assert!(rows.last().unwrap().excess_kurtosis < -0.02);
    }

    #[test]
    fn free_n6_matches_exact_normal_mode_energy() {
        let mut e_exact = 0.0;
        for k in 0..6 {
            let s = (PI * k as f64 / 6.0).sin();
            e_exact += 0.5 * (OMEGA * OMEGA + 4.0 * COUPLING_G * s * s).sqrt();
        }
        let rows = run_chain(6, 5);
        let rel = (rows[0].e0 - e_exact).abs() / e_exact;
        assert!(rel < 1.0e-3, "E0={} exact={}", rows[0].e0, e_exact);
    }
}
