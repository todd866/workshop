//! Pass 33: Exact diagonalization of two coupled `λ φ⁴` anharmonic oscillators.
//!
//! Moves beyond the Gaussian Hartree–Fock approximation (Pass 29) by diagonalizing the exact
//! `M² × M²` truncated Fock-space Hamiltonian for
//! `H = ½(p₁² + p₂²) + ½ ω² (x₁² + x₂²) + (g/2)(x₁ - x₂)² + (λ/24)(x₁⁴ + x₂⁴)`.
//! Computes the exact reduced density matrix `ρ₁ = C Cᵀ`, von Neumann entanglement entropy
//! `S_exact`, Schmidt purity `Tr(ρ₁²)`, excess kurtosis `κ₄ = ⟨x₁⁴⟩/(3⟨x₁²⟩²) - 1`,
//! Gaussianized second-moment entropy `S_gauss`, extremality gap `S_gauss - S_exact`, and
//! exact Hartree–Fock entropy `S_hf`.

use crate::{bosonic_entropy, jacobi_eigen, mat_mul, sym_func};

pub const OMEGA: f64 = 1.0;
pub const COUPLING_G: f64 = 1.5;
pub const LOCAL_DIM: usize = 10;
const PAD_EXTRA: usize = 4;

#[derive(Debug, Clone)]
pub struct ExactPhi4Row {
    pub lambda: f64,
    pub e0: f64,
    pub gap: f64,
    pub s_exact: f64,
    pub s_gauss: f64,
    pub s_hf: f64,
    pub ext_gap: f64,
    pub purity: f64,
    pub m2_x: f64,
    pub m2_p: f64,
    pub m4_x: f64,
    pub excess_kurtosis: f64,
}

#[derive(Debug, Clone)]
pub struct ExactPhi4Result {
    pub omega: f64,
    pub coupling_g: f64,
    pub local_dim: usize,
    pub hilbert_dim: usize,
    pub rows: Vec<ExactPhi4Row>,
}

fn slice_head(a: &[f64], n_pad: usize, m: usize) -> Vec<f64> {
    let mut out = vec![0.0; m * m];
    for i in 0..m {
        for j in 0..m {
            out[i * m + j] = a[i * n_pad + j];
        }
    }
    out
}

fn build_local_ops(m: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
    let n_pad = m + PAD_EXTRA;
    let mut x_pad = vec![0.0; n_pad * n_pad];
    for n in 0..(n_pad - 1) {
        let val = (((n + 1) as f64) * 0.5).sqrt();
        x_pad[n * n_pad + (n + 1)] = val;
        x_pad[(n + 1) * n_pad + n] = val;
    }
    let x2_pad = mat_mul(&x_pad, &x_pad, n_pad);
    let x4_pad = mat_mul(&x2_pad, &x2_pad, n_pad);
    let mut p2_pad = vec![0.0; n_pad * n_pad];
    for i in 0..n_pad {
        for j in 0..n_pad {
            let h0 = if i == j { 2.0 * (i as f64 + 0.5) } else { 0.0 };
            p2_pad[i * n_pad + j] = h0 - x2_pad[i * n_pad + j];
        }
    }
    (
        slice_head(&x_pad, n_pad, m),
        slice_head(&x2_pad, n_pad, m),
        slice_head(&x4_pad, n_pad, m),
        slice_head(&p2_pad, n_pad, m),
    )
}

fn solve_2site_hf(lambda: f64) -> f64 {
    let k00 = OMEGA * OMEGA + COUPLING_G;
    let k01 = -COUPLING_G;
    let k0 = [k00, k01, k01, k00];
    let mut x_diag = [0.5_f64; 2];
    for _ in 0..100 {
        let keff = [k0[0] + 0.5 * lambda * x_diag[0], k0[1], k0[2], k0[3] + 0.5 * lambda * x_diag[1]];
        let x_new = sym_func(&keff, 2, |e| 0.5 / e.max(1e-18).sqrt());
        let d = (x_new[0] - x_diag[0]).abs().max((x_new[3] - x_diag[1]).abs());
        x_diag[0] = 0.5 * x_diag[0] + 0.5 * x_new[0];
        x_diag[1] = 0.5 * x_diag[1] + 0.5 * x_new[3];
        if d < 1e-12 {
            break;
        }
    }
    let keff = [k0[0] + 0.5 * lambda * x_diag[0], k0[1], k0[2], k0[3] + 0.5 * lambda * x_diag[1]];
    let x_full = sym_func(&keff, 2, |e| 0.5 / e.max(1e-18).sqrt());
    let p_full = sym_func(&keff, 2, |e| 0.5 * e.max(1e-18).sqrt());
    let nu = (x_full[0] * p_full[0]).max(0.25).sqrt();
    bosonic_entropy((nu - 0.5).max(0.0))
}

fn trace_prod(a: &[f64], b: &[f64], m: usize) -> f64 {
    let mut sum = 0.0;
    for i in 0..m {
        for j in 0..m {
            sum += a[i * m + j] * b[j * m + i];
        }
    }
    sum
}

pub fn solve_exact_phi4(lambda: f64) -> ExactPhi4Row {
    let m = LOCAL_DIM;
    let dim = m * m;
    let (x, x2, x4, p2) = build_local_ops(m);

    // Local 1-site Hamiltonian H_1 = 0.5 * P2 + 0.5 * (ω² + g) * X2 + (λ/24) * X4
    let mut h1 = vec![0.0; m * m];
    let k_diag = 0.5 * (OMEGA * OMEGA + COUPLING_G);
    let c_quart = lambda / 24.0;
    for i in 0..(m * m) {
        h1[i] = 0.5 * p2[i] + k_diag * x2[i] + c_quart * x4[i];
    }

    // Two-site Hamiltonian H = H_1 ⊗ I + I ⊗ H_1 - g (X ⊗ X)
    let mut h = vec![0.0; dim * dim];
    for i1 in 0..m {
        for j1 in 0..m {
            let h1_ij = h1[i1 * m + j1];
            for k in 0..m {
                let r1 = i1 * m + k;
                let c1 = j1 * m + k;
                h[r1 * dim + c1] += h1_ij;
                let r2 = k * m + i1;
                let c2 = k * m + j1;
                h[r2 * dim + c2] += h1_ij;
            }
        }
    }
    for i1 in 0..m {
        for j1 in 0..m {
            let x1 = x[i1 * m + j1];
            if x1 == 0.0 {
                continue;
            }
            for i2 in 0..m {
                for j2 in 0..m {
                    let x2v = x[i2 * m + j2];
                    if x2v == 0.0 {
                        continue;
                    }
                    let r = i1 * m + i2;
                    let c = j1 * m + j2;
                    h[r * dim + c] -= COUPLING_G * x1 * x2v;
                }
            }
        }
    }

    let (evals, evecs) = jacobi_eigen(&h, dim);
    let mut order: Vec<usize> = (0..dim).collect();
    order.sort_by(|&a, &b| evals[a].partial_cmp(&evals[b]).unwrap_or(std::cmp::Ordering::Equal));
    let i0 = order[0];
    let i1 = order[1];
    let e0 = evals[i0];
    let gap = evals[i1] - e0;

    // Ground-state wavefunction C_{i, j}
    let mut cmat = vec![0.0; m * m];
    let mut norm2 = 0.0;
    for i in 0..m {
        for j in 0..m {
            let val = evecs[(i * m + j) * dim + i0];
            cmat[i * m + j] = val;
            norm2 += val * val;
        }
    }
    let inv_norm = 1.0 / norm2.sqrt();
    for v in &mut cmat {
        *v *= inv_norm;
    }

    // Reduced density matrix ρ_1 = C Cᵀ
    let mut rho1 = vec![0.0; m * m];
    for i in 0..m {
        for j in i..m {
            let mut sum = 0.0;
            for k in 0..m {
                sum += cmat[i * m + k] * cmat[j * m + k];
            }
            rho1[i * m + j] = sum;
            rho1[j * m + i] = sum;
        }
    }

    let (peigs, _) = jacobi_eigen(&rho1, m);
    let mut s_exact = 0.0;
    let mut purity = 0.0;
    for &ev in &peigs {
        let p = ev.max(0.0);
        purity += p * p;
        if p > 1e-15 {
            s_exact -= p * p.ln();
        }
    }

    let m2_x = trace_prod(&rho1, &x2, m);
    let m2_p = trace_prod(&rho1, &p2, m);
    let m4_x = trace_prod(&rho1, &x4, m);
    let excess_kurtosis = m4_x / (3.0 * m2_x * m2_x) - 1.0;
    let nu_gauss = (m2_x * m2_p).max(0.25).sqrt();
    let s_gauss = bosonic_entropy((nu_gauss - 0.5).max(0.0));
    let s_hf = solve_2site_hf(lambda);

    ExactPhi4Row {
        lambda,
        e0,
        gap,
        s_exact,
        s_gauss,
        s_hf,
        ext_gap: s_gauss - s_exact,
        purity,
        m2_x,
        m2_p,
        m4_x,
        excess_kurtosis,
    }
}

pub fn run_exact_phi4_experiment() -> ExactPhi4Result {
    let lambdas = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0];
    let rows: Vec<ExactPhi4Row> = std::thread::scope(|s| {
        let hs: Vec<_> = lambdas.iter().map(|&lam| s.spawn(move || solve_exact_phi4(lam))).collect();
        hs.into_iter().map(|h| h.join().expect("exact_phi4 thread")).collect()
    });
    ExactPhi4Result {
        omega: OMEGA,
        coupling_g: COUPLING_G,
        local_dim: LOCAL_DIM,
        hilbert_dim: LOCAL_DIM * LOCAL_DIM,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn free_limit_matches_exact_gaussian_and_zero_kurtosis() {
        let r0 = solve_exact_phi4(0.0);
        assert!(r0.gap > 0.9, "gap={}", r0.gap);
        assert!(r0.purity <= 1.0 + 1e-12);
        assert!((r0.s_exact - r0.s_gauss).abs() < 1e-3, "s_exact={} s_gauss={}", r0.s_exact, r0.s_gauss);
        assert!((r0.s_exact - r0.s_hf).abs() < 1e-3, "s_exact={} s_hf={}", r0.s_exact, r0.s_hf);
        assert!(r0.excess_kurtosis.abs() < 5e-3, "kappa4={}", r0.excess_kurtosis);
    }

    #[test]
    fn interacting_ground_state_is_subgaussian_and_obeys_extremality() {
        let r4 = solve_exact_phi4(4.0);
        let r16 = solve_exact_phi4(16.0);
        assert!(r4.gap > 0.0 && r16.gap > r4.gap);
        assert!(r4.purity <= 1.0 + 1e-12 && r16.purity <= 1.0 + 1e-12);
        assert!(r4.excess_kurtosis < -0.02, "k4={}", r4.excess_kurtosis);
        assert!(r16.excess_kurtosis < r4.excess_kurtosis, "k16={} k4={}", r16.excess_kurtosis, r4.excess_kurtosis);
        assert!(r4.ext_gap >= -1e-9 && r16.ext_gap > r4.ext_gap, "ext4={} ext16={}", r4.ext_gap, r16.ext_gap);
        assert!(r16.s_exact < r4.s_exact);
    }
}
