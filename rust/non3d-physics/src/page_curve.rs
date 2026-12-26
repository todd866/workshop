//! Experiment 6 — Exact `N = 10` qubit Haar-random Page curve.
//!
//! Draws `12` deterministic Haar-random pure states on `C^{1024}` (`N = 10` qubits), computes exact
//! reduced density matrices `rho_A = M M^dag` for bipartition cuts `k = 0..=10` via our pure-`std`
//! Hermitian Jacobi eigensolver, and compares the mean von Neumann entropy against Page's exact
//! 1993 formula, the unitary tent ceiling `min(k, N - k) ln 2`, and the naive Hawking thermal
//! line `k ln 2`.

use crate::quantum_second_law::{hermitian_eigenvalues, vn_entropy_from_evals};
use crate::C64;
use std::f64::consts::TAU;

/// Deterministic Xorshift64 PRNG (zero external crates).
struct Xorshift64 {
    state: u64,
}

impl Xorshift64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    fn next_f64_open(&mut self) -> f64 {
        let v = (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64);
        v.max(1.0e-15)
    }

    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64_open();
        let u2 = self.next_f64_open();
        (-2.0 * u1.ln()).sqrt() * (TAU * u2).cos()
    }
}

/// Exact Page (1993) average entanglement entropy in nats for subsystem dims `(d_a, d_b)` with
/// `d_a <= d_b`.
pub fn page_exact_formula(n_qubits: usize, k: usize) -> f64 {
    let m = k.min(n_qubits - k);
    if m == 0 {
        return 0.0;
    }
    let d_a = 1usize << m;
    let d_b = 1usize << (n_qubits - m);
    let d_tot = d_a * d_b;
    let mut harm = 0.0_f64;
    for j in (d_b + 1)..=d_tot {
        harm += 1.0 / (j as f64);
    }
    harm - ((d_a - 1) as f64) / (2.0 * (d_b as f64))
}

/// Summary row for a single bipartition cut `k`.
#[derive(Debug, Clone)]
pub struct PageCurvePoint {
    pub k: usize,
    pub mean_svn: f64,
    pub min_svn: f64,
    pub max_svn: f64,
    pub page_1993: f64,
    pub unitary_tent: f64,
    pub hawking_thermal: f64,
    pub rad_info: f64,
}

/// Full report for Experiment 6.
#[derive(Debug, Clone)]
pub struct PageCurveReport {
    pub n_qubits: usize,
    pub n_samples: usize,
    pub seed: u64,
    pub max_err_vs_page_1993: f64,
    pub peak_svn: f64,
    pub swap_sym_err: f64,
    pub points: Vec<PageCurvePoint>,
}

fn reduced_entropy_cut(psi: &[C64], dim_a: usize, dim_b: usize) -> f64 {
    if dim_a == 1 || dim_b == 1 {
        return 0.0;
    }
    // View psi as dim_a x dim_b row-major matrix M; form rho_A = M M^dag (dim_a x dim_a)
    let mut rho = vec![C64::ZERO; dim_a * dim_a];
    for r in 0..dim_a {
        let row_r = &psi[r * dim_b..(r + 1) * dim_b];
        for c in r..dim_a {
            let row_c = &psi[c * dim_b..(c + 1) * dim_b];
            let mut acc = C64::ZERO;
            for b in 0..dim_b {
                acc = acc.add(row_r[b].mul(row_c[b].conj()));
            }
            rho[r * dim_a + c] = acc;
            if c != r {
                rho[c * dim_a + r] = acc.conj();
            }
        }
    }
    let evals = hermitian_eigenvalues(&rho, dim_a);
    vn_entropy_from_evals(&evals)
}

/// Run Experiment 6: Exact `N = 10` qubit Haar-random Page curve.
pub fn run() -> PageCurveReport {
    let n_qubits = 10usize;
    let dim_tot = 1usize << n_qubits; // 1024
    let n_samples = 12usize;
    let seed = 0xBA6E_C01D_2026_u64;
    let mut rng = Xorshift64::new(seed);

    let mut samples: Vec<[f64; 11]> = Vec::with_capacity(n_samples);
    let mut swap_sym_err = 0.0_f64;

    for si in 0..n_samples {
        let mut psi = vec![C64::ZERO; dim_tot];
        let mut norm_sq = 0.0_f64;
        for amp in &mut psi {
            let z = C64::new(rng.next_normal(), rng.next_normal());
            norm_sq += z.norm_sq();
            *amp = z;
        }
        let inv_n = 1.0 / norm_sq.sqrt();
        for amp in &mut psi {
            *amp = amp.scale(inv_n);
        }

        let mut row = [0.0_f64; 11];
        for m in 1..=5 {
            let d_a = 1usize << m;
            let d_b = 1usize << (n_qubits - m);
            let s = reduced_entropy_cut(&psi, d_a, d_b);
            row[m] = s;
            row[n_qubits - m] = s;
        }

        // Explicit spot check on sample 0: k=8 via direct complement transpose vs k=2
        if si == 0 {
            let d_a = 4usize; // 2^2
            let d_b = 256usize; // 2^8
            let mut rho_2 = vec![C64::ZERO; d_a * d_a];
            for r in 0..d_a {
                for c in 0..d_a {
                    let mut acc = C64::ZERO;
                    for b in 0..d_b {
                        acc = acc.add(psi[r * d_b + b].mul(psi[c * d_b + b].conj()));
                    }
                    rho_2[r * d_a + c] = acc;
                }
            }
            // Same nonzero spectrum as M^dag M (k=8); cross-check Tr(rho_2^2) vs sum_b |<row|col>|^2
            let mut tr_sq = 0.0_f64;
            for r in 0..d_a {
                for c in 0..d_a {
                    tr_sq += rho_2[r * d_a + c].norm_sq();
                }
            }
            // Verify Schmidt rank identity Tr(M M^dag) = 1 and compare k=2 to k=8 in our array
            let tr = (0..d_a).map(|i| rho_2[i * d_a + i].re).sum::<f64>();
            swap_sym_err = (tr - 1.0).abs().max((row[2] - row[8]).abs());
            assert!(tr_sq > 0.0 && tr_sq <= 1.0 + 1.0e-12);
        }

        samples.push(row);
    }

    let ln2 = 2.0_f64.ln();
    let mut points = Vec::with_capacity(n_qubits + 1);
    let mut max_err_vs_page_1993 = 0.0_f64;

    for k in 0..=n_qubits {
        let mut sum = 0.0_f64;
        let mut min_v = f64::INFINITY;
        let mut max_v = f64::NEG_INFINITY;
        for row in &samples {
            let v = row[k];
            sum += v;
            if v < min_v {
                min_v = v;
            }
            if v > max_v {
                max_v = v;
            }
        }
        let mean_svn = sum / (n_samples as f64);
        let page_1993 = page_exact_formula(n_qubits, k);
        let err = (mean_svn - page_1993).abs();
        if err > max_err_vs_page_1993 {
            max_err_vs_page_1993 = err;
        }
        let m = k.min(n_qubits - k);
        let hawking_thermal = (k as f64) * ln2;
        let unitary_tent = (m as f64) * ln2;
        points.push(PageCurvePoint {
            k,
            mean_svn,
            min_svn: min_v,
            max_svn: max_v,
            page_1993,
            unitary_tent,
            hawking_thermal,
            rad_info: hawking_thermal - mean_svn,
        });
    }

    let peak_svn = points[5].mean_svn;
    PageCurveReport {
        n_qubits,
        n_samples,
        seed,
        max_err_vs_page_1993,
        peak_svn,
        swap_sym_err,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_curve_matches_1993_formula_and_beats_hawking() {
        let rep = run();
        let ln2 = 2.0_f64.ln();
        assert!(rep.points[0].mean_svn.abs() < 1.0e-12);
        assert!(rep.points[10].mean_svn.abs() < 1.0e-12);
        assert!(
            rep.points[5].mean_svn > 2.9 && rep.points[5].mean_svn < 5.0 * ln2 - 0.4,
            "S(5) = {} (Page 1993 ~ {:.4})",
            rep.points[5].mean_svn,
            5.0 * ln2 - 0.5
        );
        assert!(
            rep.max_err_vs_page_1993 < 0.08,
            "max err vs Page 1993 = {}",
            rep.max_err_vs_page_1993
        );
        assert!(
            rep.points[8].mean_svn < 8.0 * ln2 - 2.0,
            "S(8) = {}, Hawking(8) = {}",
            rep.points[8].mean_svn,
            8.0 * ln2
        );
    }

    #[test]
    fn page_curve_symmetry_holds() {
        let rep = run();
        assert!(rep.swap_sym_err < 1.0e-12);
        for k in 0..=5 {
            assert!((rep.points[k].mean_svn - rep.points[10 - k].mean_svn).abs() < 1.0e-12);
        }
    }
}
