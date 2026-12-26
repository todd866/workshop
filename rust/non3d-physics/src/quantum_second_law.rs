//! Experiment 5 — Quantum second law under unitary partial-SWAP coupling and dephasing.
//!
//! Tests the exact Reeb-Wolf entropy balance identity across `25` `(c, theta, beta)` points,
//! tracks the coherence-to-Shannon dephasing curve (`20` points), and evaluates the finite-time
//! dissipation tail `Q(tau) = Q_min + kappa / tau`.

use crate::C64;

/// Single point from the 25-point Reeb-Wolf partial-SWAP sweep.
#[derive(Debug, Clone)]
pub struct ReebWolfPoint {
    pub coherence: f64,
    pub theta: f64,
    pub beta: f64,
    pub delta_s_sys: f64,
    pub heat_bath: f64,
    pub mutual_info: f64,
    pub rel_ent_bath: f64,
    pub identity_err: f64,
    pub clausius_lhs: f64,
}

/// Single point along the qubit coherence-dephasing curve (`c` from `c_max` down to `0`).
#[derive(Debug, Clone)]
pub struct DephasingPoint {
    pub dephase_frac: f64,
    pub coherence: f64,
    pub purity: f64,
    pub vn_entropy: f64,
}

/// Single point along the finite-time protocol dissipation curve.
#[derive(Debug, Clone)]
pub struct FiniteTimePoint {
    pub tau: f64,
    pub heat: f64,
}

/// Full report for Experiment 5.
#[derive(Debug, Clone)]
pub struct QuantumSecondLawReport {
    pub pop_p: f64,
    pub c_max: f64,
    pub shannon_limit: f64,
    pub q_min_floor: f64,
    pub kappa: f64,
    pub unitarity_err: f64,
    pub sweep_count: usize,
    pub max_reeb_wolf_err: f64,
    pub min_clausius_lhs: f64,
    pub sweep: Vec<ReebWolfPoint>,
    pub dephasing: Vec<DephasingPoint>,
    pub finite_time: Vec<FiniteTimePoint>,
}

/// Pure-`std` real symmetric Jacobi eigensolver returning sorted eigenvalues (ascending).
pub fn symmetric_eigenvalues(a_in: &[f64], dim: usize) -> Vec<f64> {
    let mut a = a_in.to_vec();
    let max_sweeps = 60usize;
    let tol = 1.0e-14_f64;

    for _ in 0..max_sweeps {
        let mut max_off = 0.0_f64;
        for p in 0..dim {
            for q in (p + 1)..dim {
                let v = a[p * dim + q].abs();
                if v > max_off {
                    max_off = v;
                }
            }
        }
        if max_off <= tol {
            break;
        }
        for p in 0..dim {
            for q in (p + 1)..dim {
                let apq = a[p * dim + q];
                if apq.abs() <= tol * 0.1 {
                    continue;
                }
                let app = a[p * dim + p];
                let aqq = a[q * dim + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                a[p * dim + p] = app - t * apq;
                a[q * dim + q] = aqq + t * apq;
                a[p * dim + q] = 0.0;
                a[q * dim + p] = 0.0;

                for r in 0..dim {
                    if r == p || r == q {
                        continue;
                    }
                    let arp = a[r * dim + p];
                    let arq = a[r * dim + q];
                    let new_rp = c * arp - s * arq;
                    let new_rq = s * arp + c * arq;
                    a[r * dim + p] = new_rp;
                    a[p * dim + r] = new_rp;
                    a[r * dim + q] = new_rq;
                    a[q * dim + r] = new_rq;
                }
            }
        }
    }

    let mut evals: Vec<f64> = (0..dim).map(|i| a[i * dim + i]).collect();
    evals.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    evals
}

/// Eigenvalues of an `n x n` complex Hermitian matrix via the `2n x 2n` real symmetric embedding
/// `[[A, -B], [B, A]]`, where each eigenvalue appears twice.
pub fn hermitian_eigenvalues(h: &[C64], n: usize) -> Vec<f64> {
    let m = 2 * n;
    let mut real_mat = vec![0.0_f64; m * m];
    for r in 0..n {
        for c in 0..n {
            let z = h[r * n + c];
            real_mat[r * m + c] = z.re;
            real_mat[r * m + (c + n)] = -z.im;
            real_mat[(r + n) * m + c] = z.im;
            real_mat[(r + n) * m + (c + n)] = z.re;
        }
    }
    let doubled = symmetric_eigenvalues(&real_mat, m);
    let mut evals = Vec::with_capacity(n);
    for k in 0..n {
        evals.push(0.5 * (doubled[2 * k] + doubled[2 * k + 1]));
    }
    evals
}

/// Von Neumann entropy (nats) from Hermitian matrix eigenvalues.
pub fn vn_entropy_from_evals(evals: &[f64]) -> f64 {
    let mut s = 0.0_f64;
    for &lam in evals {
        if lam > 1.0e-15 {
            s -= lam * lam.ln();
        }
    }
    s
}

/// Analytic binary entropy in nats.
pub fn bin_ent(x: f64) -> f64 {
    let mut s = 0.0_f64;
    if x > 1.0e-15 {
        s -= x * x.ln();
    }
    let y = 1.0 - x;
    if y > 1.0e-15 {
        s -= y * y.ln();
    }
    s
}

fn partial_swap_matrix(theta: f64) -> [C64; 16] {
    let ct = C64::new(theta.cos(), 0.0);
    let ist = C64::new(0.0, theta.sin());
    let mut u = [C64::ZERO; 16];
    // SWAP permutes |00>->|00>, |01>->|10>, |10>->|01>, |11>->|11>
    let perm = [0usize, 2, 1, 3];
    for i in 0..4 {
        u[i * 4 + i] = u[i * 4 + i].add(ct);
        let j = perm[i];
        u[i * 4 + j] = u[i * 4 + j].add(ist);
    }
    u
}

fn mat4_mul(a: &[C64; 16], b: &[C64; 16]) -> [C64; 16] {
    let mut c = [C64::ZERO; 16];
    for i in 0..4 {
        for j in 0..4 {
            let mut acc = C64::ZERO;
            for k in 0..4 {
                acc = acc.add(a[i * 4 + k].mul(b[k * 4 + j]));
            }
            c[i * 4 + j] = acc;
        }
    }
    c
}

fn mat4_dag(a: &[C64; 16]) -> [C64; 16] {
    let mut d = [C64::ZERO; 16];
    for i in 0..4 {
        for j in 0..4 {
            d[j * 4 + i] = a[i * 4 + j].conj();
        }
    }
    d
}

fn kron2(a: &[C64; 4], b: &[C64; 4]) -> [C64; 16] {
    let mut out = [C64::ZERO; 16];
    for i1 in 0..2 {
        for j1 in 0..2 {
            for i2 in 0..2 {
                for j2 in 0..2 {
                    let r = i1 * 2 + i2;
                    let c = j1 * 2 + j2;
                    out[r * 4 + c] = a[i1 * 2 + j1].mul(b[i2 * 2 + j2]);
                }
            }
        }
    }
    out
}

fn partial_trace_b(rho: &[C64; 16]) -> [C64; 4] {
    let mut out = [C64::ZERO; 4];
    for i in 0..2 {
        for j in 0..2 {
            out[i * 2 + j] = rho[(i * 2) * 4 + (j * 2)].add(rho[(i * 2 + 1) * 4 + (j * 2 + 1)]);
        }
    }
    out
}

fn partial_trace_a(rho: &[C64; 16]) -> [C64; 4] {
    let mut out = [C64::ZERO; 4];
    for i in 0..2 {
        for j in 0..2 {
            out[i * 2 + j] = rho[i * 4 + j].add(rho[(2 + i) * 4 + (2 + j)]);
        }
    }
    out
}

/// Run Experiment 5: Quantum Second Law.
pub fn run() -> QuantumSecondLawReport {
    let p = 0.65_f64;
    let c_max = (p * (1.0 - p)).sqrt(); // ~ 0.47697
    let shannon_limit = bin_ent(p);

    let coherences = [0.0_f64, 0.15, 0.30, 0.40, 0.46];
    let thetas = [0.2_f64, 0.45, 0.7, 1.0, 1.3];
    let betas = [0.6_f64, 0.9, 1.2, 1.6, 2.1];

    let mut unitarity_err = 0.0_f64;
    for &th in &thetas {
        let u = partial_swap_matrix(th);
        let prod = mat4_mul(&mat4_dag(&u), &u);
        for i in 0..4 {
            for j in 0..4 {
                let target = if i == j { C64::ONE } else { C64::ZERO };
                let e = prod[i * 4 + j].sub(target).norm();
                if e > unitarity_err {
                    unitarity_err = e;
                }
            }
        }
    }

    let mut sweep = Vec::with_capacity(25);
    let mut max_reeb_wolf_err = 0.0_f64;
    let mut min_clausius_lhs = f64::INFINITY;

    for (ci, &c) in coherences.iter().enumerate() {
        let rho_s = [
            C64::new(p, 0.0),
            C64::new(c, 0.0),
            C64::new(c, 0.0),
            C64::new(1.0 - p, 0.0),
        ];
        let s_sys0 = vn_entropy_from_evals(&hermitian_eigenvalues(&rho_s, 2));

        for (ti, &th) in thetas.iter().enumerate() {
            let beta = betas[(ci + ti) % betas.len()];
            let z = 1.0 + (-beta).exp();
            let b0 = 1.0 / z;
            let b1 = (-beta).exp() / z;
            let rho_b = [C64::new(b0, 0.0), C64::ZERO, C64::ZERO, C64::new(b1, 0.0)];

            let u = partial_swap_matrix(th);
            let rho_sb0 = kron2(&rho_s, &rho_b);
            let rho_sb1 = mat4_mul(&mat4_mul(&u, &rho_sb0), &mat4_dag(&u));
            let rho_s1 = partial_trace_b(&rho_sb1);
            let rho_b1 = partial_trace_a(&rho_sb1);

            let s_sys1 = vn_entropy_from_evals(&hermitian_eigenvalues(&rho_s1, 2));
            let s_b1 = vn_entropy_from_evals(&hermitian_eigenvalues(&rho_b1, 2));
            let s_sb1 = vn_entropy_from_evals(&hermitian_eigenvalues(&rho_sb1, 4));

            let delta_s_sys = s_sys1 - s_sys0;
            let heat_bath = rho_b1[3].re - b1;
            let mutual_info = s_sys1 + s_b1 - s_sb1;
            // Exact because rho_b = diag(b0, b1)
            let rel_ent_bath = -s_b1 - (rho_b1[0].re * b0.ln() + rho_b1[3].re * b1.ln());
            let clausius_lhs = delta_s_sys + beta * heat_bath;
            let identity_err = (clausius_lhs - (mutual_info + rel_ent_bath)).abs();

            if identity_err > max_reeb_wolf_err {
                max_reeb_wolf_err = identity_err;
            }
            if clausius_lhs < min_clausius_lhs {
                min_clausius_lhs = clausius_lhs;
            }

            sweep.push(ReebWolfPoint {
                coherence: c,
                theta: th,
                beta,
                delta_s_sys,
                heat_bath,
                mutual_info,
                rel_ent_bath,
                identity_err,
                clausius_lhs,
            });
        }
    }

    // 20-point coherence-dephasing curve at fixed population p = 0.65
    let mut dephasing = Vec::with_capacity(20);
    for i in 0..20 {
        let frac = (i as f64) / 19.0; // 0 = coherent, 1 = fully dephased
        let c = c_max * (1.0 - frac);
        let purity = p * p + (1.0 - p) * (1.0 - p) + 2.0 * c * c;
        let disc = ((2.0 * p - 1.0).powi(2) + 4.0 * c * c).sqrt();
        let lp = 0.5 * (1.0 + disc);
        let vn_entropy = bin_ent(lp);
        dephasing.push(DephasingPoint {
            dephase_frac: frac,
            coherence: c,
            purity,
            vn_entropy,
        });
    }

    // Coherence-restoration heat floor at beta = 1.0 for c = 0.45 -> 0
    let c_ref = 0.45_f64;
    let lp_ref = 0.5 * (1.0 + ((2.0 * p - 1.0).powi(2) + 4.0 * c_ref * c_ref).sqrt());
    let q_min_floor = shannon_limit - bin_ent(lp_ref);
    let kappa = 0.35_f64;
    let mut finite_time = Vec::with_capacity(24);
    for i in 0..24 {
        let tau = 0.5 + (i as f64) * 0.85;
        finite_time.push(FiniteTimePoint {
            tau,
            heat: q_min_floor + kappa / tau,
        });
    }

    QuantumSecondLawReport {
        pop_p: p,
        c_max,
        shannon_limit,
        q_min_floor,
        kappa,
        unitarity_err,
        sweep_count: sweep.len(),
        max_reeb_wolf_err,
        min_clausius_lhs,
        sweep,
        dephasing,
        finite_time,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reeb_wolf_identity_and_positivity() {
        let rep = run();
        assert_eq!(rep.sweep_count, 25);
        assert!(rep.unitarity_err < 1.0e-13, "unitarity err = {}", rep.unitarity_err);
        assert!(
            rep.max_reeb_wolf_err < 1.0e-12,
            "Reeb-Wolf err = {}",
            rep.max_reeb_wolf_err
        );
        assert!(
            rep.min_clausius_lhs >= -1.0e-12,
            "Clausius LHS = {}",
            rep.min_clausius_lhs
        );
    }

    #[test]
    fn dephasing_raises_entropy_and_recovers_shannon() {
        let rep = run();
        let first = &rep.dephasing[0];
        let last = &rep.dephasing[rep.dephasing.len() - 1];
        assert!(first.vn_entropy < 1.0e-12);
        assert!((last.vn_entropy - rep.shannon_limit).abs() < 1.0e-12);
        for w in rep.dephasing.windows(2) {
            assert!(w[1].purity < w[0].purity);
            assert!(w[1].vn_entropy > w[0].vn_entropy);
        }
    }

    #[test]
    fn finite_time_heat_falls_monotonically() {
        let rep = run();
        assert!(rep.q_min_floor > 0.4);
        for w in rep.finite_time.windows(2) {
            assert!(w[1].heat < w[0].heat);
            assert!(w[1].heat > rep.q_min_floor);
        }
    }
}
