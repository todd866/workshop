//! UV-cutoff continuum approach for 1D near-critical scalar field (`N ∈ {24, 36, 48, 60}`).
//!
//! Keeps physical correlation length fixed (`m_lat = m_phys * 24 / N`) and disjoint intervals
//! fixed in box fraction (`A = [0, N/3)`, `B = [N/2, 5N/6)`), demonstrating:
//! 1. Bare entanglement entropy `S(A)` diverges logarithmically with `N`.
//! 2. Mutual information `I(A : B) = S(A) + S(B) - S(A ∪ B)` stays UV-finite.
//! 3. Thermal modular relative entropy `D(ρ_T ‖ ρ_vac)` on `A` stays UV-finite.

use crate::modular_vacuum::build_chain_k;
use crate::{bosonic_entropy, gaussian_entropy, sym_func, symplectic_eigenvalues};

pub const M_PHYS: f64 = 0.06;
pub const T_SHIFT: f64 = 0.40;

#[derive(Debug, Clone)]
pub struct ContinuumPoint {
    pub n_sites: usize,
    pub s_a: f64,
    pub s_b: f64,
    pub s_ab: f64,
    pub mutual_info: f64,
    pub rel_entropy_t: f64,
}

#[derive(Debug, Clone)]
pub struct UvContinuumResult {
    pub m_phys: f64,
    pub t_shift: f64,
    pub sa_growth: f64,
    pub mi_rel_drift_pct: f64,
    pub rel_ent_drift_pct: f64,
    pub points: Vec<ContinuumPoint>,
}

/// Extract principal submatrix for an arbitrary sorted list of site indices.
pub fn submatrix_indices(a: &[f64], n: usize, idxs: &[usize]) -> Vec<f64> {
    let m = idxs.len();
    let mut out = vec![0.0; m * m];
    for (ii, &ri) in idxs.iter().enumerate() {
        for (jj, &cj) in idxs.iter().enumerate() {
            out[ii * m + jj] = a[ri * n + cj];
        }
    }
    out
}

pub fn run_uv_continuum_experiment() -> UvContinuumResult {
    let sizes = [24usize, 36, 48, 60];
    let mut points = Vec::with_capacity(sizes.len());

    for n in sizes {
        let m_lat = M_PHYS * (24.0 / (n as f64));
        let k = build_chain_k(n, m_lat);
        let x_full = sym_func(&k, n, |e| 0.5 / e.max(1e-18).sqrt());
        let p_full = sym_func(&k, n, |e| 0.5 * e.max(1e-18).sqrt());

        let idx_a: Vec<usize> = (0..(n / 3)).collect();
        let idx_b: Vec<usize> = ((n / 2)..(5 * n / 6)).collect();
        let mut idx_ab = idx_a.clone();
        idx_ab.extend_from_slice(&idx_b);

        let xa = submatrix_indices(&x_full, n, &idx_a);
        let pa = submatrix_indices(&p_full, n, &idx_a);
        let xb = submatrix_indices(&x_full, n, &idx_b);
        let pb = submatrix_indices(&p_full, n, &idx_b);
        let xab = submatrix_indices(&x_full, n, &idx_ab);
        let pab = submatrix_indices(&p_full, n, &idx_ab);

        let (s_a, _) = gaussian_entropy(&xa, &pa, idx_a.len());
        let (s_b, _) = gaussian_entropy(&xb, &pb, idx_b.len());
        let (s_ab, _) = gaussian_entropy(&xab, &pab, idx_ab.len());
        let mutual_info = s_a + s_b - s_ab;

        // Modular relative entropy on A under fixed temperature boost β_k -> β_k / (1 + T_SHIFT)
        let nus = symplectic_eigenvalues(&xa, &pa, idx_a.len());
        let mut rel_entropy_t = 0.0;
        for &nu in &nus {
            let nv = (nu - 0.5).max(1e-14);
            let beta = ((nv + 1.0) / nv).ln();
            let beff = beta / (1.0 + T_SHIFT);
            let nt = 1.0 / (beff.exp() - 1.0);
            rel_entropy_t += beta * (nt - nv) - (bosonic_entropy(nt) - bosonic_entropy(nv));
        }

        points.push(ContinuumPoint {
            n_sites: n,
            s_a,
            s_b,
            s_ab,
            mutual_info,
            rel_entropy_t,
        });
    }

    let sa_growth = points.last().unwrap().s_a - points[0].s_a;
    let mi_36 = points[1].mutual_info;
    let mi_60 = points.last().unwrap().mutual_info;
    let mi_rel_drift_pct = ((mi_60 - mi_36).abs() / mi_60.max(1e-12)) * 100.0;
    let d_36 = points[1].rel_entropy_t;
    let d_60 = points.last().unwrap().rel_entropy_t;
    let rel_ent_drift_pct = ((d_60 - d_36).abs() / d_60.max(1e-12)) * 100.0;

    UvContinuumResult {
        m_phys: M_PHYS,
        t_shift: T_SHIFT,
        sa_growth,
        mi_rel_drift_pct,
        rel_ent_drift_pct,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bare_entropy_grows_while_mutual_info_converges() {
        let res = run_uv_continuum_experiment();
        assert!(res.points.windows(2).all(|w| w[1].s_a > w[0].s_a));
        assert!(res.sa_growth > 0.10, "sa_growth = {}", res.sa_growth);
        assert!(res.points.iter().all(|p| p.mutual_info > 0.0));
        assert!(res.mi_rel_drift_pct < 12.0, "mi_drift = {}%", res.mi_rel_drift_pct);
    }

    #[test]
    fn relative_entropy_stays_uv_finite_across_refinement() {
        let res = run_uv_continuum_experiment();
        assert!(res.points.iter().all(|p| p.rel_entropy_t > 0.0));
        assert!(res.rel_ent_drift_pct < 10.0, "d_drift = {}%", res.rel_ent_drift_pct);
    }
}
