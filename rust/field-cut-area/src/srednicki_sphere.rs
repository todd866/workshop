//! Srednicki (1993) 3D massless scalar field radial-shell entanglement entropy.
//!
//! Uses the exact sum-of-squares radial Hamiltonian `K_l` on `N = 28` shells across
//! partial waves `l = 0..100` (with tiny IR regulator `μ = 1e-4`), verifying:
//! 1. Strict positive definiteness of `K_l` and Heisenberg bound `ν_k ≥ 1/2`.
//! 2. Area-law scaling `S(R) ≈ c_area * R² + c_0` vs. volume scaling `R³`.

use crate::{gaussian_entropy, submatrix_head, sym_func};

pub const N_SHELLS: usize = 28;
pub const L_MAX: usize = 90;
pub const MU: f64 = 1e-4;
pub const CUTS: [usize; 8] = [2, 4, 6, 8, 10, 12, 14, 16];

#[derive(Debug, Clone)]
pub struct SrednickiPoint {
    pub radius: usize,
    pub entropy: f64,
    pub area_fit: f64,
    pub vol_fit: f64,
    pub s_over_r2: f64,
}

#[derive(Debug, Clone)]
pub struct SrednickiResult {
    pub n_shells: usize,
    pub l_max: usize,
    pub min_symplectic_eig: f64,
    pub c_area: f64,
    pub c_area_intercept: f64,
    pub r2_area: f64,
    pub c_vol: f64,
    pub r2_vol: f64,
    pub points: Vec<SrednickiPoint>,
    pub partial_wave_tail_r10: Vec<(usize, f64)>,
}

/// Build Srednicki (1993) radial potential matrix `K_l` for partial wave `l`.
/// Constructed directly from the positive-definite quadratic energy form
/// `∑ (j+1/2)² (φ_{j+1}/(j+1) - φ_j/j)² + ∑ (l(l+1)/j² + μ²) φ_j²`.
pub fn build_kl(n: usize, l: usize, mu: f64) -> Vec<f64> {
    let mut k = vec![0.0; n * n];
    let ll = (l * (l + 1)) as f64;
    let mu2 = mu * mu;

    for i in 0..n {
        let j = (i + 1) as f64;
        // Boundary link between j and j+1
        let jp_half = j + 0.5;
        let w = jp_half * jp_half;
        k[i * n + i] += w / (j * j) + ll / (j * j) + mu2;
        if i + 1 < n {
            let j1 = (i + 2) as f64;
            k[(i + 1) * n + (i + 1)] += w / (j1 * j1);
            let off = -w / (j * j1);
            k[i * n + (i + 1)] += off;
            k[(i + 1) * n + i] += off;
        }
    }
    k
}

fn linear_fit_r2(xs: &[f64], ys: &[f64]) -> (f64, f64, f64) {
    let n = xs.len() as f64;
    let xm = xs.iter().sum::<f64>() / n;
    let ym = ys.iter().sum::<f64>() / n;
    let sxx = xs.iter().map(|x| (x - xm).powi(2)).sum::<f64>();
    let sxy = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum::<f64>();
    let slope = sxy / sxx;
    let intercept = ym - slope * xm;
    let ss_tot = ys.iter().map(|y| (y - ym).powi(2)).sum::<f64>();
    let ss_res = xs
        .iter()
        .zip(ys.iter())
        .map(|(x, y)| (y - (slope * x + intercept)).powi(2))
        .sum::<f64>();
    let r2 = 1.0 - ss_res / ss_tot;
    (slope, intercept, r2)
}

pub fn run_srednicki_experiment() -> SrednickiResult {
    let mut totals = vec![0.0; CUTS.len()];
    let mut min_nu_global = f64::INFINITY;
    let mut partial_wave_tail_r10 = Vec::new();

    for l in 0..=L_MAX {
        let kl = build_kl(N_SHELLS, l, MU);
        let x_full = sym_func(&kl, N_SHELLS, |e| 0.5 / e.max(1e-18).sqrt());
        let p_full = sym_func(&kl, N_SHELLS, |e| 0.5 * e.max(1e-18).sqrt());
        let mult = (2 * l + 1) as f64;

        let mut max_contrib = 0.0_f64;
        for (ci, &r) in CUTS.iter().enumerate() {
            let xa = submatrix_head(&x_full, N_SHELLS, r);
            let pa = submatrix_head(&p_full, N_SHELLS, r);
            let (sl, min_nu) = gaussian_entropy(&xa, &pa, r);
            if min_nu < min_nu_global {
                min_nu_global = min_nu;
            }
            let contrib = mult * sl;
            totals[ci] += contrib;
            if contrib > max_contrib {
                max_contrib = contrib;
            }
            if r == 10 && l <= 60 {
                partial_wave_tail_r10.push((l, contrib));
            }
        }
        if l > 35 && max_contrib < 1e-8 {
            break;
        }
    }

    let r2_xs: Vec<f64> = CUTS.iter().map(|&r| (r as f64).powi(2)).collect();
    let r3_xs: Vec<f64> = CUTS.iter().map(|&r| (r as f64).powi(3)).collect();
    let (c_area, c_area_intercept, r2_area) = linear_fit_r2(&r2_xs, &totals);
    let (c_vol, c_vol_intercept, r2_vol) = linear_fit_r2(&r3_xs, &totals);

    let mut points = Vec::with_capacity(CUTS.len());
    for (ci, &r) in CUTS.iter().enumerate() {
        let rf = r as f64;
        let s = totals[ci];
        points.push(SrednickiPoint {
            radius: r,
            entropy: s,
            area_fit: c_area * rf * rf + c_area_intercept,
            vol_fit: c_vol * rf * rf * rf + c_vol_intercept,
            s_over_r2: s / (rf * rf),
        });
    }

    SrednickiResult {
        n_shells: N_SHELLS,
        l_max: L_MAX,
        min_symplectic_eig: min_nu_global,
        c_area,
        c_area_intercept,
        r2_area,
        c_vol,
        r2_vol,
        points,
        partial_wave_tail_r10,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kl_is_symmetric_and_positive_definite() {
        let k = build_kl(8, 2, MU);
        for i in 0..8 {
            for j in 0..8 {
                assert!((k[i * 8 + j] - k[j * 8 + i]).abs() < 1e-14);
            }
        }
        let (evals, _) = crate::jacobi_eigen(&k, 8);
        assert!(evals.iter().all(|&e| e > 0.0));
    }

    #[test]
    fn srednicki_area_law_beats_volume_law_decisively() {
        let res = run_srednicki_experiment();
        assert!(res.min_symplectic_eig >= 0.5 - 1e-8);
        assert!(res.r2_area > 0.995, "R2_area = {}", res.r2_area);
        assert!(res.r2_area > res.r2_vol, "area {} should beat vol {}", res.r2_area, res.r2_vol);
        assert!(res.c_area > 0.1 && res.c_area < 0.6, "c_area = {}", res.c_area);
    }
}
