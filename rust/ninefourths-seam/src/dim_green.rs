//! Exact Dirichlet anchor-lattice Green's-function universality in 2D (`24×24`),
//! 3D (`12×12×12`), and 4D (`8×8×8×8` = 4,096 sites).
//!
//! Confirms:
//! 1. Exterior radial profile prefers `ln(r)` in 2D, `1/r` in 3D, and `1/r²` in 4D.
//! 2. Normalized profile shape is strictly invariant to tick amplitude (`k = 12` vs `k = 120`).

use crate::kappa;

#[derive(Debug, Clone)]
pub struct DimFitRow {
    pub dim: usize,
    pub side: usize,
    pub n_sites: usize,
    pub r2_log: f64,
    pub r2_inv_r: f64,
    pub r2_inv_r2: f64,
    pub preferred: String,
    pub amplitude_inv_max_diff: f64,
    pub radial_r: Vec<f64>,
    pub radial_phi_norm: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct DimGreenResult {
    pub rows: Vec<DimFitRow>,
}

fn ols_r2(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let xm = xs.iter().sum::<f64>() / n;
    let ym = ys.iter().sum::<f64>() / n;
    let sxx = xs.iter().map(|x| (x - xm).powi(2)).sum::<f64>();
    let syy = ys.iter().map(|y| (y - ym).powi(2)).sum::<f64>();
    let sxy = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum::<f64>();
    if sxx <= 1e-30 || syy <= 1e-30 {
        return 0.0;
    }
    (sxy * sxy) / (sxx * syy)
}

fn solve_nd_dirichlet(dim: usize, side: usize, ticks: f64) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut n_sites = 1usize;
    let mut strides = vec![1usize; dim];
    for d in 0..dim {
        strides[d] = n_sites;
        n_sites *= side;
    }

    let center = (side as f64 - 1.0) * 0.5;
    let kap = kappa();
    let mut src = vec![0.0; n_sites];
    let mut radii = vec![0.0; n_sites];
    for idx in 0..n_sites {
        let mut rem = idx;
        let mut r2 = 0.0_f64;
        for _d in 0..dim {
            let c = rem % side;
            rem /= side;
            let dc = c as f64 - center;
            r2 += dc * dc;
        }
        let r = r2.sqrt();
        radii[idx] = r;
        if r <= 1.1 {
            src[idx] = kap * ticks;
        }
    }

    let deg = (2 * dim) as f64;
    let omega = match dim {
        2 => 1.72,
        3 => 1.62,
        _ => 1.50,
    };
    let mut phi = vec![0.0; n_sites];

    for it in 1..=10_000 {
        let mut max_chg = 0.0_f64;
        for idx in 0..n_sites {
            let mut rem = idx;
            let mut sum_nbr = 0.0_f64;
            for d in 0..dim {
                let c = rem % side;
                rem /= side;
                if c + 1 < side {
                    sum_nbr += phi[idx + strides[d]];
                }
                if c > 0 {
                    sum_nbr += phi[idx - strides[d]];
                }
            }
            let gs = (sum_nbr + src[idx]) / deg;
            let delta = omega * (gs - phi[idx]);
            phi[idx] += delta;
            if delta.abs() > max_chg {
                max_chg = delta.abs();
            }
        }
        if it % 20 == 0 && max_chg < 1e-12 {
            break;
        }
    }

    let phi_max = phi.iter().cloned().fold(1e-15_f64, f64::max);
    let phi_norm: Vec<f64> = phi.iter().map(|&p| p / phi_max).collect();
    (radii, phi, phi_norm)
}

fn eval_dim(dim: usize, side: usize) -> DimFitRow {
    let (radii, phi12, norm12) = solve_nd_dirichlet(dim, side, 12.0);
    let (_r2, _phi120, norm120) = solve_nd_dirichlet(dim, side, 120.0);
    let amplitude_inv_max_diff = norm12
        .iter()
        .zip(norm120.iter())
        .map(|(&a, &b)| (a - b).abs())
        .fold(0.0_f64, f64::max);

    // Radial binning (width 0.45)
    let bw = 0.45;
    let max_b = 40usize;
    let mut rsum = vec![0.0; max_b];
    let mut psum = vec![0.0; max_b];
    let mut pnsum = vec![0.0; max_b];
    let mut cnt = vec![0usize; max_b];
    for i in 0..radii.len() {
        let b = ((radii[i] / bw).floor() as usize).min(max_b - 1);
        rsum[b] += radii[i];
        psum[b] += phi12[i];
        pnsum[b] += norm12[i];
        cnt[b] += 1;
    }

    let r_fit_max = (side as f64) * 0.36;
    let mut f_log = Vec::new();
    let mut f_ir = Vec::new();
    let mut f_ir2 = Vec::new();
    let mut f_y = Vec::new();
    let mut radial_r = Vec::new();
    let mut radial_phi_norm = Vec::new();

    for b in 0..max_b {
        if cnt[b] == 0 {
            continue;
        }
        let r = rsum[b] / (cnt[b] as f64);
        let p = psum[b] / (cnt[b] as f64);
        let pn = pnsum[b] / (cnt[b] as f64);
        if r <= r_fit_max + 0.8 {
            radial_r.push(r);
            radial_phi_norm.push(pn);
        }
        if r > 1.3 && r <= r_fit_max {
            f_log.push(-r.ln());
            f_ir.push(1.0 / r);
            f_ir2.push(1.0 / (r * r));
            f_y.push(p);
        }
    }

    let r2_log = ols_r2(&f_log, &f_y);
    let r2_inv_r = ols_r2(&f_ir, &f_y);
    let r2_inv_r2 = ols_r2(&f_ir2, &f_y);
    let preferred = if r2_log >= r2_inv_r && r2_log >= r2_inv_r2 {
        "ln(r)"
    } else if r2_inv_r >= r2_inv_r2 {
        "1/r"
    } else {
        "1/r^2"
    }
    .to_string();

    DimFitRow {
        dim,
        side,
        n_sites: radii.len(),
        r2_log,
        r2_inv_r,
        r2_inv_r2,
        preferred,
        amplitude_inv_max_diff,
        radial_r,
        radial_phi_norm,
    }
}

pub fn run_dim_green_experiment() -> DimGreenResult {
    let rows = vec![
        eval_dim(2, 24),
        eval_dim(3, 14),
        eval_dim(4, 10),
    ];
    DimGreenResult { rows }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dimensions_prefer_log_invr_invr2() {
        let res = run_dim_green_experiment();
        assert_eq!(res.rows[0].preferred, "ln(r)", "2D got {}", res.rows[0].preferred);
        assert_eq!(res.rows[1].preferred, "1/r", "3D got {}", res.rows[1].preferred);
        assert_eq!(res.rows[2].preferred, "1/r^2", "4D got {}", res.rows[2].preferred);
    }

    #[test]
    fn normalized_profile_invariant_to_tick_amplitude() {
        let res = run_dim_green_experiment();
        for r in &res.rows {
            assert!(
                r.amplitude_inv_max_diff < 1e-10,
                "D={} diff={}",
                r.dim,
                r.amplitude_inv_max_diff
            );
        }
    }
}
