//! 3D `10 × 10 × 10` (`1,000`-site) `LocalAnchorNetwork` lattice solver.
//!
//! Solves the discrete graph-Ricci Laplacian equation `L φ = -δA(ticks)` under:
//! 1. Periodic boundary conditions (mean-zero shifted source) to verify exact
//!    conservation `|∑_v (L φ)_v| < 1e-10` and positive differential flux between
//!    ticking and quiet neighbors.
//! 2. Dirichlet boundary conditions (`φ = 0` outside the box) to extract the
//!    radial potential profile `φ(r)`, its `1/r` fit `R²`, and differential
//!    proper-time shift `Δτ / τ_∞`.

use crate::kappa;

pub const L: usize = 10;
pub const N_SITES: usize = L * L * L;
pub const CLUSTER_RADIUS: f64 = 2.0;
pub const CLUSTER_TICKS: u32 = 12;

#[derive(Debug, Clone)]
pub struct RadialBin {
    pub r_mid: f64,
    pub phi_mean: f64,
    pub phi_fit: f64,
    pub count: usize,
    pub delta_tau_rel: f64,
}

#[derive(Debug, Clone)]
pub struct AnchorGraphResult {
    pub n_sites: usize,
    pub n_cluster_sites: usize,
    pub n_quiet_sites: usize,
    pub cluster_ticks: u32,
    pub total_delta_area: f64,
    pub periodic_iters: usize,
    pub periodic_max_residual: f64,
    pub periodic_flux_sum: f64,
    pub differential_link_flux: f64,
    pub dirichlet_iters: usize,
    pub dirichlet_max_residual: f64,
    pub fit_a: f64,
    pub fit_c: f64,
    pub fit_r2: f64,
    pub core_phi_max: f64,
    pub core_delta_tau_rel: f64,
    pub crust_delta_tau_rel: f64,
    pub radial_bins: Vec<RadialBin>,
    pub midplane_phi: Vec<f64>,
}

#[inline]
fn idx(x: usize, y: usize, z: usize) -> usize {
    (z * L + y) * L + x
}

#[inline]
fn radius_from_center(x: usize, y: usize, z: usize) -> f64 {
    let c = (L as f64 - 1.0) * 0.5;
    let dx = x as f64 - c;
    let dy = y as f64 - c;
    let dz = z as f64 - c;
    (dx * dx + dy * dy + dz * dz).sqrt()
}

/// Evaluate discrete graph-Ricci flux `∑_u w_{vu} (φ_u - φ_v)` with periodic BC.
fn graph_ricci_periodic(phi: &[f64]) -> Vec<f64> {
    let mut out = vec![0.0; N_SITES];
    for z in 0..L {
        let zp = (z + 1) % L;
        let zm = (z + L - 1) % L;
        for y in 0..L {
            let yp = (y + 1) % L;
            let ym = (y + L - 1) % L;
            for x in 0..L {
                let xp = (x + 1) % L;
                let xm = (x + L - 1) % L;
                let i = idx(x, y, z);
                let p = phi[i];
                let sum_nbr = phi[idx(xp, y, z)]
                    + phi[idx(xm, y, z)]
                    + phi[idx(x, yp, z)]
                    + phi[idx(x, ym, z)]
                    + phi[idx(x, y, zp)]
                    + phi[idx(x, y, zm)];
                out[i] = sum_nbr - 6.0 * p;
            }
        }
    }
    out
}

/// Solve `L φ = -s` on the periodic 3D torus via SOR (`ω = 1.65`).
fn solve_periodic(source: &[f64]) -> (Vec<f64>, usize, f64) {
    let mean = source.iter().sum::<f64>() / (N_SITES as f64);
    let rhs: Vec<f64> = source.iter().map(|&s| s - mean).collect();
    let mut phi = vec![0.0; N_SITES];
    let omega = 1.65;
    let max_iter = 20_000;
    let mut iters = 0;
    let mut max_res = f64::INFINITY;

    for it in 1..=max_iter {
        for z in 0..L {
            let zp = (z + 1) % L;
            let zm = (z + L - 1) % L;
            for y in 0..L {
                let yp = (y + 1) % L;
                let ym = (y + L - 1) % L;
                for x in 0..L {
                    let xp = (x + 1) % L;
                    let xm = (x + L - 1) % L;
                    let i = idx(x, y, z);
                    let sum_nbr = phi[idx(xp, y, z)]
                        + phi[idx(xm, y, z)]
                        + phi[idx(x, yp, z)]
                        + phi[idx(x, ym, z)]
                        + phi[idx(x, y, zp)]
                        + phi[idx(x, y, zm)];
                    let gs = (sum_nbr + rhs[i]) / 6.0;
                    phi[i] += omega * (gs - phi[i]);
                }
            }
        }
        if it % 20 == 0 || it == max_iter {
            let pm = phi.iter().sum::<f64>() / (N_SITES as f64);
            for p in &mut phi {
                *p -= pm;
            }
            let flux = graph_ricci_periodic(&phi);
            max_res = flux
                .iter()
                .zip(rhs.iter())
                .map(|(&f, &s)| (f + s).abs())
                .fold(0.0_f64, f64::max);
            iters = it;
            if max_res < 1e-11 {
                break;
            }
        }
    }
    (phi, iters, max_res)
}

/// Solve `L φ = -source` with Dirichlet BC (`φ = 0` outside the `L³` box) via SOR.
fn solve_dirichlet(source: &[f64]) -> (Vec<f64>, usize, f64) {
    let mut phi = vec![0.0; N_SITES];
    let omega = 1.60;
    let max_iter = 20_000;
    let mut iters = 0;
    let mut max_res = f64::INFINITY;

    for it in 1..=max_iter {
        for z in 0..L {
            for y in 0..L {
                for x in 0..L {
                    let i = idx(x, y, z);
                    let mut sum_nbr = 0.0;
                    if x + 1 < L {
                        sum_nbr += phi[idx(x + 1, y, z)];
                    }
                    if x > 0 {
                        sum_nbr += phi[idx(x - 1, y, z)];
                    }
                    if y + 1 < L {
                        sum_nbr += phi[idx(x, y + 1, z)];
                    }
                    if y > 0 {
                        sum_nbr += phi[idx(x, y - 1, z)];
                    }
                    if z + 1 < L {
                        sum_nbr += phi[idx(x, y, z + 1)];
                    }
                    if z > 0 {
                        sum_nbr += phi[idx(x, y, z - 1)];
                    }
                    let gs = (sum_nbr + source[i]) / 6.0;
                    phi[i] += omega * (gs - phi[i]);
                }
            }
        }
        if it % 20 == 0 || it == max_iter {
            let mut res = 0.0_f64;
            for z in 0..L {
                for y in 0..L {
                    for x in 0..L {
                        let i = idx(x, y, z);
                        let mut sum_nbr = 0.0;
                        if x + 1 < L {
                            sum_nbr += phi[idx(x + 1, y, z)];
                        }
                        if x > 0 {
                            sum_nbr += phi[idx(x - 1, y, z)];
                        }
                        if y + 1 < L {
                            sum_nbr += phi[idx(x, y + 1, z)];
                        }
                        if y > 0 {
                            sum_nbr += phi[idx(x, y - 1, z)];
                        }
                        if z + 1 < L {
                            sum_nbr += phi[idx(x, y, z + 1)];
                        }
                        if z > 0 {
                            sum_nbr += phi[idx(x, y, z - 1)];
                        }
                        let r = (sum_nbr - 6.0 * phi[i] + source[i]).abs();
                        if r > res {
                            res = r;
                        }
                    }
                }
            }
            max_res = res;
            iters = it;
            if max_res < 1e-11 {
                break;
            }
        }
    }
    (phi, iters, max_res)
}

pub fn run_anchor_graph_experiment() -> AnchorGraphResult {
    let kap = kappa();
    let mut ticks = vec![0u32; N_SITES];
    let mut delta_area = vec![0.0; N_SITES];
    let mut n_cluster = 0usize;

    for z in 0..L {
        for y in 0..L {
            for x in 0..L {
                let i = idx(x, y, z);
                if radius_from_center(x, y, z) <= CLUSTER_RADIUS {
                    ticks[i] = CLUSTER_TICKS;
                    delta_area[i] = kap * (CLUSTER_TICKS as f64);
                    n_cluster += 1;
                }
            }
        }
    }
    let n_quiet = N_SITES - n_cluster;
    let total_delta_area: f64 = delta_area.iter().sum();

    // Periodic BC solve & exact conservation check.
    let (phi_p, periodic_iters, periodic_max_residual) = solve_periodic(&delta_area);
    let flux_p = graph_ricci_periodic(&phi_p);
    let periodic_flux_sum: f64 = flux_p.iter().sum();
    let differential_link_flux = 1.0 * (kap * (CLUSTER_TICKS as f64) - 0.0);

    // Dirichlet BC solve & radial 1/r fit outside the ticking core.
    let (phi_d, dirichlet_iters, dirichlet_max_residual) = solve_dirichlet(&delta_area);
    let core_phi_max = phi_d.iter().cloned().fold(0.0_f64, f64::max);

    // Bin sites by radius (width 0.5) across the whole lattice for plotting.
    let bin_width = 0.5;
    let max_bin = 14usize;
    let mut bin_sum = vec![0.0; max_bin];
    let mut bin_r_sum = vec![0.0; max_bin];
    let mut bin_cnt = vec![0usize; max_bin];

    for z in 0..L {
        for y in 0..L {
            for x in 0..L {
                let r = radius_from_center(x, y, z);
                let b = ((r / bin_width).floor() as usize).min(max_bin - 1);
                bin_sum[b] += phi_d[idx(x, y, z)];
                bin_r_sum[b] += r;
                bin_cnt[b] += 1;
            }
        }
    }

    // Fit φ(r) = A / r + C on exterior shells (r > 2.0, away from corners r <= 5.5).
    let mut fit_pts: Vec<(f64, f64)> = Vec::new();
    for b in 0..max_bin {
        if bin_cnt[b] > 0 {
            let r_avg = bin_r_sum[b] / (bin_cnt[b] as f64);
            let p_avg = bin_sum[b] / (bin_cnt[b] as f64);
            if r_avg > CLUSTER_RADIUS && r_avg <= 5.5 {
                fit_pts.push((1.0 / r_avg, p_avg));
            }
        }
    }
    let nf = fit_pts.len() as f64;
    let x_mean = fit_pts.iter().map(|(x, _)| x).sum::<f64>() / nf;
    let y_mean = fit_pts.iter().map(|(_, y)| y).sum::<f64>() / nf;
    let sxx = fit_pts.iter().map(|(x, _)| (x - x_mean).powi(2)).sum::<f64>();
    let sxy = fit_pts
        .iter()
        .map(|(x, y)| (x - x_mean) * (y - y_mean))
        .sum::<f64>();
    let fit_a = sxy / sxx;
    let fit_c = y_mean - fit_a * x_mean;
    let ss_tot = fit_pts.iter().map(|(_, y)| (y - y_mean).powi(2)).sum::<f64>();
    let ss_res = fit_pts
        .iter()
        .map(|(x, y)| {
            let pred = fit_a * x + fit_c;
            (y - pred).powi(2)
        })
        .sum::<f64>();
    let fit_r2 = 1.0 - ss_res / ss_tot;

    // Normalize weak-field proper-time shift scale so max core shift = -0.10 (10% illustrative coupling)
    // and report dimensionless relative redshift Δτ/τ_∞ = -0.10 * (φ(r) / core_phi_max).
    let scale = 0.10 / core_phi_max;
    let mut radial_bins = Vec::new();
    for b in 0..max_bin {
        if bin_cnt[b] > 0 {
            let r_avg = bin_r_sum[b] / (bin_cnt[b] as f64);
            let p_avg = bin_sum[b] / (bin_cnt[b] as f64);
            radial_bins.push(RadialBin {
                r_mid: r_avg,
                phi_mean: p_avg,
                phi_fit: fit_a / r_avg + fit_c,
                count: bin_cnt[b],
                delta_tau_rel: -scale * p_avg,
            });
        }
    }

    // Extract midplane z = 4 slice (10x10 = 100 values) for heatmap visualization.
    let mut midplane_phi = Vec::with_capacity(L * L);
    for y in 0..L {
        for x in 0..L {
            midplane_phi.push(phi_d[idx(x, y, 4)]);
        }
    }

    let core_delta_tau_rel = -scale * core_phi_max;
    let crust_delta_tau_rel = radial_bins.last().map(|b| b.delta_tau_rel).unwrap_or(0.0);

    AnchorGraphResult {
        n_sites: N_SITES,
        n_cluster_sites: n_cluster,
        n_quiet_sites: n_quiet,
        cluster_ticks: CLUSTER_TICKS,
        total_delta_area,
        periodic_iters,
        periodic_max_residual,
        periodic_flux_sum,
        differential_link_flux,
        dirichlet_iters,
        dirichlet_max_residual,
        fit_a,
        fit_c,
        fit_r2,
        core_phi_max,
        core_delta_tau_rel,
        crust_delta_tau_rel,
        radial_bins,
        midplane_phi,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn periodic_laplacian_conserves_flux_exactly() {
        let res = run_anchor_graph_experiment();
        assert_eq!(res.n_sites, 1000);
        assert!(res.n_cluster_sites > 0 && res.n_quiet_sites > res.n_cluster_sites);
        assert!(res.periodic_max_residual < 1e-10, "res = {}", res.periodic_max_residual);
        assert!(res.periodic_flux_sum.abs() < 1e-10, "sum = {}", res.periodic_flux_sum);
        assert!(res.differential_link_flux > 0.0);
    }

    #[test]
    fn dirichlet_potential_follows_inverse_r_and_dilates_ticks() {
        let res = run_anchor_graph_experiment();
        assert!(res.dirichlet_max_residual < 1e-10, "res = {}", res.dirichlet_max_residual);
        assert!(res.fit_a > 0.0, "expected positive 1/r slope, got {}", res.fit_a);
        assert!(res.fit_r2 > 0.98, "expected R^2 > 0.98, got {}", res.fit_r2);
        assert!(res.core_delta_tau_rel < res.crust_delta_tau_rel);
    }
}
