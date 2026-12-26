//! Experiment 8: Misaligned matter & high-D threshold bifurcation.
//!
//! Samples an isotropic ensemble on `S^{D-1}` (single unified substrate, `d_crust = 4`) and
//! evolves crust alignment `alpha in [0, 1]` through the locking bifurcation
//! `d alpha / d tau = K * alpha * (1 - alpha) * (alpha - alpha_crit)`.

use crate::PLANCK_DARK_RATIO;

const D_CRUST: usize = 4;
const N_PACKETS: usize = 2000;
const N_OVERLAP_PAIRS: usize = 10_000;
const ALPHA_FIXED: f64 = 0.25;
const SEED: u64 = 0xA116_3D01_2026;

/// Summary metrics for one total substrate dimension `D`.
#[derive(Debug, Clone)]
pub struct DimensionAlignmentRow {
    pub dim_total: usize,
    pub mean_alpha_init: f64,
    pub alpha_crit_planck: f64,
    pub dark_to_visible_fixed_threshold: f64,
    pub dark_dark_mean_overlap: f64,
    pub dark_dark_theory_overlap: f64,
    pub dark_dark_lock_prob: f64,
}

/// Complete output of Experiment 8.
#[derive(Debug, Clone)]
pub struct PartialAlignmentReport {
    pub dim_bifurcation: usize,
    pub d_crust: usize,
    pub n_packets: usize,
    pub alpha_crit_d24: f64,
    pub n_baryon_final: usize,
    pub n_grazing_final: usize,
    pub n_dark_final: usize,
    pub hist_initial_20: Vec<usize>,
    pub hist_final_20: Vec<usize>,
    pub dim_sweep: Vec<DimensionAlignmentRow>,
}

struct Xorshift64(u64);
impl Xorshift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1.0e-12);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn sample_unit_sphere(rng: &mut Xorshift64, dim: usize) -> Vec<f64> {
    let mut v = Vec::with_capacity(dim);
    let mut norm2 = 0.0_f64;
    for _ in 0..dim {
        let g = rng.next_normal();
        norm2 += g * g;
        v.push(g);
    }
    let inv = 1.0 / norm2.sqrt().max(1.0e-15);
    for x in &mut v {
        *x *= inv;
    }
    v
}

fn rk4_bifurcate(mut a: f64, alpha_crit: f64) -> f64 {
    let k = 3.0_f64;
    let dt = 0.05_f64;
    let steps = 180usize;
    let f = |x: f64| k * x * (1.0 - x) * (x - alpha_crit);
    for _ in 0..steps {
        let k1 = f(a);
        let k2 = f((a + 0.5 * dt * k1).clamp(0.0, 1.0));
        let k3 = f((a + 0.5 * dt * k2).clamp(0.0, 1.0));
        let k4 = f((a + dt * k3).clamp(0.0, 1.0));
        a = (a + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)).clamp(0.0, 1.0);
    }
    a
}

fn hist_20(vals: &[f64]) -> Vec<usize> {
    let mut h = vec![0usize; 20];
    for &v in vals {
        let b = (v * 20.0).floor() as isize;
        h[b.clamp(0, 19) as usize] += 1;
    }
    h
}

/// Run Experiment 8 across `D = [12, 20, 24, 32, 48, 64]` with RK4 bifurcation at `D = 24`.
pub fn run() -> PartialAlignmentReport {
    let dims = [12usize, 20, 24, 32, 48, 64];
    let target_crust_frac = 1.0 / (1.0 + PLANCK_DARK_RATIO);
    let mut rng = Xorshift64(SEED);
    let mut dim_sweep = Vec::with_capacity(dims.len());

    let mut d24_alpha_crit = 0.0_f64;
    let mut d24_hist_init = Vec::new();
    let mut d24_hist_final = Vec::new();
    let (mut n_bar, mut n_grz, mut n_drk) = (0usize, 0usize, 0usize);

    for &dim in &dims {
        let mut alphas = Vec::with_capacity(N_PACKETS);
        let mut bulk_vecs: Vec<Vec<f64>> = Vec::with_capacity(N_PACKETS);
        for _ in 0..N_PACKETS {
            let v = sample_unit_sphere(&mut rng, dim);
            let a0: f64 = v[..D_CRUST].iter().map(|x| x * x).sum();
            alphas.push(a0);

            let mut bv = v[D_CRUST..].to_vec();
            let bn2: f64 = bv.iter().map(|x| x * x).sum();
            let inv = 1.0 / bn2.sqrt().max(1.0e-15);
            for x in &mut bv {
                *x *= inv;
            }
            bulk_vecs.push(bv);
        }

        let mean_a = alphas.iter().sum::<f64>() / (N_PACKETS as f64);
        let mut sorted = alphas.clone();
        sorted.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
        let idx = ((N_PACKETS as f64) * (1.0 - target_crust_frac)) as usize;
        let alpha_crit = sorted[idx.min(N_PACKETS - 1)];

        let fixed_aligned = alphas.iter().filter(|&&a| a >= ALPHA_FIXED).count();
        let fixed_ratio = if fixed_aligned > 0 {
            ((N_PACKETS - fixed_aligned) as f64) / (fixed_aligned as f64)
        } else {
            f64::INFINITY
        };

        // Measure mutual squared overlap across 10,000 random bulk-projected pairs.
        let mut sum_ov = 0.0_f64;
        let mut lock_hits = 0usize;
        for _ in 0..N_OVERLAP_PAIRS {
            let i = rng.next_usize(N_PACKETS);
            let mut j = rng.next_usize(N_PACKETS);
            if i == j {
                j = (j + 1) % N_PACKETS;
            }
            let dot: f64 = bulk_vecs[i]
                .iter()
                .zip(bulk_vecs[j].iter())
                .map(|(a, b)| a * b)
                .sum();
            let ov = dot * dot;
            sum_ov += ov;
            if ov >= alpha_crit {
                lock_hits += 1;
            }
        }

        if dim == 24 {
            d24_alpha_crit = alpha_crit;
            d24_hist_init = hist_20(&alphas);
            let finals: Vec<f64> = alphas.iter().map(|&a| rk4_bifurcate(a, alpha_crit)).collect();
            d24_hist_final = hist_20(&finals);
            for &af in &finals {
                if af > 0.95 {
                    n_bar += 1;
                } else if af < 0.05 {
                    n_drk += 1;
                } else {
                    n_grz += 1;
                }
            }
        }

        dim_sweep.push(DimensionAlignmentRow {
            dim_total: dim,
            mean_alpha_init: mean_a,
            alpha_crit_planck: alpha_crit,
            dark_to_visible_fixed_threshold: fixed_ratio,
            dark_dark_mean_overlap: sum_ov / (N_OVERLAP_PAIRS as f64),
            dark_dark_theory_overlap: 1.0 / ((dim - D_CRUST) as f64),
            dark_dark_lock_prob: (lock_hits as f64) / (N_OVERLAP_PAIRS as f64),
        });
    }

    PartialAlignmentReport {
        dim_bifurcation: 24,
        d_crust: D_CRUST,
        n_packets: N_PACKETS,
        alpha_crit_d24: d24_alpha_crit,
        n_baryon_final: n_bar,
        n_grazing_final: n_grz,
        n_dark_final: n_drk,
        hist_initial_20: d24_hist_init,
        hist_final_20: d24_hist_final,
        dim_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bifurcation_splits_unimodal_into_dark_dominated_bimodal() {
        let rep = run();
        assert!(rep.n_baryon_final + rep.n_dark_final > 1900);
        assert!(rep.n_dark_final > 4 * rep.n_baryon_final);
    }

    #[test]
    fn bulk_overlap_matches_inverse_dimension_and_drops() {
        let rep = run();
        for row in &rep.dim_sweep {
            let rel = (row.dark_dark_mean_overlap - row.dark_dark_theory_overlap).abs()
                / row.dark_dark_theory_overlap;
            assert!(rel < 0.15, "D={} rel err {}", row.dim_total, rel);
        }
        assert!(rep.dim_sweep.last().unwrap().dark_dark_mean_overlap < rep.dim_sweep[0].dark_dark_mean_overlap);
        assert!(rep.dim_sweep[3].dark_to_visible_fixed_threshold > rep.dim_sweep[0].dark_to_visible_fixed_threshold);
    }
}
