//! Record-axis rank rigidity: `m` independent prime phase axes yield full-rank
//! covariance (`λ_min / λ_max > 0.95`), whereas substituting one composite generator
//! (`θ_6 = θ_2 + θ_3`, etc.) collapses `λ_min → 0` (rank drops from `m` to `m - 1`).

use crate::{symmetric_eigenvalues, Rng};

#[derive(Debug, Clone)]
pub struct AxisSpectrumRow {
    pub m: usize,
    pub prime_min_eig: f64,
    pub prime_max_eig: f64,
    pub prime_cond_ratio: f64,
    pub comp_min_eig: f64,
    pub comp_max_eig: f64,
    pub comp_cond_ratio: f64,
}

#[derive(Debug, Clone)]
pub struct RecordAxisResult {
    pub n_samples: usize,
    pub rows: Vec<AxisSpectrumRow>,
}

fn corr_eigs(samples: &[Vec<f64>], m: usize) -> Vec<f64> {
    let n = samples.len() as f64;
    let mut means = vec![0.0; m];
    for s in samples {
        for j in 0..m {
            means[j] += s[j];
        }
    }
    for mu in &mut means {
        *mu /= n;
    }

    let mut stds = vec![0.0; m];
    for s in samples {
        for j in 0..m {
            stds[j] += (s[j] - means[j]).powi(2);
        }
    }
    for sd in &mut stds {
        *sd = (*sd / n).sqrt().max(1e-12);
    }

    let mut cov = vec![0.0; m * m];
    for s in samples {
        for i in 0..m {
            let xi = (s[i] - means[i]) / stds[i];
            for j in i..m {
                let xj = (s[j] - means[j]) / stds[j];
                cov[i * m + j] += xi * xj;
            }
        }
    }
    for i in 0..m {
        for j in i..m {
            cov[i * m + j] /= n;
            cov[j * m + i] = cov[i * m + j];
        }
    }
    symmetric_eigenvalues(&cov, m)
}

pub fn run_record_axis_experiment() -> RecordAxisResult {
    let n_samples = 40_000usize;
    let mut rng = Rng::new(0xA715_59EC_2026);
    let mut rows = Vec::new();

    for m in 2..=6usize {
        // Independent prime generators θ_0..θ_{m-1}
        let mut prime_s = Vec::with_capacity(n_samples);
        // Composite substitution: last axis = θ_0 + θ_1 (since log(p_0 p_1) = log p_0 + log p_1)
        let mut comp_s = Vec::with_capacity(n_samples);
        for _ in 0..n_samples {
            let mut vp = vec![0.0; m];
            for j in 0..m {
                vp[j] = rng.next_normal();
            }
            let mut vc = vp.clone();
            vc[m - 1] = vp[0] + vp[1];
            prime_s.push(vp);
            comp_s.push(vc);
        }
        let pe = corr_eigs(&prime_s, m);
        let ce = corr_eigs(&comp_s, m);
        let pmin = pe[0].max(0.0);
        let pmax = *pe.last().unwrap();
        let cmin = ce[0].max(0.0);
        let cmax = *ce.last().unwrap();
        rows.push(AxisSpectrumRow {
            m,
            prime_min_eig: pmin,
            prime_max_eig: pmax,
            prime_cond_ratio: pmin / pmax,
            comp_min_eig: cmin,
            comp_max_eig: cmax,
            comp_cond_ratio: cmin / cmax,
        });
    }

    RecordAxisResult { n_samples, rows }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prime_axes_are_full_rank_and_composite_collapses() {
        let res = run_record_axis_experiment();
        for r in &res.rows {
            if r.m >= 3 {
                assert!(r.prime_cond_ratio > 0.94, "m={} prime ratio={}", r.m, r.prime_cond_ratio);
                assert!(r.comp_min_eig < 1e-10, "m={} comp_min={}", r.m, r.comp_min_eig);
            }
        }
    }
}
