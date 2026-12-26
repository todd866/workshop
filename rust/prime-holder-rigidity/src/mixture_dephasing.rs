//! Long-time Parseval dephasing verification for `k`-prime mixtures.
//!
//! Computes `⟨|∑ w_p e^{i t ln p}|²⟩_T` over `t ∈ [0, 50_000]` with `100_000` samples
//! for both uniform and Dirichlet-skewed mixtures across `k ∈ {1, 2, 3, 5, 8, 12}`.

use crate::{Rng, PRIMES};

#[derive(Debug, Clone)]
pub struct DephasingRow {
    pub k: usize,
    pub family: String,
    pub theory_purity: f64,
    pub empirical_mean: f64,
    pub abs_err: f64,
    pub peak_amplitude: f64,
}

#[derive(Debug, Clone)]
pub struct MixtureDephasingResult {
    pub n_samples: usize,
    pub t_max: f64,
    pub max_abs_err: f64,
    pub rows: Vec<DephasingRow>,
}

fn eval_mixture(label: &str, k: usize, weights: &[f64], t_samples: &[f64]) -> DephasingRow {
    let freqs: Vec<f64> = PRIMES[..k].iter().map(|&p| (p as f64).ln()).collect();
    let theory_purity: f64 = weights.iter().map(|w| w * w).sum();

    let mut sum_sq = 0.0_f64;
    let mut peak = 0.0_f64;
    for &t in t_samples {
        let mut re = 0.0_f64;
        let mut im = 0.0_f64;
        for (&w, &om) in weights.iter().zip(freqs.iter()) {
            let phase = t * om;
            re += w * phase.cos();
            im += w * phase.sin();
        }
        let mag2 = re * re + im * im;
        sum_sq += mag2;
        let mag = mag2.sqrt();
        if mag > peak {
            peak = mag;
        }
    }
    let empirical_mean = sum_sq / (t_samples.len() as f64);
    let abs_err = (empirical_mean - theory_purity).abs();
    DephasingRow {
        k,
        family: label.to_string(),
        theory_purity,
        empirical_mean,
        abs_err,
        peak_amplitude: peak,
    }
}

pub fn run_mixture_dephasing_experiment() -> MixtureDephasingResult {
    let n_samples = 100_000usize;
    let t_max = 50_000.0_f64;
    let mut rng = Rng::new(0x94D3_1620_2026);
    let t_samples: Vec<f64> = (0..n_samples).map(|_| rng.next_f64() * t_max).collect();

    let mut rows = Vec::new();
    for k in [1usize, 2, 3, 5, 8, 12] {
        // Uniform mixture
        let w_uni = vec![1.0 / (k as f64); k];
        rows.push(eval_mixture("uniform", k, &w_uni, &t_samples));

        // Skewed mixture (geometric weights r = 0.55)
        let raw: Vec<f64> = (0..k).map(|i| 0.55_f64.powi(i as i32)).collect();
        let s: f64 = raw.iter().sum();
        let w_skew: Vec<f64> = raw.iter().map(|x| x / s).collect();
        rows.push(eval_mixture("skewed", k, &w_skew, &t_samples));
    }

    let max_abs_err = rows.iter().map(|r| r.abs_err).fold(0.0_f64, f64::max);
    MixtureDephasingResult {
        n_samples,
        t_max,
        max_abs_err,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn time_average_converges_to_parseval_purity() {
        let res = run_mixture_dephasing_experiment();
        assert!(res.max_abs_err < 0.01, "max_abs_err = {}", res.max_abs_err);
        let u1 = res.rows.iter().find(|r| r.family == "uniform" && r.k == 1).unwrap();
        assert!((u1.empirical_mean - 1.0).abs() < 1e-12);
        let u2 = res.rows.iter().find(|r| r.family == "uniform" && r.k == 2).unwrap();
        assert!((u2.theory_purity - 0.5).abs() < 1e-12);
    }
}
