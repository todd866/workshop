//! Competitive holder purification under coherence replicator dynamics + thermal noise.
//!
//! Simulates `64` holders initialized as random mixtures across `16` prime modes evolving via:
//! `dw_p / dt = w_p * (c_p - ⟨c⟩) + η * (1/M - w_p)` (coherence gain `c_p = w_p` with linear
//! mixing noise `η`), sweeping `η ∈ {0.0, 0.05, 0.15, 0.40}` to identify the locking threshold.

use crate::{Rng, PRIMES};

pub const N_HOLDERS: usize = 64;
pub const N_MODES: usize = PRIMES.len();
pub const N_STEPS: usize = 160;
pub const DT: f64 = 0.25;

#[derive(Debug, Clone)]
pub struct PurificationCurve {
    pub noise_eta: f64,
    pub final_mean_purity: f64,
    pub final_mean_entropy: f64,
    pub final_locked_frac: f64,
    pub purity_trace: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct HolderPurificationResult {
    pub n_holders: usize,
    pub n_modes: usize,
    pub n_steps: usize,
    pub curves: Vec<PurificationCurve>,
}

fn entropy(w: &[f64]) -> f64 {
    -w.iter()
        .filter(|&&x| x > 1e-15)
        .map(|&x| x * x.ln())
        .sum::<f64>()
}

fn purity(w: &[f64]) -> f64 {
    w.iter().map(|&x| x * x).sum()
}

pub fn run_holder_purification_experiment() -> HolderPurificationResult {
    let mut rng = Rng::new(0x16_94_02_2026);
    let mut init_holders = Vec::with_capacity(N_HOLDERS);
    for _ in 0..N_HOLDERS {
        let raw: Vec<f64> = (0..N_MODES).map(|_| -rng.next_f64().max(1e-12).ln()).collect();
        let s: f64 = raw.iter().sum();
        init_holders.push(raw.into_iter().map(|x| x / s).collect::<Vec<f64>>());
    }

    let inv_m = 1.0 / (N_MODES as f64);
    let mut curves = Vec::new();
    for eta in [0.0, 0.05, 0.15, 0.40] {
        let mut holders = init_holders.clone();
        let mut purity_trace = Vec::with_capacity(N_STEPS + 1);
        let init_p = holders.iter().map(|w| purity(w)).sum::<f64>() / (N_HOLDERS as f64);
        purity_trace.push(init_p);

        for _step in 0..N_STEPS {
            for w in &mut holders {
                let c_bar: f64 = w.iter().map(|&x| x * x).sum();
                let mut next = vec![0.0; N_MODES];
                let mut sum = 0.0;
                for i in 0..N_MODES {
                    let dw = w[i] * (w[i] - c_bar) + eta * (inv_m - w[i]);
                    let nw = (w[i] + DT * dw).max(1e-12);
                    next[i] = nw;
                    sum += nw;
                }
                for x in &mut next {
                    *x /= sum;
                }
                *w = next;
            }
            let mp = holders.iter().map(|w| purity(w)).sum::<f64>() / (N_HOLDERS as f64);
            purity_trace.push(mp);
        }

        let final_mean_purity = *purity_trace.last().unwrap();
        let final_mean_entropy = holders.iter().map(|w| entropy(w)).sum::<f64>() / (N_HOLDERS as f64);
        let locked = holders
            .iter()
            .filter(|w| w.iter().cloned().fold(0.0_f64, f64::max) > 0.99)
            .count();
        let final_locked_frac = (locked as f64) / (N_HOLDERS as f64);

        curves.push(PurificationCurve {
            noise_eta: eta,
            final_mean_purity,
            final_mean_entropy,
            final_locked_frac,
            purity_trace,
        });
    }

    HolderPurificationResult {
        n_holders: N_HOLDERS,
        n_modes: N_MODES,
        n_steps: N_STEPS,
        curves,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn noiseless_selection_purifies_to_single_prime_holders() {
        let res = run_holder_purification_experiment();
        let c0 = &res.curves[0];
        assert!(c0.final_mean_purity > 0.99, "purity = {}", c0.final_mean_purity);
        assert!(c0.final_locked_frac > 0.95, "locked = {}", c0.final_locked_frac);
    }

    #[test]
    fn strong_noise_prevents_full_purification() {
        let res = run_holder_purification_experiment();
        let c_hi = res.curves.last().unwrap();
        assert!(c_hi.final_mean_purity < res.curves[0].final_mean_purity - 0.5);
        assert!(c_hi.final_locked_frac < 0.05);
    }
}
