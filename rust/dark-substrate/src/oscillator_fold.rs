//! Experiment 6: Live reversible symplectic prime-oscillator system coupled to one shared
//! collective spacetime mode `Q_ST`, emergent fold-clock slowdown with cut dimension, and exact
//! prime-gas fold overflow ratio `R(K, beta) = E_off(beta) / E_crust(beta)`.

use crate::PLANCK_DARK_RATIO;
use std::f64::consts::PI;

const N_MODES: usize = 64;
const N_STEPS: usize = 4000;
const DT_FLOW: f64 = 0.02;
const OMEGA_ST: f64 = 1.0;
const COUPLING_KAPPA: f64 = 0.015;
const BETA_SIM: f64 = 1.12;
const ALIGN_EPS_RAD: f64 = 0.85;
const SIM_SEED: u64 = 0xF01D_57AC_E001;
const SIEVE_MAX: usize = 200_000;

/// Emergent fold-clock measurement on the first `d` prime oscillators.
#[derive(Debug, Clone)]
pub struct FoldClockSample {
    pub cut_dim: usize,
    pub aligned_fraction: f64,
    pub haar_bound: f64,
    pub entry_events: usize,
    pub ticks_per_tau: f64,
}

/// One sample of the exact prime-gas overflow ratio `E_off(beta) / E_crust(beta)`.
#[derive(Debug, Clone)]
pub struct OverflowCurvePoint {
    pub beta: f64,
    pub ratio_k3: f64,
    pub ratio_k4: f64,
}

/// Complete output of Experiment 6.
#[derive(Debug, Clone)]
pub struct OscillatorFoldReport {
    pub n_modes: usize,
    pub n_steps: usize,
    pub dt_flow: f64,
    pub tau_final: f64,
    pub beta_sim: f64,
    pub coupling_kappa: f64,
    pub align_eps_rad: f64,
    pub seed: u64,
    pub hamiltonian_drift: f64,
    pub e_crust_initial: f64,
    pub e_off_initial: f64,
    pub off_to_crust_energy_ratio: f64,
    pub q_st_drive_rms_crust: f64,
    pub q_st_drive_rms_off: f64,
    pub fold_clocks: Vec<FoldClockSample>,
    pub beta_star_k3: f64,
    pub beta_star_k4: f64,
    pub overflow_curve: Vec<OverflowCurvePoint>,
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
}

/// Sieve of Eratosthenes returning all primes `<= limit`.
pub fn sieve_primes(limit: usize) -> Vec<usize> {
    let mut is_prime = vec![true; limit + 1];
    is_prime[0] = false;
    if limit >= 1 {
        is_prime[1] = false;
    }
    let mut p = 2usize;
    while p * p <= limit {
        if is_prime[p] {
            let mut m = p * p;
            while m <= limit {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    is_prime
        .iter()
        .enumerate()
        .filter_map(|(i, &ok)| if ok { Some(i) } else { None })
        .collect()
}

/// Exact sum of `ln(p) / (p^beta - 1)` up to `primes.last()` plus PNT analytic tail
/// `int_{P_max}^inf x^(-beta) dx = P_max^(1 - beta) / (beta - 1)`.
pub fn prime_gas_overflow_ratio(primes: &[usize], k_crust: usize, beta: f64) -> f64 {
    let mut e_crust = 0.0_f64;
    let mut e_off = 0.0_f64;
    for (i, &p) in primes.iter().enumerate() {
        let pf = p as f64;
        let term = pf.ln() / (pf.powf(beta) - 1.0);
        if i < k_crust {
            e_crust += term;
        } else {
            e_off += term;
        }
    }
    let p_max = *primes.last().unwrap_or(&2) as f64;
    let tail = p_max.powf(1.0 - beta) / (beta - 1.0);
    (e_off + tail) / e_crust
}

/// Bisect `beta_* in (1.005, 2.5)` where `prime_gas_overflow_ratio(primes, k_crust, beta_*) == target`.
fn bisect_beta_star(primes: &[usize], k_crust: usize, target: f64) -> f64 {
    let mut lo = 1.005_f64;
    let mut hi = 2.50_f64;
    for _ in 0..64 {
        let mid = 0.5 * (lo + hi);
        let val = prime_gas_overflow_ratio(primes, k_crust, mid);
        if val > target {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

fn hamiltonian(
    q_st: f64,
    p_st: f64,
    q: &[f64],
    p: &[f64],
    omega: &[f64],
) -> f64 {
    let mut h = 0.5 * (p_st * p_st + OMEGA_ST * OMEGA_ST * q_st * q_st);
    let mut drive = 0.0_f64;
    for k in 0..q.len() {
        h += 0.5 * (p[k] * p[k] + omega[k] * omega[k] * q[k] * q[k]);
        drive += omega[k] * q[k];
    }
    h - COUPLING_KAPPA * q_st * drive
}

/// Run Experiment 6: symplectic prime-oscillator fold simulation + exact overflow curve.
pub fn run() -> OscillatorFoldReport {
    let all_primes = sieve_primes(SIEVE_MAX);
    let sim_primes: Vec<usize> = all_primes.iter().copied().take(N_MODES).collect();
    let omega: Vec<f64> = sim_primes.iter().map(|&p| (p as f64).ln()).collect();

    let mut rng = Xorshift64(SIM_SEED);
    let mut q = vec![0.0_f64; N_MODES];
    let mut p = vec![0.0_f64; N_MODES];
    let mut e_crust_initial = 0.0_f64;
    let mut e_off_initial = 0.0_f64;

    for k in 0..N_MODES {
        let pf = sim_primes[k] as f64;
        let ek = omega[k] / (pf.powf(BETA_SIM) - 1.0);
        if k < 3 {
            e_crust_initial += ek;
        } else {
            e_off_initial += ek;
        }
        let phase = 2.0 * PI * rng.next_f64();
        let amp = (2.0 * ek).sqrt();
        q[k] = (amp / omega[k]) * phase.cos();
        p[k] = amp * phase.sin();
    }

    let mut q_st = 0.0_f64;
    let mut p_st = 0.0_f64;
    let h0 = hamiltonian(q_st, p_st, &q, &p, &omega);

    let mut aligned_counts = [0usize; 4];
    let mut entry_events = [0usize; 4];
    let mut prev_aligned = [false; 4];
    let mut drive_crust_sq = 0.0_f64;
    let mut drive_off_sq = 0.0_f64;
    let mut max_drift = 0.0_f64;

    // Stormer-Verlet (kick-drift-kick) integration along unclocked flow parameter tau.
    let mut drive_sum = 0.0_f64;
    for k in 0..N_MODES {
        drive_sum += omega[k] * q[k];
    }

    for step in 0..N_STEPS {
        // Half-kick
        let f_st = -OMEGA_ST * OMEGA_ST * q_st + COUPLING_KAPPA * drive_sum;
        p_st += 0.5 * DT_FLOW * f_st;
        for k in 0..N_MODES {
            let fk = -omega[k] * omega[k] * q[k] + COUPLING_KAPPA * omega[k] * q_st;
            p[k] += 0.5 * DT_FLOW * fk;
        }
        // Drift
        q_st += DT_FLOW * p_st;
        drive_sum = 0.0;
        let mut d_crust = 0.0_f64;
        let mut d_off = 0.0_f64;
        for k in 0..N_MODES {
            q[k] += DT_FLOW * p[k];
            let term = omega[k] * q[k];
            drive_sum += term;
            if k < 3 {
                d_crust += term;
            } else {
                d_off += term;
            }
        }
        // Second half-kick
        let f_st2 = -OMEGA_ST * OMEGA_ST * q_st + COUPLING_KAPPA * drive_sum;
        p_st += 0.5 * DT_FLOW * f_st2;
        for k in 0..N_MODES {
            let fk2 = -omega[k] * omega[k] * q[k] + COUPLING_KAPPA * omega[k] * q_st;
            p[k] += 0.5 * DT_FLOW * fk2;
        }

        drive_crust_sq += (COUPLING_KAPPA * d_crust).powi(2);
        drive_off_sq += (COUPLING_KAPPA * d_off).powi(2);

        // Check simultaneous alignment inside [-ALIGN_EPS_RAD, +ALIGN_EPS_RAD] for d = 1..4.
        let mut all_in = true;
        for d in 0..4 {
            let ang = (p[d] / omega[d]).atan2(q[d]).abs();
            all_in = all_in && (ang < ALIGN_EPS_RAD);
            if all_in {
                aligned_counts[d] += 1;
                if !prev_aligned[d] {
                    entry_events[d] += 1;
                }
            }
            prev_aligned[d] = all_in;
        }

        if step % 20 == 19 || step + 1 == N_STEPS {
            let h = hamiltonian(q_st, p_st, &q, &p, &omega);
            let drift = ((h - h0) / h0).abs();
            if drift > max_drift {
                max_drift = drift;
            }
        }
    }

    let tau_final = (N_STEPS as f64) * DT_FLOW;
    let fold_clocks: Vec<FoldClockSample> = (0..4)
        .map(|idx| {
            let d = idx + 1;
            FoldClockSample {
                cut_dim: d,
                aligned_fraction: (aligned_counts[idx] as f64) / (N_STEPS as f64),
                haar_bound: (ALIGN_EPS_RAD / PI).powi(d as i32),
                entry_events: entry_events[idx],
                ticks_per_tau: (entry_events[idx] as f64) / tau_final,
            }
        })
        .collect();

    let n_f = N_STEPS as f64;
    let beta_star_k3 = bisect_beta_star(&all_primes, 3, PLANCK_DARK_RATIO);
    let beta_star_k4 = bisect_beta_star(&all_primes, 4, PLANCK_DARK_RATIO);

    let mut overflow_curve = Vec::new();
    let n_curve = 30usize;
    for i in 0..n_curve {
        let beta = 1.03 + (2.20 - 1.03) * (i as f64) / ((n_curve - 1) as f64);
        overflow_curve.push(OverflowCurvePoint {
            beta,
            ratio_k3: prime_gas_overflow_ratio(&all_primes, 3, beta),
            ratio_k4: prime_gas_overflow_ratio(&all_primes, 4, beta),
        });
    }

    OscillatorFoldReport {
        n_modes: N_MODES,
        n_steps: N_STEPS,
        dt_flow: DT_FLOW,
        tau_final,
        beta_sim: BETA_SIM,
        coupling_kappa: COUPLING_KAPPA,
        align_eps_rad: ALIGN_EPS_RAD,
        seed: SIM_SEED,
        hamiltonian_drift: max_drift,
        e_crust_initial,
        e_off_initial,
        off_to_crust_energy_ratio: e_off_initial / e_crust_initial,
        q_st_drive_rms_crust: (drive_crust_sq / n_f).sqrt(),
        q_st_drive_rms_off: (drive_off_sq / n_f).sqrt(),
        fold_clocks,
        beta_star_k3,
        beta_star_k4,
        overflow_curve,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symplectic_hamiltonian_conserved() {
        let rep = run();
        assert!(
            rep.hamiltonian_drift < 1.0e-3,
            "expected Hamiltonian drift < 1e-3, got {}",
            rep.hamiltonian_drift
        );
        assert!(rep.off_to_crust_energy_ratio > 1.0);
    }

    #[test]
    fn fold_clock_slows_monotonically_with_dimension() {
        let rep = run();
        assert!(rep.fold_clocks[0].aligned_fraction > rep.fold_clocks[1].aligned_fraction);
        assert!(rep.fold_clocks[1].aligned_fraction > rep.fold_clocks[2].aligned_fraction);
        assert!(rep.fold_clocks[2].aligned_fraction >= rep.fold_clocks[3].aligned_fraction);
        assert!(rep.fold_clocks[3].haar_bound < rep.fold_clocks[0].haar_bound);
    }

    #[test]
    fn prime_gas_overflow_crosses_planck_ratio_cleanly() {
        let primes = sieve_primes(SIEVE_MAX);
        let r_near = prime_gas_overflow_ratio(&primes, 3, 1.05);
        let r_far = prime_gas_overflow_ratio(&primes, 3, 1.80);
        assert!(r_near > r_far);
        let b3 = bisect_beta_star(&primes, 3, PLANCK_DARK_RATIO);
        assert!(
            b3 > 1.05 && b3 < 1.30,
            "expected beta_* for K=3 in (1.05, 1.30), got {}",
            b3
        );
        let check = prime_gas_overflow_ratio(&primes, 3, b3);
        assert!((check - PLANCK_DARK_RATIO).abs() < 1.0e-6);
    }
}
