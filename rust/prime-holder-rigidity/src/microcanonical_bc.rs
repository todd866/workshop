//! Pass 31: Self-tuning microcanonical Bost–Connes `β*(E)` and active prime dimension `D_eff(E)`.
//!
//! Inverts the exact total energy `U_1000(β) = ∑_{i=1}^{1000} ln(p_i) / (p_i^β - 1)` via
//! 100-step bisection to determine the dynamical inverse temperature `β*(E)` along a cooling
//! trajectory `E ∈ [0.04, 6.5]`, tracking both:
//! - low-D energy share `f_top3(E) = U_3(β*) / U_1000(β*)`, and
//! - effective active prime dimension `D_eff(E) = exp(-∑ w_i ln w_i)` (Shannon participation).

use crate::bost_connes_zeta::first_primes;

#[derive(Debug, Clone)]
pub struct MicroBcRow {
    pub energy_e: f64,
    pub beta_star: f64,
    pub temp_star: f64,
    pub residual: f64,
    pub f_top3: f64,
    pub d_eff_active: f64,
}

#[derive(Debug, Clone)]
pub struct MicroBcResult {
    pub n_primes: usize,
    pub max_prime: u32,
    pub rows: Vec<MicroBcRow>,
}

fn eval_u_and_stats(ln_primes: &[f64], beta: f64) -> (f64, f64, f64) {
    let mut u_tot = 0.0_f64;
    let mut u3 = 0.0_f64;
    let mut us = Vec::with_capacity(ln_primes.len());
    for (i, &lp) in ln_primes.iter().enumerate() {
        let x = (-beta * lp).exp();
        let u = lp * (x / (1.0 - x));
        u_tot += u;
        if i < 3 {
            u3 += u;
        }
        us.push(u);
    }
    let inv = 1.0 / u_tot.max(1e-30);
    let mut h = 0.0_f64;
    for u in us {
        let w = u * inv;
        if w > 1e-18 {
            h -= w * w.ln();
        }
    }
    (u_tot, u3 / u_tot.max(1e-30), h.exp())
}

pub fn solve_beta_for_energy(ln_primes: &[f64], target_e: f64) -> (f64, f64) {
    let mut lo = 1.001_f64;
    let mut hi = 20.0_f64;
    for _ in 0..100 {
        let mid = 0.5 * (lo + hi);
        let (u_mid, _, _) = eval_u_and_stats(ln_primes, mid);
        if u_mid > target_e {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let beta = 0.5 * (lo + hi);
    let (u_b, _, _) = eval_u_and_stats(ln_primes, beta);
    (beta, (u_b - target_e).abs())
}

pub fn run_microcanonical_bc_experiment() -> MicroBcResult {
    let primes = first_primes(1000);
    let ln_primes: Vec<f64> = primes.iter().map(|&p| (p as f64).ln()).collect();
    let energies = [6.5, 5.0, 3.5, 2.5, 1.5, 1.0, 0.6, 0.4, 0.25, 0.15, 0.08, 0.04];

    let mut rows = Vec::with_capacity(energies.len());
    for &e in &energies {
        let (beta_star, residual) = solve_beta_for_energy(&ln_primes, e);
        let (_, f_top3, d_eff_active) = eval_u_and_stats(&ln_primes, beta_star);
        rows.push(MicroBcRow {
            energy_e: e,
            beta_star,
            temp_star: 1.0 / beta_star,
            residual,
            f_top3,
            d_eff_active,
        });
    }

    MicroBcResult {
        n_primes: primes.len(),
        max_prime: *primes.last().unwrap(),
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn microcanonical_inversion_is_exact_and_monotone() {
        let res = run_microcanonical_bc_experiment();
        for r in &res.rows {
            assert!(r.residual < 1e-10, "E={} residual={}", r.energy_e, r.residual);
        }
        assert!(
            res.rows.windows(2).all(|w| w[1].beta_star > w[0].beta_star),
            "expected beta*(E) strictly increasing as E cools"
        );
    }

    #[test]
    fn cooling_collapses_active_prime_dimension_to_low_d_crust() {
        let res = run_microcanonical_bc_experiment();
        let hot = &res.rows[0]; // E = 6.5
        let cold = res.rows.iter().find(|r| (r.energy_e - 0.08).abs() < 1e-9).unwrap();
        assert!(hot.d_eff_active > 20.0, "hot D_eff = {}", hot.d_eff_active);
        assert!(cold.d_eff_active < 3.5, "cold D_eff = {}", cold.d_eff_active);
        assert!(cold.f_top3 > 0.95, "cold f_top3 = {}", cold.f_top3);
    }
}
