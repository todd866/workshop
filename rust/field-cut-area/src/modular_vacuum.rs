//! Modular vacuum least-room verification on a 1D coupled harmonic chain (`N = 24`, cut `L = 12`).
//!
//! Compares exact Gaussian relative entropy `D(ρ ‖ ρ_vac) = Δ⟨K_A⟩ - ΔS_A` across:
//! - the vacuum itself (`D = 0`),
//! - thermal excitations (`T ∈ {0.1, 0.3, 0.6, 1.0}`),
//! - local squeezed/boosted excitations (`λ ∈ {0.05, 0.15, 0.30, 0.50}`).

use crate::{bosonic_entropy, submatrix_head, sym_func, symplectic_eigenvalues};

pub const CHAIN_N: usize = 24;
pub const CHAIN_CUT: usize = 12;
pub const CHAIN_MASS: f64 = 0.25;

#[derive(Debug, Clone)]
pub struct VacuumProbe {
    pub family: String,
    pub param: f64,
    pub delta_k: f64,
    pub delta_s: f64,
    pub rel_entropy: f64,
}

#[derive(Debug, Clone)]
pub struct ModularVacuumResult {
    pub n_sites: usize,
    pub cut: usize,
    pub vac_entropy: f64,
    pub vac_rel_entropy: f64,
    pub all_non_vac_positive: bool,
    pub probes: Vec<VacuumProbe>,
}

pub fn build_chain_k(n: usize, mass: f64) -> Vec<f64> {
    let mut k = vec![0.0; n * n];
    let m2 = mass * mass;
    for i in 0..n {
        k[i * n + i] = 2.0 + m2;
        if i + 1 < n {
            k[i * n + (i + 1)] = -1.0;
            k[(i + 1) * n + i] = -1.0;
        }
    }
    k
}

/// Exact Gaussian relative entropy for a diagonal-in-modular-basis state with occupations `n_state`
/// relative to vacuum modular occupations `n_vac` (having inverse modular temperature `β_k`).
fn eval_probe(family: &str, param: f64, n_vac: &[f64], betas: &[f64], n_state: &[f64]) -> VacuumProbe {
    let mut delta_k = 0.0;
    let mut delta_s = 0.0;
    for i in 0..n_vac.len() {
        let nv = n_vac[i];
        let ns = n_state[i];
        delta_k += betas[i] * (ns - nv);
        delta_s += bosonic_entropy(ns) - bosonic_entropy(nv);
    }
    let rel_entropy = delta_k - delta_s;
    VacuumProbe {
        family: family.to_string(),
        param,
        delta_k,
        delta_s,
        rel_entropy,
    }
}

pub fn run_modular_vacuum_experiment() -> ModularVacuumResult {
    let k = build_chain_k(CHAIN_N, CHAIN_MASS);
    let x_full = sym_func(&k, CHAIN_N, |e| 0.5 / e.max(1e-18).sqrt());
    let p_full = sym_func(&k, CHAIN_N, |e| 0.5 * e.max(1e-18).sqrt());

    let xa = submatrix_head(&x_full, CHAIN_N, CHAIN_CUT);
    let pa = submatrix_head(&p_full, CHAIN_N, CHAIN_CUT);
    let nus = symplectic_eigenvalues(&xa, &pa, CHAIN_CUT);

    let n_vac: Vec<f64> = nus.iter().map(|&nu| (nu - 0.5).max(1e-12)).collect();
    let betas: Vec<f64> = n_vac.iter().map(|&n| ((n + 1.0) / n).ln()).collect();
    let vac_entropy: f64 = n_vac.iter().map(|&n| bosonic_entropy(n)).sum();

    let mut probes = Vec::new();
    // Vacuum reference
    probes.push(eval_probe("vacuum", 0.0, &n_vac, &betas, &n_vac));

    // Thermal perturbations: scale inverse modular temperature β_k -> β_k / (1 + T)
    for t in [0.10, 0.30, 0.60, 1.00] {
        let ns: Vec<f64> = betas
            .iter()
            .map(|&b| {
                let beff = b / (1.0 + t);
                1.0 / (beff.exp() - 1.0)
            })
            .collect();
        probes.push(eval_probe("thermal", t, &n_vac, &betas, &ns));
    }

    // Local squeezed/kick perturbations: add λ * exp(-0.35 * idx) occupation excess
    for lam in [0.05, 0.15, 0.30, 0.50] {
        let ns: Vec<f64> = n_vac
            .iter()
            .enumerate()
            .map(|(i, &nv)| nv + lam * (-0.35 * (i as f64)).exp())
            .collect();
        probes.push(eval_probe("squeezed", lam, &n_vac, &betas, &ns));
    }

    let vac_rel_entropy = probes[0].rel_entropy;
    let all_non_vac_positive = probes.iter().skip(1).all(|p| p.rel_entropy > 0.0);

    ModularVacuumResult {
        n_sites: CHAIN_N,
        cut: CHAIN_CUT,
        vac_entropy,
        vac_rel_entropy,
        all_non_vac_positive,
        probes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vacuum_has_zero_relative_entropy_and_excitations_are_strictly_positive() {
        let res = run_modular_vacuum_experiment();
        assert!(res.vac_rel_entropy.abs() < 1e-12);
        assert!(res.all_non_vac_positive);
    }

    #[test]
    fn relative_entropy_increases_monotonically_within_each_family() {
        let res = run_modular_vacuum_experiment();
        let therm: Vec<f64> = res.probes.iter().filter(|p| p.family == "thermal").map(|p| p.rel_entropy).collect();
        let sq: Vec<f64> = res.probes.iter().filter(|p| p.family == "squeezed").map(|p| p.rel_entropy).collect();
        assert!(therm.windows(2).all(|w| w[1] > w[0]));
        assert!(sq.windows(2).all(|w| w[1] > w[0]));
    }
}
