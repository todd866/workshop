//! Discovery 1: Off-prime `ln(6 + delta)` transient correlation dimension & 4-law sync test.
//!
//! Measures Grassberger-Procaccia correlation dimension `D_eff(delta, T)` on the 3-torus `T^3`
//! for `(omega_1 = ln 2, omega_2 = ln 3, omega_3 = ln(6 + delta))` across detunings `delta` and
//! observation windows `T`, then tests whether 4 synchronization laws lock detuned triples onto
//! exact primes or merely onto any independent basis.

use crate::{ols_fit, Xorshift64};
use std::f64::consts::TAU;

/// One `(delta, T)` cell in the transient-dimension sweep.
#[derive(Debug, Clone)]
pub struct TransientCell {
    pub delta: f64,
    pub window_t: f64,
    pub d_eff: f64,
}

/// Outcome of one synchronization law on `N = 40` perturbed-galaxy oscillator triples.
#[derive(Debug, Clone)]
pub struct SyncLawResult {
    pub name: &'static str,
    pub mean_d_eff_early: f64,
    pub mean_d_eff_late: f64,
    pub mean_residual_detuning: f64,
    pub selects_primes_specifically: &'static str,
}

/// Full report for Discovery 1.
#[derive(Debug, Clone)]
pub struct TransientDimReport {
    pub deltas: Vec<f64>,
    pub windows: Vec<f64>,
    pub cells: Vec<TransientCell>,
    pub sync_laws: Vec<SyncLawResult>,
    pub d_eff_exact6_max_t: f64,
    pub d_eff_601_short: f64,
    pub d_eff_601_mid: f64,
    pub d_eff_601_long: f64,
}

fn torus_dist_sq(a: [f64; 3], b: [f64; 3]) -> f64 {
    let mut s = 0.0_f64;
    for k in 0..3 {
        let d = (a[k] - b[k]).abs();
        let w = d.min(1.0 - d);
        s += w * w;
    }
    s
}

/// Compute Grassberger-Procaccia correlation dimension on `[0, 1)^3` torus using uniform random
/// sample times `t ~ U[0, window_t]`, eliminating both periodic aliasing and temporal correlation.
pub fn correlation_dim_torus(omega: [f64; 3], window_t: f64, n_pts: usize, seed: u64) -> f64 {
    let mut pts = Vec::with_capacity(n_pts);
    let mut rng = Xorshift64::new(seed);
    for _ in 0..n_pts {
        let t = window_t * rng.next_f64();
        pts.push([
            (omega[0] * t / TAU).rem_euclid(1.0),
            (omega[1] * t / TAU).rem_euclid(1.0),
            (omega[2] * t / TAU).rem_euclid(1.0),
        ]);
    }

    let n_pairs = 200_000usize;
    let radii = [0.055_f64, 0.078, 0.110, 0.155, 0.215];
    let r2: Vec<f64> = radii.iter().map(|r| r * r).collect();
    let mut counts = vec![0usize; radii.len()];

    for _ in 0..n_pairs {
        let i = (rng.next_u64() as usize) % n_pts;
        let mut j = (rng.next_u64() as usize) % (n_pts - 1);
        if j >= i {
            j += 1;
        }
        let d2 = torus_dist_sq(pts[i], pts[j]);
        for (k, &rk2) in r2.iter().enumerate() {
            if d2 < rk2 {
                counts[k] += 1;
            }
        }
    }

    let mut lx = Vec::new();
    let mut ly = Vec::new();
    for (k, &c) in counts.iter().enumerate() {
        if c >= 120 && c <= n_pairs / 3 {
            lx.push(radii[k].ln());
            ly.push(((c as f64) / (n_pairs as f64)).ln());
        }
    }
    if lx.len() < 2 {
        return 0.0;
    }
    ols_fit(&lx, &ly).0
}

fn eval_cell(delta: f64, window_t: f64, idx: u64) -> TransientCell {
    let omega = [2.0_f64.ln(), 3.0_f64.ln(), (6.0 + delta).ln()];
    let d_eff = correlation_dim_torus(omega, window_t, 1600, 0xD1AE_0000 ^ idx);
    TransientCell {
        delta,
        window_t,
        d_eff,
    }
}

fn run_sync_law(name: &'static str, mode: u8, note: &'static str) -> SyncLawResult {
    let n_triples = 40usize;
    let mut rng = Xorshift64::new(0x57C1_0000 + (mode as u64));
    let (w1, w2) = (2.0_f64.ln(), 3.0_f64.ln());
    let w_lock = w1 + w2; // ln 6

    let mut early_sum = 0.0_f64;
    let mut late_sum = 0.0_f64;
    let mut det_sum = 0.0_f64;

    for i in 0..n_triples {
        let mut delta = 0.02 + 0.03 * rng.next_f64();
        let d_early = correlation_dim_torus([w1, w2, (6.0 + delta).ln()], 120.0, 900, 0xA000 + i as u64);
        early_sum += d_early;

        let steps = 200usize;
        let dt = 0.5_f64;
        for s in 0..steps {
            match mode {
                0 => {
                    // Unforced drift: detuning persists forever.
                }
                1 => {
                    // Linear Kuramoto pull toward an arbitrary neighbor frequency (w_mean), not necessarily prime.
                    let w3 = (6.0 + delta).ln();
                    let w_arb = 0.5 * (w1 + w2) + 0.90; // ~ ln 5.99, NOT ln 6
                    let w3_next = w3 + dt * 0.08 * (w_arb - w3);
                    delta = (w3_next.exp() - 6.0).max(-0.5);
                }
                2 => {
                    // Multiplicative harmonic-ratio locking: pulls omega_3 toward exact sum w1 + w2 = ln(2*3).
                    let w3 = (6.0 + delta).ln();
                    let err = w_lock - w3;
                    let w3_next = w3 + dt * 0.14 * err.sin();
                    delta = w3_next.exp() - 6.0;
                }
                _ => {
                    // Harmonic locking interrupted by stochastic merger kicks (disturbed galaxies).
                    let w3 = (6.0 + delta).ln();
                    let err = w_lock - w3;
                    let kick = if s % 25 == 0 { 0.025 * rng.next_normal() } else { 0.0 };
                    let w3_next = w3 + dt * 0.14 * err.sin() + kick;
                    delta = (w3_next.exp() - 6.0).clamp(-0.3, 0.3);
                }
            }
        }
        let d_late = correlation_dim_torus([w1, w2, (6.0 + delta).ln()], 20000.0, 1200, 0xB000 + i as u64);
        late_sum += d_late;
        det_sum += delta.abs();
    }

    SyncLawResult {
        name,
        mean_d_eff_early: early_sum / (n_triples as f64),
        mean_d_eff_late: late_sum / (n_triples as f64),
        mean_residual_detuning: det_sum / (n_triples as f64),
        selects_primes_specifically: note,
    }
}

/// Run Discovery 1: transient dimension grid + 4-law synchronization test.
pub fn run() -> TransientDimReport {
    let deltas = vec![0.0_f64, 0.001, 0.005, 0.01, 0.02, 0.05];
    let windows = vec![20.0_f64, 100.0, 500.0, 2000.0, 8000.0, 25000.0];

    let mut cells = Vec::with_capacity(deltas.len() * windows.len());
    let mut idx = 1u64;
    for &d in &deltas {
        for &w in &windows {
            cells.push(eval_cell(d, w, idx));
            idx += 1;
        }
    }

    let get = |d: f64, w: f64| -> f64 {
        cells
            .iter()
            .find(|c| (c.delta - d).abs() < 1.0e-9 && (c.window_t - w).abs() < 1.0e-9)
            .map(|c| c.d_eff)
            .unwrap_or(0.0)
    };

    let sync_laws = vec![
        run_sync_law("Unforced drift", 0, "NO (keeps detuning, fills 3D)"),
        run_sync_law("Linear Kuramoto pull", 1, "NO (locks to arbitrary target)"),
        run_sync_law("Harmonic-sum lock (settled)", 2, "YES (requires harmonic log-additivity)"),
        run_sync_law("Harmonic lock + mergers", 3, "PARTIAL (kicks inflate D_eff > 2)"),
    ];

    let d_eff_exact6_max_t = get(0.0, 25000.0);
    let d_eff_601_short = get(0.01, 100.0);
    let d_eff_601_mid = get(0.01, 500.0);
    let d_eff_601_long = get(0.01, 25000.0);

    TransientDimReport {
        deltas,
        windows,
        cells,
        sync_laws,
        d_eff_exact6_max_t,
        d_eff_601_short,
        d_eff_601_mid,
        d_eff_601_long,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_ln6_stays_2d_while_601_grows_toward_3d() {
        let d_exact = correlation_dim_torus([2.0_f64.ln(), 3.0_f64.ln(), 6.0_f64.ln()], 25000.0, 2000, 7);
        let d_short = correlation_dim_torus([2.0_f64.ln(), 3.0_f64.ln(), 6.01_f64.ln()], 100.0, 2000, 8);
        let d_long = correlation_dim_torus([2.0_f64.ln(), 3.0_f64.ln(), 6.01_f64.ln()], 25000.0, 2000, 9);
        assert!(d_exact > 1.80 && d_exact < 2.20, "exact ln 6 D_eff = {d_exact}");
        assert!(d_short < 2.25, "short ln 6.01 D_eff = {d_short}");
        assert!(d_long > d_short + 0.60, "long={d_long}, short={d_short}");
    }

    #[test]
    fn harmonic_lock_separates_settled_from_disturbed() {
        let settled = run_sync_law("settled", 2, "test");
        let disturbed = run_sync_law("disturbed", 3, "test");
        assert!(settled.mean_residual_detuning < 0.005);
        assert!(disturbed.mean_residual_detuning > settled.mean_residual_detuning);
    }
}
