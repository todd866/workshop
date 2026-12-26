//! Search 7: Dynamical cooling / freeze-out on the 64-prime lattice.
//!
//! Honest test: sweeps quench rate `H_quench` across 3 decades and coupling exponent `alpha`
//! in `Gamma_p = Gamma_0 / p^alpha`, reporting the exact frozen dark-to-visible ratio `R_freeze`
//! AND its log-sensitivity `|d ln R_freeze / d ln H_quench|` around Planck's `5.39`.

use crate::PLANCK_DARK_RATIO;

const N_MODES: usize = 64;
const BETA_INIT: f64 = 1.04;
const BETA_FINAL: f64 = 3.00;
const COOL_STEPS: usize = 200;

/// One point on the freeze-out curve for a given `(alpha, H_quench)`.
#[derive(Debug, Clone)]
pub struct FreezePoint {
    pub alpha: f64,
    pub h_quench: f64,
    pub frozen_off_modes: usize,
    pub r_freeze: f64,
    pub sensitivity_dlnr_dlnh: f64,
}

/// Complete output of Search 7.
#[derive(Debug, Clone)]
pub struct FreezeoutReport {
    pub alphas: Vec<f64>,
    pub curves: Vec<Vec<FreezePoint>>,
    pub crossing_summary: Vec<(f64, f64, f64)>, // (alpha, H_star, |d ln R / d ln H| at crossing)
}

fn first_n_primes(n: usize) -> Vec<usize> {
    let mut primes = Vec::with_capacity(n);
    let mut c = 2usize;
    while primes.len() < n {
        let mut ok = true;
        let mut d = 2usize;
        while d * d <= c {
            if c % d == 0 {
                ok = false;
                break;
            }
            d += 1;
        }
        if ok {
            primes.push(c);
        }
        c += 1;
    }
    primes
}

fn mode_energy(p: usize, beta: f64) -> f64 {
    let pf = p as f64;
    pf.ln() / (pf.powf(beta) - 1.0)
}

/// Simulate cooling from `BETA_INIT` to `BETA_FINAL`; modes freeze when `Gamma_p(t) < H_quench`.
fn simulate_freeze(primes: &[usize], alpha: f64, h_quench: f64) -> (usize, f64) {
    let mut energies: Vec<f64> = primes.iter().map(|&p| mode_energy(p, BETA_INIT)).collect();
    let mut frozen = vec![false; primes.len()];

    for s in 1..=COOL_STEPS {
        let frac = (s as f64) / (COOL_STEPS as f64);
        let beta = BETA_INIT + frac * (BETA_FINAL - BETA_INIT);
        // Relaxation weakens with both prime index p^alpha and cooling exp(-0.8*(beta - beta_0)).
        let thermal_fac = (-0.8 * (beta - BETA_INIT)).exp();
        for (i, &p) in primes.iter().enumerate() {
            if !frozen[i] {
                let gamma_p = thermal_fac / (p as f64).powf(alpha);
                if gamma_p < h_quench {
                    frozen[i] = true;
                } else {
                    energies[i] = mode_energy(p, beta);
                }
            }
        }
    }

    let e_crust: f64 = energies[..3].iter().sum();
    let e_off: f64 = energies[3..].iter().sum();
    let frozen_off = frozen[3..].iter().filter(|&&f| f).count();
    (frozen_off, e_off / e_crust)
}

/// Run Search 7 across 4 coupling exponents and 25 log-spaced quench rates.
pub fn run() -> FreezeoutReport {
    let primes = first_n_primes(N_MODES);
    let alphas = vec![0.5_f64, 1.0, 1.5, 2.0];
    let n_h = 25usize;
    let h_lo = (-4.5_f64) * 10.0_f64.ln();
    let h_hi = (-0.2_f64) * 10.0_f64.ln();

    let mut curves = Vec::new();
    let mut crossing_summary = Vec::new();

    for &alpha in &alphas {
        let mut pts = Vec::with_capacity(n_h);
        for i in 0..n_h {
            let h = (h_lo + (h_hi - h_lo) * (i as f64) / ((n_h - 1) as f64)).exp();
            let (foff, rf) = simulate_freeze(&primes, alpha, h);
            pts.push(FreezePoint {
                alpha,
                h_quench: h,
                frozen_off_modes: foff,
                r_freeze: rf,
                sensitivity_dlnr_dlnh: 0.0,
            });
        }
        // Central finite-difference log sensitivity d ln R / d ln H.
        for i in 0..n_h {
            let i0 = i.saturating_sub(1);
            let i1 = (i + 1).min(n_h - 1);
            let dlnh = (pts[i1].h_quench / pts[i0].h_quench).ln();
            let dlnr = (pts[i1].r_freeze.max(1e-9) / pts[i0].r_freeze.max(1e-9)).ln();
            pts[i].sensitivity_dlnr_dlnh = if dlnh.abs() > 1e-12 { (dlnr / dlnh).abs() } else { 0.0 };
        }
        // Find closest point to Planck 5.39 for honest calibration summary.
        let mut best_idx = 0usize;
        let mut best_err = f64::INFINITY;
        for (i, pt) in pts.iter().enumerate() {
            let e = (pt.r_freeze - PLANCK_DARK_RATIO).abs();
            if e < best_err {
                best_err = e;
                best_idx = i;
            }
        }
        crossing_summary.push((
            alpha,
            pts[best_idx].h_quench,
            pts[best_idx].sensitivity_dlnr_dlnh,
        ));
        curves.push(pts);
    }

    FreezeoutReport {
        alphas,
        curves,
        crossing_summary,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn faster_quench_freezes_more_off_crust_modes() {
        let rep = run();
        let c = &rep.curves[1]; // alpha = 1.0
        assert!(c.last().unwrap().r_freeze >= c.first().unwrap().r_freeze);
        assert!(c.last().unwrap().frozen_off_modes >= c.first().unwrap().frozen_off_modes);
        assert!(c.iter().any(|p| p.r_freeze > 1.0));
    }
}
