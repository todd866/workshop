//! Experiment 4: Three-phase substrate simplex (`p_3D + q_2D + f_bulk = 1`, `p_3D <= p_max`).
//!
//! IMPORTANT: This is an illustrative calibrated phase-competition model mirroring
//! `CollapsedSubstrate2D.three_phase_dark_ratio` and `Favoured.weight_eq`. It does NOT
//! derive `Omega_c h^2` or CMB acoustic peak amplitudes from first principles.

/// Single point evaluated on the 3-phase simplex.
#[derive(Debug, Clone)]
pub struct SimplexCell {
    pub p_3d: f64,
    pub q_2d: f64,
    pub f_bulk: f64,
    pub objective: f64,
}

/// Optimal point found for a given saturation ceiling `p_max`.
#[derive(Debug, Clone)]
pub struct PhaseRidgePoint {
    pub p_max: f64,
    pub opt_p_3d: f64,
    pub opt_q_2d: f64,
    pub opt_f_bulk: f64,
    pub dark_to_visible_ratio: f64,
    pub objective: f64,
}

/// Full output of Experiment 4.
#[derive(Debug, Clone)]
pub struct SubstratePhaseReport {
    pub grid_size: usize,
    pub p_max_nominal: f64,
    pub opt_p_3d: f64,
    pub opt_q_2d: f64,
    pub opt_f_bulk: f64,
    pub opt_dark_to_visible: f64,
    pub cells: Vec<SimplexCell>,
    pub ridge_sweep: Vec<PhaseRidgePoint>,
}

/// Shannon entropy term `H_3(p, q, f) = -(p ln p + q ln q + f ln f)`.
fn entropy_3(p: f64, q: f64, f: f64) -> f64 {
    let term = |x: f64| if x > 1.0e-15 { -x * x.ln() } else { 0.0 };
    term(p) + term(q) + term(f)
}

/// Calibrated free-energy gain objective on the simplex `p_3D + q_2D + f_bulk = 1`:
/// `G = (c_3D^2/2) p^2 + (c_2D^2/2) q^2 + c_cross p q - s_3D p - s_2D q + alpha_h * H_3`.
pub fn phase_objective(p_3d: f64, q_2d: f64) -> f64 {
    let f_bulk = (1.0 - p_3d - q_2d).max(0.0);
    // Calibrated so that at p_max = 0.049, the 3D phase hits saturation and the optimal
    // 2D-collapsed fraction sits near q_2D ~ 0.264 (q_2D / p_3D ~ 5.36).
    let c_3d_sq = 6.0;
    let c_2d_sq = 1.6;
    let c_cross = 2.4;
    let s_3d = 0.15;
    let s_2d = 1.29;
    let alpha_h = 0.85;

    0.5 * c_3d_sq * p_3d * p_3d
        + 0.5 * c_2d_sq * q_2d * q_2d
        + c_cross * p_3d * q_2d
        - s_3d * p_3d
        - s_2d * q_2d
        + alpha_h * entropy_3(p_3d, q_2d, f_bulk)
}

fn optimize_for_pmax(p_max: f64) -> PhaseRidgePoint {
    let n_p = 40usize;
    let n_q = 120usize;
    let mut best = PhaseRidgePoint {
        p_max,
        opt_p_3d: 0.0,
        opt_q_2d: 0.0,
        opt_f_bulk: 1.0,
        dark_to_visible_ratio: 0.0,
        objective: f64::NEG_INFINITY,
    };

    for i in 0..=n_p {
        let p = p_max * (i as f64) / (n_p as f64);
        let q_hi = 1.0 - p;
        for j in 0..=n_q {
            let q = q_hi * (j as f64) / (n_q as f64);
            let f = 1.0 - p - q;
            let obj = phase_objective(p, q);
            if obj > best.objective {
                best = PhaseRidgePoint {
                    p_max,
                    opt_p_3d: p,
                    opt_q_2d: q,
                    opt_f_bulk: f,
                    dark_to_visible_ratio: if p > 0.0 { q / p } else { 0.0 },
                    objective: obj,
                };
            }
        }
    }
    best
}

/// Run the full Experiment 4 suite (`40 x 40` simplex grid + `p_max` ridge sweep).
pub fn run() -> SubstratePhaseReport {
    let grid_size = 40usize;
    let p_max_nominal = 0.049;
    let mut cells = Vec::new();

    for i in 0..=grid_size {
        let p = (i as f64) / (grid_size as f64);
        for j in 0..=(grid_size - i) {
            let q = (j as f64) / (grid_size as f64);
            let f = (1.0 - p - q).max(0.0);
            cells.push(SimplexCell {
                p_3d: p,
                q_2d: q,
                f_bulk: f,
                objective: phase_objective(p, q),
            });
        }
    }

    let opt = optimize_for_pmax(p_max_nominal);
    let p_caps = [0.025, 0.035, 0.049, 0.065, 0.085, 0.110, 0.140];
    let ridge_sweep = p_caps.iter().map(|&pm| optimize_for_pmax(pm)).collect();

    SubstratePhaseReport {
        grid_size,
        p_max_nominal,
        opt_p_3d: opt.opt_p_3d,
        opt_q_2d: opt.opt_q_2d,
        opt_f_bulk: opt.opt_f_bulk,
        opt_dark_to_visible: opt.dark_to_visible_ratio,
        cells,
        ridge_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simplex_conserved_and_saturates_near_ratio_five() {
        let rep = run();
        let sum = rep.opt_p_3d + rep.opt_q_2d + rep.opt_f_bulk;
        assert!((sum - 1.0).abs() < 1.0e-12);
        assert!((rep.opt_p_3d - rep.p_max_nominal).abs() < 1.0e-6);
        assert!(
            rep.opt_dark_to_visible > 3.5 && rep.opt_dark_to_visible < 7.5,
            "expected calibrated ratio near 5.36, got {}",
            rep.opt_dark_to_visible
        );
    }

    #[test]
    fn entropy_is_nonnegative_and_peaks_at_uniform() {
        let h_unif = entropy_3(1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0);
        let h_corner = entropy_3(1.0, 0.0, 0.0);
        assert!(h_corner.abs() < 1.0e-12);
        assert!((h_unif - 3.0_f64.ln()).abs() < 1.0e-12);
    }
}
