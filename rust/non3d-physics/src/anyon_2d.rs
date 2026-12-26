//! Experiment 4: 2D topological Fibonacci anyon braiding vs. 3D `+-1` boson/fermion collapse.

use crate::C64;
use std::f64::consts::PI;

type M2 = [[C64; 2]; 2];

/// One step along the 24-braid non-Abelian trajectory.
#[derive(Debug, Clone)]
pub struct BraidStep {
    pub step: usize,
    pub prob_state0: f64,
    pub phase_00: f64,
    pub generator: u8,
}

/// Complete output of Experiment 4.
#[derive(Debug, Clone)]
pub struct AnyonReport {
    pub unitarity_err_s1: f64,
    pub unitarity_err_s2: f64,
    pub yang_baxter_err: f64,
    pub sigma1_sq_minus_id: f64,
    pub commutator_norm: f64,
    pub eigen_phases_rad: [f64; 2],
    pub semion_phase_rad: f64,
    pub trajectory: Vec<BraidStep>,
}

fn mat_mul(a: M2, b: M2) -> M2 {
    let mut c = [[C64::ZERO; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            c[i][j] = a[i][0].mul(b[0][j]).add(a[i][1].mul(b[1][j]));
        }
    }
    c
}

fn mat_dag(a: M2) -> M2 {
    [
        [a[0][0].conj(), a[1][0].conj()],
        [a[0][1].conj(), a[1][1].conj()],
    ]
}

fn frob_diff(a: M2, b: M2) -> f64 {
    let mut s = 0.0_f64;
    for i in 0..2 {
        for j in 0..2 {
            s += a[i][j].sub(b[i][j]).norm_sq();
        }
    }
    s.sqrt()
}

/// Run Experiment 4: exact `2x2` Fibonacci anyon generators, Yang-Baxter relation, and 24-step braid.
pub fn run() -> AnyonReport {
    let id: M2 = [[C64::ONE, C64::ZERO], [C64::ZERO, C64::ONE]];
    let th0 = -0.8 * PI;
    let th1 = 0.6 * PI;
    let s1: M2 = [[C64::exp_i(th0), C64::ZERO], [C64::ZERO, C64::exp_i(th1)]];

    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let inv_phi = 1.0 / phi;
    let inv_sqrt_phi = inv_phi.sqrt();
    let f_mat: M2 = [
        [C64::new(inv_phi, 0.0), C64::new(inv_sqrt_phi, 0.0)],
        [C64::new(inv_sqrt_phi, 0.0), C64::new(-inv_phi, 0.0)],
    ];
    // F is real symmetric orthogonal: F^-1 = F.
    let s2 = mat_mul(mat_mul(f_mat, s1), f_mat);

    let unit_s1 = frob_diff(mat_mul(mat_dag(s1), s1), id);
    let unit_s2 = frob_diff(mat_mul(mat_dag(s2), s2), id);
    let yb_lhs = mat_mul(mat_mul(s1, s2), s1);
    let yb_rhs = mat_mul(mat_mul(s2, s1), s2);
    let yb_err = frob_diff(yb_lhs, yb_rhs);

    let s1_sq_diff = frob_diff(mat_mul(s1, s1), id);
    let comm_norm = frob_diff(mat_mul(s1, s2), mat_mul(s2, s1));

    let pattern: [u8; 24] = [
        1, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2,
    ];
    let mut u = id;
    let mut trajectory = Vec::with_capacity(25);
    trajectory.push(BraidStep {
        step: 0,
        prob_state0: 1.0,
        phase_00: 0.0,
        generator: 0,
    });
    for (idx, &g) in pattern.iter().enumerate() {
        let gen = if g == 1 { s1 } else { s2 };
        u = mat_mul(gen, u);
        trajectory.push(BraidStep {
            step: idx + 1,
            prob_state0: u[0][0].norm_sq(),
            phase_00: u[0][0].im.atan2(u[0][0].re),
            generator: g,
        });
    }

    AnyonReport {
        unitarity_err_s1: unit_s1,
        unitarity_err_s2: unit_s2,
        yang_baxter_err: yb_err,
        sigma1_sq_minus_id: s1_sq_diff,
        commutator_norm: comm_norm,
        eigen_phases_rad: [th0, th1],
        semion_phase_rad: 0.25 * PI,
        trajectory,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fibonacci_anyons_satisfy_unitarity_and_yang_baxter() {
        let rep = run();
        assert!(rep.unitarity_err_s1 < 1.0e-14);
        assert!(rep.unitarity_err_s2 < 1.0e-14);
        assert!(rep.yang_baxter_err < 1.0e-14, "YB err {}", rep.yang_baxter_err);
    }

    #[test]
    fn fibonacci_braids_escape_3d_boson_fermion_limit() {
        let rep = run();
        assert!(rep.sigma1_sq_minus_id > 1.0, "s1^2 - I = {}", rep.sigma1_sq_minus_id);
        assert!(rep.commutator_norm > 0.5, "comm = {}", rep.commutator_norm);
    }
}
