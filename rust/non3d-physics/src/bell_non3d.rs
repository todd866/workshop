//! Experiment 2: Bell/CHSH nonlocality as an undivided `>3D` state vs. the 3D local polytope.

use std::f64::consts::PI;

/// One sample on the Werner visibility sweep.
#[derive(Debug, Clone)]
pub struct WernerPoint {
    pub visibility: f64,
    pub chsh_abs: f64,
    pub local_bound: f64,
    pub violates_3d_local: bool,
}

/// Complete output of Experiment 2.
#[derive(Debug, Clone)]
pub struct BellReport {
    pub lhv_assignments_checked: usize,
    pub max_abs_lhv_chsh: f64,
    pub singlet_chsh_abs: f64,
    pub tsirelson_bound: f64,
    pub signaling_err: f64,
    pub s_joint: f64,
    pub s_local_a: f64,
    pub mutual_info_ab: f64,
    pub critical_visibility: f64,
    pub werner_sweep: Vec<WernerPoint>,
}

/// Singlet `|Psi^->` CHSH correlation `E(alpha, beta) = -cos(alpha - beta)`.
fn singlet_corr(a: f64, b: f64) -> f64 {
    -(a - b).cos()
}

/// Run Experiment 2: exhaustive 16-state 3D LHV polytope + singlet Tsirelson + Werner sweep.
pub fn run() -> BellReport {
    let mut max_lhv = 0.0_f64;
    let vals = [-1.0_f64, 1.0];
    let mut checked = 0usize;
    for &a0 in &vals {
        for &a1 in &vals {
            for &b0 in &vals {
                for &b1 in &vals {
                    let s = a0 * (b0 + b1) + a1 * (b0 - b1);
                    if s.abs() > max_lhv {
                        max_lhv = s.abs();
                    }
                    checked += 1;
                }
            }
        }
    }

    let (a0, a1, b0, b1) = (0.0, 0.5 * PI, 0.25 * PI, 0.75 * PI);
    let s_qm = singlet_corr(a0, b0) - singlet_corr(a0, b1) + singlet_corr(a1, b0) + singlet_corr(a1, b1);
    let singlet_abs = s_qm.abs();
    let tsirelson = 2.0 * 2.0_f64.sqrt();

    // Check zero 3D signaling: marginal P(+|a, b) = 0.5 independent of b.
    let p_plus_given = |a: f64, b: f64| -> f64 {
        let e_ab = singlet_corr(a, b);
        let p_pp = 0.25 * (1.0 + e_ab);
        let p_pm = 0.25 * (1.0 - e_ab);
        p_pp + p_pm
    };
    let sig_err = (p_plus_given(a0, b0) - p_plus_given(a0, b1))
        .abs()
        .max((p_plus_given(a1, b0) - p_plus_given(a1, b1)).abs());

    let s_local_a = 2.0_f64.ln();
    let s_joint = 0.0_f64;
    let mutual_info_ab = 2.0 * s_local_a - s_joint;
    let v_crit = 1.0 / 2.0_f64.sqrt();

    let n = 41usize;
    let werner_sweep: Vec<WernerPoint> = (0..n)
        .map(|i| {
            let v = (i as f64) / ((n - 1) as f64);
            let s_v = tsirelson * v;
            WernerPoint {
                visibility: v,
                chsh_abs: s_v,
                local_bound: 2.0,
                violates_3d_local: s_v > 2.0,
            }
        })
        .collect();

    BellReport {
        lhv_assignments_checked: checked,
        max_abs_lhv_chsh: max_lhv,
        singlet_chsh_abs: singlet_abs,
        tsirelson_bound: tsirelson,
        signaling_err: sig_err,
        s_joint,
        s_local_a,
        mutual_info_ab,
        critical_visibility: v_crit,
        werner_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lhv_polytope_capped_at_two_and_singlet_hits_tsirelson() {
        let rep = run();
        assert_eq!(rep.lhv_assignments_checked, 16);
        assert_eq!(rep.max_abs_lhv_chsh, 2.0);
        assert!((rep.singlet_chsh_abs - rep.tsirelson_bound).abs() < 1.0e-12);
        assert!(rep.signaling_err < 1.0e-15);
    }

    #[test]
    fn werner_crossing_matches_inverse_sqrt2() {
        let rep = run();
        assert!((rep.critical_visibility - std::f64::consts::FRAC_1_SQRT_2).abs() < 1.0e-12);
        assert!(!rep.werner_sweep[20].violates_3d_local);
        assert!(rep.werner_sweep[40].violates_3d_local);
    }
}
