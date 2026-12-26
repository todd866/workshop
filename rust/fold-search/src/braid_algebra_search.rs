//! Search 5: Blind brute-force discovery of `2x2` non-Abelian Yang-Baxter braiding algebras.
//!
//! Scans the relative phase `delta = alpha - beta` in `(0, 2*pi)` and mixing angle `theta` in
//! `(0, pi/2)` WITHOUT hardcoding Fibonacci or Ising, sharpens every candidate via coordinate
//! refinement to `< 1e-12`, and deduplicates modulo conjugation `delta <-> 2*pi - delta`.

use crate::C64;
use std::f64::consts::PI;

/// One discovered non-Abelian Yang-Baxter braiding solution.
#[derive(Debug, Clone)]
pub struct BraidSolution {
    pub delta_over_pi: f64,
    pub cos_theta: f64,
    pub yb_err: f64,
    pub s1_sq_minus_id: f64,
    pub commutator_norm: f64,
    pub classification: String,
}

/// Complete output of Search 5.
#[derive(Debug, Clone)]
pub struct BraidAlgebraReport {
    pub grid_points_checked: usize,
    pub raw_hits: usize,
    pub solutions: Vec<BraidSolution>,
    pub max_jones_curve_err: f64,
    pub found_fibonacci: bool,
    pub found_ising: bool,
    pub sample_grid_points: Vec<(f64, f64)>,
}

type M2 = [[C64; 2]; 2];

fn mat_mul(a: M2, b: M2) -> M2 {
    [
        [
            a[0][0].mul(b[0][0]).add(a[0][1].mul(b[1][0])),
            a[0][0].mul(b[0][1]).add(a[0][1].mul(b[1][1])),
        ],
        [
            a[1][0].mul(b[0][0]).add(a[1][1].mul(b[1][0])),
            a[1][0].mul(b[0][1]).add(a[1][1].mul(b[1][1])),
        ],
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

fn build_generators(delta: f64, theta: f64) -> (M2, M2) {
    let s1: M2 = [[C64::ONE, C64::ZERO], [C64::ZERO, C64::exp_i(delta)]];
    let (sn, cs) = theta.sin_cos();
    let f: M2 = [[C64::new(cs, 0.0), C64::new(sn, 0.0)], [C64::new(sn, 0.0), C64::new(-cs, 0.0)]];
    let s2 = mat_mul(mat_mul(f, s1), f);
    (s1, s2)
}

fn yb_error(delta: f64, theta: f64) -> f64 {
    let (s1, s2) = build_generators(delta, theta);
    frob_diff(mat_mul(mat_mul(s1, s2), s1), mat_mul(mat_mul(s2, s1), s2))
}

fn refine(mut delta: f64, mut theta: f64) -> (f64, f64, f64) {
    let mut best = yb_error(delta, theta);
    let mut step = 0.02_f64;
    for _ in 0..55 {
        let mut improved = true;
        while improved {
            improved = false;
            for (dd, dt) in [(step, 0.0), (-step, 0.0), (0.0, step), (0.0, -step), (step, step), (-step, -step), (step, -step), (-step, step)] {
                let nd = (delta + dd).rem_euclid(2.0 * PI);
                let nt = (theta + dt).clamp(0.05, 0.5 * PI - 0.05);
                let e = yb_error(nd, nt);
                if e < best {
                    best = e;
                    delta = nd;
                    theta = nt;
                    improved = true;
                }
            }
        }
        step *= 0.5;
        if step < 1.0e-14 {
            break;
        }
    }
    (delta, theta, best)
}

fn classify(delta_over_pi: f64, cos_theta: f64) -> String {
    let phi_inv = 0.5 * (5.0_f64.sqrt() - 1.0);
    let inv_sqrt2 = std::f64::consts::FRAC_1_SQRT_2;
    if (cos_theta - phi_inv).abs() < 1.0e-3 && (delta_over_pi - 0.6).abs() < 1.0e-2 {
        "Fibonacci SU(2)_3".to_string()
    } else if (cos_theta - inv_sqrt2).abs() < 1.0e-3 && (delta_over_pi - 0.5).abs() < 1.0e-2 {
        "Ising / Majorana SU(2)_2".to_string()
    } else if (cos_theta - 0.5).abs() < 1.0e-3 {
        "SU(2)_1 / Semion-like".to_string()
    } else if (delta_over_pi - 0.5).abs() < 1.0e-2 {
        "Ising-family (delta=pi/2)".to_string()
    } else {
        "Non-Abelian YB branch".to_string()
    }
}

/// Run Search 5: blind `240 x 240` grid scan in `(delta, theta)` + coordinate refinement.
pub fn run() -> BraidAlgebraReport {
    let n_d = 240usize;
    let n_t = 240usize;
    let mut checked = 0usize;
    let mut raw_hits = 0usize;
    let mut solutions: Vec<BraidSolution> = Vec::new();
    let mut sample_grid_points = Vec::new();

    for i in 1..n_d {
        let delta = 2.0 * PI * (i as f64) / (n_d as f64);
        // Fold delta to (0, pi] because 2*pi - delta is the conjugate mirror.
        if delta > PI + 1.0e-9 {
            continue;
        }
        for j in 1..n_t {
            let theta = 0.5 * PI * (j as f64) / (n_t as f64);
            if (2.0 * theta).sin() < 0.08 {
                continue;
            }
            checked += 1;
            let err0 = yb_error(delta, theta);
            if err0 < 0.08 {
                raw_hits += 1;
                if sample_grid_points.len() < 400 {
                    sample_grid_points.push((theta.cos(), delta / PI));
                }
                let (rd, rt, re) = refine(delta, theta);
                if re < 1.0e-10 {
                    let dp = (rd.min(2.0 * PI - rd)) / PI;
                    let ct = rt.cos();
                    let (s1, s2) = build_generators(rd, rt);
                    let id: M2 = [[C64::ONE, C64::ZERO], [C64::ZERO, C64::ONE]];
                    let s1_sq = frob_diff(mat_mul(s1, s1), id);
                    let comm = frob_diff(mat_mul(s1, s2), mat_mul(s2, s1));
                    if comm < 0.1 {
                        continue;
                    }
                    let dup = solutions
                        .iter()
                        .any(|s| (s.delta_over_pi - dp).abs() < 0.02 && (s.cos_theta - ct).abs() < 0.02);
                    if !dup {
                        solutions.push(BraidSolution {
                            delta_over_pi: dp,
                            cos_theta: ct,
                            yb_err: re,
                            s1_sq_minus_id: s1_sq,
                            commutator_norm: comm,
                            classification: classify(dp, ct),
                        });
                    }
                }
            }
        }
    }

    solutions.sort_by(|a, b| {
        a.cos_theta
            .partial_cmp(&b.cos_theta)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let max_jones_curve_err = solutions
        .iter()
        .map(|s| {
            let pred = 1.0 / (2.0 * (0.5 * s.delta_over_pi * PI).sin());
            (s.cos_theta - pred).abs()
        })
        .fold(0.0_f64, f64::max);

    let phi_inv = 0.5 * (5.0_f64.sqrt() - 1.0);
    let found_fib = solutions
        .iter()
        .any(|s| (s.cos_theta - phi_inv).abs() < 0.015 && (s.delta_over_pi - 0.6).abs() < 0.02);
    let found_ising = solutions
        .iter()
        .any(|s| s.classification.contains("Ising"));

    BraidAlgebraReport {
        grid_points_checked: checked,
        raw_hits,
        solutions,
        max_jones_curve_err,
        found_fibonacci: found_fib,
        found_ising,
        sample_grid_points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blind_search_rediscovers_jones_curve_fibonacci_and_ising() {
        let rep = run();
        assert!(rep.solutions.len() >= 10, "found only {} solutions", rep.solutions.len());
        assert!(
            rep.max_jones_curve_err < 1.0e-9,
            "curve err vs 1/(2 sin(delta/2)): {}",
            rep.max_jones_curve_err
        );
        assert!(rep.found_fibonacci, "blind search missed Fibonacci neighborhood");
        assert!(rep.found_ising, "blind search missed Ising");
        for s in &rep.solutions {
            assert!(s.yb_err < 1.0e-10);
        }
    }
}
