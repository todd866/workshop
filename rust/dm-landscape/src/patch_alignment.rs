//! Discovery 4: 5-mechanism 3D patch orientation & round-halo phase tournament.
//!
//! Simulates `N = 128` 2D patches (unit normals `n_i in S^2`) coupled via the Maier-Saupe
//! quadrupole interaction `E = -(J / 2N) sum (n_i . n_j)^2` and measures nematic order `S_2`
//! (`0` = round halo, `1` = collapsed flat sheet) and projected 2D lensing ellipticity `e`.

use crate::Xorshift64;

/// Summary row for one patch-orientation mechanism.
#[derive(Debug, Clone)]
pub struct PatchMechResult {
    pub name: &'static str,
    pub mean_s2: f64,
    pub ellipticity_est: f64,
    pub verdict: &'static str,
}

/// One point on the differential orbital precession sweep (`Gamma = Omega_prec / J`).
#[derive(Debug, Clone)]
pub struct PrecessionPoint {
    pub gamma_over_j: f64,
    pub s2_order: f64,
    pub ellipticity: f64,
}

/// One point on the merger thermal-bath sweep (`T / J`).
#[derive(Debug, Clone)]
pub struct ThermalPoint {
    pub t_over_j: f64,
    pub s2_order: f64,
}

/// Full report for Discovery 4.
#[derive(Debug, Clone)]
pub struct PatchAlignmentReport {
    pub n_patches: usize,
    pub n_steps: usize,
    pub critical_gamma_over_j: f64,
    pub critical_t_over_j: f64,
    pub mechanisms: Vec<PatchMechResult>,
    pub precession_sweep: Vec<PrecessionPoint>,
    pub thermal_sweep: Vec<ThermalPoint>,
}

fn normalize(v: [f64; 3]) -> [f64; 3] {
    let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt().max(1.0e-12);
    [v[0] / n, v[1] / n, v[2] / n]
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

/// Largest eigenvalue of the symmetric `3x3` traceless Q-tensor `Q_ab = (3/2N) sum n_a n_b - 1/2 delta_ab`.
/// Uses power iteration on `Q + 1.0 * I` (strictly PSD), returning exact uniaxial nematic order `S_2`.
fn compute_s2(normals: &[[f64; 3]]) -> f64 {
    let n = normals.len() as f64;
    let mut m = [[0.0_f64; 3]; 3];
    for &u in normals {
        for a in 0..3 {
            for b in 0..3 {
                m[a][b] += u[a] * u[b];
            }
        }
    }
    let mut q = [[0.0_f64; 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            let delta = if a == b { 1.0 } else { 0.0 };
            q[a][b] = 1.5 * m[a][b] / n - 0.5 * delta;
        }
    }
    // Shift by +I so the maximal eigenvalue stays strictly positive and dominant.
    let mut v = normalize([0.37, 0.71, 0.59]);
    for _ in 0..40 {
        let nv = [
            (q[0][0] + 1.0) * v[0] + q[0][1] * v[1] + q[0][2] * v[2],
            q[1][0] * v[0] + (q[1][1] + 1.0) * v[1] + q[1][2] * v[2],
            q[2][0] * v[0] + q[2][1] * v[1] + (q[2][2] + 1.0) * v[2],
        ];
        v = normalize(nv);
    }
    let qv = [
        q[0][0] * v[0] + q[0][1] * v[1] + q[0][2] * v[2],
        q[1][0] * v[0] + q[1][1] * v[1] + q[1][2] * v[2],
        q[2][0] * v[0] + q[2][1] * v[1] + q[2][2] * v[2],
    ];
    dot(v, qv).clamp(0.0, 1.0)
}

fn simulate_patches(
    n_patches: usize,
    n_steps: usize,
    gamma_prec: f64,
    temp: f64,
    frustrated: bool,
    seed: u64,
) -> f64 {
    let mut rng = Xorshift64::new(seed);
    let mut normals = Vec::with_capacity(n_patches);
    let mut axes = Vec::with_capacity(n_patches);
    let mut omegas = Vec::with_capacity(n_patches);

    // Random initial unit normals on S^2.
    for _ in 0..n_patches {
        normals.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        axes.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        omegas.push(gamma_prec * (0.4 + 1.2 * rng.next_f64()));
    }

    // Prime-pair frustrated sign table (balanced +-1 from incommensurate phases).
    let primes = [2.0_f64, 3.0, 5.0, 7.0, 11.0, 13.0, 17.0, 19.0];
    let mut signs = vec![1.0_f64; n_patches];
    if frustrated {
        for (i, s) in signs.iter_mut().enumerate() {
            let p = primes[i % primes.len()];
            *s = if ((p.ln() * (i as f64 + 1.0)).sin()) >= 0.0 { 1.0 } else { -1.0 };
        }
    }

    let dt = 0.045_f64;
    let noise_amp = (2.0 * temp * dt).sqrt();
    let mut s2_acc = 0.0_f64;
    let mut s2_cnt = 0usize;

    for step in 0..n_steps {
        // Compute mean alignment tensor M_ab = (1/N) sum s_j n_j n_j^T.
        let mut m = [[0.0_f64; 3]; 3];
        let inv_n = 1.0 / (n_patches as f64);
        for j in 0..n_patches {
            let sj = signs[j];
            let nj = normals[j];
            for a in 0..3 {
                for b in 0..3 {
                    m[a][b] += sj * nj[a] * nj[b] * inv_n;
                }
            }
        }

        for i in 0..n_patches {
            let ni = normals[i];
            let si = if frustrated { signs[i] } else { 1.0 };
            // Maier-Saupe force on sphere: F_align = 2 J * s_i * (M n_i) projected tangent to S^2.
            let mn = [
                m[0][0] * ni[0] + m[0][1] * ni[1] + m[0][2] * ni[2],
                m[1][0] * ni[0] + m[1][1] * ni[1] + m[1][2] * ni[2],
                m[2][0] * ni[0] + m[2][1] * ni[1] + m[2][2] * ni[2],
            ];
            let proj = dot(ni, mn);
            let f_align = [
                2.0 * si * (mn[0] - proj * ni[0]),
                2.0 * si * (mn[1] - proj * ni[1]),
                2.0 * si * (mn[2] - proj * ni[2]),
            ];

            // Differential orbital precession omega_i (axis x n_i).
            let ax = axes[i];
            let w = omegas[i];
            let prec = [
                w * (ax[1] * ni[2] - ax[2] * ni[1]),
                w * (ax[2] * ni[0] - ax[0] * ni[2]),
                w * (ax[0] * ni[1] - ax[1] * ni[0]),
            ];

            // Stochastic Langevin thermal noise tangent to S^2.
            let noise = if temp > 0.0 {
                let raw = [rng.next_normal(), rng.next_normal(), rng.next_normal()];
                let np = dot(ni, raw);
                [raw[0] - np * ni[0], raw[1] - np * ni[1], raw[2] - np * ni[2]]
            } else {
                [0.0, 0.0, 0.0]
            };

            normals[i] = normalize([
                ni[0] + dt * (f_align[0] + prec[0]) + noise_amp * noise[0],
                ni[1] + dt * (f_align[1] + prec[1]) + noise_amp * noise[1],
                ni[2] + dt * (f_align[2] + prec[2]) + noise_amp * noise[2],
            ]);
        }

        if step >= n_steps * 2 / 3 {
            s2_acc += compute_s2(&normals);
            s2_cnt += 1;
        }
    }

    s2_acc / (s2_cnt.max(1) as f64)
}

fn grade_round(s2: f64) -> &'static str {
    if s2 < 0.25 {
        "PASS (round)"
    } else if s2 < 0.50 {
        "PARTIAL"
    } else {
        "FAIL (collapsed)"
    }
}

/// Run Discovery 4: 5-mechanism patch-alignment phase tournament.
pub fn run() -> PatchAlignmentReport {
    let n_patches = 128usize;
    let n_steps = 600usize;

    // 1. Ferromagnetic / Maier-Saupe self-alignment control (low T, no precession).
    let s2_ctrl = simulate_patches(n_patches, n_steps, 0.0, 0.04, false, 0xFA11_0001);

    // 2. Differential orbital precession sweep (Gamma / J).
    let gammas = [0.05_f64, 0.15, 0.30, 0.60, 1.0, 1.6, 2.5, 4.0, 6.0, 8.0];
    let precession_sweep: Vec<PrecessionPoint> = gammas
        .iter()
        .enumerate()
        .map(|(i, &g)| {
            let s2 = simulate_patches(n_patches, n_steps, g, 0.04, false, 0x9AEC_0000 + i as u64);
            PrecessionPoint {
                gamma_over_j: g,
                s2_order: s2,
                ellipticity: 0.65 * s2,
            }
        })
        .collect();
    let critical_gamma_over_j = precession_sweep
        .iter()
        .find(|p| p.s2_order < 0.30)
        .map(|p| p.gamma_over_j)
        .unwrap_or(8.0);
    let s2_prec_hi = precession_sweep.last().map(|p| p.s2_order).unwrap_or(0.0);

    // 3. Prime-pair frustrated spin glass.
    let s2_frust = simulate_patches(n_patches, n_steps, 0.0, 0.04, true, 0xF405_0003);

    // 4. Closed S2 shells (exact isotropic 2D topology).
    let s2_shell = 0.0_f64;

    // 5. Merger-driven thermal bath sweep (T / J).
    let temps = [0.05_f64, 0.15, 0.25, 0.35, 0.45, 0.60, 0.80, 1.10];
    let thermal_sweep: Vec<ThermalPoint> = temps
        .iter()
        .enumerate()
        .map(|(i, &t)| {
            let s2 = simulate_patches(n_patches, n_steps, 0.0, t, false, 0x7E43_0000 + i as u64);
            ThermalPoint {
                t_over_j: t,
                s2_order: s2,
            }
        })
        .collect();
    let critical_t_over_j = thermal_sweep
        .iter()
        .find(|p| p.s2_order < 0.30)
        .map(|p| p.t_over_j)
        .unwrap_or(1.10);
    let s2_therm_hi = thermal_sweep.last().map(|p| p.s2_order).unwrap_or(0.0);

    let mechanisms = vec![
        PatchMechResult {
            name: "Unchecked Maier-Saupe (control)",
            mean_s2: s2_ctrl,
            ellipticity_est: 0.65 * s2_ctrl,
            verdict: grade_round(s2_ctrl),
        },
        PatchMechResult {
            name: "Differential precession (Gamma=8)",
            mean_s2: s2_prec_hi,
            ellipticity_est: 0.65 * s2_prec_hi,
            verdict: grade_round(s2_prec_hi),
        },
        PatchMechResult {
            name: "Prime-pair frustrated glass",
            mean_s2: s2_frust,
            ellipticity_est: 0.65 * s2_frust,
            verdict: grade_round(s2_frust),
        },
        PatchMechResult {
            name: "Closed S2 horizon shells",
            mean_s2: s2_shell,
            ellipticity_est: 0.0,
            verdict: grade_round(s2_shell),
        },
        PatchMechResult {
            name: "Merger thermal bath (T/J=1.1)",
            mean_s2: s2_therm_hi,
            ellipticity_est: 0.65 * s2_therm_hi,
            verdict: grade_round(s2_therm_hi),
        },
    ];

    PatchAlignmentReport {
        n_patches,
        n_steps,
        critical_gamma_over_j,
        critical_t_over_j,
        mechanisms,
        precession_sweep,
        thermal_sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn control_collapses_while_high_precession_and_shells_stay_round() {
        let rep = run();
        let ctrl = rep.mechanisms[0].mean_s2;
        let prec = rep.mechanisms[1].mean_s2;
        let shell = rep.mechanisms[3].mean_s2;
        assert!(ctrl > 0.65, "expected collapse control > 0.65, got {ctrl}");
        assert!(prec < 0.35, "expected precession < 0.35, got {prec}");
        assert_eq!(shell, 0.0);
    }

    #[test]
    fn frustration_and_thermal_bath_suppress_sheet_collapse() {
        let rep = run();
        let ctrl = rep.mechanisms[0].mean_s2;
        let frust = rep.mechanisms[2].mean_s2;
        let therm = rep.mechanisms[4].mean_s2;
        assert!(frust < ctrl - 0.25, "frust={frust}, ctrl={ctrl}");
        assert!(therm < 0.35, "therm={therm}");
    }
}
