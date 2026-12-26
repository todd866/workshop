//! Experiment 1: Coherent `>3D` 3-flavor PMNS neutrino oscillations vs. partial/full 3D
//! decoherence, tracking purity `Tr(rho^2)` and exact von Neumann entropy `S(rho)`.

use crate::C64;
use std::f64::consts::PI;

/// NuFIT 5.2 normal-ordering angles and mass-squared splittings (empirical inputs, NOT derived).
const THETA12_DEG: f64 = 33.41;
const THETA23_DEG: f64 = 49.0;
const THETA13_DEG: f64 = 8.54;
const DELTA_CP_DEG: f64 = 197.0;
const DM2_21: f64 = 7.41e-5;
const DM2_31: f64 = 2.51e-3;
/// Standard oscillation phase factor `1 / (2 hbar c)` in `eV^-2 km^-1 GeV` (`2 * 1.2669328`).
const PHASE_COEFF: f64 = 2.533_865_6;
/// Partial 3D decoherence rate in `GeV / km`.
const GAMMA_PARTIAL: f64 = 1.2e-4;

/// Sample point along `L / E` (`km / GeV`).
#[derive(Debug, Clone)]
pub struct NeutrinoPoint {
    pub l_over_e: f64,
    pub p_ee_coherent: f64,
    pub p_emu_coherent: f64,
    pub p_etau_coherent: f64,
    pub p_ee_partial: f64,
    pub p_ee_classical: f64,
    pub purity_coherent: f64,
    pub purity_partial: f64,
    pub entropy_partial: f64,
}

/// Complete output of Experiment 1.
#[derive(Debug, Clone)]
pub struct NeutrinoReport {
    pub unitarity_err: f64,
    pub max_prob_sum_err: f64,
    pub p_ee_classical_shadow: f64,
    pub purity_coherent_end: f64,
    pub entropy_coherent_end: f64,
    pub purity_partial_end: f64,
    pub entropy_partial_end: f64,
    pub crust_coupling_suppression: f64,
    pub points: Vec<NeutrinoPoint>,
}

/// Build the `3x3` unitary PMNS matrix `U` (flavor rows `e, mu, tau`; mass cols `1, 2, 3`).
pub fn pmns_matrix() -> [[C64; 3]; 3] {
    let t12 = THETA12_DEG * PI / 180.0;
    let t23 = THETA23_DEG * PI / 180.0;
    let t13 = THETA13_DEG * PI / 180.0;
    let dcp = DELTA_CP_DEG * PI / 180.0;

    let (s12, c12) = t12.sin_cos();
    let (s23, c23) = t23.sin_cos();
    let (s13, c13) = t13.sin_cos();
    let e_pos = C64::exp_i(dcp);
    let e_neg = C64::exp_i(-dcp);

    let r1 = [
        [C64::ONE, C64::ZERO, C64::ZERO],
        [C64::ZERO, C64::new(c23, 0.0), C64::new(s23, 0.0)],
        [C64::ZERO, C64::new(-s23, 0.0), C64::new(c23, 0.0)],
    ];
    let r2 = [
        [C64::new(c13, 0.0), C64::ZERO, e_neg.scale(s13)],
        [C64::ZERO, C64::ONE, C64::ZERO],
        [e_pos.scale(-s13), C64::ZERO, C64::new(c13, 0.0)],
    ];
    let r3 = [
        [C64::new(c12, 0.0), C64::new(s12, 0.0), C64::ZERO],
        [C64::new(-s12, 0.0), C64::new(c12, 0.0), C64::ZERO],
        [C64::ZERO, C64::ZERO, C64::ONE],
    ];

    let mm = |a: [[C64; 3]; 3], b: [[C64; 3]; 3]| -> [[C64; 3]; 3] {
        let mut c = [[C64::ZERO; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                let mut sum = C64::ZERO;
                for k in 0..3 {
                    sum = sum.add(a[i][k].mul(b[k][j]));
                }
                c[i][j] = sum;
            }
        }
        c
    };
    mm(mm(r1, r2), r3)
}

/// Frobenius norm `||U^dagger U - I||`.
pub fn unitarity_error(u: &[[C64; 3]; 3]) -> f64 {
    let mut sum = 0.0_f64;
    for i in 0..3 {
        for j in 0..3 {
            let mut dot = C64::ZERO;
            for k in 0..3 {
                dot = dot.add(u[k][i].conj().mul(u[k][j]));
            }
            let target = if i == j { C64::ONE } else { C64::ZERO };
            sum += dot.sub(target).norm_sq();
        }
    }
    sum.sqrt()
}

/// Exact von Neumann entropy `S(rho) = -Tr(rho ln rho)` of a `3x3` Hermitian density matrix
/// via real `6x6` symmetric Jacobi diagonalization (each eigenvalue appears twice).
fn von_neumann_entropy_3x3(rho: &[[C64; 3]; 3]) -> f64 {
    let mut m = [[0.0_f64; 6]; 6];
    for i in 0..3 {
        for j in 0..3 {
            m[i][j] = rho[i][j].re;
            m[i + 3][j + 3] = rho[i][j].re;
            m[i][j + 3] = -rho[i][j].im;
            m[i + 3][j] = rho[i][j].im;
        }
    }
    for _ in 0..120 {
        let mut max_val = 0.0_f64;
        let (mut p, mut q) = (0usize, 1usize);
        for i in 0..6 {
            for j in (i + 1)..6 {
                let v = m[i][j].abs();
                if v > max_val {
                    max_val = v;
                    p = i;
                    q = j;
                }
            }
        }
        if max_val < 1.0e-14 {
            break;
        }
        let diff = m[q][q] - m[p][p];
        let theta = if diff.abs() < 1.0e-18 {
            0.25 * PI
        } else {
            0.5 * (2.0 * m[p][q] / diff).atan()
        };
        let (s, c) = theta.sin_cos();
        for k in 0..6 {
            if k != p && k != q {
                let mkp = m[k][p];
                let mkq = m[k][q];
                m[k][p] = c * mkp - s * mkq;
                m[p][k] = m[k][p];
                m[k][q] = s * mkp + c * mkq;
                m[q][k] = m[k][q];
            }
        }
        let mpp = m[p][p];
        let mqq = m[q][q];
        let mpq = m[p][q];
        m[p][p] = c * c * mpp - 2.0 * s * c * mpq + s * s * mqq;
        m[q][q] = s * s * mpp + 2.0 * s * c * mpq + c * c * mqq;
        m[p][q] = 0.0;
        m[q][p] = 0.0;
    }
    let mut s_vn = 0.0_f64;
    for i in 0..6 {
        let lam = m[i][i];
        if lam > 1.0e-15 {
            s_vn -= lam * lam.ln();
        }
    }
    0.5 * s_vn
}

fn rho_mass_basis(u: &[[C64; 3]; 3], l_over_e: f64, gamma: f64) -> [[C64; 3]; 3] {
    let m2 = [0.0, DM2_21, DM2_31];
    let mut rho = [[C64::ZERO; 3]; 3];
    let damp = (-gamma * l_over_e).exp();
    for j in 0..3 {
        for k in 0..3 {
            let phase = -PHASE_COEFF * (m2[j] - m2[k]) * l_over_e;
            let base = u[0][j].conj().mul(u[0][k]).mul(C64::exp_i(phase));
            rho[j][k] = if j == k { base } else { base.scale(damp) };
        }
    }
    rho
}

fn flavor_prob(u: &[[C64; 3]; 3], rho: &[[C64; 3]; 3], flavor: usize) -> f64 {
    let mut p = C64::ZERO;
    for j in 0..3 {
        for k in 0..3 {
            p = p.add(u[flavor][j].mul(rho[j][k]).mul(u[flavor][k].conj()));
        }
    }
    p.re.clamp(0.0, 1.0)
}

fn purity(rho: &[[C64; 3]; 3]) -> f64 {
    let mut tr = 0.0_f64;
    for j in 0..3 {
        for k in 0..3 {
            tr += rho[j][k].norm_sq();
        }
    }
    tr
}

/// Run Experiment 1 across `L/E in [0, 30,000] km/GeV` (`121` points).
pub fn run() -> NeutrinoReport {
    let u = pmns_matrix();
    let u_err = unitarity_error(&u);
    let p_ee_shadow: f64 = (0..3).map(|k| u[0][k].norm_sq().powi(2)).sum();

    let n = 121usize;
    let max_le = 30_000.0_f64;
    let mut points = Vec::with_capacity(n);
    let mut max_sum_err = 0.0_f64;

    for i in 0..n {
        let le = max_le * (i as f64) / ((n - 1) as f64);
        let rho_c = rho_mass_basis(&u, le, 0.0);
        let rho_p = rho_mass_basis(&u, le, GAMMA_PARTIAL);

        let pee_c = flavor_prob(&u, &rho_c, 0);
        let pemu_c = flavor_prob(&u, &rho_c, 1);
        let petau_c = flavor_prob(&u, &rho_c, 2);
        let sum_err = (pee_c + pemu_c + petau_c - 1.0).abs();
        if sum_err > max_sum_err {
            max_sum_err = sum_err;
        }

        points.push(NeutrinoPoint {
            l_over_e: le,
            p_ee_coherent: pee_c,
            p_emu_coherent: pemu_c,
            p_etau_coherent: petau_c,
            p_ee_partial: flavor_prob(&u, &rho_p, 0),
            p_ee_classical: p_ee_shadow,
            purity_coherent: purity(&rho_c),
            purity_partial: purity(&rho_p),
            entropy_partial: von_neumann_entropy_3x3(&rho_p),
        });
    }

    let rho_c_end = rho_mass_basis(&u, max_le, 0.0);
    let rho_p_end = rho_mass_basis(&u, max_le, GAMMA_PARTIAL);
    let m_nu_ev = 0.05_f64;
    let m_e_ev = 510_998.95_f64;

    NeutrinoReport {
        unitarity_err: u_err,
        max_prob_sum_err: max_sum_err,
        p_ee_classical_shadow: p_ee_shadow,
        purity_coherent_end: purity(&rho_c_end),
        entropy_coherent_end: von_neumann_entropy_3x3(&rho_c_end),
        purity_partial_end: purity(&rho_p_end),
        entropy_partial_end: von_neumann_entropy_3x3(&rho_p_end),
        crust_coupling_suppression: (m_nu_ev / m_e_ev).powi(2),
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pmns_unitary_and_probabilities_conserved() {
        let rep = run();
        assert!(rep.unitarity_err < 1.0e-14, "unitarity err {}", rep.unitarity_err);
        assert!(rep.max_prob_sum_err < 1.0e-14, "prob sum err {}", rep.max_prob_sum_err);
    }

    #[test]
    fn coherent_stays_pure_while_decoherence_adds_entropy() {
        let rep = run();
        assert!((rep.purity_coherent_end - 1.0).abs() < 1.0e-12);
        assert!(rep.entropy_coherent_end < 1.0e-12);
        assert!(rep.purity_partial_end < 0.65);
        assert!(rep.entropy_partial_end > 0.70);
    }
}
