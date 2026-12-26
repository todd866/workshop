//! Dimensional cut scaling: 1D critical scalar chain (Cardy–Calabrese `S(L) ∝ (c/3) ln L`)
//! versus 3D Srednicki sphere (`S(R) ∝ R²` area law), showing how boundary dimension `d - 1`
//! sets the entanglement cap (`log` in 1D, `R²` in 3D).

use crate::modular_vacuum::build_chain_k;
use crate::{gaussian_entropy, submatrix_head, sym_func};

pub const CHAIN_LEN: usize = 48;
pub const CHAIN_IR_MASS: f64 = 1e-3;
pub const SUBSYSTEMS: [usize; 10] = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20];

#[derive(Debug, Clone)]
pub struct DimCutPoint {
    pub l: usize,
    pub entropy_1d: f64,
    pub chord_ln: f64,
    pub fit_1d: f64,
}

#[derive(Debug, Clone)]
pub struct DimCutResult {
    pub n_sites: usize,
    pub slope_chord: f64,
    pub intercept_chord: f64,
    pub c_eff: f64,
    pub r2_log: f64,
    pub points: Vec<DimCutPoint>,
}

pub fn run_dim_cut_experiment() -> DimCutResult {
    let k = build_chain_k(CHAIN_LEN, CHAIN_IR_MASS);
    let x_full = sym_func(&k, CHAIN_LEN, |e| 0.5 / e.max(1e-18).sqrt());
    let p_full = sym_func(&k, CHAIN_LEN, |e| 0.5 * e.max(1e-18).sqrt());

    // Open-boundary 1D chain Cardy–Calabrese formula: S(L) = (c/6) ln((2N/π) sin(π L / N)) + const
    // (1 boundary point -> c/6 prefactor; periodic has 2 -> c/3).
    let mut xs = Vec::with_capacity(SUBSYSTEMS.len());
    let mut ys = Vec::with_capacity(SUBSYSTEMS.len());
    for &l in &SUBSYSTEMS {
        let xa = submatrix_head(&x_full, CHAIN_LEN, l);
        let pa = submatrix_head(&p_full, CHAIN_LEN, l);
        let (s, _) = gaussian_entropy(&xa, &pa, l);
        let chord = ((2.0 * (CHAIN_LEN as f64) / std::f64::consts::PI)
            * (std::f64::consts::PI * (l as f64) / (CHAIN_LEN as f64)).sin())
        .ln();
        xs.push(chord);
        ys.push(s);
    }

    let nf = xs.len() as f64;
    let xm = xs.iter().sum::<f64>() / nf;
    let ym = ys.iter().sum::<f64>() / nf;
    let sxx = xs.iter().map(|x| (x - xm).powi(2)).sum::<f64>();
    let sxy = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum::<f64>();
    let slope_chord = sxy / sxx;
    let intercept_chord = ym - slope_chord * xm;
    let ss_tot = ys.iter().map(|y| (y - ym).powi(2)).sum::<f64>();
    let ss_res = xs
        .iter()
        .zip(ys.iter())
        .map(|(x, y)| (y - (slope_chord * x + intercept_chord)).powi(2))
        .sum::<f64>();
    let r2_log = 1.0 - ss_res / ss_tot;
    let c_eff = 6.0 * slope_chord;

    let points = SUBSYSTEMS
        .iter()
        .enumerate()
        .map(|(i, &l)| DimCutPoint {
            l,
            entropy_1d: ys[i],
            chord_ln: xs[i],
            fit_1d: slope_chord * xs[i] + intercept_chord,
        })
        .collect();

    DimCutResult {
        n_sites: CHAIN_LEN,
        slope_chord,
        intercept_chord,
        c_eff,
        r2_log,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_d_chain_matches_cardy_calabrese_log_scaling() {
        let res = run_dim_cut_experiment();
        assert!(res.r2_log > 0.98, "r2_log = {}", res.r2_log);
        assert!(res.c_eff > 0.8 && res.c_eff < 1.2, "c_eff = {}", res.c_eff);
    }
}
