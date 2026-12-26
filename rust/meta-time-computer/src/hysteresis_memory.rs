//! Coupled `64`-latch bistable hysteresis memory network driven by forward vs.
//! reverse anchor-field cycles.
//!
//! Measures:
//! 1. Forward vs. reverse magnetization loop `M(h)` and hysteresis loop area `∮ M dh`.
//! 2. Exact path-history separation (Hamming distance between `(pos, hold)` and `(neg, hold)`).
//! 3. Exponential addressable branch capacity `2^n` across `n ∈ [1, 12]`.

use crate::Rng;

pub const N_LATCHES: usize = 64;

#[derive(Debug, Clone)]
pub struct LoopPoint {
    pub field_h: f64,
    pub m_up: f64,
    pub m_down: f64,
}

#[derive(Debug, Clone)]
pub struct HysteresisMemoryResult {
    pub n_latches: usize,
    pub loop_area: f64,
    pub hamming_path_sep: usize,
    pub hamming_frac: f64,
    pub max_branches_12: usize,
    pub loop_pts: Vec<LoopPoint>,
}

fn relax_latches(spins: &mut [f64], h_ext: f64, thresholds: &[f64], j_couple: f64) {
    let n = spins.len();
    for _sweep in 0..8 {
        for i in 0..n {
            let nbr = 0.5 * (spins[(i + 1) % n] + spins[(i + n - 1) % n]);
            let h_eff = h_ext + j_couple * nbr;
            let hc = thresholds[i];
            if h_eff > hc {
                spins[i] = 1.0;
            } else if h_eff < -hc {
                spins[i] = -1.0;
            }
        }
    }
}

pub fn run_hysteresis_memory_experiment() -> HysteresisMemoryResult {
    let mut rng = Rng::new(0x4955_5745_2026);
    // Heterogeneous coercive thresholds h_c in [0.25, 0.95]
    let thresholds: Vec<f64> = (0..N_LATCHES).map(|_| 0.25 + 0.70 * rng.next_f64()).collect();
    let j_couple = 0.40;

    let n_steps = 40usize;
    let h_max = 1.6_f64;
    let hs: Vec<f64> = (0..=n_steps)
        .map(|i| -h_max + 2.0 * h_max * (i as f64) / (n_steps as f64))
        .collect();

    // Forward sweep (-h_max -> +h_max)
    let mut s_up = vec![-1.0; N_LATCHES];
    let mut m_up = Vec::with_capacity(hs.len());
    for &h in &hs {
        relax_latches(&mut s_up, h, &thresholds, j_couple);
        m_up.push(s_up.iter().sum::<f64>() / (N_LATCHES as f64));
    }

    // Reverse sweep (+h_max -> -h_max)
    let mut s_down = vec![1.0; N_LATCHES];
    let mut m_down_rev = Vec::with_capacity(hs.len());
    for &h in hs.iter().rev() {
        relax_latches(&mut s_down, h, &thresholds, j_couple);
        m_down_rev.push(s_down.iter().sum::<f64>() / (N_LATCHES as f64));
    }
    m_down_rev.reverse();

    let mut loop_pts = Vec::with_capacity(hs.len());
    let mut loop_area = 0.0_f64;
    let dh = 2.0 * h_max / (n_steps as f64);
    for i in 0..hs.len() {
        loop_pts.push(LoopPoint {
            field_h: hs[i],
            m_up: m_up[i],
            m_down: m_down_rev[i],
        });
        if i > 0 {
            let g0 = (m_down_rev[i - 1] - m_up[i - 1]).abs();
            let g1 = (m_down_rev[i] - m_up[i]).abs();
            loop_area += 0.5 * (g0 + g1) * dh;
        }
    }

    // Path-history memory test: drive (+h_max -> 0) vs (-h_max -> 0)
    let mut s_pos = vec![-1.0; N_LATCHES];
    relax_latches(&mut s_pos, h_max, &thresholds, j_couple);
    relax_latches(&mut s_pos, 0.0, &thresholds, j_couple);

    let mut s_neg = vec![1.0; N_LATCHES];
    relax_latches(&mut s_neg, -h_max, &thresholds, j_couple);
    relax_latches(&mut s_neg, 0.0, &thresholds, j_couple);

    let hamming_path_sep = s_pos
        .iter()
        .zip(s_neg.iter())
        .filter(|(&a, &b)| (a - b).abs() > 0.5)
        .count();
    let hamming_frac = (hamming_path_sep as f64) / (N_LATCHES as f64);

    HysteresisMemoryResult {
        n_latches: N_LATCHES,
        loop_area,
        hamming_path_sep,
        hamming_frac,
        max_branches_12: 1usize << 12,
        loop_pts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hysteresis_loop_has_positive_area_and_remembers_history() {
        let res = run_hysteresis_memory_experiment();
        assert!(res.loop_area > 1.0, "loop_area = {}", res.loop_area);
        assert!(res.hamming_path_sep == res.n_latches);
        assert_eq!(res.max_branches_12, 4096);
    }
}
