//! Exact `(m, d) = (3, 3)` Kolmogorov K41 / record-capacity intersection at `9/4`
//! and `ModeDictionary` mismatch across Reynolds numbers `Re ∈ [10^2, 10^8]`.

#[derive(Debug, Clone)]
pub struct GridCell {
    pub m: u32,
    pub d: u32,
    pub turb_exp: f64,
    pub rec_exp: f64,
    pub diff: f64,
    pub is_nine_fourths: bool,
}

#[derive(Debug, Clone)]
pub struct MismatchSeries {
    pub alpha_label: String,
    pub alpha: f64,
    pub log10_re: Vec<f64>,
    pub log10_mismatch: Vec<f64>,
    pub max_mismatch_dex: f64,
}

#[derive(Debug, Clone)]
pub struct K41BridgeResult {
    pub grid: Vec<GridCell>,
    pub nine_fourths_hits: Vec<(u32, u32)>,
    pub mismatch_series: Vec<MismatchSeries>,
}

pub fn turb_exp(m: u32, d: u32) -> f64 {
    (d as f64) * (m as f64) / ((m as f64) + 1.0)
}

pub fn rec_exp(m: u32, d: u32) -> f64 {
    (m as f64) * (d as f64) / ((d as f64) + 1.0)
}

pub fn run_k41_bridge_experiment() -> K41BridgeResult {
    let mut grid = Vec::new();
    let mut nine_fourths_hits = Vec::new();

    for m in 2..=4u32 {
        for d in 2..=4u32 {
            let te = turb_exp(m, d);
            let re = rec_exp(m, d);
            let hit = (te - 2.25).abs() < 1e-12 && (re - 2.25).abs() < 1e-12;
            if hit {
                nine_fourths_hits.push((m, d));
            }
            grid.push(GridCell {
                m,
                d,
                turb_exp: te,
                rec_exp: re,
                diff: (te - re).abs(),
                is_nine_fourths: hit,
            });
        }
    }

    let log_res: Vec<f64> = (0..=12).map(|i| 2.0 + 0.5 * (i as f64)).collect();
    let candidates = [
        ("alpha = 1/2 (diffusive)", 0.5_f64),
        ("alpha = 2/3 (2D sheet)", 2.0 / 3.0),
        ("alpha = 3/4 (K41 / 9/4)", 0.75_f64),
        ("alpha = 1.0 (linear bulk)", 1.0_f64),
    ];

    let mut mismatch_series = Vec::new();
    for (label, alpha) in candidates {
        let log10_mismatch: Vec<f64> = log_res
            .iter()
            .map(|&lre| (3.0 * alpha - 2.25).abs() * lre)
            .collect();
        let max_mismatch_dex = log10_mismatch.iter().cloned().fold(0.0_f64, f64::max);
        mismatch_series.push(MismatchSeries {
            alpha_label: label.to_string(),
            alpha,
            log10_re: log_res.clone(),
            log10_mismatch,
            max_mismatch_dex,
        });
    }

    K41BridgeResult {
        grid,
        nine_fourths_hits,
        mismatch_series,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nine_fourths_unique_at_m3_d3() {
        let res = run_k41_bridge_experiment();
        assert_eq!(res.grid.len(), 9);
        assert_eq!(res.nine_fourths_hits, vec![(3, 3)]);
    }

    #[test]
    fn mode_dictionary_mismatch_vanishes_only_at_three_quarters() {
        let res = run_k41_bridge_experiment();
        for s in &res.mismatch_series {
            if (s.alpha - 0.75).abs() < 1e-12 {
                assert!(s.max_mismatch_dex < 1e-12);
            } else {
                assert!(s.max_mismatch_dex > 1.0, "expected >1 dex mismatch for {}", s.alpha_label);
            }
        }
    }
}
