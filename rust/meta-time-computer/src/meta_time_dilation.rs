//! Entangled anchor-clock tick dilation vs. internal reversible compute depth `N_rev`.
//!
//! Verifies `f_anchor(f_sub, N_rev) = f_sub / (N_rev + 1)` and linear compute-per-Landauer-bit
//! leverage `N_rev / ln 2` across `N_rev ∈ {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024}`.

pub const F_SUB: f64 = 1.0;

#[derive(Debug, Clone)]
pub struct DilationPoint {
    pub n_rev: usize,
    pub f_anchor: f64,
    pub tau_ratio: f64,
    pub rev_ops_per_ln2: f64,
}

#[derive(Debug, Clone)]
pub struct MetaTimeDilationResult {
    pub f_sub: f64,
    pub strictly_decreasing_rate: bool,
    pub points: Vec<DilationPoint>,
}

pub fn run_meta_time_dilation_experiment() -> MetaTimeDilationResult {
    let ln2 = std::f64::consts::LN_2;
    let depths = [1usize, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];
    let mut points = Vec::with_capacity(depths.len());
    for n_rev in depths {
        let f_anchor = F_SUB / ((n_rev as f64) + 1.0);
        let tau_ratio = ((n_rev as f64) + 1.0) / 1.0;
        let rev_ops_per_ln2 = (n_rev as f64) / ln2;
        points.push(DilationPoint {
            n_rev,
            f_anchor,
            tau_ratio,
            rev_ops_per_ln2,
        });
    }
    let strictly_decreasing_rate = points.windows(2).all(|w| w[1].f_anchor < w[0].f_anchor);
    MetaTimeDilationResult {
        f_sub: F_SUB,
        strictly_decreasing_rate,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anchor_rate_strictly_dilates_with_reversible_depth() {
        let res = run_meta_time_dilation_experiment();
        assert!(res.strictly_decreasing_rate);
        let last = res.points.last().unwrap();
        assert!((last.f_anchor - 1.0 / 1025.0).abs() < 1e-12);
        assert!(last.rev_ops_per_ln2 > 1400.0);
    }
}
