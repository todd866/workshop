//! Goldilocks V-curve sweep over mediator dimension `k ∈ 1..=20` for an `m = 8`-mode source.

pub const M_SOURCE: usize = 8;
pub const C_LOSS: f64 = 1.0;
pub const C_UPKEEP: f64 = 0.25;

#[derive(Debug, Clone)]
pub struct VCurvePoint {
    pub k: usize,
    pub proj_loss: f64,
    pub upkeep: f64,
    pub total_cost: f64,
}

#[derive(Debug, Clone)]
pub struct VCurveResult {
    pub m_source: usize,
    pub argmin_k: usize,
    pub min_cost: f64,
    pub cost_at_3: f64,
    pub cost_at_16: f64,
    pub points: Vec<VCurvePoint>,
}

pub fn run_v_curve_experiment() -> VCurveResult {
    let mut points = Vec::with_capacity(20);
    let mut argmin_k = 1usize;
    let mut min_cost = f64::INFINITY;

    for k in 1..=20usize {
        let deficit = M_SOURCE.saturating_sub(k) as f64;
        let proj_loss = C_LOSS * deficit;
        let upkeep = C_UPKEEP * (k as f64);
        let total_cost = proj_loss + upkeep;
        if total_cost < min_cost {
            min_cost = total_cost;
            argmin_k = k;
        }
        points.push(VCurvePoint {
            k,
            proj_loss,
            upkeep,
            total_cost,
        });
    }

    let cost_at_3 = points[2].total_cost;
    let cost_at_16 = points[15].total_cost;
    VCurveResult {
        m_source: M_SOURCE,
        argmin_k,
        min_cost,
        cost_at_3,
        cost_at_16,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn v_curve_has_unique_goldilocks_minimum_at_m() {
        let res = run_v_curve_experiment();
        assert_eq!(res.argmin_k, 8);
        assert!((res.min_cost - 2.0).abs() < 1e-12);
        assert!((res.cost_at_3 - 5.75).abs() < 1e-12);
        assert!((res.cost_at_16 - 4.0).abs() < 1e-12);
    }
}
