//! Redshift evolution of `a_H(z) = c H(z)/(2π)` and BTFR `v_flat(z)/v_flat(0)`.

use crate::{h_ratio_lcdm, h_ratio_w0wa, C_LIGHT, H0_SI};

#[derive(Debug, Clone)]
pub struct DriftPoint {
    pub z: f64,
    pub ah_lcdm: f64,
    pub ah_w0wa: f64,
    pub vboost_lcdm: f64,
    pub vboost_w0wa: f64,
    pub rel_diff_pct: f64,
}

#[derive(Debug, Clone)]
pub struct RedshiftDriftResult {
    pub ah0: f64,
    pub vboost_z2_lcdm: f64,
    pub vboost_z2_w0wa: f64,
    pub max_rel_diff_pct: f64,
    pub points: Vec<DriftPoint>,
}

pub fn run_redshift_drift_experiment() -> RedshiftDriftResult {
    let ah0 = C_LIGHT * H0_SI / (2.0 * std::f64::consts::PI);
    let n = 40usize;
    let z_max = 4.0;
    let mut points = Vec::with_capacity(n + 1);
    let mut max_rel_diff_pct = 0.0_f64;

    for i in 0..=n {
        let z = z_max * (i as f64) / (n as f64);
        let hl = h_ratio_lcdm(z);
        let hw = h_ratio_w0wa(z);
        let ah_lcdm = ah0 * hl;
        let ah_w0wa = ah0 * hw;
        let vboost_lcdm = hl.powf(0.25);
        let vboost_w0wa = hw.powf(0.25);
        let rel_diff_pct = ((vboost_w0wa - vboost_lcdm) / vboost_lcdm).abs() * 100.0;
        if rel_diff_pct > max_rel_diff_pct {
            max_rel_diff_pct = rel_diff_pct;
        }
        points.push(DriftPoint {
            z,
            ah_lcdm,
            ah_w0wa,
            vboost_lcdm,
            vboost_w0wa,
            rel_diff_pct,
        });
    }

    let z2 = &points[20];
    RedshiftDriftResult {
        ah0,
        vboost_z2_lcdm: z2.vboost_lcdm,
        vboost_z2_w0wa: z2.vboost_w0wa,
        max_rel_diff_pct,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ah0_matches_cosmic_horizon_scale_and_drifts_monotonically() {
        let res = run_redshift_drift_experiment();
        assert!(res.ah0 > 1.0e-10 && res.ah0 < 1.1e-10, "ah0 = {:e}", res.ah0);
        assert!(res.points.windows(2).all(|w| w[1].vboost_lcdm > w[0].vboost_lcdm));
        assert!(res.vboost_z2_lcdm > 1.25 && res.vboost_z2_lcdm < 1.45);
    }
}
