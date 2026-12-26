//! Effective equation of state `w(z)` and deceleration `q(z)` comparing `ΛCDM` vs `w₀–wₐ`.

use crate::{h_ratio_lcdm, h_ratio_w0wa, rho_de_w0wa, OL, OM, WA_DESI, W0_DESI};

#[derive(Debug, Clone)]
pub struct EosPoint {
    pub z: f64,
    pub w_de_w0wa: f64,
    pub q_lcdm: f64,
    pub q_w0wa: f64,
}

#[derive(Debug, Clone)]
pub struct HorizonEosResult {
    pub z_acc_lcdm: f64,
    pub z_acc_w0wa: f64,
    pub points: Vec<EosPoint>,
}

pub fn run_horizon_eos_experiment() -> HorizonEosResult {
    let n = 60usize;
    let z_max = 3.0;
    let mut points: Vec<EosPoint> = Vec::with_capacity(n + 1);
    let mut z_acc_lcdm = 0.0;
    let mut z_acc_w0wa = 0.0;

    for i in 0..=n {
        let z = z_max * (i as f64) / (n as f64);
        let opz = 1.0 + z;
        let w_de = W0_DESI + WA_DESI * z / opz;

        let e2_l = h_ratio_lcdm(z).powi(2);
        let om_l = OM * opz.powi(3) / e2_l;
        let ol_l = OL / e2_l;
        let q_lcdm = 0.5 * (om_l + (1.0 + 3.0 * (-1.0)) * ol_l);

        let e2_w = h_ratio_w0wa(z).powi(2);
        let om_w = OM * opz.powi(3) / e2_w;
        let ode_w = OL * rho_de_w0wa(z) / e2_w;
        let q_w0wa = 0.5 * (om_w + (1.0 + 3.0 * w_de) * ode_w);

        if i > 0 {
            let prev = &points[i - 1];
            if prev.q_lcdm <= 0.0 && q_lcdm > 0.0 {
                let frac = (-prev.q_lcdm) / (q_lcdm - prev.q_lcdm);
                z_acc_lcdm = prev.z + frac * (z - prev.z);
            }
            if prev.q_w0wa <= 0.0 && q_w0wa > 0.0 {
                let frac = (-prev.q_w0wa) / (q_w0wa - prev.q_w0wa);
                z_acc_w0wa = prev.z + frac * (z - prev.z);
            }
        }
        points.push(EosPoint {
            z,
            w_de_w0wa: w_de,
            q_lcdm,
            q_w0wa,
        });
    }

    HorizonEosResult {
        z_acc_lcdm,
        z_acc_w0wa,
        points,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lcdm_transition_redshift_in_physical_window() {
        let res = run_horizon_eos_experiment();
        assert!(res.z_acc_lcdm > 0.5 && res.z_acc_lcdm < 0.85, "z_acc = {}", res.z_acc_lcdm);
        assert!(res.z_acc_w0wa > 0.4 && res.z_acc_w0wa < 1.0, "z_acc_w = {}", res.z_acc_w0wa);
    }
}
