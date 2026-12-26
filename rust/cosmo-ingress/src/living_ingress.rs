//! Living thermodynamic ingress across metabolic depth `Δk ∈ [0, 16]` bits.

#[derive(Debug, Clone)]
pub struct IngressRow {
    pub dk: usize,
    pub accessible_states: f64,
    pub leverage_ratio: f64,
    pub capped_dk_low: f64,
    pub capped_dk_mid: f64,
}

#[derive(Debug, Clone)]
pub struct LivingIngressResult {
    pub leverage_at_12: f64,
    pub cap_low_bits: f64,
    pub cap_mid_bits: f64,
    pub rows: Vec<IngressRow>,
}

pub fn run_living_ingress_experiment() -> LivingIngressResult {
    let cap_low_bits = 4.0_f64;  // minimal cellular clock
    let cap_mid_bits = 10.0_f64; // vertebrate cortex budget
    let mut rows = Vec::with_capacity(17);

    for dk in 0..=16usize {
        let accessible_states = 2.0_f64.powi(dk as i32);
        let leverage_ratio = accessible_states / (1.0 + (dk as f64));
        rows.push(IngressRow {
            dk,
            accessible_states,
            leverage_ratio,
            capped_dk_low: (dk as f64).min(cap_low_bits),
            capped_dk_mid: (dk as f64).min(cap_mid_bits),
        });
    }

    let leverage_at_12 = rows[12].leverage_ratio;
    LivingIngressResult {
        leverage_at_12,
        cap_low_bits,
        cap_mid_bits,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ingress_leverage_compounds_and_respects_power_caps() {
        let res = run_living_ingress_experiment();
        assert!((res.rows[0].accessible_states - 1.0).abs() < 1e-12);
        assert!(res.leverage_at_12 > 300.0);
        assert!(res.rows.last().unwrap().capped_dk_low <= res.cap_low_bits);
        assert!(res.rows.last().unwrap().capped_dk_mid <= res.cap_mid_bits);
    }
}
