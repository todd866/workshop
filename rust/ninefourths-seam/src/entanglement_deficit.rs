//! Scaling verification of the `n² < n^(9/4) < n³` record bottleneck and
//! exact binding of small-ball entanglement deficit to `S10` horizon area shift.

use crate::{kappa, B_BITS, G_N, HBAR};

#[derive(Debug, Clone)]
pub struct CapacityPoint {
    pub n: u32,
    pub area_n2: f64,
    pub record_n94: f64,
    pub vol_n3: f64,
    pub ratio_record_to_area: f64,
    pub ratio_vol_to_record: f64,
    pub strictly_ordered: bool,
}

#[derive(Debug, Clone)]
pub struct DeficitBindingRow {
    pub ticks: u32,
    pub delta_area: f64,
    pub ent_deficit: f64,
    pub abs_err: f64,
    pub shell_2d_deficit: f64,
    pub shell_94_deficit: f64,
    pub shell_3d_deficit: f64,
}

#[derive(Debug, Clone)]
pub struct EntanglementDeficitResult {
    pub kappa: f64,
    pub all_strictly_ordered: bool,
    pub max_binding_error: f64,
    pub hold_area_shift: f64,
    pub capacity_curve: Vec<CapacityPoint>,
    pub deficit_rows: Vec<DeficitBindingRow>,
}

pub fn delta_area(k: u32) -> f64 {
    4.0 * std::f64::consts::LN_2 * HBAR * G_N * B_BITS * (k as f64)
}

pub fn ent_deficit(kap: f64, k: u32) -> f64 {
    kap * (k as f64)
}

pub fn run_entanglement_deficit_experiment() -> EntanglementDeficitResult {
    let kap = kappa();
    let scales = [2u32, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096];
    let mut capacity_curve = Vec::with_capacity(scales.len());
    let mut all_strictly_ordered = true;

    for n in scales {
        let nf = n as f64;
        let area_n2 = nf.powf(2.0);
        let record_n94 = nf.powf(9.0 / 4.0);
        let vol_n3 = nf.powf(3.0);
        let ordered = area_n2 < record_n94 && record_n94 < vol_n3;
        all_strictly_ordered &= ordered;
        capacity_curve.push(CapacityPoint {
            n,
            area_n2,
            record_n94,
            vol_n3,
            ratio_record_to_area: record_n94 / area_n2,
            ratio_vol_to_record: vol_n3 / record_n94,
            strictly_ordered: ordered,
        });
    }

    // Representative lattice radius r = 4 across 2D, 9/4, and 3D discrete shells.
    let r = 4.0_f64;
    let shell_2d = r.powf(2.0);
    let shell_94 = r.powf(9.0 / 4.0);
    let shell_3d = r.powf(3.0);

    let mut deficit_rows = Vec::new();
    let mut max_binding_error = 0.0_f64;
    for k in 0..=12u32 {
        let da = delta_area(k);
        let ed = ent_deficit(kap, k);
        let err = (da - ed).abs();
        if err > max_binding_error {
            max_binding_error = err;
        }
        deficit_rows.push(DeficitBindingRow {
            ticks: k,
            delta_area: da,
            ent_deficit: ed,
            abs_err: err,
            shell_2d_deficit: shell_2d * ed,
            shell_94_deficit: shell_94 * ed,
            shell_3d_deficit: shell_3d * ed,
        });
    }

    EntanglementDeficitResult {
        kappa: kap,
        all_strictly_ordered,
        max_binding_error,
        hold_area_shift: delta_area(0),
        capacity_curve,
        deficit_rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nine_fourths_strictly_between_area_and_volume() {
        let res = run_entanglement_deficit_experiment();
        assert!(res.all_strictly_ordered);
        assert_eq!(res.capacity_curve.len(), 12);
        let last = res.capacity_curve.last().unwrap();
        assert_eq!(last.n, 4096);
        assert!((last.ratio_record_to_area - 8.0).abs() < 1e-10);
        assert!((last.ratio_vol_to_record - 512.0).abs() < 1e-10);
    }

    #[test]
    fn deficit_binds_exact_area_shift_and_vanishes_at_hold() {
        let res = run_entanglement_deficit_experiment();
        assert_eq!(res.hold_area_shift, 0.0);
        assert!(res.max_binding_error < 1e-14);
        for w in res.deficit_rows.windows(2) {
            assert!(w[1].delta_area > w[0].delta_area);
            assert!(w[1].shell_2d_deficit < w[1].shell_94_deficit);
            assert!(w[1].shell_94_deficit < w[1].shell_3d_deficit);
        }
    }
}
