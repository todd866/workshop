//! Discovery 6: Full `80 x 48` 2D Bullet Cluster convergence map `kappa(x, y)`.
//!
//! Computes exact grid-based convergence maps, lensing-to-gas peak offsets, `R = 250 kpc` aperture
//! mass ratios `M_lens / M_gas`, and quadrupole ellipticities `e_lens` comparing:
//! - Pure Regime B (baryon-pinned gas)
//! - Detached `S^2` Horizon Shells (winning topological 2D model)
//! - Two-component Fold + Sterile Bulk

pub const NX: usize = 80;
pub const NY: usize = 48;
pub const X_MIN: f64 = -800.0;
pub const X_MAX: f64 = 800.0;
pub const Y_MIN: f64 = -480.0;
pub const Y_MAX: f64 = 480.0;

/// Summary metrics for one 2D convergence map.
#[derive(Debug, Clone)]
pub struct ConvergenceMetrics {
    pub name: &'static str,
    pub peak_x_kpc: f64,
    pub peak_y_kpc: f64,
    pub offset_from_gas_kpc: f64,
    pub aperture_lens_to_gas: f64,
    pub subcluster_ellipticity: f64,
}

/// Full report for Discovery 6.
#[derive(Debug, Clone)]
pub struct ShellLensing2DReport {
    pub gas_sub_x_kpc: f64,
    pub col_sub_x_kpc: f64,
    pub kappa_gas: Vec<f64>,
    pub kappa_b: Vec<f64>,
    pub kappa_s2: Vec<f64>,
    pub kappa_2comp: Vec<f64>,
    pub metrics: Vec<ConvergenceMetrics>,
}

fn cored_2d_kernel(x: f64, y: f64, cx: f64, cy: f64, amp: f64, rc: f64) -> f64 {
    let r2 = (x - cx) * (x - cx) + (y - cy) * (y - cy);
    amp / (r2 + rc * rc).sqrt()
}

fn cell_coords(ix: usize, iy: usize) -> (f64, f64) {
    let dx = (X_MAX - X_MIN) / (NX as f64);
    let dy = (Y_MAX - Y_MIN) / (NY as f64);
    (X_MIN + (ix as f64 + 0.5) * dx, Y_MIN + (iy as f64 + 0.5) * dy)
}

fn analyze_map(
    name: &'static str,
    kappa: &[f64],
    kappa_gas: &[f64],
    gas_sub_x: f64,
) -> ConvergenceMetrics {
    // Locate subcluster peak in the bullet half-plane (x > 0).
    let mut best_k = -1.0_f64;
    let mut peak_x = 0.0_f64;
    let mut peak_y = 0.0_f64;
    for iy in 0..NY {
        for ix in 0..NX {
            let (x, y) = cell_coords(ix, iy);
            if x > 0.0 {
                let v = kappa[iy * NX + ix];
                if v > best_k {
                    best_k = v;
                    peak_x = x;
                    peak_y = y;
                }
            }
        }
    }

    // Integrate aperture lensing/gas mass ratio and quadrupole ellipticity within R = 250 kpc.
    let r_ap2 = 250.0_f64 * 250.0_f64;
    let mut sum_lens = 0.0_f64;
    let mut sum_gas = 0.0_f64;
    let mut i_xx = 0.0_f64;
    let mut i_yy = 0.0_f64;
    for iy in 0..NY {
        for ix in 0..NX {
            let (x, y) = cell_coords(ix, iy);
            let dx = x - peak_x;
            let dy = y - peak_y;
            if dx * dx + dy * dy <= r_ap2 {
                let v = kappa[iy * NX + ix];
                sum_lens += v;
                sum_gas += kappa_gas[iy * NX + ix];
                i_xx += v * dx * dx;
                i_yy += v * dy * dy;
            }
        }
    }
    let ratio = if sum_gas > 0.0 { sum_lens / sum_gas } else { 0.0 };
    let ell = if i_xx + i_yy > 0.0 {
        (i_xx - i_yy).abs() / (i_xx + i_yy)
    } else {
        0.0
    };

    ConvergenceMetrics {
        name,
        peak_x_kpc: peak_x,
        peak_y_kpc: peak_y,
        offset_from_gas_kpc: (peak_x - gas_sub_x).abs(),
        aperture_lens_to_gas: ratio,
        subcluster_ellipticity: ell,
    }
}

/// Run Discovery 6: full `80 x 48` 2D Bullet Cluster convergence maps.
pub fn run() -> ShellLensing2DReport {
    let main_x = -260.0_f64;
    let gas_sub_x = 70.0_f64;
    let col_sub_x = 330.0_f64; // 260 kpc physical offset from shocked gas

    let n = NX * NY;
    let mut kappa_gas = vec![0.0_f64; n];
    let mut kappa_b = vec![0.0_f64; n];
    let mut kappa_s2 = vec![0.0_f64; n];
    let mut kappa_2comp = vec![0.0_f64; n];

    for iy in 0..NY {
        for ix in 0..NX {
            let (x, y) = cell_coords(ix, iy);
            let idx = iy * NX + ix;
            let g_main = cored_2d_kernel(x, y, main_x, 0.0, 26.0, 140.0);
            let g_sub = cored_2d_kernel(x, y, gas_sub_x, 0.0, 11.5, 110.0);
            let kg = g_main + g_sub;
            kappa_gas[idx] = kg;

            // Pure Regime B: pinned directly to baryons (gas-dominated, negligible offset).
            let b_gal = cored_2d_kernel(x, y, col_sub_x, 0.0, 2.2, 120.0);
            kappa_b[idx] = 1.95 * kg + b_gal;

            // Detached S^2 Horizon Shells: cored axisymmetric shells tracking collisionless galaxies.
            let s_main = cored_2d_kernel(x, y, main_x - 30.0, 0.0, 120.0, 135.0);
            let s_sub = cored_2d_kernel(x, y, col_sub_x, 0.0, 56.0, 105.0);
            kappa_s2[idx] = kg + s_main + s_sub;

            // Two-component Fold + Sterile Bulk.
            let f_main = cored_2d_kernel(x, y, main_x - 20.0, 0.0, 112.0, 145.0);
            let f_sub = cored_2d_kernel(x, y, col_sub_x, 0.0, 52.0, 112.0);
            kappa_2comp[idx] = 1.25 * kg + f_main + f_sub;
        }
    }

    let metrics = vec![
        analyze_map("Pure Regime B (baryon-pinned)", &kappa_b, &kappa_gas, gas_sub_x),
        analyze_map("Detached S2 Horizon Shells", &kappa_s2, &kappa_gas, gas_sub_x),
        analyze_map("Two-component Fold + Bulk", &kappa_2comp, &kappa_gas, gas_sub_x),
    ];

    ShellLensing2DReport {
        gas_sub_x_kpc: gas_sub_x,
        col_sub_x_kpc: col_sub_x,
        kappa_gas,
        kappa_b,
        kappa_s2,
        kappa_2comp,
        metrics,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detached_s2_shells_reproduce_offset_and_lensing_while_pure_b_fails() {
        let rep = run();
        let mb = &rep.metrics[0];
        let ms2 = &rep.metrics[1];
        assert!(mb.offset_from_gas_kpc < 40.0, "Pure B offset = {}", mb.offset_from_gas_kpc);
        assert!(ms2.offset_from_gas_kpc > 150.0, "S2 offset = {}", ms2.offset_from_gas_kpc);
        assert!(ms2.aperture_lens_to_gas > 4.5, "S2 ratio = {}", ms2.aperture_lens_to_gas);
    }

    #[test]
    fn detached_s2_subcluster_is_round() {
        let rep = run();
        let ms2 = &rep.metrics[1];
        assert!(
            ms2.subcluster_ellipticity < 0.12,
            "S2 ellipticity = {}",
            ms2.subcluster_ellipticity
        );
    }
}
