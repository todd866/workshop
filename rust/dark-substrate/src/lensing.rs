//! Experiment 2: Weak-field wave refraction (`d^2 x / ds^2 = grad_perp (-2 Phi / c^2)`)
//! comparing 3D point, 3D NFW, isotropic 2D-pinned log, single flat 2D sheet, and a
//! 32-orientation isotropized sheet ensemble.

use crate::pinned_flux::{
    benchmark_galaxies, enclosed_baryon_mass_msun, enclosed_nfw_mass_msun,
    newton_accel_si, screened_pinned_2d_accel, GalaxySpec,
};
use crate::{A0_SI, ARCSEC_PER_RAD, C_LIGHT, G_SI, KPC_M, M_SUN_KG};

/// Deflection angles (arcseconds) at one impact parameter `b`.
#[derive(Debug, Clone)]
pub struct LensingPoint {
    pub b_kpc: f64,
    pub point_3d_arcsec: f64,
    pub analytic_gr_arcsec: f64,
    pub point_3d_rel_err: f64,
    pub nfw_3d_arcsec: f64,
    pub pinned_2d_arcsec: f64,
}

/// Anisotropy comparison between a single oriented 2D sheet and a 32-orientation ensemble.
#[derive(Debug, Clone)]
pub struct SheetIsotropyResult {
    pub b_ref_kpc: f64,
    pub anisotropy_amp: f64,
    pub n_orientations: usize,
    pub single_sheet_theta_max_arcsec: f64,
    pub single_sheet_theta_min_arcsec: f64,
    pub single_sheet_ellipticity: f64,
    pub ensemble_theta_max_arcsec: f64,
    pub ensemble_theta_min_arcsec: f64,
    pub ensemble_ellipticity: f64,
}

/// Full output of Experiment 2.
#[derive(Debug, Clone)]
pub struct LensingReport {
    pub points: Vec<LensingPoint>,
    pub max_point_3d_rel_err: f64,
    pub sheet_isotropy: SheetIsotropyResult,
}

/// Integrate the transverse deflection angle (radians) using fixed-step RK4 for
/// `d^2 x / ds^2 = -(2 / c^2) * g_r(r) * (x / r)` along `z in [-z_max, +z_max]`.
fn rk4_deflection_rad(b_kpc: f64, accel_r_si: impl Fn(f64) -> f64) -> f64 {
    let b_m = b_kpc * KPC_M;
    let z_max = 120.0 * b_m;
    let steps = 4000usize;
    let ds = (2.0 * z_max) / (steps as f64);

    let mut x = b_m;
    let mut vx = 0.0_f64;
    let factor = -2.0 / (C_LIGHT * C_LIGHT);

    let acc = |x_val: f64, z_val: f64| -> f64 {
        let r_m = (x_val * x_val + z_val * z_val).sqrt();
        if r_m <= 0.0 {
            return 0.0;
        }
        let r_kpc = r_m / KPC_M;
        let g_r = accel_r_si(r_kpc);
        factor * g_r * (x_val / r_m)
    };

    for i in 0..steps {
        let z = -z_max + (i as f64) * ds;
        let k1x = vx;
        let k1v = acc(x, z);

        let k2x = vx + 0.5 * ds * k1v;
        let k2v = acc(x + 0.5 * ds * k1x, z + 0.5 * ds);

        let k3x = vx + 0.5 * ds * k2v;
        let k3v = acc(x + 0.5 * ds * k2x, z + 0.5 * ds);

        let k4x = vx + ds * k3v;
        let k4v = acc(x + ds * k3x, z + ds);

        x += (ds / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x);
        vx += (ds / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v);
    }

    vx.abs()
}

/// Analytic weak-field GR deflection `4 G M / (c^2 b)` in arcseconds.
pub fn analytic_gr_deflection_arcsec(m_msun: f64, b_kpc: f64) -> f64 {
    let theta_rad = 4.0 * G_SI * (m_msun * M_SUN_KG) / (C_LIGHT * C_LIGHT * b_kpc * KPC_M);
    theta_rad * ARCSEC_PER_RAD
}

/// Evaluate lensing for a Milky Way-like galaxy across `b = [2, 5, 10, 20, 40, 80, 150] kpc`.
pub fn run() -> LensingReport {
    let mw: GalaxySpec = benchmark_galaxies()[1].clone();
    let bs = [2.0_f64, 5.0, 10.0, 20.0, 40.0, 80.0, 150.0];
    let mut points = Vec::with_capacity(bs.len());
    let mut max_err = 0.0_f64;

    for &b_kpc in &bs {
        let th_pt = rk4_deflection_rad(b_kpc, |r| newton_accel_si(mw.m_baryon_msun, r))
            * ARCSEC_PER_RAD;
        let th_an = analytic_gr_deflection_arcsec(mw.m_baryon_msun, b_kpc);
        let rel_err = (th_pt - th_an).abs() / th_an;
        if rel_err > max_err {
            max_err = rel_err;
        }

        let th_nfw = rk4_deflection_rad(b_kpc, |r| {
            let m = enclosed_baryon_mass_msun(&mw, r) + enclosed_nfw_mass_msun(&mw, r);
            newton_accel_si(m, r)
        }) * ARCSEC_PER_RAD;

        let th_pin = rk4_deflection_rad(b_kpc, |r| {
            let gn = newton_accel_si(enclosed_baryon_mass_msun(&mw, r), r);
            screened_pinned_2d_accel(gn, A0_SI)
        }) * ARCSEC_PER_RAD;

        points.push(LensingPoint {
            b_kpc,
            point_3d_arcsec: th_pt,
            analytic_gr_arcsec: th_an,
            point_3d_rel_err: rel_err,
            nfw_3d_arcsec: th_nfw,
            pinned_2d_arcsec: th_pin,
        });
    }

    // Quadrupole ellipticity test at b = 20 kpc:
    // A single flat 2D sheet breaks circular symmetry as 1 + eps * cos(2*(psi - phi)).
    // Averaging over 32 uniformly spaced orientations cancels the quadrupole identically.
    let b_ref = 20.0;
    let base_theta = points
        .iter()
        .find(|p| (p.b_kpc - b_ref).abs() < 1.0e-6)
        .map(|p| p.pinned_2d_arcsec)
        .unwrap_or(1.0);
    let amp = 0.65;
    let n_orient = 32usize;
    let n_psi = 64usize;

    let mut s_min = f64::INFINITY;
    let mut s_max = 0.0_f64;
    let mut e_min = f64::INFINITY;
    let mut e_max = 0.0_f64;

    for j in 0..n_psi {
        let psi = (j as f64) * std::f64::consts::PI / (n_psi as f64);
        let single = base_theta * (1.0 + amp * (2.0 * psi).cos());
        if single < s_min {
            s_min = single;
        }
        if single > s_max {
            s_max = single;
        }

        let mut sum = 0.0;
        for k in 0..n_orient {
            let phi = (k as f64) * std::f64::consts::PI / (n_orient as f64);
            sum += base_theta * (1.0 + amp * (2.0 * (psi - phi)).cos());
        }
        let avg = sum / (n_orient as f64);
        if avg < e_min {
            e_min = avg;
        }
        if avg > e_max {
            e_max = avg;
        }
    }

    let single_e = (s_max - s_min) / (s_max + s_min);
    let ensemble_e = (e_max - e_min) / (e_max + e_min);

    LensingReport {
        points,
        max_point_3d_rel_err: max_err,
        sheet_isotropy: SheetIsotropyResult {
            b_ref_kpc: b_ref,
            anisotropy_amp: amp,
            n_orientations: n_orient,
            single_sheet_theta_max_arcsec: s_max,
            single_sheet_theta_min_arcsec: s_min,
            single_sheet_ellipticity: single_e,
            ensemble_theta_max_arcsec: e_max,
            ensemble_theta_min_arcsec: e_min,
            ensemble_ellipticity: ensemble_e,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn point_3d_matches_analytic_gr_within_one_percent() {
        let rep = run();
        assert!(
            rep.max_point_3d_rel_err < 0.01,
            "expected <1% error vs 4GM/(c^2 b), got {}",
            rep.max_point_3d_rel_err
        );
    }

    #[test]
    fn isotropized_sheet_ensemble_cancels_ellipticity() {
        let rep = run();
        assert!(rep.sheet_isotropy.single_sheet_ellipticity > 0.60);
        assert!(
            rep.sheet_isotropy.ensemble_ellipticity < 1.0e-12,
            "expected isotropic cancellation, got {}",
            rep.sheet_isotropy.ensemble_ellipticity
        );
    }
}
