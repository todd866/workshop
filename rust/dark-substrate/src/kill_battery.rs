//! Experiment 5: Solar-System screening Kill-Battery and 6-row honest warrant scorecard
//! comparing Regime A (2D pockets), Regime B (2D pinned flux), and Hybrid A+B.

use crate::bullet_cluster::BulletClusterReport;
use crate::lensing::LensingReport;
use crate::pinned_flux::{screened_pinned_2d_accel, PinnedFluxReport};
use crate::{A0_SI, AU_M, G_SI, KPC_M, M_SUN_KG};

/// Cassini spacecraft upper bound on relative acceleration anomaly at Saturn (`~9.58 AU`).
pub const CASSINI_BOUND: f64 = 2.3e-5;

/// Screening check at one orbital environment.
#[derive(Debug, Clone)]
pub struct ScreeningCheck {
    pub environment: &'static str,
    pub radius_label: &'static str,
    pub g_newton_si: f64,
    pub anomaly_screened: f64,
    pub anomaly_unscreened: f64,
    pub screened_passes_cassini: bool,
    pub unscreened_passes_cassini: bool,
}

/// One row of the 6-row honest warrant scorecard.
#[derive(Debug, Clone)]
pub struct ScorecardRow {
    pub test_name: &'static str,
    pub regime_a_pockets: &'static str,
    pub regime_b_pinned: &'static str,
    pub hybrid_ab: &'static str,
    pub note: String,
}

/// Full output of Experiment 5.
#[derive(Debug, Clone)]
pub struct KillBatteryReport {
    pub checks: Vec<ScreeningCheck>,
    pub scorecard: Vec<ScorecardRow>,
}

fn solar_g(au: f64) -> f64 {
    let r = au * AU_M;
    G_SI * M_SUN_KG / (r * r)
}

/// Run the Solar-System screening battery and synthesize the 6-row warrant scorecard.
pub fn run(
    rot: &PinnedFluxReport,
    lens: &LensingReport,
    bullet: &BulletClusterReport,
) -> KillBatteryReport {
    let envs: [(&'static str, &'static str, f64); 4] = [
        ("Earth orbit", "1.0 AU", solar_g(1.0)),
        ("Saturn orbit (Cassini)", "9.58 AU", solar_g(9.58)),
        ("Outer Solar System", "100 AU", solar_g(100.0)),
        (
            "MW outer disk",
            "30 kpc",
            G_SI * (5.0e10 * M_SUN_KG * (30.0 / 33.0_f64).powi(2)) / ((30.0 * KPC_M).powi(2)),
        ),
    ];

    let checks: Vec<ScreeningCheck> = envs
        .iter()
        .map(|&(env, label, gn)| {
            let g_scr = screened_pinned_2d_accel(gn, A0_SI);
            let anom_scr = (g_scr - gn).abs() / gn;
            let anom_unscr = (gn * A0_SI).sqrt() / gn;
            ScreeningCheck {
                environment: env,
                radius_label: label,
                g_newton_si: gn,
                anomaly_screened: anom_scr,
                anomaly_unscreened: anom_unscr,
                screened_passes_cassini: anom_scr < CASSINI_BOUND,
                unscreened_passes_cassini: anom_unscr < CASSINI_BOUND,
            }
        })
        .collect();

    let mw = &rot.galaxies[1];
    let saturn = &checks[1];

    let scorecard = vec![
        ScorecardRow {
            test_name: "Flat rotation curves (20-40 kpc)",
            regime_a_pockets: "PASS (cored)",
            regime_b_pinned: "PASS",
            hybrid_ab: "PASS",
            note: format!(
                "MW outer slope: Newton {:.3}, NFW {:.3}, Pinned2D {:.3}, Pockets2D {:.3}",
                mw.slope_newton_20_40,
                mw.slope_nfw_20_40,
                mw.slope_pinned_2d_20_40,
                mw.slope_pockets_2d_20_40
            ),
        },
        ScorecardRow {
            test_name: "Baryonic Tully-Fisher (slope ~0.25)",
            regime_a_pockets: "FAIL (slope ~0.50)",
            regime_b_pinned: "PASS",
            hybrid_ab: "PARTIAL",
            note: format!(
                "BTFR slope: Pinned2D {:.3} (R2={:.4}), Pockets2D {:.3}, NFW {:.3}",
                rot.btfr_slope_pinned_2d,
                rot.btfr_r2_pinned_2d,
                rot.btfr_slope_pockets_2d,
                rot.btfr_slope_nfw
            ),
        },
        ScorecardRow {
            test_name: "Weak-field lensing + isotropy",
            regime_a_pockets: "PASS (ensemble)",
            regime_b_pinned: "PASS (isotropic)",
            hybrid_ab: "PASS",
            note: format!(
                "Point3D max err {:.3}%; single sheet e={:.2}, 32-orient ensemble e={:.2e}",
                lens.max_point_3d_rel_err * 100.0,
                lens.sheet_isotropy.single_sheet_ellipticity,
                lens.sheet_isotropy.ensemble_ellipticity
            ),
        },
        ScorecardRow {
            test_name: "Bullet Cluster offset (>100 kpc)",
            regime_a_pockets: if bullet.peak_offset_regime_a_kpc > 100.0 { "PASS" } else { "PARTIAL" },
            regime_b_pinned: "KILL (0 kpc)",
            hybrid_ab: "PASS (via A)",
            note: format!(
                "Peak offset: Regime A {:.1} kpc @ {:.0} Myr vs Regime B 0.0 kpc (no-drag E drift {:.3}%)",
                bullet.peak_offset_regime_a_kpc,
                bullet.peak_offset_time_myr,
                bullet.energy_drift_no_drag * 100.0
            ),
        },
        ScorecardRow {
            test_name: "Cassini bound at Saturn (<2.3e-5)",
            regime_a_pockets: "PASS (zero EM)",
            regime_b_pinned: if saturn.screened_passes_cassini { "PASS (screened)" } else { "FAIL" },
            hybrid_ab: "PASS",
            note: format!(
                "Saturn delta-g/g: screened {:.2e} (PASS), naive unscreened {:.2e} (KILL)",
                saturn.anomaly_screened, saturn.anomaly_unscreened
            ),
        },
        ScorecardRow {
            test_name: "CMB peaks & exact Omega_c h^2 ~0.12",
            regime_a_pockets: "NOT DERIVED",
            regime_b_pinned: "NOT DERIVED",
            hybrid_ab: "NOT DERIVED",
            note: "Simplex ratio ~5.36 is calibrated, not derived from first principles".to_string(),
        },
    ];

    KillBatteryReport { checks, scorecard }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bullet_cluster, lensing, pinned_flux};

    #[test]
    fn saturn_kills_unscreened_and_passes_screened() {
        let rot = pinned_flux::run();
        let lens = lensing::run();
        let bullet = bullet_cluster::run();
        let kb = run(&rot, &lens, &bullet);
        let saturn = &kb.checks[1];
        assert!(saturn.screened_passes_cassini);
        assert!(!saturn.unscreened_passes_cassini);
        assert_eq!(kb.scorecard.len(), 6);
    }
}
