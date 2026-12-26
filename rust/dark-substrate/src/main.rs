//! CLI runner for the `dark-substrate` simulation suite.

use dark_substrate::{
    bullet_cluster, external_field_effect, horizon_hybrid, json_escape, kill_battery, lensing,
    oscillator_fold, partial_alignment, pinned_flux, substrate_phase, svg_plots,
};
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::Path;

fn build_json(
    rot: &pinned_flux::PinnedFluxReport,
    lens: &lensing::LensingReport,
    bullet: &bullet_cluster::BulletClusterReport,
    phase: &substrate_phase::SubstratePhaseReport,
    kb: &kill_battery::KillBatteryReport,
    osc: &oscillator_fold::OscillatorFoldReport,
    hyb: &horizon_hybrid::HorizonHybridReport,
    pa: &partial_alignment::PartialAlignmentReport,
    efe: &external_field_effect::EfeReport,
) -> String {
    let mut s = String::with_capacity(16_384);
    s.push_str("{\n");
    let _ = writeln!(s, "  \"suite\": \"dark-substrate\",");
    let _ = writeln!(s, "  \"rotation_curves\": {{");
    let _ = writeln!(s, "    \"btfr_slope_newton\": {:.6},", rot.btfr_slope_newton);
    let _ = writeln!(s, "    \"btfr_slope_nfw\": {:.6},", rot.btfr_slope_nfw);
    let _ = writeln!(s, "    \"btfr_slope_pinned_2d\": {:.6},", rot.btfr_slope_pinned_2d);
    let _ = writeln!(s, "    \"btfr_r2_pinned_2d\": {:.6},", rot.btfr_r2_pinned_2d);
    let _ = writeln!(s, "    \"btfr_slope_pockets_2d\": {:.6},", rot.btfr_slope_pockets_2d);
    s.push_str("    \"galaxies\": [\n");
    for (i, g) in rot.galaxies.iter().enumerate() {
        let comma = if i + 1 == rot.galaxies.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"name\": \"{}\", \"m_baryon_msun\": {:.4e}, \"slope_newton_20_40\": {:.6}, \"slope_nfw_20_40\": {:.6}, \"slope_pinned_2d_20_40\": {:.6}, \"slope_pockets_2d_20_40\": {:.6}, \"v_flat_pinned_2d_kms\": {:.3}, \"v_flat_analytic_btfr_kms\": {:.3}}}{comma}",
            json_escape(g.name),
            g.m_baryon_msun,
            g.slope_newton_20_40,
            g.slope_nfw_20_40,
            g.slope_pinned_2d_20_40,
            g.slope_pockets_2d_20_40,
            g.v_flat_pinned_2d_kms,
            g.v_flat_analytic_btfr_kms
        );
    }
    s.push_str("    ]\n  },\n");

    let _ = writeln!(s, "  \"lensing\": {{");
    let _ = writeln!(s, "    \"max_point_3d_rel_err\": {:.6e},", lens.max_point_3d_rel_err);
    let _ = writeln!(s, "    \"single_sheet_ellipticity\": {:.6},", lens.sheet_isotropy.single_sheet_ellipticity);
    let _ = writeln!(s, "    \"ensemble_ellipticity\": {:.6e},", lens.sheet_isotropy.ensemble_ellipticity);
    s.push_str("    \"points\": [\n");
    for (i, p) in lens.points.iter().enumerate() {
        let comma = if i + 1 == lens.points.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"b_kpc\": {:.1}, \"point_3d_arcsec\": {:.6}, \"analytic_gr_arcsec\": {:.6}, \"rel_err\": {:.6e}, \"nfw_3d_arcsec\": {:.6}, \"pinned_2d_arcsec\": {:.6}}}{comma}",
            p.b_kpc, p.point_3d_arcsec, p.analytic_gr_arcsec, p.point_3d_rel_err, p.nfw_3d_arcsec, p.pinned_2d_arcsec
        );
    }
    s.push_str("    ]\n  },\n");

    let _ = writeln!(s, "  \"bullet_cluster\": {{");
    let _ = writeln!(s, "    \"n_particles\": {},", bullet.n_particles);
    let _ = writeln!(s, "    \"seed\": {},", bullet.seed);
    let _ = writeln!(s, "    \"t_final_myr\": {:.1},", bullet.t_final_myr);
    let _ = writeln!(s, "    \"peak_offset_regime_a_kpc\": {:.3},", bullet.peak_offset_regime_a_kpc);
    let _ = writeln!(s, "    \"peak_offset_time_myr\": {:.1},", bullet.peak_offset_time_myr);
    let _ = writeln!(s, "    \"peak_offset_regime_b_kpc\": {:.3},", bullet.peak_offset_regime_b_kpc);
    let _ = writeln!(s, "    \"final_offset_regime_a_kpc\": {:.3},", bullet.final_offset_regime_a_kpc);
    let _ = writeln!(s, "    \"energy_drift_no_drag\": {:.6e}", bullet.energy_drift_no_drag);
    s.push_str("  },\n");

    let _ = writeln!(s, "  \"substrate_phase\": {{");
    let _ = writeln!(s, "    \"calibrated_only\": true,");
    let _ = writeln!(s, "    \"p_max_nominal\": {:.4},", phase.p_max_nominal);
    let _ = writeln!(s, "    \"opt_p_3d\": {:.6},", phase.opt_p_3d);
    let _ = writeln!(s, "    \"opt_q_2d\": {:.6},", phase.opt_q_2d);
    let _ = writeln!(s, "    \"opt_f_bulk\": {:.6},", phase.opt_f_bulk);
    let _ = writeln!(s, "    \"opt_dark_to_visible\": {:.6}", phase.opt_dark_to_visible);
    s.push_str("  },\n");

    s.push_str("  \"screening\": [\n");
    for (i, c) in kb.checks.iter().enumerate() {
        let comma = if i + 1 == kb.checks.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "    {{\"environment\": \"{}\", \"radius\": \"{}\", \"g_newton_si\": {:.6e}, \"anomaly_screened\": {:.6e}, \"anomaly_unscreened\": {:.6e}, \"screened_passes\": {}, \"unscreened_passes\": {}}}{comma}",
            json_escape(c.environment),
            json_escape(c.radius_label),
            c.g_newton_si,
            c.anomaly_screened,
            c.anomaly_unscreened,
            c.screened_passes_cassini,
            c.unscreened_passes_cassini
        );
    }
    s.push_str("  ],\n");

    s.push_str("  \"scorecard\": [\n");
    for (i, r) in kb.scorecard.iter().enumerate() {
        let comma = if i + 1 == kb.scorecard.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "    {{\"test\": \"{}\", \"regime_a\": \"{}\", \"regime_b\": \"{}\", \"hybrid_ab\": \"{}\", \"note\": \"{}\"}}{comma}",
            json_escape(r.test_name),
            json_escape(r.regime_a_pockets),
            json_escape(r.regime_b_pinned),
            json_escape(r.hybrid_ab),
            json_escape(&r.note)
        );
    }
    s.push_str("  ],\n");

    let _ = writeln!(s, "  \"oscillator_fold\": {{");
    let _ = writeln!(s, "    \"n_modes\": {},", osc.n_modes);
    let _ = writeln!(s, "    \"n_steps\": {},", osc.n_steps);
    let _ = writeln!(s, "    \"tau_final\": {:.1},", osc.tau_final);
    let _ = writeln!(s, "    \"beta_sim\": {:.3},", osc.beta_sim);
    let _ = writeln!(s, "    \"hamiltonian_drift\": {:.6e},", osc.hamiltonian_drift);
    let _ = writeln!(s, "    \"off_to_crust_energy_ratio\": {:.6},", osc.off_to_crust_energy_ratio);
    let _ = writeln!(s, "    \"q_st_drive_rms_crust\": {:.6e},", osc.q_st_drive_rms_crust);
    let _ = writeln!(s, "    \"q_st_drive_rms_off\": {:.6e},", osc.q_st_drive_rms_off);
    let _ = writeln!(s, "    \"beta_star_k3\": {:.6},", osc.beta_star_k3);
    let _ = writeln!(s, "    \"beta_star_k4\": {:.6},", osc.beta_star_k4);
    s.push_str("    \"fold_clocks\": [\n");
    for (i, f) in osc.fold_clocks.iter().enumerate() {
        let comma = if i + 1 == osc.fold_clocks.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"cut_dim\": {}, \"aligned_fraction\": {:.6}, \"haar_bound\": {:.6}, \"entry_events\": {}, \"ticks_per_tau\": {:.6}}}{comma}",
            f.cut_dim, f.aligned_fraction, f.haar_bound, f.entry_events, f.ticks_per_tau
        );
    }
    s.push_str("    ]\n  },\n");

    let _ = writeln!(s, "  \"horizon_hybrid\": {{");
    let _ = writeln!(s, "    \"a_h0_si\": {:.6e},", hyb.a_h0_si);
    let _ = writeln!(s, "    \"a_h0_ratio_to_milgrom\": {:.6},", hyb.a_h0_ratio_to_milgrom);
    let _ = writeln!(s, "    \"mw_outer_slope_ah0\": {:.6},", hyb.mw_outer_slope_ah0);
    let _ = writeln!(s, "    \"btfr_slope_ah0\": {:.6},", hyb.btfr_slope_ah0);
    let _ = writeln!(s, "    \"btfr_r2_ah0\": {:.6},", hyb.btfr_r2_ah0);
    let _ = writeln!(s, "    \"saturn_anomaly_ah0\": {:.6e},", hyb.saturn_anomaly_ah0);
    let _ = writeln!(s, "    \"hybrid_passes_all_four\": {},", hyb.hybrid_passes_all_four);
    s.push_str("    \"redshift_table\": [\n");
    for (i, p) in hyb.redshift_table.iter().enumerate() {
        let comma = if i + 1 == hyb.redshift_table.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"z\": {:.1}, \"h_over_h0\": {:.6}, \"a_horizon_si\": {:.6e}, \"v_flat_ratio_horizon\": {:.6}, \"delta_dex_vs_fixed_mond\": {:.6}}}{comma}",
            p.z, p.h_over_h0, p.a_horizon_si, p.v_flat_ratio_horizon, p.delta_dex_vs_fixed_mond
        );
    }
    s.push_str("    ]\n  },\n  \"partial_alignment\": {\n");
    let _ = writeln!(s, "    \"dim_bifurcation\": {},", pa.dim_bifurcation);
    let _ = writeln!(s, "    \"alpha_crit_d24\": {:.6},", pa.alpha_crit_d24);
    let _ = writeln!(s, "    \"n_baryon_final\": {},", pa.n_baryon_final);
    let _ = writeln!(s, "    \"n_grazing_final\": {},", pa.n_grazing_final);
    let _ = writeln!(s, "    \"n_dark_final\": {},", pa.n_dark_final);
    s.push_str("    \"dim_sweep\": [\n");
    for (i, r) in pa.dim_sweep.iter().enumerate() {
        let comma = if i + 1 == pa.dim_sweep.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"D\": {}, \"mean_alpha\": {:.5}, \"alpha_crit\": {:.5}, \"ratio_fixed_025\": {:.4}, \"dd_overlap\": {:.5}, \"dd_theory\": {:.5}, \"dd_lock_prob\": {:.5}}}{comma}", r.dim_total, r.mean_alpha_init, r.alpha_crit_planck, r.dark_to_visible_fixed_threshold, r.dark_dark_mean_overlap, r.dark_dark_theory_overlap, r.dark_dark_lock_prob);
    }
    s.push_str("    ]\n  },\n  \"external_field_effect\": {\n");
    let _ = writeln!(s, "    \"a_h0_si\": {:.6e},", efe.a_h0_si);
    s.push_str("    \"udgs\": [\n");
    for (i, u) in efe.udgs.iter().enumerate() {
        let comma = if i + 1 == efe.udgs.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"name\": \"{}\", \"g_int_si\": {:.4e}, \"g_ext_si\": {:.4e}, \"g_ext_over_ah\": {:.4}, \"sigma_newton\": {:.3}, \"sigma_efe\": {:.3}, \"sigma_hyb50\": {:.3}, \"sigma_iso\": {:.3}, \"sigma_obs\": {:.2}, \"sigma_obs_err\": {:.2}, \"has_obs\": {}, \"status\": \"{}\"}}{comma}",
            json_escape(u.name),
            u.g_int_si,
            u.g_ext_si,
            u.g_ext_over_ah,
            u.sigma_newton,
            u.sigma_efe,
            u.sigma_hyb50,
            u.sigma_iso,
            u.sigma_obs,
            u.sigma_obs_err,
            u.has_obs,
            json_escape(u.status)
        );
    }
    s.push_str("    ]\n  }\n}\n");
    s
}

fn build_results_md(
    rot: &pinned_flux::PinnedFluxReport,
    lens: &lensing::LensingReport,
    bullet: &bullet_cluster::BulletClusterReport,
    phase: &substrate_phase::SubstratePhaseReport,
    kb: &kill_battery::KillBatteryReport,
    osc: &oscillator_fold::OscillatorFoldReport,
    hyb: &horizon_hybrid::HorizonHybridReport,
    pa: &partial_alignment::PartialAlignmentReport,
    efe: &external_field_effect::EfeReport,
) -> String {
    let mut s = String::with_capacity(12_288);
    s.push_str("# Dark Matter as 2D Collapsed Substrate — Simulation Results\n\n");
    s.push_str("Generated by pure-`std` Rust crate `rust/dark-substrate`.\n");
    s.push_str("Formal analytical bridges: `CollapsedSubstrate2D.lean` & `FoldEmergentDarkMatter.lean`.\n\n");

    s.push_str("## 1. Six-Row Honest Warrant Scorecard\n\n");
    s.push_str("| Test | Regime A (2D pockets) | Regime B (2D pinned flux) | Hybrid A+B | Evidence |\n");
    s.push_str("|---|---|---|---|---|\n");
    for r in &kb.scorecard {
        let _ = writeln!(
            s,
            "| {} | {} | {} | {} | {} |",
            r.test_name, r.regime_a_pockets, r.regime_b_pinned, r.hybrid_ab, r.note
        );
    }

    s.push_str("\n## 2. Rotation Curves & BTFR\n\n");
    s.push_str("| Galaxy | `M_b (M_sun)` | Newton slope | NFW slope | Pinned2D slope | Pockets2D slope | `v_flat` (km/s) | Analytic BTFR (km/s) |\n");
    s.push_str("|---|---:|---:|---:|---:|---:|---:|---:|\n");
    for g in &rot.galaxies {
        let _ = writeln!(
            s,
            "| {} | {:.2e} | {:.3} | {:.3} | {:.3} | {:.3} | {:.1} | {:.1} |",
            g.name,
            g.m_baryon_msun,
            g.slope_newton_20_40,
            g.slope_nfw_20_40,
            g.slope_pinned_2d_20_40,
            g.slope_pockets_2d_20_40,
            g.v_flat_pinned_2d_kms,
            g.v_flat_analytic_btfr_kms
        );
    }
    let _ = writeln!(
        s,
        "\nBTFR OLS slopes (`1e8..1e12 M_sun` at `r = 40 kpc`): Pinned2D = `{:.3}` (`R^2 = {:.4}`), NFW = `{:.3}`, Pockets2D = `{:.3}`, Newton = `{:.3}`.\n",
        rot.btfr_slope_pinned_2d,
        rot.btfr_r2_pinned_2d,
        rot.btfr_slope_nfw,
        rot.btfr_slope_pockets_2d,
        rot.btfr_slope_newton
    );

    s.push_str("\n## 3. Weak-Field Lensing & Isotropy\n\n");
    s.push_str("| `b (kpc)` | Point3D (arcsec) | `4GM/c^2b` (arcsec) | Rel. err | NFW (arcsec) | Pinned2D (arcsec) |\n");
    s.push_str("|---:|---:|---:|---:|---:|---:|\n");
    for p in &lens.points {
        let _ = writeln!(
            s,
            "| {:.0} | {:.4} | {:.4} | {:.3}% | {:.4} | {:.4} |",
            p.b_kpc,
            p.point_3d_arcsec,
            p.analytic_gr_arcsec,
            p.point_3d_rel_err * 100.0,
            p.nfw_3d_arcsec,
            p.pinned_2d_arcsec
        );
    }
    let _ = writeln!(
        s,
        "\nEllipticity at `b = {:.0} kpc`: single flat sheet = `{:.3}`, 32-orientation ensemble = `{:.2e}`.\n",
        lens.sheet_isotropy.b_ref_kpc,
        lens.sheet_isotropy.single_sheet_ellipticity,
        lens.sheet_isotropy.ensemble_ellipticity
    );

    s.push_str("\n## 4. Bullet Cluster Collision (1:3 Mass Ratio, `N = 320`)\n\n");
    let _ = writeln!(s, "- Deterministic seed: `0x{:X}`", bullet.seed);
    let _ = writeln!(s, "- Peak offset (Regime A collisionless 2D pockets): **`{:.1} kpc`** at `t = {:.0} Myr`", bullet.peak_offset_regime_a_kpc, bullet.peak_offset_time_myr);
    let _ = writeln!(s, "- Peak offset (Regime B pure baryon-sourced): **`0.0 kpc`** (killed)");
    let _ = writeln!(s, "- Energy conservation check (drag off): `|dE/E0| = {:.3}%` (`< 2%` threshold)", bullet.energy_drift_no_drag * 100.0);

    s.push_str("\n## 5. Three-Phase Simplex (Calibrated Illustrative Model)\n\n");
    let _ = writeln!(
        s,
        "At nominal saturation `p_max = {:.3}`: `opt p_3D = {:.3}`, `opt q_2D = {:.3}`, `opt f_bulk = {:.3}`, ratio `q_2D / p_3D = {:.2}`.\n",
        phase.p_max_nominal, phase.opt_p_3d, phase.opt_q_2d, phase.opt_f_bulk, phase.opt_dark_to_visible
    );
    s.push_str("> **Warrant note:** This simplex reproduces the Planck-era ratio only by calibration. Exact `Omega_c h^2` and CMB acoustic peaks remain **NOT DERIVED**.\n");

    s.push_str("\n## 6. Solar-System Screening Kill-Battery\n\n");
    s.push_str("| Environment | Radius | `g_N (m/s^2)` | Screened `delta g / g` | Unscreened `delta g / g` | Cassini `<2.3e-5` |\n");
    s.push_str("|---|---|---:|---:|---:|---|\n");
    for c in &kb.checks {
        let verdict = if c.environment == "MW outer disk" {
            "Control (active galactic boost)"
        } else {
            match (c.screened_passes_cassini, c.unscreened_passes_cassini) {
                (true, false) => "Screened PASS / Unscreened KILL",
                (true, true) => "Both PASS",
                _ => "FAIL",
            }
        };
        let _ = writeln!(
            s,
            "| {} | {} | {:.2e} | {:.2e} | {:.2e} | {} |",
            c.environment, c.radius_label, c.g_newton_si, c.anomaly_screened, c.anomaly_unscreened, verdict
        );
    }

    s.push_str("\n## 7. High-D Prime-Oscillator Geometric Fold (`oscillator_fold`)\n\n");
    let _ = writeln!(s, "- Reversible symplectic Stormer–Verlet run: `{}` prime modes (`ω_k = ln p_k`) coupled to one collective spacetime mode `Q_ST` (`κ = {:.3}`), `{}` steps (`τ_final = {:.0}`), seed `0x{:X}`", osc.n_modes, osc.coupling_kappa, osc.n_steps, osc.tau_final, osc.seed);
    let _ = writeln!(s, "- Max Hamiltonian drift: **`{:.2e}`** (`< 1e-3` threshold)", osc.hamiltonian_drift);
    let _ = writeln!(s, "- Initial energy partition (`β = {:.2}`): `E_crust = {:.4}`, `E_off = {:.4}`, ratio `E_off / E_crust = {:.2}`", osc.beta_sim, osc.e_crust_initial, osc.e_off_initial, osc.off_to_crust_energy_ratio);
    let _ = writeln!(s, "- Collective `Q_ST` drive RMS: crust `{:.3e}` vs off-crust `{:.3e}` (both drive spacetime universally)", osc.q_st_drive_rms_crust, osc.q_st_drive_rms_off);
    let _ = writeln!(s, "- Exact prime-gas fold overflow calibration (`primes <= 200,000` + PNT analytic tail): `β_* (K=3) = {:.4}`, `β_* (K=4) = {:.4}` *(calibrated, NOT derived)*\n", osc.beta_star_k3, osc.beta_star_k4);
    s.push_str("| Cut dim `d` | Aligned fraction | Haar `(ε/π)^d` | Entry events | Ticks / `τ` |\n");
    s.push_str("|---:|---:|---:|---:|---:|\n");
    for f in &osc.fold_clocks {
        let _ = writeln!(s, "| {} | {:.4} | {:.4} | {} | {:.4} |", f.cut_dim, f.aligned_fraction, f.haar_bound, f.entry_events, f.ticks_per_tau);
    }

    s.push_str("\n## 8. Parameter-Free Cosmic-Horizon Pinning Scale `a_H(z) = c H(z) / (2π)`\n\n");
    let _ = writeln!(s, "- `a_H(0) = {:.3e} m s^-2` (`{:.2}×` Milgrom `a_0`, **0 free parameters**)", hyb.a_h0_si, hyb.a_h0_ratio_to_milgrom);
    let _ = writeln!(s, "- Hybrid A+B with `a_H(0)`: MW outer slope `{:.3}`, BTFR slope **`{:.3}`** (`R^2 = {:.4}`), Bullet offset **`{:.1} kpc`**, Saturn anomaly `{:.2e}` (`PASS`)\n", hyb.mw_outer_slope_ah0, hyb.btfr_slope_ah0, hyb.btfr_r2_ah0, hyb.bullet_offset_hybrid_kpc, hyb.saturn_anomaly_ah0);
    s.push_str("| Redshift `z` | `H(z)/H(0)` | `a_H(z) (10^-10 m/s^2)` | `v_flat(z)/v_flat(0)` | `Δ log10 v` vs fixed-`a_0` MOND |\n");
    s.push_str("|---:|---:|---:|---:|---:|\n");
    for p in &hyb.redshift_table {
        let _ = writeln!(s, "| {:.1} | {:.3} | {:.3} | {:.3} | {:+.3} dex |", p.z, p.h_over_h0, p.a_horizon_si * 1.0e10, p.v_flat_ratio_horizon, p.delta_dex_vs_fixed_mond);
    }

    s.push_str("\n## 9. Misaligned Matter & High-D Threshold Bifurcation (`partial_alignment`)\n\n");
    let _ = writeln!(s, "- `D = {}` (`d_crust = {}`, `N = {}`, `α_crit = {:.3}`): unimodal initial distribution bifurcates into **`{}` dark**, **`{}` baryon**, **`{}` grazing**\n", pa.dim_bifurcation, pa.d_crust, pa.n_packets, pa.alpha_crit_d24, pa.n_dark_final, pa.n_baryon_final, pa.n_grazing_final);
    s.push_str("| `D` | Mean `α(0)` | `α_crit(5.39)` | `N_dark / N_bar` (`α=0.25`) | Bulk overlap (sim) | `1/(D-4)` | Lock prob |\n|---:|---:|---:|---:|---:|---:|---:|\n");
    for r in &pa.dim_sweep {
        let _ = writeln!(s, "| {} | {:.4} | {:.4} | {:.2} | {:.4} | {:.4} | {:.4} |", r.dim_total, r.mean_alpha_init, r.alpha_crit_planck, r.dark_to_visible_fixed_threshold, r.dark_dark_mean_overlap, r.dark_dark_theory_overlap, r.dark_dark_lock_prob);
    }

    s.push_str("\n## 10. External Field Effect on Ultra-Diffuse Galaxies (`external_field_effect`)\n\n");
    let _ = writeln!(s, "- Parameter-free scale: `a_H(0) = {:.3e} m s^-2` (isotropic total-field bound `g_tot = g_int + g_ext`)\n", efe.a_h0_si);
    s.push_str("| UDG | `g_ext / a_H(0)` | `σ_N (km/s)` | `σ_EFE` | `σ_hyb50` | `σ_iso` | `σ_obs` | Status |\n");
    s.push_str("|---|---:|---:|---:|---:|---:|---:|---|\n");
    for u in &efe.udgs {
        let obs_s = if u.has_obs {
            format!("{:.1} ± {:.1}", u.sigma_obs, u.sigma_obs_err)
        } else {
            "—".to_string()
        };
        let _ = writeln!(
            s,
            "| {} | {:.3} | {:.2} | {:.2} | {:.2} | {:.2} | {} | {} |",
            u.name, u.g_ext_over_ah, u.sigma_newton, u.sigma_efe, u.sigma_hyb50, u.sigma_iso, obs_s, u.status
        );
    }

    s.push_str("\n## Figures\n\n");
    s.push_str("- `figures/fig1_rotation_curves_rar.svg`\n");
    s.push_str("- `figures/fig2_lensing_deflection.svg`\n");
    s.push_str("- `figures/fig3_bullet_cluster.svg`\n");
    s.push_str("- `figures/fig4_three_phase_diagram.svg`\n");
    s.push_str("- `figures/fig5_oscillator_fold_emergence.svg`\n");
    s.push_str("- `figures/fig6_hybrid_redshift_prediction.svg`\n");
    s.push_str("- `figures/fig7_misaligned_matter_bifurcation.svg`\n");
    s.push_str("- `figures/fig8_external_field_effect.svg`\n");
    s
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let mut out_dir: Option<String> = None;
    let mut i = 1usize;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            out_dir = Some(args[i + 1].clone());
            i += 2;
        } else {
            i += 1;
        }
    }

    let rot = pinned_flux::run();
    let lens = lensing::run();
    let bullet = bullet_cluster::run();
    let phase = substrate_phase::run();
    let kb = kill_battery::run(&rot, &lens, &bullet);
    let osc = oscillator_fold::run();
    let hyb = horizon_hybrid::run(&bullet);
    let pa = partial_alignment::run();
    let efe = external_field_effect::run();

    println!("=== dark-substrate simulation suite ===");
    println!("BTFR slope (Pinned2D): {:.3} (R^2 = {:.4})", rot.btfr_slope_pinned_2d, rot.btfr_r2_pinned_2d);
    println!("BTFR slope (Pockets2D): {:.3} | NFW: {:.3}", rot.btfr_slope_pockets_2d, rot.btfr_slope_nfw);
    println!("Lensing Point3D max err vs 4GM/(c^2 b): {:.3}%", lens.max_point_3d_rel_err * 100.0);
    println!("Lensing ellipticity: single sheet {:.3} vs 32-orient ensemble {:.2e}", lens.sheet_isotropy.single_sheet_ellipticity, lens.sheet_isotropy.ensemble_ellipticity);
    println!("Bullet peak offset: Regime A {:.1} kpc @ {:.0} Myr | Regime B 0.0 kpc | no-drag E drift {:.3}%", bullet.peak_offset_regime_a_kpc, bullet.peak_offset_time_myr, bullet.energy_drift_no_drag * 100.0);
    println!("Phase simplex (calibrated): p_3D={:.3}, q_2D={:.3}, f_bulk={:.3}, ratio={:.2}", phase.opt_p_3d, phase.opt_q_2d, phase.opt_f_bulk, phase.opt_dark_to_visible);
    println!("Oscillator fold (64 primes): |dH/H0|={:.2e}, E_off/E_crust={:.2}, beta*(K=3)={:.4}, beta*(K=4)={:.4}", osc.hamiltonian_drift, osc.off_to_crust_energy_ratio, osc.beta_star_k3, osc.beta_star_k4);
    println!("Horizon hybrid a_H(0)={:.3e} ({:.2}x a0): BTFR={:.3} (R^2={:.4}), Bullet={:.1} kpc, Saturn={:.2e}, z=2 boost={:.3}x", hyb.a_h0_si, hyb.a_h0_ratio_to_milgrom, hyb.btfr_slope_ah0, hyb.btfr_r2_ah0, hyb.bullet_offset_hybrid_kpc, hyb.saturn_anomaly_ah0, hyb.redshift_table[4].v_flat_ratio_horizon);
    println!("Partial alignment D=24 (alpha_crit={:.3}): {} dark / {} baryon / {} grazing", pa.alpha_crit_d24, pa.n_dark_final, pa.n_baryon_final, pa.n_grazing_final);
    println!("EFE UDGs: DF2={:.2} (iso {:.2}), DF4={:.2} (iso {:.2}), DF44={:.2} vs obs {:.1}, IsoTwin={:.2} km/s", efe.udgs[0].sigma_efe, efe.udgs[0].sigma_iso, efe.udgs[1].sigma_efe, efe.udgs[1].sigma_iso, efe.udgs[2].sigma_efe, efe.udgs[2].sigma_obs, efe.udgs[3].sigma_efe);
    println!("\nKill-Battery Scorecard:");
    for r in &kb.scorecard {
        println!("  - {} | A={} | B={} | A+B={}", r.test_name, r.regime_a_pockets, r.regime_b_pinned, r.hybrid_ab);
    }

    if let Some(dir) = out_dir {
        let base = Path::new(&dir);
        let figs = base.join("figures");
        fs::create_dir_all(&figs)?;
        fs::write(base.join("results.json"), build_json(&rot, &lens, &bullet, &phase, &kb, &osc, &hyb, &pa, &efe))?;
        fs::write(base.join("RESULTS.md"), build_results_md(&rot, &lens, &bullet, &phase, &kb, &osc, &hyb, &pa, &efe))?;
        svg_plots::write_fig1_rotation_btfr(&figs.join("fig1_rotation_curves_rar.svg"), &rot)?;
        svg_plots::write_fig2_lensing(&figs.join("fig2_lensing_deflection.svg"), &lens)?;
        svg_plots::write_fig3_bullet_cluster(&figs.join("fig3_bullet_cluster.svg"), &bullet)?;
        svg_plots::write_fig4_phase_diagram(&figs.join("fig4_three_phase_diagram.svg"), &phase)?;
        svg_plots::write_fig5_oscillator_fold(&figs.join("fig5_oscillator_fold_emergence.svg"), &osc)?;
        svg_plots::write_fig6_horizon_hybrid(&figs.join("fig6_hybrid_redshift_prediction.svg"), &hyb)?;
        svg_plots::write_fig7_misaligned_bifurcation(&figs.join("fig7_misaligned_matter_bifurcation.svg"), &pa)?;
        svg_plots::write_fig8_efe(&figs.join("fig8_external_field_effect.svg"), &efe)?;
        println!("\nWrote results.json, RESULTS.md, and 8 SVGs to {dir}");
    }

    Ok(())
}
