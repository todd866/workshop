//! Parallel CLI runner for the `dm-landscape` multi-architecture discovery engine.

use dm_landscape::{
    bullet_architectures, bullet_reckoning, highz_btfr, highz_per_galaxy, json_escape,
    patch_alignment, patch_halo_3d, patch_merger_2048, scaling_tournament, shell_lensing_2d,
    sparc_btfr_lelli2019, sparc_cv_ml, sparc_efe_udg, sparc_galaxy_radial, sparc_matched_controls,
    sparc_matched_sb, sparc_rar_full, sparc_real_test, sparc_sb_profile, svg_plots, transient_dim,
};
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::thread;

#[allow(clippy::too_many_arguments)]
fn build_json(
    td: &transient_dim::TransientDimReport,
    sc: &scaling_tournament::ScalingTournamentReport,
    ba: &bullet_architectures::BulletArchitecturesReport,
    pa: &patch_alignment::PatchAlignmentReport,
    sp: &sparc_real_test::SparcRealReport,
    sl: &shell_lensing_2d::ShellLensing2DReport,
    ph: &patch_halo_3d::PatchHalo3DReport,
    rar: &sparc_rar_full::SparcRarReport,
    pm: &patch_merger_2048::PatchMerger2048Report,
    cv: &sparc_cv_ml::SparcCvMlReport,
    b19: &sparc_btfr_lelli2019::Btfr2019Report,
    sbm: &sparc_sb_profile::SparcSbMdarReport,
    gr: &sparc_galaxy_radial::GalaxyRadialReport,
    msb: &sparc_matched_sb::MatchedSbReport,
    ctrl: &sparc_matched_controls::SparcControlsReport,
    br: &bullet_reckoning::BulletReckoningReport,
    hz: &highz_btfr::HighzBtfrReport,
    efe: &sparc_efe_udg::SparcEfeUdgReport,
    hzp: &highz_per_galaxy::HighzPerGalaxyReport,
) -> String {
    let mut s = String::with_capacity(32_768);
    s.push_str("{\n  \"suite\": \"dm-landscape\",\n");
    let _ = writeln!(s, "  \"transient_dim\": {{");
    let _ = writeln!(s, "    \"d_eff_exact6_max_t\": {:.4},", td.d_eff_exact6_max_t);
    let _ = writeln!(s, "    \"d_eff_601_short\": {:.4},", td.d_eff_601_short);
    let _ = writeln!(s, "    \"d_eff_601_mid\": {:.4},", td.d_eff_601_mid);
    let _ = writeln!(s, "    \"d_eff_601_long\": {:.4},", td.d_eff_601_long);
    s.push_str("    \"sync_laws\": [\n");
    for (i, l) in td.sync_laws.iter().enumerate() {
        let comma = if i + 1 == td.sync_laws.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"d_early\": {:.4}, \"d_late\": {:.4}, \"res_det\": {:.5}, \"selects_primes\": \"{}\"}}{comma}", json_escape(l.name), l.mean_d_eff_early, l.mean_d_eff_late, l.mean_residual_detuning, json_escape(l.selects_primes_specifically));
    }
    s.push_str("    ]\n  },\n  \"scaling_tournament\": {\n");
    let _ = writeln!(s, "    \"n_galaxies\": {}, \"n_pass_both\": {},", sc.n_galaxies, sc.n_pass_both);
    s.push_str("    \"mechanisms\": [\n");
    for (i, m) in sc.mechanisms.iter().enumerate() {
        let comma = if i + 1 == sc.mechanisms.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"alpha_dm\": {:.4}, \"d_rad\": {:.4}, \"z_alpha\": {:.2}, \"z_rad\": {:.2}, \"verdict\": \"{}\"}}{comma}", json_escape(m.name), m.alpha_dm, m.d_rad, m.z_alpha, m.z_rad, m.verdict);
    }
    s.push_str("    ]\n  },\n  \"bullet_architectures\": {\n");
    let _ = writeln!(s, "    \"n_particles\": {}, \"n_pass_bullet\": {}, \"n_pass_joint\": {},", ba.n_particles, ba.n_pass_bullet, ba.n_pass_joint);
    s.push_str("    \"architectures\": [\n");
    for (i, a) in ba.architectures.iter().enumerate() {
        let comma = if i + 1 == ba.architectures.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"offset_kpc\": {:.2}, \"lens_to_gas\": {:.3}, \"alpha_dm\": {:.3}, \"bullet\": \"{}\", \"joint\": \"{}\"}}{comma}", json_escape(a.name), a.peak_offset_kpc, a.lens_to_gas_ratio, a.implied_sparc_alpha, a.bullet_verdict, a.joint_verdict);
    }
    s.push_str("    ]\n  },\n  \"patch_alignment\": {\n");
    let _ = writeln!(s, "    \"n_patches\": {}, \"critical_gamma_over_j\": {:.3}, \"critical_t_over_j\": {:.3},", pa.n_patches, pa.critical_gamma_over_j, pa.critical_t_over_j);
    s.push_str("    \"mechanisms\": [\n");
    for (i, m) in pa.mechanisms.iter().enumerate() {
        let comma = if i + 1 == pa.mechanisms.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"mean_s2\": {:.4}, \"ellipticity\": {:.4}, \"verdict\": \"{}\"}}{comma}", json_escape(m.name), m.mean_s2, m.ellipticity_est, m.verdict);
    }
    s.push_str("    ]\n  },\n  \"sparc_real_test\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_vflat\": {},", json_escape(&sp.source_label), sp.n_vflat_kept);
    let _ = writeln!(s, "    \"all_d_btfr\": {:.4}, \"all_d_btfr_err\": {:.4}, \"all_beta\": {:.4}, \"all_alpha_dm\": {:.4},", sp.all_fit.d_btfr, sp.all_fit.d_btfr_err, sp.all_fit.beta_btfr, sp.all_fit.alpha_dm);
    let _ = writeln!(s, "    \"morph_delta_d\": {:.4}, \"morph_z\": {:.3}, \"morph_verdict\": \"{}\",", sp.morph_split.delta_d, sp.morph_split.z_score, sp.morph_split.verdict);
    let _ = writeln!(s, "    \"quality_delta_d\": {:.4}, \"quality_z\": {:.3}, \"quality_verdict\": \"{}\",", sp.quality_split.delta_d, sp.quality_split.z_score, sp.quality_split.verdict);
    s.push_str("    \"models\": [\n");
    for (i, m) in sp.model_fits.iter().enumerate() {
        let comma = if i + 1 == sp.model_fits.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"n_params\": {}, \"params\": \"{}\", \"rms_dex\": {:.4}, \"bias_dex\": {:.4}}}{comma}", json_escape(m.name), m.n_params, json_escape(&m.params_desc), m.rms_dex, m.mean_bias_dex);
    }
    s.push_str("    ]\n  },\n  \"shell_lensing_2d\": {\n");
    s.push_str("    \"maps\": [\n");
    for (i, m) in sl.metrics.iter().enumerate() {
        let comma = if i + 1 == sl.metrics.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"offset_kpc\": {:.2}, \"aperture_lens_to_gas\": {:.3}, \"ellipticity\": {:.4}}}{comma}", json_escape(m.name), m.offset_from_gas_kpc, m.aperture_lens_to_gas, m.subcluster_ellipticity);
    }
    s.push_str("    ]\n  },\n  \"patch_halo_3d\": {\n");
    let _ = writeln!(s, "    \"n_patches\": {}, \"control_s2_global\": {:.4},", ph.n_patches, ph.control_no_prec.s2_global);
    s.push_str("    \"sweep\": [\n");
    for (i, r) in ph.sweep.iter().enumerate() {
        let comma = if i + 1 == ph.sweep.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"j0\": {:.2}, \"s2_inner\": {:.4}, \"s2_mid\": {:.4}, \"s2_outer\": {:.4}, \"s2_global\": {:.4}}}{comma}", r.j0, r.s2_inner, r.s2_mid, r.s2_outer, r.s2_global);
    }
    s.push_str("    ]\n  },\n  \"sparc_rar_full\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_points\": {}, \"n_high_g\": {}, \"n_low_g\": {},", json_escape(&rar.source_label), rar.n_points_kept, rar.n_high_g, rar.n_low_g);
    let _ = writeln!(s, "    \"best_g_dag_si\": {:.6e}, \"best_f_bulk\": {:.4},", rar.best_g_dag_si, rar.best_f_bulk);
    let _ = writeln!(s, "    \"rms_settled_t5\": {:.4}, \"n_settled_pts\": {}, \"rms_irreg_t8\": {:.4}, \"n_irreg_pts\": {},", rar.rms_settled_t5, rar.n_settled_pts, rar.rms_irreg_t8, rar.n_irreg_pts);
    s.push_str("    \"models\": [\n");
    for (i, m) in rar.models.iter().enumerate() {
        let comma = if i + 1 == rar.models.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"n_params\": {}, \"params\": \"{}\", \"rms_dex\": {:.4}, \"rms_high_g\": {:.4}, \"rms_low_g\": {:.4}, \"bias_dex\": {:.4}}}{comma}", json_escape(m.name), m.n_params, json_escape(&m.params_desc), m.rms_dex, m.rms_high_g, m.rms_low_g, m.bias_dex);
    }
    s.push_str("    ]\n  },\n  \"patch_merger_2048\": {\n");
    let _ = writeln!(s, "    \"n_patches\": {}, \"tau_half_inner_steps\": {}, \"tau_half_outer_steps\": {},", pm.n_patches, pm.tau_half_inner_steps, pm.tau_half_outer_steps);
    s.push_str("    \"sweep\": [\n");
    for (i, r) in pm.sweep.iter().enumerate() {
        let comma = if i + 1 == pm.sweep.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"j0\": {:.2}, \"s2_inner\": {:.4}, \"s2_mid\": {:.4}, \"s2_outer\": {:.4}, \"s2_global\": {:.4}}}{comma}", r.j0, r.s2_inner, r.s2_mid, r.s2_outer, r.s2_global);
    }
    s.push_str("    ]\n  },\n  \"sparc_cv_ml\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_catalog_hubble\": {}, \"n_galaxies\": {}, \"n_points\": {}, \"n_with_hubble\": {},", json_escape(&cv.source_label), cv.n_catalog_hubble, cv.n_galaxies, cv.n_points, cv.n_with_hubble);
    let _ = writeln!(s, "    \"loocv_rms_ah0\": {:.6}, \"loocv_rms_1p\": {:.6}, \"loocv_rms_2p\": {:.6},", cv.loocv_rms_ah0, cv.loocv_rms_1p, cv.loocv_rms_2p);
    let _ = writeln!(s, "    \"paired_delta_mean\": {:.6}, \"paired_ci_low\": {:.6}, \"paired_ci_high\": {:.6}, \"ci_crosses_zero\": {},", cv.paired_delta_mean, cv.paired_ci_low, cv.paired_ci_high, cv.ci_crosses_zero);
    s.push_str("    \"ml_sweep\": [\n");
    for (i, m) in cv.ml_sweep.iter().enumerate() {
        let comma = if i + 1 == cv.ml_sweep.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"upsilon_disk\": {:.2}, \"upsilon_bul\": {:.2}, \"best_f_bulk\": {:.4}, \"rms_ah0\": {:.6}, \"loocv_rms_1p\": {:.6}, \"loocv_rms_2p\": {:.6}}}{comma}", m.upsilon_disk, m.upsilon_bul, m.best_f_bulk, m.rms_ah0, m.loocv_rms_1p, m.loocv_rms_2p);
    }
    s.push_str("    ]\n  },\n  \"btfr_lelli2019\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_total\": {},", json_escape(&b19.source_label), b19.n_total_parsed);
    s.push_str("    \"velocity_defs\": [\n");
    for (i, f) in b19.fits.iter().enumerate() {
        let comma = if i + 1 == b19.fits.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"label\": \"{}\", \"n\": {}, \"beta_fwd\": {:.4}, \"beta_inv\": {:.4}, \"beta_orth\": {:.4}, \"beta_err\": {:.4}, \"d_eff\": {:.4}, \"d_err\": {:.4}, \"rms_orth\": {:.4}, \"rms_ah0\": {:.4}}}{comma}", json_escape(f.label), f.n_gal, f.beta_fwd, f.beta_inv, f.beta_orth, f.beta_orth_err, f.d_eff, f.d_eff_err, f.rms_orth_dex, f.rms_ah0_dex);
    }
    s.push_str("    ]\n  },\n  \"sparc_sb_mdar\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_galaxies\": {}, \"n_hsb_gal\": {}, \"n_lsb_gal\": {}, \"n_points\": {},", json_escape(&sbm.source_label), sbm.n_galaxies, sbm.n_hsb_gal, sbm.n_lsb_gal, sbm.n_points);
    let _ = writeln!(s, "    \"median_sb_eff\": {:.2}, \"rms_ah0_dex\": {:.5}, \"rms_mcgaugh_a0_dex\": {:.5},", sbm.median_sb_eff, sbm.rms_ah0_dex, sbm.rms_mcgaugh_a0_dex);
    let _ = writeln!(s, "    \"hsb_mean_resid\": {:.5}, \"lsb_mean_resid\": {:.5}, \"delta_hsb_minus_lsb\": {:.5}, \"welch_z\": {:.3}, \"boot_ci_low\": {:.5}, \"boot_ci_high\": {:.5}, \"ci_crosses_zero\": {},", sbm.hsb_mean_resid, sbm.lsb_mean_resid, sbm.delta_hsb_minus_lsb, sbm.welch_z, sbm.boot_ci_low, sbm.boot_ci_high, sbm.ci_crosses_zero);
    s.push_str("    \"bins\": [\n");
    for (i, b) in sbm.bins.iter().enumerate() {
        let comma = if i + 1 == sbm.bins.len() { "" } else { "," };
        let sr = if b.s_rar.is_finite() { format!("{:.4}", b.s_rar) } else { "null".to_string() };
        let sm = if b.s_mdar.is_finite() { format!("{:.4}", b.s_mdar) } else { "null".to_string() };
        let _ = writeln!(s, "      {{\"label\": \"{}\", \"n_pts\": {}, \"n_hsb\": {}, \"n_lsb\": {}, \"s_rar\": {}, \"s_mdar\": {}}}{comma}", json_escape(&b.label), b.n_pts, b.n_hsb, b.n_lsb, sr, sm);
    }
    s.push_str("    ]\n  },\n  \"sparc_galaxy_radial\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_qualifying\": {}, \"frac_delta_d_pos\": {:.4}, \"mean_delta_log_d\": {:.5}, \"delta_d_ci_low\": {:.5}, \"delta_d_ci_high\": {:.5},", json_escape(&gr.source_label), gr.n_qualifying, gr.frac_delta_d_pos, gr.mean_delta_log_d, gr.delta_d_ci_low, gr.delta_d_ci_high);
    let _ = writeln!(s, "    \"mean_tilt_ah0\": {:.5}, \"tilt_z\": {:.3}, \"tilt_ci_low\": {:.5}, \"tilt_ci_high\": {:.5}, \"tilt_crosses_zero\": {},", gr.mean_tilt_ah0, gr.tilt_z, gr.tilt_ci_low, gr.tilt_ci_high, gr.tilt_crosses_zero);
    let _ = writeln!(s, "    \"n_bridge\": {}, \"mean_s_outer\": {:.4}, \"mean_s_inner\": {:.4}, \"mean_delta_s\": {:.4}, \"frac_inner_steeper\": {:.4}", gr.n_bridge, gr.mean_s_outer, gr.mean_s_inner, gr.mean_delta_s, gr.frac_inner_steeper);
    s.push_str("  },\n  \"sparc_matched_sb\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"median_sb_eff\": {:.2},", json_escape(&msb.source_label), msb.median_sb_eff);
    s.push_str("    \"windows\": [\n");
    for (i, w) in msb.windows.iter().enumerate() {
        let comma = if i + 1 == msb.windows.len() { "" } else { "," };
        let sh = if w.s_rar_hsb.is_finite() { format!("{:.4}", w.s_rar_hsb) } else { "null".to_string() };
        let sl = if w.s_rar_lsb.is_finite() { format!("{:.4}", w.s_rar_lsb) } else { "null".to_string() };
        let _ = writeln!(
            s,
            "      {{\"label\": \"{}\", \"n_hsb_pts\": {}, \"n_lsb_pts\": {}, \"n_hsb_gal\": {}, \"n_lsb_gal\": {}, \"mean_log_gbar_hsb\": {:.4}, \"mean_log_gbar_lsb\": {:.4}, \"delta\": {:.5}, \"welch_z\": {:.3}, \"ci_low\": {:.5}, \"ci_high\": {:.5}, \"crosses_zero\": {}, \"rms_hsb\": {:.5}, \"rms_lsb\": {:.5}, \"scatter_ratio\": {:.4}, \"s_rar_hsb\": {}, \"s_rar_lsb\": {}}}{comma}",
            json_escape(&w.label), w.n_hsb_pts, w.n_lsb_pts, w.n_hsb_gal, w.n_lsb_gal,
            w.mean_log_gbar_hsb, w.mean_log_gbar_lsb, w.delta_hsb_minus_lsb, w.welch_z,
            w.boot_ci_low, w.boot_ci_high, w.ci_crosses_zero, w.rms_hsb, w.rms_lsb,
            w.scatter_ratio_hsb_lsb, sh, sl
        );
    }
    s.push_str("    ]\n  },\n  \"sparc_matched_controls\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"median_sb_eff\": {:.2}, \"raw_w2_delta\": {:.5}, \"raw_w2_gbar_shift\": {:.4},", json_escape(&ctrl.source_label), ctrl.median_sb_eff, ctrl.raw_w2_delta, ctrl.raw_w2_gbar_shift);
    let fmt_c = |r: &sparc_matched_controls::ControlRow| {
        format!(
            "{{\"label\": \"{}\", \"n_hsb_pts\": {}, \"n_lsb_pts\": {}, \"n_hsb_gal\": {}, \"n_lsb_gal\": {}, \"delta\": {:.5}, \"se\": {:.5}, \"z\": {:.3}, \"ci_low\": {:.5}, \"ci_high\": {:.5}, \"crosses_zero\": {}, \"gbar_shift\": {:.4}, \"verdict\": \"{}\"}}",
            json_escape(&r.label), r.n_hsb_pts, r.n_lsb_pts, r.n_hsb_gal, r.n_lsb_gal,
            r.delta_dex, r.se_dex, r.z_score, r.ci_low, r.ci_high, r.crosses_zero, r.resid_gbar_shift, r.verdict
        )
    };
    let _ = writeln!(s, "    \"fine_bin_w2\": {},", fmt_c(&ctrl.fine_bin_w2));
    let _ = writeln!(s, "    \"clean_q1_inc45\": {},", fmt_c(&ctrl.clean_q1_inc45));
    let _ = writeln!(s, "    \"direct_dist_fd2\": {},", fmt_c(&ctrl.direct_dist_fd2));
    let _ = writeln!(s, "    \"hubble_dist_fd1\": {},", fmt_c(&ctrl.hubble_dist_fd1));
    let _ = writeln!(s, "    \"ols\": {{\"n_gal\": {}, \"r2\": {:.4}, \"beta_hsb\": {:.5}, \"se_hsb\": {:.5}, \"z_hsb\": {:.3}, \"ci_low\": {:.5}, \"ci_high\": {:.5}, \"crosses_zero\": {}}},", ctrl.ols.n_gal, ctrl.ols.r2, ctrl.ols.beta[1], ctrl.ols.se[1], ctrl.ols.z[1], ctrl.ols.hsb_ci_low, ctrl.ols.hsb_ci_high, ctrl.ols.hsb_crosses_zero);
    s.push_str("    \"ml_sweep\": [\n");
    for (i, r) in ctrl.ml_sweep.iter().enumerate() {
        let comma = if i + 1 == ctrl.ml_sweep.len() { "" } else { "," };
        let _ = writeln!(s, "      {}{comma}", fmt_c(r));
    }
    s.push_str("    ]\n  },\n  \"bullet_reckoning\": {\n");
    let _ = writeln!(s, "    \"z\": {:.3}, \"e_z\": {:.5}, \"a_hz_si\": {:.4e}, \"a_mond_si\": {:.4e}, \"core_ratio_min\": {:.3}, \"core_ratio_max\": {:.3}, \"acs_mond_ratio\": {:.3}, \"passes_all_4_1sigma\": {},", br.z, br.e_z, br.a_hz_si, br.a_mond_si, br.core_ratio_min, br.core_ratio_max, br.acs_mond_ratio, br.zero_param_passes_all_4_1sigma);
    s.push_str("    \"apertures\": [\n");
    for (i, a) in br.apertures.iter().enumerate() {
        let comma = if i + 1 == br.apertures.len() { "" } else { "," };
        let _ = writeln!(
            s,
            "      {{\"name\": \"{}\", \"is_full_field\": {}, \"r_eff_kpc\": {:.1}, \"m_b_1e13\": {:.3}, \"m_obs_1e13\": {:.2}, \"e_m_obs\": {:.2}, \"g_bar_si\": {:.3e}, \"m_pred_ahz\": {:.3}, \"ratio_ahz\": {:.3}, \"sigma_ahz\": {:.2}, \"m_pred_mond\": {:.3}, \"ratio_mond\": {:.3}, \"m_pred_lag\": {:.3}, \"ratio_lag\": {:.3}, \"m_pred_proj2\": {:.3}, \"ratio_proj2\": {:.3}}}{comma}",
            json_escape(a.name), a.is_full_field, a.r_eff_kpc, a.m_b_1e13, a.m_obs_1e13, a.e_m_obs_1e13,
            a.g_bar_si, a.m_pred_ahz, a.ratio_ahz, a.sigma_ahz, a.m_pred_mond, a.ratio_mond,
            a.m_pred_lag, a.ratio_lag, a.m_pred_proj2, a.ratio_proj2
        );
    }
    s.push_str("    ]\n  },\n  \"highz_btfr\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"is_published_summary\": {}, \"verdict\": \"{}\",", json_escape(&hz.source_label), hz.is_published_summary, json_escape(hz.verdict));
    s.push_str("    \"zero_points\": [\n");
    for (i, zp) in hz.zero_points.iter().enumerate() {
        let comma = if i + 1 == hz.zero_points.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"z\": {:.1}, \"n\": {}, \"obs_btfr\": {:.3}, \"err_quoted\": {:.3}, \"err_comb\": {:.3}, \"obs_stfr\": {:.3}, \"pred_ahz\": {:.4}, \"pred_ah0\": {:.4}, \"sigma_ahz_q\": {:.2}, \"sigma_ah0_q\": {:.2}, \"sigma_ahz_c\": {:.2}, \"sigma_ah0_c\": {:.2}}}{comma}", zp.z, zp.n_gal, zp.obs_btfr, zp.err_quoted, zp.err_combined, zp.obs_stfr, zp.pred_ahz, zp.pred_ah0, zp.resid_ahz_sigma_quoted, zp.resid_ah0_sigma_quoted, zp.resid_ahz_sigma_comb, zp.resid_ah0_sigma_comb);
    }
    s.push_str("    ],\n    \"median_disks\": [\n");
    for (i, m) in hz.median_disks.iter().enumerate() {
        let comma = if i + 1 == hz.median_disks.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"z\": {:.1}, \"n\": {}, \"log_mbar\": {:.2}, \"r_e_kpc\": {:.1}, \"r_eval_kpc\": {:.2}, \"g_bar_si\": {:.3e}, \"v_obs\": {:.1}, \"v_ahz\": {:.1}, \"v_ah0\": {:.1}}}{comma}", m.z, m.n_gal, m.log_mbar, m.r_e_kpc, m.r_eval_kpc, m.g_bar_si, m.v_obs_kms, m.v_ahz_kms, m.v_ah0_kms);
    }
    s.push_str("    ]\n  },\n  \"sparc_efe_udg\": {\n");
    let _ = writeln!(s, "    \"source\": \"{}\", \"n_chae_matched\": {}, \"n_chae_total\": {}, \"sparc_efe_verdict\": \"{}\", \"udg_verdict\": \"{}\",", json_escape(&efe.source_label), efe.n_chae_matched, efe.n_chae_total, json_escape(efe.sparc_efe_verdict), json_escape(efe.udg_verdict));
    s.push_str("    \"env_windows\": [\n");
    for (i, w) in efe.env_windows.iter().enumerate() {
        let comma = if i + 1 == efe.env_windows.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"label\": \"{}\", \"n_gal\": {}, \"n_pts\": {}, \"delta_hi_minus_lo\": {:.5}, \"se\": {:.5}, \"z\": {:.2}, \"ci_low\": {:.5}, \"ci_high\": {:.5}, \"crosses_zero\": {}, \"efe_sign_match\": {}}}{comma}", json_escape(&w.label), w.n_gal, w.n_pts, w.delta_hi_minus_lo, w.se_delta, w.z_score, w.ci_low, w.ci_high, w.crosses_zero, w.efe_sign_match);
    }
    s.push_str("    ],\n    \"fd_strata\": [\n");
    for (i, f) in efe.fd_strata.iter().enumerate() {
        let comma = if i + 1 == efe.fd_strata.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"label\": \"{}\", \"n_hsb_gal\": {}, \"n_lsb_gal\": {}, \"mean_e_env\": {:.4}, \"delta\": {:.5}, \"se\": {:.5}, \"z\": {:.2}, \"ci_low\": {:.5}, \"ci_high\": {:.5}, \"crosses_zero\": {}}}{comma}", json_escape(&f.label), f.n_hsb_gal, f.n_lsb_gal, f.mean_e_env, f.delta_dex, f.se_dex, f.z_score, f.ci_low, f.ci_high, f.crosses_zero);
    }
    s.push_str("    ],\n    \"ext_ols\": {\n");
    let _ = writeln!(s, "      \"n_gal\": {}, \"r2\": {:.4}, \"is_hsb\": {:.5}, \"is_hsb_z\": {:.2}, \"q1\": {:.5}, \"q1_z\": {:.2}, \"fd1\": {:.5}, \"fd1_z\": {:.2}, \"fd4_uma\": {:.5}, \"fd4_uma_z\": {:.2}, \"log_eenv\": {:.5}, \"log_eenv_z\": {:.2}", efe.ext_ols.n_gal, efe.ext_ols.r2, efe.ext_ols.beta[1], efe.ext_ols.z[1], efe.ext_ols.beta[4], efe.ext_ols.z[4], efe.ext_ols.beta[5], efe.ext_ols.z[5], efe.ext_ols.beta[6], efe.ext_ols.z[6], efe.ext_ols.beta[7], efe.ext_ols.z[7]);
    s.push_str("    },\n    \"udgs\": [\n");
    for (i, u) in efe.udg_rows.iter().enumerate() {
        let comma = if i + 1 == efe.udg_rows.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"ref\": \"{}\", \"is_primary\": {}, \"sigma_obs\": {:.2}, \"e_sigma\": {:.2}, \"e_ext\": {:.3}, \"s_newt\": {:.2}, \"s_iso\": {:.2}, \"s_efe\": {:.2}, \"z_newt\": {:.2}, \"z_iso\": {:.2}, \"z_efe\": {:.2}}}{comma}", json_escape(u.name), u.ref_id, u.is_primary, u.sigma_obs, u.e_sigma_sym, u.e_ext_ah0, u.sigma_newt, u.sigma_iso, u.sigma_efe, u.z_newt, u.z_iso, u.z_efe);
    }
    let _ = writeln!(s, "    ],\n    \"chi2_newt\": {:.2}, \"chi2_iso\": {:.2}, \"chi2_efe\": {:.2}, \"n_primary_udg\": {}", efe.chi2_newt, efe.chi2_iso, efe.chi2_efe, efe.n_primary_udg);
    s.push_str("  },\n  \"highz_per_galaxy\": {\n");
    let _ = writeln!(s, "    \"n_edt\": {}, \"n_alma\": {}, \"a_h0\": {:.4e}, \"a_lambda\": {:.4e}, \"verdict\": \"{}\",", hzp.n_edt, hzp.n_alma, hzp.a_h0, hzp.a_lambda, json_escape(hzp.verdict));
    let _ = writeln!(s, "    \"med_ratio_z09_star\": {:.4}, \"med_ratio_z09_gas\": {:.4}, \"med_ratio_z45\": {:.4}, \"pred_ratio_z09\": {:.4}, \"pred_ratio_z45\": {:.4},", hzp.med_ratio_z09_star, hzp.med_ratio_z09_gas, hzp.med_ratio_z45, hzp.pred_ratio_z09, hzp.pred_ratio_z45);
    s.push_str("    \"floor_stats\": [\n");
    for (i, st) in hzp.floor_stats.iter().enumerate() {
        let comma = if i + 1 == hzp.floor_stats.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"sample\": \"{}\", \"model\": \"{}\", \"n\": {}, \"mean_dlog_v\": {:.4}, \"rms_dlog_v\": {:.4}, \"chi2_dof\": {:.2}, \"viol_1sig\": {}, \"viol_2sig\": {}}}{comma}", json_escape(st.sample_label), json_escape(st.model_name), st.n_gal, st.mean_dlog_v, st.rms_dlog_v, st.chi2_dof, st.n_viol_1sig, st.n_viol_2sig);
    }
    s.push_str("    ],\n    \"alma_disks\": [\n");
    for (i, d) in hzp.alma_rows.iter().enumerate() {
        let comma = if i + 1 == hzp.alma_rows.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"z\": {:.2}, \"log_mbar\": {:.2}, \"r_bar_kpc\": {:.2}, \"v_obs\": {:.1}, \"vf_ahz\": {:.1}, \"vf_ah0\": {:.1}, \"vf_alam\": {:.1}, \"g_over_ahz_22\": {:.2}, \"v_newt_22\": {:.1}, \"v_rar_ahz_22\": {:.1}, \"v_rar_ah0_22\": {:.1}, \"viol_ahz_sigma\": {:.2}, \"baryon_dom\": {}}}{comma}", d.name, d.z, d.log_mbar, d.r_bar_kpc, d.v_obs, d.v_floor_ahz, d.v_floor_ah0, d.v_floor_alam, d.g_bar_over_ahz_22, d.v_newt_22, d.v_rar_ahz_22, d.v_rar_ah0_22, d.viol_ahz_sigma, d.baryon_dominated);
    }
    s.push_str("    ]\n  }\n}\n");
    s
}

#[allow(clippy::too_many_arguments)]
fn build_results_md(
    td: &transient_dim::TransientDimReport,
    sc: &scaling_tournament::ScalingTournamentReport,
    ba: &bullet_architectures::BulletArchitecturesReport,
    pa: &patch_alignment::PatchAlignmentReport,
    sp: &sparc_real_test::SparcRealReport,
    sl: &shell_lensing_2d::ShellLensing2DReport,
    ph: &patch_halo_3d::PatchHalo3DReport,
    rar: &sparc_rar_full::SparcRarReport,
    pm: &patch_merger_2048::PatchMerger2048Report,
    cv: &sparc_cv_ml::SparcCvMlReport,
    b19: &sparc_btfr_lelli2019::Btfr2019Report,
    sbm: &sparc_sb_profile::SparcSbMdarReport,
    gr: &sparc_galaxy_radial::GalaxyRadialReport,
    msb: &sparc_matched_sb::MatchedSbReport,
    ctrl: &sparc_matched_controls::SparcControlsReport,
    br: &bullet_reckoning::BulletReckoningReport,
    hz: &highz_btfr::HighzBtfrReport,
    efe: &sparc_efe_udg::SparcEfeUdgReport,
    hzp: &highz_per_galaxy::HighzPerGalaxyReport,
) -> String {
    let mut s = String::with_capacity(16_384);
    s.push_str("# `dm-landscape` — Multi-Architecture Discovery Results\n\n");
    s.push_str("Pure-`std` Rust discovery engine with **zero hand-coded scorecards**.\n");
    s.push_str("Formal Lean 4 bridges: `TransientDimensionAndPatches.lean`, `ShellLensingAndRelaxation.lean`, `RadialAccelerationAndSeam.lean`.\n\n");

    s.push_str("## 1. Off-Prime `ln(6 + δ)` Transient Dimension & Sync Laws\n\n");
    let _ = writeln!(s, "- Exact `ln 6` @ `T = 25,000`: **`D_eff = {:.2}`** (stays 2D forever)", td.d_eff_exact6_max_t);
    let _ = writeln!(s, "- Detuned `ln 6.01`: `T = 100` → **`{:.2}`**, `T = 500` → **`{:.2}`**, `T = 25,000` → **`{:.2}`**\n", td.d_eff_601_short, td.d_eff_601_mid, td.d_eff_601_long);
    s.push_str("| Sync Law | Early `D_eff` | Late `D_eff` | Residual `|δ|` | Selects Primes? |\n|---|---:|---:|---:|---|\n");
    for l in &td.sync_laws {
        let _ = writeln!(s, "| {} | {:.3} | {:.3} | {:.4} | {} |", l.name, l.mean_d_eff_early, l.mean_d_eff_late, l.mean_residual_detuning, l.selects_primes_specifically);
    }

    s.push_str("\n## 2. Automated 8-Mechanism Scaling Tournament vs. SPARC (149 Galaxies)\n\n");
    let _ = writeln!(s, "Target: `α_DM = 0.520 ± 0.012`, `D_rad = 1.95 ± 0.03`. **`{} / {}` pass both (`≤ 2σ`).**\n", sc.n_pass_both, sc.mechanisms.len());
    s.push_str("| Mechanism | Family | `α_DM` | `D_rad` | `z_α` | `z_rad` | Verdict |\n|---|---|---:|---:|---:|---:|---|\n");
    for m in &sc.mechanisms {
        let _ = writeln!(s, "| {} | {} | {:.3} | {:.3} | {:.2} | {:.2} | {} |", m.name, m.family, m.alpha_dm, m.d_rad, m.z_alpha, m.z_rad, m.verdict);
    }

    s.push_str("\n## 3. Bullet Cluster 6-Architecture Tournament (`N = 400`)\n\n");
    let _ = writeln!(s, "Targets: `M_lens/M_gas ∈ [5.0, 7.5]`, `offset ≥ 120 kpc`, `α_DM = 0.520 ± 0.012`. **`{}` pass Bullet, `{}` pass joint.**\n", ba.n_pass_bullet, ba.n_pass_joint);
    s.push_str("| Architecture | Family | Offset (kpc) | `M_lens/M_gas` | `α_DM` | Bullet | Joint |\n|---|---|---:|---:|---:|---|---|\n");
    for a in &ba.architectures {
        let _ = writeln!(s, "| {} | {} | {:.1} | {:.2} | {:.2} | {} | {} |", a.name, a.family, a.peak_offset_kpc, a.lens_to_gas_ratio, a.implied_sparc_alpha, a.bullet_verdict, a.joint_verdict);
    }
    s.push_str("\nHysteresis wake sweep: ");
    for h in &ba.hysteresis_sweep {
        let _ = write!(s, "`τ={:.0} Myr → {:.1} kpc (M_L/M_g={:.2})` · ", h.tau_myr, h.peak_offset_kpc, h.lens_to_gas);
    }

    s.push_str("\n\n## 4. 2D Patch Orientation & Round-Halo Phase Tournament (`N = 128`)\n\n");
    let _ = writeln!(s, "- Critical differential precession: **`Γ_c ≈ {:.2} J`**\n- Critical merger thermal bath: **`T_c ≈ {:.2} J`**\n", pa.critical_gamma_over_j, pa.critical_t_over_j);
    s.push_str("| Mechanism | Mean `S_2` | Ellipticity `e` | Verdict |\n|---|---:|---:|---|\n");
    for m in &pa.mechanisms {
        let _ = writeln!(s, "| {} | {:.3} | {:.3} | {} |", m.name, m.mean_s2, m.ellipticity_est, m.verdict);
    }

    let _ = writeln!(s, "\n## 5. SPARC Morphology & 4-Model Test ({}, `n = {}`)\n", sp.source_label, sp.n_vflat_kept);
    let _ = writeln!(s, "- Full sample: `β_BTFR = {:.4} ± {:.4}`, **`D_btfr = {:.3} ± {:.3}`**, `α_DM = {:.3}`, RMS `{:.3} dex`\n", sp.all_fit.beta_btfr, sp.all_fit.beta_err, sp.all_fit.d_btfr, sp.all_fit.d_btfr_err, sp.all_fit.alpha_dm, sp.all_fit.rms_dex);
    s.push_str("| Split | Settled `D_btfr` (`n`) | Disturbed `D_btfr` (`n`) | `ΔD` | `z` | Verdict |\n|---|---:|---:|---:|---:|---|\n");
    for r in [&sp.morph_split, &sp.quality_split] {
        let _ = writeln!(s, "| {} | {:.3} ± {:.3} ({}) | {:.3} ± {:.3} ({}) | {:+.3} | {:+.2} | {} |", r.split_name, r.settled.d_btfr, r.settled.d_btfr_err, r.settled.count, r.disturbed.d_btfr, r.disturbed.d_btfr_err, r.disturbed.count, r.delta_d, r.z_score, r.verdict);
    }
    s.push_str("\n| Model | Params | Fitted Values | `RMS (dex)` | Bias (dex) |\n|---|---:|---|---:|---:|\n");
    for m in &sp.model_fits {
        let _ = writeln!(s, "| {} | {} | `{}` | {:.4} | {:+.4} |", m.name, m.n_params, m.params_desc, m.rms_dex, m.mean_bias_dex);
    }

    s.push_str("\n## 6. Full `80 × 48` 2D Bullet Cluster Convergence Maps\n\n");
    s.push_str("| Map | Peak Offset (kpc) | Aperture `M_lens/M_gas` (`R=250`) | Subcluster Ellipticity `e` |\n|---|---:|---:|---:|\n");
    for m in &sl.metrics {
        let _ = writeln!(s, "| {} | {:.1} | {:.2} | {:.4} |", m.name, m.offset_from_gas_kpc, m.aperture_lens_to_gas, m.subcluster_ellipticity);
    }

    s.push_str("\n## 7. 512-Patch 3D Spatial Precession Halo (`Ω(r) = v_c / r`)\n\n");
    let _ = writeln!(s, "- No-precession control (`J_0 = 2.5, Ω = 0`): global **`S_2 = {:.3}`**\n", ph.control_no_prec.s2_global);
    s.push_str("| `J_0` | Inner `2–12 kpc` | Mid `12–28 kpc` | Outer `28–50 kpc` | Global |\n|---:|---:|---:|---:|---:|\n");
    for r in &ph.sweep {
        let _ = writeln!(s, "| {:.1} | {:.3} | {:.3} | {:.3} | {:.3} |", r.j0, r.s2_inner, r.s2_mid, r.s2_outer, r.s2_global);
    }

    let _ = writeln!(s, "\n## 8. Full Radial Acceleration Relation ({}, `n = {}` pts)\n", rar.source_label, rar.n_points_kept);
    let _ = writeln!(s, "- High-`g` (`g_bar > a_H(0)`): `n = {}` · Low-`g` (`g_bar < 0.2 a_H(0)`): `n = {}`", rar.n_high_g, rar.n_low_g);
    let _ = writeln!(s, "- Morphology RAR scatter around `a_H(0)`: settled `T≤5` = **`{:.4} dex`** (`n = {}`) vs. irregular `T≥8` = **`{:.4} dex`** (`n = {}`)\n", rar.rms_settled_t5, rar.n_settled_pts, rar.rms_irreg_t8, rar.n_irreg_pts);
    s.push_str("| Model | Params | Fitted Values | `RMS all` | `RMS high-g` | `RMS low-g` | Bias |\n|---|---:|---|---:|---:|---:|---:|\n");
    for m in &rar.models {
        let _ = writeln!(s, "| {} | {} | `{}` | {:.4} | {:.4} | {:.4} | {:+.4} |", m.name, m.n_params, m.params_desc, m.rms_dex, m.rms_high_g, m.rms_low_g, m.bias_dex);
    }

    let _ = writeln!(s, "\n## 9. 2,048-Patch 3D Spatial Halo & Post-Merger Relaxation (`J_0 = 0.8`)\n");
    let _ = writeln!(s, "- Half-life relaxation after tidal alignment kick: inner **`τ_1/2 = {}` steps** vs. outer **`τ_1/2 = {}` steps**\n", pm.tau_half_inner_steps, pm.tau_half_outer_steps);
    s.push_str("| `J_0` | Inner `2–12 kpc` | Mid `12–28 kpc` | Outer `28–50 kpc` | Global |\n|---:|---:|---:|---:|---:|\n");
    for r in &pm.sweep {
        let _ = writeln!(s, "| {:.1} | {:.3} | {:.3} | {:.3} | {:.3} |", r.j0, r.s2_inner, r.s2_mid, r.s2_outer, r.s2_global);
    }

    let _ = writeln!(s, "\n## 10. SPARC LOO-CV & Stellar M/L Sensitivity ({}, `{} gal`, `{} pts`)\n", cv.source_label, cv.n_galaxies, cv.n_points);
    let _ = writeln!(s, "- Pre-`V_flat` Hubble join: **`{}`** catalog types, **`{}`** points carrying `T`", cv.n_catalog_hubble, cv.n_with_hubble);
    let _ = writeln!(s, "- LOO-CV RMS (`ϒ_disk = 0.5`): `a_H(0)` `{:.5}`, 1-param `{:.5}`, 2-param `Fold+Bulk` `{:.5}`", cv.loocv_rms_ah0, cv.loocv_rms_1p, cv.loocv_rms_2p);
    let _ = writeln!(s, "- Paired galaxy-level `ΔRMS (2p - 1p)`: **`{:.5}`**, 95% CI `[{:.5}, {:.5}]`, crosses zero: **`{}`**\n", cv.paired_delta_mean, cv.paired_ci_low, cv.paired_ci_high, cv.ci_crosses_zero);
    s.push_str("| `ϒ_disk` | `ϒ_bul` | Fitted `f_bulk` | `a_H(0)` RMS | LOO-CV 1p | LOO-CV 2p |\n|---:|---:|---:|---:|---:|---:|\n");
    for m in &cv.ml_sweep {
        let _ = writeln!(s, "| {:.2} | {:.2} | {:.2} | {:.5} | {:.5} | {:.5} |", m.upsilon_disk, m.upsilon_bul, m.best_f_bulk, m.rms_ah0, m.loocv_rms_1p, m.loocv_rms_2p);
    }

    let _ = writeln!(s, "\n## 11. Lelli+ (2019) Multi-Velocity BTFR Dimensionality ({}, `{} rows`)\n", b19.source_label, b19.n_total_parsed);
    s.push_str("| Velocity | `n` | `β_fwd` | `β_inv` | `β_orth ± σ` | `D_eff ± σ` | `RMS_orth` | `RMS a_H(0)` |\n|---|---:|---:|---:|---:|---:|---:|---:|\n");
    for f in &b19.fits {
        let _ = writeln!(s, "| `{}` | {} | {:.3} | {:.3} | {:.3} ± {:.3} | {:.3} ± {:.3} | {:.3} | {:.3} |", f.label, f.n_gal, f.beta_fwd, f.beta_inv, f.beta_orth, f.beta_orth_err, f.d_eff, f.d_eff_err, f.rms_orth_dex, f.rms_ah0_dex);
    }

    let _ = writeln!(s, "\n## 12. SPARC HSB vs. LSB Split & Binned MDAR Slope ({}, `{} gal`, `{} pts`)\n", sbm.source_label, sbm.n_galaxies, sbm.n_points);
    let _ = writeln!(s, "- Median `SBeff`: **`{:.1} L_☉/pc²`** (`{} HSB` / `{} LSB` galaxies)", sbm.median_sb_eff, sbm.n_hsb_gal, sbm.n_lsb_gal);
    let _ = writeln!(s, "- MDAR log10 RMS: zero-param `a_H(0) = 1.042e-10` → **`{:.5} dex`** vs. McGaugh `a_0 = 1.20e-10` → **`{:.5} dex`**", sbm.rms_ah0_dex, sbm.rms_mcgaugh_a0_dex);
    let _ = writeln!(s, "- Per-galaxy residual `Δ(HSB - LSB)`: **`{:+.5} dex`** (`z = {:+.2}`, 95% CI `[{:+.5}, {:+.5}]`, crosses zero: **`{}`**)\n", sbm.delta_hsb_minus_lsb, sbm.welch_z, sbm.boot_ci_low, sbm.boot_ci_high, sbm.ci_crosses_zero);
    s.push_str("| `g_bar / a_H(0)` | `n_pts` | `n_HSB` | `n_LSB` | `med log10 D` | `s_RAR` | `s_MDAR` |\n|---|---:|---:|---:|---:|---:|---:|\n");
    for b in &sbm.bins {
        let sr = if b.s_rar.is_finite() { format!("{:.3}", b.s_rar) } else { "—".to_string() };
        let sm = if b.s_mdar.is_finite() { format!("{:+.3}", b.s_mdar) } else { "—".to_string() };
        let md = if b.med_log_mdar.is_finite() { format!("{:.3}", b.med_log_mdar) } else { "—".to_string() };
        let _ = writeln!(s, "| {} | {} | {} | {} | {} | {} | {} |", b.label, b.n_pts, b.n_hsb, b.n_lsb, md, sr, sm);
    }

    let _ = writeln!(s, "\n## 13. Within-Galaxy Radial Discrepancy & Bridge-Galaxy Slope ({}, `{} gal`)\n", gr.source_label, gr.n_qualifying);
    let _ = writeln!(s, "- Galaxies with rising outer discrepancy (`Δlog10 D > 0`): **`{:.1}%`**, mean **`{:+.4} dex`** (`[{:+.4}, {:+.4}]`)", gr.frac_delta_d_pos * 100.0, gr.mean_delta_log_d, gr.delta_d_ci_low, gr.delta_d_ci_high);
    let _ = writeln!(s, "- Paired `a_H(0)` radial residual tilt (`out - in`): **`{:+.5} dex`** (`z = {:+.2}`, 95% CI `[{:+.5}, {:+.5}]`, crosses zero: **`{}`**)", gr.mean_tilt_ah0, gr.tilt_z, gr.tilt_ci_low, gr.tilt_ci_high, gr.tilt_crosses_zero);
    let _ = writeln!(s, "- Bridge galaxies (`≥3` pts `<0.7 a_H` & `≥3` pts `>1.3 a_H`): **`n = {}`**, mean `s_outer = {:.3}` vs. `s_inner = {:.3}` (`Δs = {:+.3}`, **`{:.1}%`** steeper inside)\n", gr.n_bridge, gr.mean_s_outer, gr.mean_s_inner, gr.mean_delta_s, gr.frac_inner_steeper * 100.0);

    let _ = writeln!(s, "\n## 14. Matched-Acceleration HSB vs. LSB Invariance ({}, `med SBeff = {:.1}`)\n", msb.source_label, msb.median_sb_eff);
    s.push_str("| Window | `n_HSB (gal)` | `n_LSB (gal)` | `mean log g_bar` H/L | `Δ(HSB-LSB)` | `z` | 95% CI | `cross0` | `RMS H/L` | `ratio` | `s_RAR H/L` |\n|---|---:|---:|---:|---:|---:|---|---|---:|---:|---:|\n");
    for w in &msb.windows {
        let sh = if w.s_rar_hsb.is_finite() { format!("{:.3}", w.s_rar_hsb) } else { "—".to_string() };
        let sl = if w.s_rar_lsb.is_finite() { format!("{:.3}", w.s_rar_lsb) } else { "—".to_string() };
        let _ = writeln!(
            s,
            "| `{}` | {} ({}) | {} ({}) | {:.2}/{:.2} | {:+.5} | {:+.2} | `[{:+.5},{:+.5}]` | `{}` | {:.4}/{:.4} | {:.2} | {}/{} |",
            w.label, w.n_hsb_pts, w.n_hsb_gal, w.n_lsb_pts, w.n_lsb_gal,
            w.mean_log_gbar_hsb, w.mean_log_gbar_lsb, w.delta_hsb_minus_lsb, w.welch_z,
            w.boot_ci_low, w.boot_ci_high, w.ci_crosses_zero, w.rms_hsb, w.rms_lsb,
            w.scatter_ratio_hsb_lsb, sh, sl
        );
    }

    let _ = writeln!(s, "\n## 15. Controls for the Pass 34 HSB vs. LSB Offset (`W2: 0.03–0.30 a_H(0)`)\n");
    let _ = writeln!(s, "- Unbinned W2 baseline: **`Δ = {:+.5} dex`**, `mean log g_bar` shift = **`{:+.3} dex`** (`med SBeff = {:.1}`)\n", ctrl.raw_w2_delta, ctrl.raw_w2_gbar_shift, ctrl.median_sb_eff);
    s.push_str("| Control | `n_HSB (gal)` | `n_LSB (gal)` | `Δ(HSB-LSB)` | `SE` | `z` | 95% CI | `cross0` | `Δ log g_bar` | Verdict |\n|---|---:|---:|---:|---:|---:|---|---|---:|---|\n");
    for r in [
        &ctrl.fine_bin_w2,
        &ctrl.clean_q1_inc45,
        &ctrl.direct_dist_fd2,
        &ctrl.hubble_dist_fd1,
        &ctrl.ml_sweep[0],
        &ctrl.ml_sweep[1],
        &ctrl.ml_sweep[2],
    ] {
        let _ = writeln!(
            s,
            "| {} | {} ({}) | {} ({}) | {:+.5} | {:.5} | {:+.2} | `[{:+.5},{:+.5}]` | `{}` | {:+.4} | **{}** |",
            r.label, r.n_hsb_pts, r.n_hsb_gal, r.n_lsb_pts, r.n_lsb_gal,
            r.delta_dex, r.se_dex, r.z_score, r.ci_low, r.ci_high,
            r.crosses_zero, r.resid_gbar_shift, r.verdict
        );
    }
    let _ = writeln!(s, "\nCovariate OLS (`n = {}` galaxies, `R² = {:.3}`): `is_hsb` = **`{:+.5} ± {:.5}`** (`z = {:+.2}`, 95% CI `[{:+.5},{:+.5}]`, `crosses_zero = {}`)\n", ctrl.ols.n_gal, ctrl.ols.r2, ctrl.ols.beta[1], ctrl.ols.se[1], ctrl.ols.z[1], ctrl.ols.hsb_ci_low, ctrl.ols.hsb_ci_high, ctrl.ols.hsb_crosses_zero);
    s.push_str("| Term | `β` | `SE` | `z` |\n|---|---:|---:|---:|\n");
    for i in 0..6 {
        let _ = writeln!(s, "| `{}` | {:+.5} | {:.5} | {:+.2} |", ctrl.ols.names[i], ctrl.ols.beta[i], ctrl.ols.se[i], ctrl.ols.z[i]);
    }

    let _ = writeln!(s, "\n## 16. Bullet Cluster Quantitative Aperture Reckoning (`z = {:.3}`, `a_H(z) = {:.3e} m/s²`)\n", br.z, br.a_hz_si);
    let _ = writeln!(s, "- Primary sources: Bradač+ (2006, `astro-ph/0608408`) elliptical apertures + Clowe+ (2006, `astro-ph/0608407`) Table 2 `M_*/M_X` ratios.");
    let _ = writeln!(s, "- Full ACS field MOND benchmark `M_obs/M_pred`: **`{:.2}×`** (reproduces classic ~2× cluster shortfall).", br.acs_mond_ratio);
    let _ = writeln!(s, "- Zero-parameter core-peak `M_obs/M_pred` range: **`{:.2}×` to `{:.2}×`** (`passes_all_4_1sigma = {}`).\n", br.core_ratio_min, br.core_ratio_max, br.zero_param_passes_all_4_1sigma);
    s.push_str("| Aperture | `R_eff` (kpc) | `M_b` (`10¹³`) | `M_obs` (`10¹³`) | `g_bar` | `a_H(z)` pred (ratio, `σ`) | MOND ratio | Lag ratio | Proj `2×` ratio |\n|---|---:|---:|---:|---:|---|---:|---:|---:|\n");
    for a in &br.apertures {
        let _ = writeln!(
            s,
            "| {} | {:.1} | {:.2} | {:.2} ± {:.2} | {:.2e} | {:.2} (**{:.2}×**, {:+.1}`σ`) | {:.2}× | {:.2}× | {:.2}× |",
            a.name, a.r_eff_kpc, a.m_b_1e13, a.m_obs_1e13, a.e_m_obs_1e13,
            a.g_bar_si, a.m_pred_ahz, a.ratio_ahz, a.sigma_ahz,
            a.ratio_mond, a.ratio_lag, a.ratio_proj2
        );
    }

    let _ = writeln!(s, "\n## 17. High-Redshift BTFR &amp; Median-Disk Test ({})\n", hz.source_label);
    let _ = writeln!(s, "- **Verdict: {}**", hz.verdict);
    let _ = writeln!(s, "- Comparison against a **published summary**, not per-galaxy raw data. Caveats: pressure-support corrections, inner baryon-dominated radii (`g_bar >> a_H`), gas masses from scaling relations, and ΛCDM also predicting faster rotation at high `z`.\n");
    s.push_str("| `z` | `n` | Obs `Δb_bTFR` (sTFR) | `a_H(z)` pred | `a_H(0)` pred | `a_H(z)` `σ` (q / comb) | `a_H(0)` `σ` (q / comb) |\n|---:|---:|---|---:|---:|---|---|\n");
    for zp in &hz.zero_points {
        let _ = writeln!(
            s,
            "| {:.1} | {} | `{:+.2} ± {:.2}` (`{:+.2}`) | `{:+.3}` | `{:+.3}` | {:+.1}`σ` / {:+.1}`σ` | {:+.1}`σ` / {:+.1}`σ` |",
            zp.z, zp.n_gal, zp.obs_btfr, zp.err_quoted, zp.obs_stfr,
            zp.pred_ahz, zp.pred_ah0,
            zp.resid_ahz_sigma_quoted, zp.resid_ahz_sigma_comb,
            zp.resid_ah0_sigma_quoted, zp.resid_ah0_sigma_comb
        );
    }
    s.push_str("\n| `z` | `log M_bar` | `R_e` (`2.2 R_d`) | `g_bar` | Obs `v_circ,max` [68%] | `a_H(z)` `v_c` [±0.2 dex] | `a_H(0)` `v_c` [±0.2 dex] |\n|---:|---:|---|---:|---|---|---|\n");
    for m in &hz.median_disks {
        let _ = writeln!(
            s,
            "| {:.1} | {:.2} | {:.1} ({:.2} kpc) | {:.2e} | **{:.0}** [{:.0}–{:.0}] | {:.0} [{:.0}–{:.0}] | {:.0} [{:.0}–{:.0}] |",
            m.z, m.log_mbar, m.r_e_kpc, m.r_eval_kpc, m.g_bar_si,
            m.v_obs_kms, m.v_obs_lo, m.v_obs_hi,
            m.v_ahz_kms, m.v_ahz_imf_lo, m.v_ahz_imf_hi,
            m.v_ah0_kms, m.v_ah0_imf_lo, m.v_ah0_imf_hi
        );
    }

    s.push_str("\n## Figures\n\n");
    s.push_str("- `figures/fig1_transient_dimension_primes.svg`\n");
    s.push_str("- `figures/fig2_scaling_law_tournament.svg`\n");
    s.push_str("- `figures/fig3_bullet_cluster_architectures.svg`\n");
    s.push_str("- `figures/fig4_patch_alignment_phase.svg`\n");
    s.push_str("- `figures/fig5_sparc_real_morphology.svg`\n");
    s.push_str("- `figures/fig6_bullet_2d_convergence.svg`\n");
    s.push_str("- `figures/fig7_patch_halo_3d_profile.svg`\n");
    s.push_str("- `figures/fig8_sparc_rar_full.svg`\n");
    s.push_str("- `figures/fig9_merger_relaxation_2048.svg`\n");
    s.push_str("- `figures/fig10_sparc_loocv_ml.svg`\n");
    s.push_str("- `figures/fig11_btfr_lelli2019_velocities.svg`\n");
    s.push_str("- `figures/fig12_sparc_sb_mdar.svg`\n");
    s.push_str("- `figures/fig13_sparc_galaxy_radial.svg`\n");
    s.push_str("- `figures/fig14_sparc_matched_sb.svg`\n");
    s.push_str("- `figures/fig15_sparc_sb_controls.svg`\n");
    s.push_str("- `figures/fig16_bullet_reckoning.svg`\n");
    s.push_str("- `figures/fig17_highz_btfr.svg`\n");
    s.push_str("\n## 18. Real SPARC External Field Effect (Chae+ 2020), `f_D` Decomposition & 5 UDGs/dSphs (Pass 41)\n\n");
    let _ = writeln!(s, "- Source: **{}** (`{}/{}` exact SPARC name matches; Chae+ 2020 Eq. 5 analytic AQUAL EFE).", efe.source_label, efe.n_chae_matched, efe.n_chae_total);
    let _ = writeln!(s, "- SPARC EFE verdict: **{}**", efe.sparc_efe_verdict);
    let _ = writeln!(s, "- UDG/dSph verdict: **{}** (`chi2` over {} primary systems: Newt **`{:.1}`**, Isolated `a_H(0)` **`{:.1}`**, EFE `a_H(0)` **`{:.1}`**)\n", efe.udg_verdict, efe.n_primary_udg, efe.chi2_newt, efe.chi2_iso, efe.chi2_efe);
    if !efe.env_windows.is_empty() {
        s.push_str("| Window | `n_gal` (`n_pts`) | `Δ(Q4−Q1)` (dex) | `z` | 95% CI | EFE sign? |\n|---|---:|---:|---:|---|---|\n");
        for w in &efe.env_windows {
            let _ = writeln!(s, "| {} | {} ({}) | `{:+.5}` | `{:+.2}` | `[{:+.5}, {:+.5}]` | `{}` |", w.label, w.n_gal, w.n_pts, w.delta_hi_minus_lo, w.z_score, w.ci_low, w.ci_high, w.efe_sign_match);
        }
        s.push('\n');
        for w in &efe.env_windows {
            let _ = writeln!(s, "**{} quartiles:**", w.label);
            s.push_str("| Quartile | `e_env` range (mean) | `n_gal` (`n_pts`) | mean resid (dex) | SE | RMS |\n|---|---|---:|---:|---:|---:|\n");
            for q in &w.quartiles {
                let _ = writeln!(s, "| {} | `{:.3}–{:.3}` (`{:.3}`) | {} ({}) | `{:+.5}` | `{:.5}` | `{:.4}` |", q.label, q.e_min, q.e_max, q.e_mean, q.n_gal, q.n_pts, q.mean_resid_dex, q.se_dex, q.rms_dex);
            }
            s.push('\n');
        }
    }
    if !efe.fd_strata.is_empty() {
        s.push_str("### Pass 37 `f_D` Decomposition inside W2 (`0.03–0.30 a_H(0)`)\n\n");
        s.push_str("| Stratum | HSB/LSB gal (pts) | mean `e_env` | `Δ(HSB−LSB)` (dex) | `z` | 95% CI | crosses 0? |\n|---|---|---:|---:|---:|---|---|\n");
        for f in &efe.fd_strata {
            let _ = writeln!(s, "| {} | {}/{} ({}/{}) | `{:.4}` | `{:+.5}` | `{:+.2}` | `[{:+.5}, {:+.5}]` | `{}` |", f.label, f.n_hsb_gal, f.n_lsb_gal, f.n_hsb_pts, f.n_lsb_pts, f.mean_e_env, f.delta_dex, f.z_score, f.ci_low, f.ci_high, f.crosses_zero);
        }
        let _ = writeln!(s, "\n### Extended Per-Galaxy OLS (`n = {}`, `R² = {:.4}`)\n", efe.ext_ols.n_gal, efe.ext_ols.r2);
        s.push_str("| Predictor | `β` | SE | `z` |\n|---|---:|---:|---:|\n");
        for i in 0..8 {
            let _ = writeln!(s, "| `{}` | `{:+.5}` | `{:.5}` | `{:+.2}` |", efe.ext_ols.names[i], efe.ext_ols.beta[i], efe.ext_ols.se[i], efe.ext_ols.z[i]);
        }
        s.push('\n');
    }
    s.push_str("### 5 Real UDGs & Diffuse Dwarfs (Prediction 3, Wolf 2010 Estimator)\n\n");
    s.push_str("| System (ref) | `e_ext` | `σ_obs` (km/s) | Newt (`z`) | Isolated `a_H(0)` (`z`) | EFE `a_H(0)` (`z`) | M/L `[0.5–1.5×]` |\n|---|---:|---:|---:|---:|---:|---|\n");
    for u in &efe.udg_rows {
        let tag = if u.is_primary { "" } else { " *(alt host)*" };
        let _ = writeln!(s, "| {}{} (`{}`) | `{:.3}` | `{:.2} ± {:.2}` | `{:.2}` (`{:+.1}σ`) | `{:.2}` (`{:+.1}σ`) | `{:.2}` (`{:+.1}σ`) | `{:.2}–{:.2}` |", u.name, tag, u.ref_id, u.e_ext_ah0, u.sigma_obs, u.e_sigma_sym, u.sigma_newt, u.z_newt, u.sigma_iso, u.z_iso, u.sigma_efe, u.z_efe, u.sigma_efe_ml_lo, u.sigma_efe_ml_hi);
    }
    s.push_str("\n- `figures/fig18_sparc_efe_udg.svg`\n");
    s.push_str("\n## 19. Per-Galaxy High-Redshift Rotation Curves (`z = 0.81–4.77`, `n = 25`, Pass 42)\n\n");
    let _ = writeln!(s, "- Primary sources: Di Teodoro+ 2016 (`arXiv:1602.04942`, `n = {}` at `z ~ 0.9`), Rizzo+ 2020/2021 (`arXiv:2009.01251`, `2102.05671`, `n = 6`), Lelli+ 2021 (`arXiv:2102.05957`, `ALESS 073.1`).", hzp.n_edt);
    let _ = writeln!(s, "- Accelerations (Planck 2018): `a_H(0) = {:.3e}`, `a_Lambda = {:.3e}`, predicted `V/V(z=0)` at `z=0.9`: **`{:.3}×`** vs obs med `{:.3}×` (`M*`) / `{:.3}×` (`+0.55 M*` gas); at `z=4.5`: **`{:.3}×`** vs obs med `{:.3}×`.", hzp.a_h0, hzp.a_lambda, hzp.pred_ratio_z09, hzp.med_ratio_z09_star, hzp.med_ratio_z09_gas, hzp.pred_ratio_z45, hzp.med_ratio_z45);
    let _ = writeln!(s, "- Verdict: **{}**\n", hzp.verdict);
    s.push_str("### Asymptotic BTFR Floor Test (`V_floor = (G M_bar a)^{1/4}`)\n\n");
    s.push_str("| Sample | Model | `n` | mean `Δ log10 V` | RMS (dex) | `χ²/dof` | `>1σ` below | `>2σ` below |\n|---|---|---:|---:|---:|---:|---:|---:|\n");
    for st in &hzp.floor_stats {
        let _ = writeln!(s, "| {} | `{}` | {} | `{:+.4}` | `{:.4}` | `{:.2}` | {} | {} |", st.sample_label, st.model_name, st.n_gal, st.mean_dlog_v, st.rms_dlog_v, st.chi2_dof, st.n_viol_1sig, st.n_viol_2sig);
    }
    s.push_str("\n### Finite-Radius Compact-Disk RAR Test (`z = 4.23–4.77`, `R = 2.2 R_bar`)\n\n");
    s.push_str("| Galaxy | `z` | `log M_bar` | `R_bar` | `V_obs` | `V_fl(aHz)` | `V_fl(aH0)` | `V_fl(aL)` | `g/a_H(z)` | `V_Newt` | `V_RAR(aHz)` | `V_RAR(aH0)` | `z_fl` | Regime |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|\n");
    for d in &hzp.alma_rows {
        let reg = if d.baryon_dominated { "baryon-dom" } else { "low-g test" };
        let _ = writeln!(s, "| {} | `{:.2}` | `{:.2}` | `{:.2}` | `{:.0}±{:.0}` | `{:.0}` | `{:.0}` | `{:.0}` | `{:.2}` | `{:.0}` | `{:.0}` | `{:.0}` | `{:+.1}σ` | {} |", d.name, d.z, d.log_mbar, d.r_bar_kpc, d.v_obs, d.e_v_sym, d.v_floor_ahz, d.v_floor_ah0, d.v_floor_alam, d.g_bar_over_ahz_22, d.v_newt_22, d.v_rar_ahz_22, d.v_rar_ah0_22, d.viol_ahz_sigma, reg);
    }
    s.push_str("\n- `figures/fig19_highz_per_galaxy.svg`\n");
    s
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let mut out_dir: Option<String> = None;
    let mut sparc_mrt: Option<PathBuf> = None;
    let mut mass_models: Option<PathBuf> = None;
    let mut btfr_2019: Option<PathBuf> = None;
    let mut highz_table: Option<PathBuf> = None;
    let mut chae_tsv: Option<PathBuf> = None;
    let mut i = 1usize;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            out_dir = Some(args[i + 1].clone());
            i += 2;
        } else if args[i] == "--sparc-mrt" && i + 1 < args.len() {
            sparc_mrt = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else if args[i] == "--mass-models" && i + 1 < args.len() {
            mass_models = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else if args[i] == "--btfr-2019" && i + 1 < args.len() {
            btfr_2019 = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else if args[i] == "--highz-table" && i + 1 < args.len() {
            highz_table = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else if args[i] == "--chae-tsv" && i + 1 < args.len() {
            chae_tsv = Some(PathBuf::from(&args[i + 1]));
            i += 2;
        } else {
            i += 1;
        }
    }

    let (td, sc, ba, pa, sp, sl, ph, pm) = thread::scope(|scope| {
        let sp_ref = sparc_mrt.as_deref();
        let h1 = scope.spawn(transient_dim::run);
        let h2 = scope.spawn(scaling_tournament::run);
        let h3 = scope.spawn(bullet_architectures::run);
        let h4 = scope.spawn(patch_alignment::run);
        let h5 = scope.spawn(move || sparc_real_test::run(sp_ref));
        let h6 = scope.spawn(shell_lensing_2d::run);
        let h7 = scope.spawn(patch_halo_3d::run);
        let h8 = scope.spawn(patch_merger_2048::run);
        (
            h1.join().unwrap(),
            h2.join().unwrap(),
            h3.join().unwrap(),
            h4.join().unwrap(),
            h5.join().unwrap(),
            h6.join().unwrap(),
            h7.join().unwrap(),
            h8.join().unwrap(),
        )
    });

    // Cross-join galaxy Hubble types from sp into full RAR.
    let rar = sparc_rar_full::run(mass_models.as_deref(), &sp.galaxies);
    // Pass 17: pre-V_flat Hubble join + exact 170-galaxy LOO-CV + M/L sweep.
    let cv = sparc_cv_ml::run(sparc_mrt.as_deref(), mass_models.as_deref());
    // Pass 21: Lelli+ (2019) 7-velocity-definition BTFR dimensionality.
    let b19 = sparc_btfr_lelli2019::run(btfr_2019.as_deref());
    // Pass 27: Real SPARC HSB vs LSB split & binned MDAR local slope profile.
    let sbm = sparc_sb_profile::run(sparc_mrt.as_deref(), mass_models.as_deref());
    // Pass 30: Within-galaxy radial discrepancy & bridge-galaxy slope transition.
    let gr = sparc_galaxy_radial::run(sparc_mrt.as_deref(), mass_models.as_deref());
    // Pass 34: Matched-acceleration HSB vs. LSB invariance.
    let msb = sparc_matched_sb::run(sparc_mrt.as_deref(), mass_models.as_deref());
    // Pass 37: Fine-bin matching, covariate OLS, clean subsets, and M/L sweep inside W2.
    let ctrl = sparc_matched_controls::run(sparc_mrt.as_deref(), mass_models.as_deref());
    // Pass 38: Bullet Cluster quantitative aperture reckoning (Bradac+ 2006 / Clowe+ 2006).
    let br = bullet_reckoning::run();
    // Pass 39: High-redshift BTFR & median-disk test (Ubler+ 2017 published summary).
    let hz = highz_btfr::run(highz_table.as_deref());
    // Pass 41: Real SPARC EFE (Chae+ 2020), f_D decomposition & 5 real UDGs/dSphs.
    let efe = sparc_efe_udg::run(sparc_mrt.as_deref(), mass_models.as_deref(), chae_tsv.as_deref());
    // Pass 42: Real per-galaxy high-z BTFR & compact-disk test (n=25, z=0.81-4.77).
    let hzp = highz_per_galaxy::run();

    println!("=== dm-landscape discovery engine (Pass 42) ===");
    println!("RAR ({}, n={}): a_H(0)={:.4} dex | 1p g_dag={:.3e} ({:.4} dex) | 2p f_bulk={:.2} ({:.4} dex) | lin={:.4} dex", rar.source_label, rar.n_points_kept, rar.models[0].rms_dex, rar.best_g_dag_si, rar.models[1].rms_dex, rar.best_f_bulk, rar.models[2].rms_dex, rar.models[3].rms_dex);
    println!("LOO-CV ({} gal, {} pts): a_H(0)={:.5} | 1p={:.5} | 2p={:.5} | paired dRMS={:.5} [{:.5}, {:.5}] crosses0={}", cv.n_galaxies, cv.n_points, cv.loocv_rms_ah0, cv.loocv_rms_1p, cv.loocv_rms_2p, cv.paired_delta_mean, cv.paired_ci_low, cv.paired_ci_high, cv.ci_crosses_zero);
    println!("BTFR 2019 ({}): Vf beta={:.3}+/-{:.3} (D={:.3}+/-{:.3}, RMS={:.3}) | V2exp D={:.3}", b19.source_label, b19.fits[0].beta_orth, b19.fits[0].beta_orth_err, b19.fits[0].d_eff, b19.fits[0].d_eff_err, b19.fits[0].rms_orth_dex, b19.fits[3].d_eff);
    println!("SB-MDAR ({}): {} gal ({}/{}) {} pts | medSB={:.1} | RMS aH0={:.5} vs a0={:.5} | d(HSB-LSB)={:+.5} z={:+.2} crosses0={}", sbm.source_label, sbm.n_galaxies, sbm.n_hsb_gal, sbm.n_lsb_gal, sbm.n_points, sbm.median_sb_eff, sbm.rms_ah0_dex, sbm.rms_mcgaugh_a0_dex, sbm.delta_hsb_minus_lsb, sbm.welch_z, sbm.ci_crosses_zero);
    println!("RADIAL ({}): {} gal | {:.1}% rise out (mean={:+.4}) | tilt={:+.5} (z={:+.2}, crosses0={}) | {} bridge gal: s_out={:.3} vs s_in={:.3} ({:.1}% steeper)", gr.source_label, gr.n_qualifying, gr.frac_delta_d_pos * 100.0, gr.mean_delta_log_d, gr.mean_tilt_ah0, gr.tilt_z, gr.tilt_crosses_zero, gr.n_bridge, gr.mean_s_outer, gr.mean_s_inner, gr.frac_inner_steeper * 100.0);
    let w2 = &msb.windows[1];
    println!("MATCHED-SB ({}): w2 {} HSB / {} LSB pts | d={:+.5} z={:+.2} cross0={} | RMS {:.4}/{:.4} ({:.2}x) | s_RAR {:.3}/{:.3}", msb.source_label, w2.n_hsb_pts, w2.n_lsb_pts, w2.delta_hsb_minus_lsb, w2.welch_z, w2.ci_crosses_zero, w2.rms_hsb, w2.rms_lsb, w2.scatter_ratio_hsb_lsb, w2.s_rar_hsb, w2.s_rar_lsb);
    println!("CONTROLS: raw_d={:+.5} (shift={:+.3} dex) | finebin={:+.5} (z={:+.2}, {}, shift={:+.3}) | OLS={:+.5} (z={:+.2}, R2={:.3}) | Q1+Inc45={:+.5} ({}) | fD>=2={:+.5} ({}) | M/L 0.3/0.5/0.7: {:+.4}/{:+.4}/{:+.4}", ctrl.raw_w2_delta, ctrl.raw_w2_gbar_shift, ctrl.fine_bin_w2.delta_dex, ctrl.fine_bin_w2.z_score, ctrl.fine_bin_w2.verdict, ctrl.fine_bin_w2.resid_gbar_shift, ctrl.ols.beta[1], ctrl.ols.z[1], ctrl.ols.r2, ctrl.clean_q1_inc45.delta_dex, ctrl.clean_q1_inc45.verdict, ctrl.direct_dist_fd2.delta_dex, ctrl.direct_dist_fd2.verdict, ctrl.ml_sweep[0].delta_dex, ctrl.ml_sweep[1].delta_dex, ctrl.ml_sweep[2].delta_dex);
    println!("BULLET (z={:.3}, a_H(z)={:.3e}): core ratio={:.2}x-{:.2}x | ACS MOND={:.2}x | 0-param passes all 4@1sigma={}", br.z, br.a_hz_si, br.core_ratio_min, br.core_ratio_max, br.acs_mond_ratio, br.zero_param_passes_all_4_1sigma);
    println!("HIGH-Z ({}): z=0.9 obs={:+.2} vs aHz={:+.3} / aH0=0 | z=2.3 obs={:+.2} vs aHz={:+.3} / aH0=0 | {}", if hz.is_published_summary { "Ubler+17 summary" } else { "per-gal" }, hz.zero_points[0].obs_btfr, hz.zero_points[0].pred_ahz, hz.zero_points[1].obs_btfr, hz.zero_points[1].pred_ahz, hz.verdict);
    println!("EFE-UDG (matched={}/{}): SPARC={} | chi2(5) Newt={:.1} Iso={:.1} EFE={:.1} | {}", efe.n_chae_matched, efe.n_chae_total, efe.sparc_efe_verdict, efe.chi2_newt, efe.chi2_iso, efe.chi2_efe, efe.udg_verdict);
    println!("HIGHZ-25 (n=18+7): z0.9 med={:.3}x (gas={:.3}x, pred={:.3}x) | z4.5 med={:.3}x (pred={:.3}x) | {}", hzp.med_ratio_z09_star, hzp.med_ratio_z09_gas, hzp.pred_ratio_z09, hzp.med_ratio_z45, hzp.pred_ratio_z45, hzp.verdict);
    println!("2048-patch merger kick: inner tau_1/2={} steps, outer tau_1/2={} steps", pm.tau_half_inner_steps, pm.tau_half_outer_steps);

    if let Some(dir) = out_dir {
        let base = Path::new(&dir);
        let figs = base.join("figures");
        fs::create_dir_all(&figs)?;
        fs::write(base.join("results.json"), build_json(&td, &sc, &ba, &pa, &sp, &sl, &ph, &rar, &pm, &cv, &b19, &sbm, &gr, &msb, &ctrl, &br, &hz, &efe, &hzp))?;
        fs::write(base.join("RESULTS.md"), build_results_md(&td, &sc, &ba, &pa, &sp, &sl, &ph, &rar, &pm, &cv, &b19, &sbm, &gr, &msb, &ctrl, &br, &hz, &efe, &hzp))?;
        svg_plots::write_fig1_transient_dim(&figs.join("fig1_transient_dimension_primes.svg"), &td)?;
        svg_plots::write_fig2_scaling(&figs.join("fig2_scaling_law_tournament.svg"), &sc)?;
        svg_plots::write_fig3_bullet_archs(&figs.join("fig3_bullet_cluster_architectures.svg"), &ba)?;
        svg_plots::write_fig4_patches(&figs.join("fig4_patch_alignment_phase.svg"), &pa)?;
        svg_plots::write_fig5_sparc_morphology(&figs.join("fig5_sparc_real_morphology.svg"), &sp)?;
        svg_plots::write_fig6_bullet_2d_map(&figs.join("fig6_bullet_2d_convergence.svg"), &sl)?;
        svg_plots::write_fig7_patch_halo_3d(&figs.join("fig7_patch_halo_3d_profile.svg"), &ph)?;
        svg_plots::write_fig8_sparc_rar(&figs.join("fig8_sparc_rar_full.svg"), &rar)?;
        svg_plots::write_fig9_merger_2048(&figs.join("fig9_merger_relaxation_2048.svg"), &pm)?;
        svg_plots::write_fig10_sparc_loocv_ml(&figs.join("fig10_sparc_loocv_ml.svg"), &cv)?;
        svg_plots::write_fig11_btfr_lelli2019(&figs.join("fig11_btfr_lelli2019_velocities.svg"), &b19)?;
        svg_plots::write_fig12_sparc_sb_mdar(&figs.join("fig12_sparc_sb_mdar.svg"), &sbm)?;
        svg_plots::write_fig13_sparc_galaxy_radial(&figs.join("fig13_sparc_galaxy_radial.svg"), &gr)?;
        svg_plots::write_fig14_sparc_matched_sb(&figs.join("fig14_sparc_matched_sb.svg"), &msb)?;
        svg_plots::write_fig15_sparc_sb_controls(&figs.join("fig15_sparc_sb_controls.svg"), &ctrl)?;
        svg_plots::write_fig16_bullet_reckoning(&figs.join("fig16_bullet_reckoning.svg"), &br)?;
        svg_plots::write_fig17_highz_btfr(&figs.join("fig17_highz_btfr.svg"), &hz)?;
        svg_plots::write_fig18_sparc_efe_udg(&figs.join("fig18_sparc_efe_udg.svg"), &efe)?;
        svg_plots::write_fig19_highz_per_galaxy(&figs.join("fig19_highz_per_galaxy.svg"), &hzp)?;
        println!("Wrote results.json, RESULTS.md, and 19 SVGs to {dir}");
    }

    Ok(())
}
