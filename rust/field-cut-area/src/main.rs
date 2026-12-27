//! Parallel runner for `field-cut-area` (Pass 15).

use std::fs;
use std::path::PathBuf;

use field_cut_area::anharmonic_hartree_cut::run_phi4_hartree_experiment;
use field_cut_area::continuum_3d_mutual::run_3d_continuum_experiment;
use field_cut_area::dim_cut_scaling::run_dim_cut_experiment;
use field_cut_area::exact_phi4_ed::run_exact_phi4_experiment;
use field_cut_area::modular_vacuum::run_modular_vacuum_experiment;
use field_cut_area::multisite_phi4_ed::run_multisite_phi4_experiment;
use field_cut_area::srednicki_sphere::run_srednicki_experiment;
use field_cut_area::svg_plots::{
    render_fig1_srednicki, render_fig2_vacuum, render_fig3_dim_cut, render_fig4_uv_continuum,
    render_fig5_3d_continuum, render_fig6_phi4_hartree, render_fig7_exact_phi4,
    render_fig8_multisite_phi4,
};
use field_cut_area::uv_continuum_limit::run_uv_continuum_experiment;

fn parse_out_dir() -> PathBuf {
    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            return PathBuf::from(&args[i + 1]);
        }
        i += 1;
    }
    PathBuf::from("rust/field-cut-area")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (sred, vac, dimc, uvc, c3d, p4, ed4, ms4) = std::thread::scope(|s| {
        let h1 = s.spawn(run_srednicki_experiment);
        let h2 = s.spawn(run_modular_vacuum_experiment);
        let h3 = s.spawn(run_dim_cut_experiment);
        let h4 = s.spawn(run_uv_continuum_experiment);
        let h5 = s.spawn(run_3d_continuum_experiment);
        let h6 = s.spawn(run_phi4_hartree_experiment);
        let h7 = s.spawn(run_exact_phi4_experiment);
        let h8 = s.spawn(run_multisite_phi4_experiment);
        (
            h1.join().expect("srednicki thread"),
            h2.join().expect("modular_vacuum thread"),
            h3.join().expect("dim_cut thread"),
            h4.join().expect("uv_continuum thread"),
            h5.join().expect("continuum_3d thread"),
            h6.join().expect("phi4_hartree thread"),
            h7.join().expect("exact_phi4 thread"),
            h8.join().expect("multisite_phi4 thread"),
        )
    });

    fs::write(fig_dir.join("fig1_srednicki_area_law.svg"), render_fig1_srednicki(&sred)).expect("write fig1");
    fs::write(fig_dir.join("fig2_vacuum_least_room.svg"), render_fig2_vacuum(&vac)).expect("write fig2");
    fs::write(fig_dir.join("fig3_dimensional_cut_scaling.svg"), render_fig3_dim_cut(&dimc, &sred)).expect("write fig3");
    fs::write(fig_dir.join("fig4_uv_continuum_finiteness.svg"), render_fig4_uv_continuum(&uvc)).expect("write fig4");
    fs::write(fig_dir.join("fig5_3d_continuum_shell_cut.svg"), render_fig5_3d_continuum(&c3d)).expect("write fig5");
    fs::write(fig_dir.join("fig6_interacting_phi4_cut.svg"), render_fig6_phi4_hartree(&p4)).expect("write fig6");
    fs::write(fig_dir.join("fig7_exact_nongaussian_cut.svg"), render_fig7_exact_phi4(&ed4)).expect("write fig7");
    fs::write(fig_dir.join("fig8_multisite_nongaussian_cut.svg"), render_fig8_multisite_phi4(&ms4)).expect("write fig8");

    let sred_pts: Vec<String> = sred
        .points
        .iter()
        .map(|p| {
            format!(
                "{{\"r\":{},\"entropy\":{:.6},\"s_over_r2\":{:.6}}}",
                p.radius, p.entropy, p.s_over_r2
            )
        })
        .collect();
    let vac_pts: Vec<String> = vac
        .probes
        .iter()
        .map(|p| {
            format!(
                "{{\"family\":\"{}\",\"param\":{:.4},\"delta_k\":{:.6},\"delta_s\":{:.6},\"rel_entropy\":{:.6e}}}",
                p.family, p.param, p.delta_k, p.delta_s, p.rel_entropy
            )
        })
        .collect();
    let dim_pts: Vec<String> = dimc
        .points
        .iter()
        .map(|p| {
            format!(
                "{{\"l\":{},\"entropy_1d\":{:.6},\"chord_ln\":{:.6}}}",
                p.l, p.entropy_1d, p.chord_ln
            )
        })
        .collect();
    let uv_pts: Vec<String> = uvc
        .points
        .iter()
        .map(|p| {
            format!(
                "{{\"n\":{},\"s_a\":{:.6},\"mutual_info\":{:.6},\"rel_entropy_t\":{:.6}}}",
                p.n_sites, p.s_a, p.mutual_info, p.rel_entropy_t
            )
        })
        .collect();

    let c3d_pts: Vec<String> = c3d
        .points
        .iter()
        .map(|p| {
            format!(
                "{{\"n_r\":{},\"l_max\":{},\"s_a\":{:.6},\"s_b\":{:.6},\"s_ab\":{:.6},\"mutual_info_3d\":{:.6},\"rel_entropy_3d\":{:.6}}}",
                p.n_r, p.l_max, p.s_a, p.s_b, p.s_ab, p.mutual_info_3d, p.rel_entropy_3d
            )
        })
        .collect();

    let p4_1d: Vec<String> = p4
        .rows_1d
        .iter()
        .map(|r| {
            format!(
                "{{\"lambda\":{:.2},\"iters\":{},\"residual\":{:.3e},\"m_eff\":{:.6},\"s_a\":{:.6},\"mutual_info\":{:.6},\"rel_entropy\":{:.6}}}",
                r.lambda, r.iters, r.residual, r.m_eff, r.s_a, r.mutual_info, r.rel_entropy_vs_free
            )
        })
        .collect();
    let p4_3d: Vec<String> = p4
        .curves_3d
        .iter()
        .map(|c| {
            format!(
                "{{\"lambda\":{:.2},\"m_eff\":{:.6},\"c_area\":{:.6},\"r2_area\":{:.6}}}",
                c.lambda, c.m_eff, c.c_area, c.r2_area
            )
        })
        .collect();
    let ed4_rows: Vec<String> = ed4
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"lambda\":{:.2},\"e0\":{:.6},\"gap\":{:.6},\"s_exact\":{:.6},\"s_gauss\":{:.6},\"s_hf\":{:.6},\"ext_gap\":{:.6},\"purity\":{:.6},\"excess_kurtosis\":{:.6}}}",
                r.lambda, r.e0, r.gap, r.s_exact, r.s_gauss, r.s_hf, r.ext_gap, r.purity, r.excess_kurtosis
            )
        })
        .collect();
    let ms_fmt = |rows: &[field_cut_area::multisite_phi4_ed::MultiSiteRow]| -> String {
        rows.iter()
            .map(|r| {
                let d3 = r.mi_d3_exact.map(|v| format!("{v:.6}")).unwrap_or_else(|| "null".to_string());
                format!(
                    "{{\"n\":{},\"d_loc\":{},\"dim\":{},\"lambda\":{:.2},\"e0\":{:.6},\"res\":{:.2e},\"s1_exact\":{:.6},\"s1_gauss\":{:.6},\"s1_hf\":{:.6},\"mi1_exact\":{:.6},\"mi1_gauss\":{:.6},\"mi1_hf\":{:.6},\"mi2_exact\":{:.6},\"mi3_exact\":{},\"k4\":{:.6}}}",
                    r.n_sites, r.d_loc, r.hilbert_dim, r.lambda, r.e0, r.residual, r.s1_exact, r.s1_gauss, r.s1_hf, r.mi_d1_exact, r.mi_d1_gauss, r.mi_d1_hf, r.mi_d2_exact, d3, r.excess_kurtosis
                )
            })
            .collect::<Vec<_>>()
            .join(",")
    };

    let json = format!(
        "{{\n\
  \"srednicki\": {{\n\
    \"n_shells\": {},\n\
    \"l_max\": {},\n\
    \"min_symplectic_eig\": {:.8},\n\
    \"c_area\": {:.6},\n\
    \"c_area_intercept\": {:.6},\n\
    \"r2_area\": {:.6},\n\
    \"c_vol\": {:.6},\n\
    \"r2_vol\": {:.6},\n\
    \"points\": [{}]\n\
  }},\n\
  \"modular_vacuum\": {{\n\
    \"n_sites\": {},\n\
    \"cut\": {},\n\
    \"vac_entropy\": {:.6},\n\
    \"vac_rel_entropy\": {:.6e},\n\
    \"all_non_vac_positive\": {},\n\
    \"probes\": [{}]\n\
  }},\n\
  \"dim_cut_scaling\": {{\n\
    \"n_sites\": {},\n\
    \"slope_chord\": {:.6},\n\
    \"c_eff\": {:.6},\n\
    \"r2_log\": {:.6},\n\
    \"points\": [{}]\n\
  }},\n\
  \"uv_continuum\": {{\n\
    \"m_phys\": {:.4},\n\
    \"t_shift\": {:.4},\n\
    \"sa_growth\": {:.6},\n\
    \"mi_rel_drift_pct\": {:.4},\n\
    \"rel_ent_drift_pct\": {:.4},\n\
    \"points\": [{}]\n\
  }},\n\
  \"continuum_3d\": {{\n\
    \"m_phys\": {:.4},\n\
    \"t_phys\": {:.4},\n\
    \"sa_ratio_max_to_min\": {:.6},\n\
    \"mi_drift_24_to_40_pct\": {:.4},\n\
    \"rel_ent_drift_24_to_40_pct\": {:.4},\n\
    \"points\": [{}]\n\
  }},\n\
  \"phi4_hartree\": {{\n\
    \"m0\": {:.4},\n\
    \"n_1d\": {},\n\
    \"n_3d\": {},\n\
    \"l_max_3d\": {},\n\
    \"rows_1d\": [{}],\n\
    \"curves_3d\": [{}]\n\
  }},\n\
  \"exact_phi4\": {{\n\
    \"omega\": {:.2},\n\
    \"coupling_g\": {:.2},\n\
    \"local_dim\": {},\n\
    \"hilbert_dim\": {},\n\
    \"rows\": [{}]\n\
  }},\n\
  \"multisite_phi4\": {{\n\
    \"omega\": {:.2},\n\
    \"coupling_g\": {:.2},\n\
    \"max_residual\": {:.2e},\n\
    \"rows_n4\": [{}],\n\
    \"rows_n6\": [{}]\n\
  }}\n\
}}\n",
        sred.n_shells, sred.l_max, sred.min_symplectic_eig, sred.c_area, sred.c_area_intercept,
        sred.r2_area, sred.c_vol, sred.r2_vol, sred_pts.join(","),
        vac.n_sites, vac.cut, vac.vac_entropy, vac.vac_rel_entropy, vac.all_non_vac_positive, vac_pts.join(","),
        dimc.n_sites, dimc.slope_chord, dimc.c_eff, dimc.r2_log, dim_pts.join(","),
        uvc.m_phys, uvc.t_shift, uvc.sa_growth, uvc.mi_rel_drift_pct, uvc.rel_ent_drift_pct, uv_pts.join(","),
        c3d.m_phys, c3d.t_phys, c3d.sa_ratio_max_to_min, c3d.mi_drift_24_to_40_pct, c3d.rel_ent_drift_24_to_40_pct, c3d_pts.join(","),
        p4.m0, p4.n_1d, p4.n_3d, p4.l_max_3d, p4_1d.join(","), p4_3d.join(","),
        ed4.omega, ed4.coupling_g, ed4.local_dim, ed4.hilbert_dim, ed4_rows.join(","),
        ms4.omega, ms4.coupling_g, ms4.max_residual, ms_fmt(&ms4.rows_n4), ms_fmt(&ms4.rows_n6)
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Field-Cut Entanglement Entropy & Area-Law Vacuum Minimum\n\n");
    md.push_str("## 1. Srednicki 3D Free Scalar Field\n\n");
    md.push_str(&format!("- Radial shells: `{}` (`l <= {}`)\n", sred.n_shells, sred.l_max));
    md.push_str(&format!("- Minimum symplectic eigenvalue `ν_min`: `{:.8}` (`≥ 0.5` Heisenberg bound)\n", sred.min_symplectic_eig));
    md.push_str(&format!("- Area fit `S(R) = {:.4} R² + {:.4}` (`R² = {:.6}`)\n", sred.c_area, sred.c_area_intercept, sred.r2_area));
    md.push_str(&format!("- Volume fit `S(R) ~ R³` (`R² = {:.6}`)\n\n", sred.r2_vol));
    md.push_str("| `R` | `S(R)` | `S(R) / R²` |\n|---:|---:|---:|\n");
    for p in &sred.points {
        md.push_str(&format!("| {} | {:.4} | {:.4} |\n", p.radius, p.entropy, p.s_over_r2));
    }

    md.push_str("\n## 2. Modular Vacuum Least-Room (`D(ρ ‖ ρ_vac) = ΔK - ΔS`)\n\n");
    md.push_str(&format!("- Vacuum `D(ρ_vac ‖ ρ_vac)`: `{:.2e}`\n", vac.vac_rel_entropy));
    md.push_str(&format!("- All non-vacuum excitations strictly positive: `{}`\n\n", vac.all_non_vac_positive));
    md.push_str("| Family | Param | `ΔK` | `ΔS` | `D(ρ ‖ ρ_vac)` |\n|---|---:|---:|---:|---:|\n");
    for p in &vac.probes {
        md.push_str(&format!("| {} | {:.2} | {:.4} | {:.4} | {:.4e} |\n", p.family, p.param, p.delta_k, p.delta_s, p.rel_entropy));
    }

    md.push_str("\n## 3. 1D Cardy–Calabrese vs. 3D Area Law\n\n");
    md.push_str(&format!("- 1D open chain (`N = {}`): slope `c_eff/6 = {:.4}`, **`c_eff = {:.3}`** (`R² = {:.6}`)\n", dimc.n_sites, dimc.slope_chord, dimc.c_eff, dimc.r2_log));
    md.push_str("\n## 4. UV-Cutoff Continuum Approach (`m_phys = 0.06`, `T = 0.40`)\n\n");
    md.push_str(&format!("- Bare `S(A)` growth (`24 → 60`): **`+{:.4}` nats**\n", uvc.sa_growth));
    md.push_str(&format!("- Mutual info `I(A:B)` drift (`36 → 60`): **`{:.2}%`**\n", uvc.mi_rel_drift_pct));
    md.push_str(&format!("- Relative entropy `D(ρ_T ‖ ρ_vac)` drift (`36 → 60`): **`{:.2}%`**\n\n", uvc.rel_ent_drift_pct));
    md.push_str("| `N` | `S(A)` | `I(A:B)` | `D(ρ_T ‖ ρ_vac)` |\n|---:|---:|---:|---:|\n");
    for p in &uvc.points {
        md.push_str(&format!("| {} | {:.4} | {:.4} | {:.4} |\n", p.n_sites, p.s_a, p.mutual_info, p.rel_entropy_t));
    }
    md.push_str("\n## 5. 3+1D Spherical-Shell Continuum Limit (`m_phys = 0.25`, `T_phys = 4.0`)\n\n");
    md.push_str(&format!("- Bare `S_3D(A)` growth (`16 → 40`): **`{:.2}×`**\n", c3d.sa_ratio_max_to_min));
    md.push_str(&format!("- Mutual info `I_3D(A:B)` drift (`24 → 40`): **`{:.2}%`**\n", c3d.mi_drift_24_to_40_pct));
    md.push_str(&format!("- Relative entropy `D_3D(ρ_T ‖ ρ_vac)` drift (`24 → 40`): **`{:.2}%`**\n\n", c3d.rel_ent_drift_24_to_40_pct));
    md.push_str("| `N_r` | `l_max` | `S_3D(A)` | `I_3D(A:B)` | `D_3D(ρ_T ‖ ρ_vac)` |\n|---:|---:|---:|---:|---:|\n");
    for p in &c3d.points {
        md.push_str(&format!("| {} | {} | {:.4} | {:.4} | {:.4} |\n", p.n_r, p.l_max, p.s_a, p.mutual_info_3d, p.rel_entropy_3d));
    }
    md.push_str("\n## 6. Interacting `λ φ⁴` Hartree–Fock Cut & 3D Area Law (`m₀ = 0.08`)\n\n");
    md.push_str("| `λ` | Iters | Residual | `m_eff` | `S(A)` | `I(A:B)` | `D(ρ(λ) ‖ ρ(0))` |\n|---:|---:|---:|---:|---:|---:|---:|\n");
    for r in &p4.rows_1d {
        md.push_str(&format!("| {:.2} | {} | {:.2e} | {:.4} | {:.4} | {:.4} | {:.4} |\n", r.lambda, r.iters, r.residual, r.m_eff, r.s_a, r.mutual_info, r.rel_entropy_vs_free));
    }
    md.push_str("\n| `λ` | `m_eff` | 3D `c_area` | 3D `R²` |\n|---:|---:|---:|---:|\n");
    for c in &p4.curves_3d {
        md.push_str(&format!("| {:.2} | {:.4} | {:.4} | {:.6} |\n", c.lambda, c.m_eff, c.c_area, c.r2_area));
    }
    md.push_str(&format!("\n## 7. Exact Two-Site `λ φ⁴` Diagonalization (`ω = {:.1}`, `g = {:.1}`, `dim = {}`)\n\n", ed4.omega, ed4.coupling_g, ed4.hilbert_dim));
    md.push_str("| `λ` | `E_0` | Gap | `S_exact` | `S_gauss` | `S_hf` | `S_gauss-S_exact` | Purity | `κ₄` |\n|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");
    for r in &ed4.rows {
        md.push_str(&format!("| {:.2} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} |\n", r.lambda, r.e0, r.gap, r.s_exact, r.s_gauss, r.s_hf, r.ext_gap, r.purity, r.excess_kurtosis));
    }
    md.push_str(&format!("\n## 8. Multi-Site Non-Gaussian Periodic `λ φ⁴` Chains (`N = 4, 6`, max res `{:.2e}`, Pass 43)\n\n", ms4.max_residual));
    for (label, rows) in [("`N = 4` (`d_loc = 5`, `dim = 625`)", &ms4.rows_n4), ("`N = 6` (`d_loc = 5`, `dim = 15,625`)", &ms4.rows_n6)] {
        md.push_str(&format!("### {label}\n\n"));
        md.push_str("| `λ` | `E_0` | res | `S₁(HF)` | `S₁(ex)` | `S₁(G)` | `I(0:1)` ex | `I(0:1)` G | `I(0:2)` ex | `I(0:3)` ex | `κ₄` |\n|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");
        for r in rows {
            let i3 = r.mi_d3_exact.map(|v| format!("{v:.4}")).unwrap_or_else(|| "—".to_string());
            md.push_str(&format!("| {:.1} | {:.4} | {:.1e} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {} | {:.4} |\n", r.lambda, r.e0, r.residual, r.s1_hf, r.s1_exact, r.s1_gauss, r.mi_d1_exact, r.mi_d1_gauss, r.mi_d2_exact, i3, r.excess_kurtosis));
        }
        md.push('\n');
    }
    md.push_str("- `figures/fig8_multisite_nongaussian_cut.svg`\n");
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "field-cut-area complete: c_area={:.4} (R2={:.5} vs vol {:.5}), vac_D={:.2e}, c_eff={:.3}, c3d_sa={:.2}x, p4_S0={:.3}->S8={:.3}, p4_c3d={:.3}->{:.3}, ed4_k16={:.3}, ext16={:.4}, ms_max_res={:.2e}",
        sred.c_area, sred.r2_area, sred.r2_vol, vac.vac_rel_entropy, dimc.c_eff,
        c3d.sa_ratio_max_to_min, p4.rows_1d[0].s_a, p4.rows_1d.last().unwrap().s_a,
        p4.curves_3d[0].c_area, p4.curves_3d.last().unwrap().c_area,
        ed4.rows.last().unwrap().excess_kurtosis, ed4.rows.last().unwrap().ext_gap,
        ms4.max_residual
    );
}
