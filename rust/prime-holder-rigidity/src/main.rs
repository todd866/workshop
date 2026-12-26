//! Parallel runner for `prime-holder-rigidity` (Pass 16).

use std::fs;
use std::path::PathBuf;

use prime_holder_rigidity::bost_connes_zeta::run_bost_connes_experiment;
use prime_holder_rigidity::disjoint_mixture_beats::run_disjoint_mixtures_experiment;
use prime_holder_rigidity::holder_purification::run_holder_purification_experiment;
use prime_holder_rigidity::microcanonical_bc::run_microcanonical_bc_experiment;
use prime_holder_rigidity::mixture_dephasing::run_mixture_dephasing_experiment;
use prime_holder_rigidity::record_axis_spectrum::run_record_axis_experiment;
use prime_holder_rigidity::svg_plots::{
    render_fig1_dephasing, render_fig2_purification, render_fig3_axis_spectrum,
    render_fig4_bost_connes, render_fig5_disjoint_mixtures, render_fig6_microcanonical_bc,
};

fn parse_out_dir() -> PathBuf {
    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            return PathBuf::from(&args[i + 1]);
        }
        i += 1;
    }
    PathBuf::from("rust/prime-holder-rigidity")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (dep, pur, ax, bc, dm, mbc) = std::thread::scope(|s| {
        let h1 = s.spawn(run_mixture_dephasing_experiment);
        let h2 = s.spawn(run_holder_purification_experiment);
        let h3 = s.spawn(run_record_axis_experiment);
        let h4 = s.spawn(run_bost_connes_experiment);
        let h5 = s.spawn(run_disjoint_mixtures_experiment);
        let h6 = s.spawn(run_microcanonical_bc_experiment);
        (
            h1.join().expect("dephasing thread"),
            h2.join().expect("purification thread"),
            h3.join().expect("axis thread"),
            h4.join().expect("bost-connes thread"),
            h5.join().expect("disjoint-mixtures thread"),
            h6.join().expect("microcanonical-bc thread"),
        )
    });

    fs::write(fig_dir.join("fig1_mixture_dephasing.svg"), render_fig1_dephasing(&dep)).expect("write fig1");
    fs::write(fig_dir.join("fig2_holder_purification.svg"), render_fig2_purification(&pur)).expect("write fig2");
    fs::write(fig_dir.join("fig3_record_axis_spectrum.svg"), render_fig3_axis_spectrum(&ax)).expect("write fig3");
    fs::write(fig_dir.join("fig4_bost_connes_phase_transition.svg"), render_fig4_bost_connes(&bc)).expect("write fig4");
    fs::write(fig_dir.join("fig5_disjoint_mixture_rigidity.svg"), render_fig5_disjoint_mixtures(&dm)).expect("write fig5");
    fs::write(fig_dir.join("fig6_microcanonical_bc_flow.svg"), render_fig6_microcanonical_bc(&mbc)).expect("write fig6");

    let dep_json: Vec<String> = dep
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"k\":{},\"family\":\"{}\",\"theory\":{:.6},\"empirical\":{:.6},\"abs_err\":{:.6},\"peak\":{:.6}}}",
                r.k, r.family, r.theory_purity, r.empirical_mean, r.abs_err, r.peak_amplitude
            )
        })
        .collect();
    let pur_json: Vec<String> = pur
        .curves
        .iter()
        .map(|c| {
            format!(
                "{{\"noise_eta\":{:.4},\"final_mean_purity\":{:.6},\"final_mean_entropy\":{:.6},\"final_locked_frac\":{:.6}}}",
                c.noise_eta, c.final_mean_purity, c.final_mean_entropy, c.final_locked_frac
            )
        })
        .collect();
    let ax_json: Vec<String> = ax
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"m\":{},\"prime_min_eig\":{:.6},\"prime_cond\":{:.6},\"comp_min_eig\":{:.6e},\"comp_cond\":{:.6e}}}",
                r.m, r.prime_min_eig, r.prime_cond_ratio, r.comp_min_eig, r.comp_cond_ratio
            )
        })
        .collect();

    let bc_json: Vec<String> = bc
        .rows
        .iter()
        .map(|r| {
            let s1000 = &r.stats[3];
            format!(
                "{{\"beta\":{:.2},\"ln_z_10\":{:.6},\"ln_z_50\":{:.6},\"ln_z_200\":{:.6},\"ln_z_1000\":{:.6},\"u_1000\":{:.6},\"s_1000\":{:.6},\"c_1000\":{:.6},\"f_top3\":{:.6}}}",
                r.beta, r.stats[0].ln_z, r.stats[1].ln_z, r.stats[2].ln_z, s1000.ln_z,
                s1000.energy_u, s1000.entropy_s, s1000.heat_cap_c, r.f_top3
            )
        })
        .collect();

    let dm_json: Vec<String> = dm
        .cases
        .iter()
        .map(|c| {
            format!(
                "{{\"label\":\"{}\",\"n_samples\":{},\"theory_sep_sq\":{:.6},\"empirical_sep_sq\":{:.6},\"sep_abs_err\":{:.6},\"near_triple_hits\":{},\"min_triple_delta\":{:.6},\"mean_modulus_at_near_triple\":{:.6},\"max_modulus_at_near_triple\":{:.6},\"coherent_peak_hits\":{},\"min_delta_at_coherent_peak\":{:.6}}}",
                c.label, c.n_samples, c.theory_sep_sq, c.empirical_sep_sq, c.sep_abs_err,
                c.near_triple_hits, c.min_triple_delta, c.mean_modulus_at_near_triple, c.max_modulus_at_near_triple,
                c.coherent_peak_hits, c.min_delta_at_coherent_peak
            )
        })
        .collect();

    let mbc_json: Vec<String> = mbc
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"energy_e\":{:.4},\"beta_star\":{:.6},\"temp_star\":{:.6},\"residual\":{:.3e},\"f_top3\":{:.6},\"d_eff_active\":{:.6}}}",
                r.energy_e, r.beta_star, r.temp_star, r.residual, r.f_top3, r.d_eff_active
            )
        })
        .collect();

    let json = format!(
        "{{\n\
  \"mixture_dephasing\": {{\"n_samples\":{},\"t_max\":{:.1},\"max_abs_err\":{:.6},\"rows\":[{}]}},\n\
  \"holder_purification\": {{\"n_holders\":{},\"n_modes\":{},\"n_steps\":{},\"curves\":[{}]}},\n\
  \"record_axis_spectrum\": {{\"n_samples\":{},\"rows\":[{}]}},\n\
  \"bost_connes\": {{\"n_total_primes\":{},\"max_prime\":{},\"u_ratio_105_to_200\":{:.6},\"f_top3_at_105\":{:.6},\"f_top3_at_300\":{:.6},\"rows\":[{}]}},\n\
  \"disjoint_mixtures\": {{\"cases\":[{}]}},\n\
  \"microcanonical_bc\": {{\"n_primes\":{},\"max_prime\":{},\"rows\":[{}]}}\n\
}}\n",
        dep.n_samples, dep.t_max, dep.max_abs_err, dep_json.join(","),
        pur.n_holders, pur.n_modes, pur.n_steps, pur_json.join(","),
        ax.n_samples, ax_json.join(","),
        bc.n_total_primes, bc.max_prime, bc.u_ratio_105_to_200, bc.f_top3_at_105, bc.f_top3_at_300, bc_json.join(","),
        dm_json.join(","),
        mbc.n_primes, mbc.max_prime, mbc_json.join(",")
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Prime-Mode Holder Lock & Record-Axis Rigidity\n\n");
    md.push_str("## 1. Parseval Mixture Dephasing\n\n");
    md.push_str(&format!("- Max `|empirical - ∑ w_p²|`: `{:.5}` (`{} samples, T = {:.0}`)\n\n", dep.max_abs_err, dep.n_samples, dep.t_max));
    md.push_str("| `k` | Family | Theory `∑ w_p²` | Empirical | Error |\n|---:|---|---:|---:|---:|\n");
    for r in &dep.rows {
        md.push_str(&format!("| {} | {} | {:.4} | {:.4} | {:.4} |\n", r.k, r.family, r.theory_purity, r.empirical_mean, r.abs_err));
    }

    md.push_str("\n## 2. Competitive Holder Purification\n\n");
    md.push_str("| Noise `η` | Final purity | Final entropy | Locked (`max w > 0.99`) |\n|---:|---:|---:|---:|\n");
    for c in &pur.curves {
        md.push_str(&format!("| {:.2} | {:.4} | {:.4} | {:.1}% |\n", c.noise_eta, c.final_mean_purity, c.final_mean_entropy, c.final_locked_frac * 100.0));
    }

    md.push_str("\n## 3. Record-Axis Rank Rigidity\n\n");
    md.push_str("| `m` | Prime `λ_min/λ_max` | Composite `λ_min` | Composite `λ_min/λ_max` |\n|---:|---:|---:|---:|\n");
    for r in &ax.rows {
        md.push_str(&format!("| {} | {:.4} | {:.2e} | {:.2e} |\n", r.m, r.prime_cond_ratio, r.comp_min_eig, r.comp_cond_ratio));
    }
    md.push_str("\n## 4. Bost–Connes Prime Partition Function & `β → 1⁺` Phase Transition\n\n");
    md.push_str(&format!(
        "- First `{}` primes (`2 ..= {}`)\n\
         - `U_1000(1.05) / U_1000(2.00)`: **`{:.2}×`**\n\
         - Low-D energy share `f_top3 = U_{{2,3,5}} / U_1000`: **`{:.1}%`** at `β = 1.05` vs. **`{:.1}%`** at `β = 3.00`\n\n",
        bc.n_total_primes,
        bc.max_prime,
        bc.u_ratio_105_to_200,
        bc.f_top3_at_105 * 100.0,
        bc.f_top3_at_300 * 100.0
    ));
    md.push_str("| `β` | `ln Z_10` | `ln Z_50` | `ln Z_200` | `ln Z_1000` | `U_1000` | `S_1000` | `C_1000` | `f_top3` |\n|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n");
    for r in &bc.rows {
        let s1000 = &r.stats[3];
        md.push_str(&format!(
            "| {:.2} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.4} | {:.1}% |\n",
            r.beta, r.stats[0].ln_z, r.stats[1].ln_z, r.stats[2].ln_z, s1000.ln_z,
            s1000.energy_u, s1000.entropy_s, s1000.heat_cap_c, r.f_top3 * 100.0
        ));
    }
    md.push_str("\n## 5. Disjoint-Support Weighted Prime Mixtures\n\n");
    md.push_str("| Case | Theory `P_A+P_B` | Empirical `⟨|S_A-S_B|²⟩` | Error | Hits (`δ<0.08`) | `mean |S_A|` | `max |S_A|` | Coherent peaks (`|S_A|>0.99`) | `min δ` (peak) |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|\n");
    for c in &dm.cases {
        md.push_str(&format!(
            "| {} | {:.4} | {:.4} | {:.4} | {} | {:.4} | {:.4} | {} | {:.4} |\n",
            c.label, c.theory_sep_sq, c.empirical_sep_sq, c.sep_abs_err,
            c.near_triple_hits, c.mean_modulus_at_near_triple, c.max_modulus_at_near_triple,
            c.coherent_peak_hits, c.min_delta_at_coherent_peak
        ));
    }
    md.push_str("\n## 6. Self-Tuning Microcanonical Bost–Connes `β*(E)` & Active Dimension\n\n");
    md.push_str("| `E` | `β*(E)` | `T*(E)` | Residual | `f_top3` | `D_eff = exp(H)` |\n|---:|---:|---:|---:|---:|---:|\n");
    for r in &mbc.rows {
        md.push_str(&format!(
            "| {:.2} | {:.4} | {:.4} | {:.2e} | {:.1}% | {:.2} |\n",
            r.energy_e, r.beta_star, r.temp_star, r.residual, r.f_top3 * 100.0, r.d_eff_active
        ));
    }
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "prime-holder-rigidity complete: max_err={:.5}, eta0_locked={:.1}%, bc_u_ratio={:.2}x, dm_hits={}, mbc_hot_D={:.1}, mbc_cold_D={:.2}",
        dep.max_abs_err,
        pur.curves[0].final_locked_frac * 100.0,
        bc.u_ratio_105_to_200,
        dm.cases[0].near_triple_hits,
        mbc.rows[0].d_eff_active,
        mbc.rows.iter().find(|r| (r.energy_e - 0.08).abs() < 1e-9).unwrap().d_eff_active
    );
}
