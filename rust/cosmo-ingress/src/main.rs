//! Parallel runner for `cosmo-ingress` (Pass 20).

use std::fs;
use std::path::PathBuf;

use cosmo_ingress::horizon_eos::run_horizon_eos_experiment;
use cosmo_ingress::living_ingress::run_living_ingress_experiment;
use cosmo_ingress::redshift_rar_drift::run_redshift_drift_experiment;
use cosmo_ingress::svg_plots::{render_fig1_drift, render_fig2_ingress, render_fig3_eos};

fn parse_out_dir() -> PathBuf {
    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            return PathBuf::from(&args[i + 1]);
        }
        i += 1;
    }
    PathBuf::from("rust/cosmo-ingress")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (drift, ing, eos) = std::thread::scope(|s| {
        let h1 = s.spawn(run_redshift_drift_experiment);
        let h2 = s.spawn(run_living_ingress_experiment);
        let h3 = s.spawn(run_horizon_eos_experiment);
        (
            h1.join().expect("drift thread"),
            h2.join().expect("ingress thread"),
            h3.join().expect("eos thread"),
        )
    });

    fs::write(fig_dir.join("fig1_redshift_ah_btfr_drift.svg"), render_fig1_drift(&drift)).expect("write fig1");
    fs::write(fig_dir.join("fig2_living_ingress_leverage.svg"), render_fig2_ingress(&ing)).expect("write fig2");
    fs::write(fig_dir.join("fig3_horizon_eos_w0wa.svg"), render_fig3_eos(&eos)).expect("write fig3");

    let json = format!(
        "{{\n\
  \"redshift_drift\": {{\"ah0\":{:.6e},\"vboost_z2_lcdm\":{:.6},\"vboost_z2_w0wa\":{:.6},\"max_rel_diff_pct\":{:.4}}},\n\
  \"living_ingress\": {{\"leverage_at_12\":{:.4},\"cap_low_bits\":{:.1},\"cap_mid_bits\":{:.1}}},\n\
  \"horizon_eos\": {{\"z_acc_lcdm\":{:.4},\"z_acc_w0wa\":{:.4}}}\n\
}}\n",
        drift.ah0, drift.vboost_z2_lcdm, drift.vboost_z2_w0wa, drift.max_rel_diff_pct,
        ing.leverage_at_12, ing.cap_low_bits, ing.cap_mid_bits,
        eos.z_acc_lcdm, eos.z_acc_w0wa
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Cosmological Horizon Drift & Living Thermodynamic Ingress\n\n");
    md.push_str(&format!("- `a_H(0) = {:.4e} m/s²`\n", drift.ah0));
    md.push_str(&format!("- `v_flat(z=2)/v_flat(0)`: `ΛCDM` **`{:.3}×`** vs. `w₀–wₐ` **`{:.3}×`** (max diff `{:.2}%`)\n", drift.vboost_z2_lcdm, drift.vboost_z2_w0wa, drift.max_rel_diff_pct));
    md.push_str(&format!("- Acceleration transition `q(z_acc) = 0`: `ΛCDM` **`{:.3}`** vs. `w₀–wₐ` **`{:.3}`**\n", eos.z_acc_lcdm, eos.z_acc_w0wa));
    md.push_str(&format!("- Living ingress at `Δk = 12`: `2¹² = 4,096` states, leverage **`{:.1}×`**\n", ing.leverage_at_12));
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "cosmo-ingress complete: aH0={:.3e}, z2_lcdm={:.3}, z2_w0wa={:.3}, z_acc=({:.3}, {:.3}), lev12={:.1}",
        drift.ah0, drift.vboost_z2_lcdm, drift.vboost_z2_w0wa, eos.z_acc_lcdm, eos.z_acc_w0wa, ing.leverage_at_12
    );
}
