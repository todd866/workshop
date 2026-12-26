//! Parallel runner for the 9/4ths anchor-network to link-metric gravity seam.

use std::fs;
use std::path::PathBuf;

use ninefourths_seam::anchor_graph::run_anchor_graph_experiment;
use ninefourths_seam::dim_green::run_dim_green_experiment;
use ninefourths_seam::entanglement_deficit::run_entanglement_deficit_experiment;
use ninefourths_seam::json_escape;
use ninefourths_seam::k41_record_bridge::run_k41_bridge_experiment;
use ninefourths_seam::svg_plots::{
    render_fig1_anchor_graph, render_fig2_nine_fourths_bottleneck, render_fig3_k41_intersection,
    render_fig4_dim_green,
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
    PathBuf::from("rust/ninefourths-seam")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (anchor, deficit, k41, dimg) = std::thread::scope(|s| {
        let h1 = s.spawn(run_anchor_graph_experiment);
        let h2 = s.spawn(run_entanglement_deficit_experiment);
        let h3 = s.spawn(run_k41_bridge_experiment);
        let h4 = s.spawn(run_dim_green_experiment);
        (
            h1.join().expect("anchor_graph thread"),
            h2.join().expect("entanglement_deficit thread"),
            h3.join().expect("k41_record_bridge thread"),
            h4.join().expect("dim_green thread"),
        )
    });

    // Write SVGs
    fs::write(
        fig_dir.join("fig1_anchor_graph_potential.svg"),
        render_fig1_anchor_graph(&anchor),
    )
    .expect("write fig1");
    fs::write(
        fig_dir.join("fig2_nine_fourths_bottleneck.svg"),
        render_fig2_nine_fourths_bottleneck(&deficit),
    )
    .expect("write fig2");
    fs::write(
        fig_dir.join("fig3_k41_record_intersection.svg"),
        render_fig3_k41_intersection(&k41),
    )
    .expect("write fig3");
    fs::write(
        fig_dir.join("fig4_dimensional_green_2d3d4d.svg"),
        render_fig4_dim_green(&dimg),
    )
    .expect("write fig4");

    // Serialize JSON (no leading '+' on floats!)
    let mut radial_json = String::new();
    for (i, b) in anchor.radial_bins.iter().enumerate() {
        if i > 0 {
            radial_json.push(',');
        }
        radial_json.push_str(&format!(
            "{{\"r_mid\":{:.4},\"phi_mean\":{:.6},\"phi_fit\":{:.6},\"count\":{},\"delta_tau_rel\":{:.6}}}",
            b.r_mid, b.phi_mean, b.phi_fit, b.count, b.delta_tau_rel
        ));
    }

    let mut cap_json = String::new();
    for (i, p) in deficit.capacity_curve.iter().enumerate() {
        if i > 0 {
            cap_json.push(',');
        }
        cap_json.push_str(&format!(
            "{{\"n\":{},\"area_n2\":{:.4},\"record_n94\":{:.4},\"vol_n3\":{:.4},\"ratio_record_to_area\":{:.6},\"ratio_vol_to_record\":{:.6},\"strictly_ordered\":{}}}",
            p.n, p.area_n2, p.record_n94, p.vol_n3, p.ratio_record_to_area, p.ratio_vol_to_record, p.strictly_ordered
        ));
    }

    let mut grid_json = String::new();
    for (i, g) in k41.grid.iter().enumerate() {
        if i > 0 {
            grid_json.push(',');
        }
        grid_json.push_str(&format!(
            "{{\"m\":{},\"d\":{},\"turb_exp\":{:.6},\"rec_exp\":{:.6},\"diff\":{:.6},\"is_nine_fourths\":{}}}",
            g.m, g.d, g.turb_exp, g.rec_exp, g.diff, g.is_nine_fourths
        ));
    }

    let mut mm_json = String::new();
    for (i, s) in k41.mismatch_series.iter().enumerate() {
        if i > 0 {
            mm_json.push(',');
        }
        mm_json.push_str(&format!(
            "{{\"label\":\"{}\",\"alpha\":{:.6},\"max_mismatch_dex\":{:.6}}}",
            json_escape(&s.alpha_label),
            s.alpha,
            s.max_mismatch_dex
        ));
    }

    let hits_json: Vec<String> = k41
        .nine_fourths_hits
        .iter()
        .map(|(m, d)| format!("[{},{}]", m, d))
        .collect();

    let dg_json: Vec<String> = dimg
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"dim\":{},\"side\":{},\"n_sites\":{},\"r2_log\":{:.6},\"r2_inv_r\":{:.6},\"r2_inv_r2\":{:.6},\"preferred\":\"{}\",\"amp_inv_max_diff\":{:.6e}}}",
                r.dim, r.side, r.n_sites, r.r2_log, r.r2_inv_r, r.r2_inv_r2, r.preferred, r.amplitude_inv_max_diff
            )
        })
        .collect();

    let json = format!(
        "{{\n\
  \"anchor_graph\": {{\n\
    \"n_sites\": {},\n\
    \"n_cluster_sites\": {},\n\
    \"n_quiet_sites\": {},\n\
    \"cluster_ticks\": {},\n\
    \"total_delta_area\": {:.6},\n\
    \"periodic_iters\": {},\n\
    \"periodic_max_residual\": {:.6e},\n\
    \"periodic_flux_sum\": {:.6e},\n\
    \"differential_link_flux\": {:.6},\n\
    \"dirichlet_iters\": {},\n\
    \"dirichlet_max_residual\": {:.6e},\n\
    \"fit_a\": {:.6},\n\
    \"fit_c\": {:.6},\n\
    \"fit_r2\": {:.6},\n\
    \"core_phi_max\": {:.6},\n\
    \"core_delta_tau_rel\": {:.6},\n\
    \"crust_delta_tau_rel\": {:.6},\n\
    \"radial_bins\": [{}]\n\
  }},\n\
  \"entanglement_deficit\": {{\n\
    \"kappa\": {:.12},\n\
    \"all_strictly_ordered\": {},\n\
    \"max_binding_error\": {:.6e},\n\
    \"hold_area_shift\": {:.6},\n\
    \"capacity_curve\": [{}]\n\
  }},\n\
  \"k41_record_bridge\": {{\n\
    \"nine_fourths_hits\": [{}],\n\
    \"grid\": [{}],\n\
    \"mismatch_series\": [{}]\n\
  }},\n\
  \"dim_green_universality\": [{}]\n\
}}\n",
        anchor.n_sites,
        anchor.n_cluster_sites,
        anchor.n_quiet_sites,
        anchor.cluster_ticks,
        anchor.total_delta_area,
        anchor.periodic_iters,
        anchor.periodic_max_residual,
        anchor.periodic_flux_sum,
        anchor.differential_link_flux,
        anchor.dirichlet_iters,
        anchor.dirichlet_max_residual,
        anchor.fit_a,
        anchor.fit_c,
        anchor.fit_r2,
        anchor.core_phi_max,
        anchor.core_delta_tau_rel,
        anchor.crust_delta_tau_rel,
        radial_json,
        deficit.kappa,
        deficit.all_strictly_ordered,
        deficit.max_binding_error,
        deficit.hold_area_shift,
        cap_json,
        hits_json.join(","),
        grid_json,
        mm_json,
        dg_json.join(","),
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Nine-Fourths Anchor–Metric–Gravity Seam Results\n\n");
    md.push_str("Generated by `cargo run --release --manifest-path rust/Cargo.toml -p ninefourths-seam`.\n\n");
    md.push_str("## 1. 3D Anchor-Network Lattice (`10 × 10 × 10`)\n\n");
    md.push_str("| Metric | Value |\n|---|---:|\n");
    md.push_str(&format!("| Sites (total / ticking / quiet) | {} / {} / {} |\n", anchor.n_sites, anchor.n_cluster_sites, anchor.n_quiet_sites));
    md.push_str(&format!("| Cluster ticks `k` | {} |\n", anchor.cluster_ticks));
    md.push_str(&format!("| Total area shift `∑ δA` | {:.4} |\n", anchor.total_delta_area));
    md.push_str(&format!("| Periodic SOR iters / max residual | {} / {:.2e} |\n", anchor.periodic_iters, anchor.periodic_max_residual));
    md.push_str(&format!("| Periodic Laplacian flux sum `∑ (L φ)_v` | {:.2e} |\n", anchor.periodic_flux_sum));
    md.push_str(&format!("| Differential link flux (`k=0 → 12`) | {:.4} |\n", anchor.differential_link_flux));
    md.push_str(&format!("| Dirichlet SOR iters / max residual | {} / {:.2e} |\n", anchor.dirichlet_iters, anchor.dirichlet_max_residual));
    md.push_str(&format!("| Exterior `1/r` fit `A / r + C` | `A = {:.4}`, `C = {:.4}`, `R² = {:.6}` |\n", anchor.fit_a, anchor.fit_c, anchor.fit_r2));
    md.push_str(&format!("| Relative proper-time shift (core / crust) | `{:.4}` / `{:.4}` |\n\n", anchor.core_delta_tau_rel, anchor.crust_delta_tau_rel));

    md.push_str("## 2. `n² < n^(9/4) < n³` Bottleneck & Small-Ball Deficit Binding\n\n");
    md.push_str(&format!("- `kappa = 4 ln 2 ħ G b = {:.8}`\n", deficit.kappa));
    md.push_str(&format!("- Silent-hold shift (`k = 0`): `{:.1}`\n", deficit.hold_area_shift));
    md.push_str(&format!("- Max `|entDeficit - deltaArea|`: `{:.2e}`\n", deficit.max_binding_error));
    md.push_str(&format!("- Strict ordering across `n ∈ [2, 4096]`: `{}`\n\n", deficit.all_strictly_ordered));
    md.push_str("| `n` | `n²` | `n^(9/4)` | `n³` | `n^(9/4)/n²` | `n³/n^(9/4)` |\n|---:|---:|---:|---:|---:|---:|\n");
    for p in &deficit.capacity_curve {
        if matches!(p.n, 2 | 16 | 64 | 256 | 1024 | 4096) {
            md.push_str(&format!("| {} | {:.0} | {:.1} | {:.0} | {:.3} | {:.3} |\n", p.n, p.area_n2, p.record_n94, p.vol_n3, p.ratio_record_to_area, p.ratio_vol_to_record));
        }
    }

    md.push_str("\n## 3. K41 Turbulence–Record Intersection at `(m, d) = (3, 3)`\n\n");
    md.push_str(&format!("- Exact `9/4` hits on `{{2,3,4}} × {{2,3,4}}`: `{:?}`\n\n", k41.nine_fourths_hits));
    md.push_str("| Candidate scaling | `α` | Max mismatch at `Re = 10⁸` (dex) |\n|---|---:|---:|\n");
    for s in &k41.mismatch_series {
        md.push_str(&format!("| {} | {:.4} | {:.4} |\n", s.alpha_label, s.alpha, s.max_mismatch_dex));
    }

    md.push_str("\n## 4. 2D / 3D / 4D Anchor-Lattice Green's Universality\n\n");
    md.push_str("| Dim | Grid | `R²(ln r)` | `R²(1/r)` | `R²(1/r²)` | Preferred | Amp-Inv Diff |\n|---:|---|---:|---:|---:|---|---:|\n");
    for r in &dimg.rows {
        md.push_str(&format!("| {}D | {}^{} ({}) | {:.5} | {:.5} | {:.5} | `{}` | {:.2e} |\n", r.dim, r.side, r.dim, r.n_sites, r.r2_log, r.r2_inv_r, r.r2_inv_r2, r.preferred, r.amplitude_inv_max_diff));
    }

    md.push_str("\n## Figures\n\n");
    md.push_str("- `figures/fig1_anchor_graph_potential.svg`\n");
    md.push_str("- `figures/fig2_nine_fourths_bottleneck.svg`\n");
    md.push_str("- `figures/fig3_k41_record_intersection.svg`\n");
    md.push_str("- `figures/fig4_dimensional_green_2d3d4d.svg`\n");
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "ninefourths-seam complete: R2={:.5}, flux_sum={:.2e}, max_bind_err={:.2e}, 9/4_hits={:?}, green=[{},{},{}]",
        anchor.fit_r2, anchor.periodic_flux_sum, deficit.max_binding_error, k41.nine_fourths_hits,
        dimg.rows[0].preferred, dimg.rows[1].preferred, dimg.rows[2].preferred
    );
}
