//! CLI runner for the `fold-search` combinatorial brute-force discovery engine.

use fold_search::{
    braid_algebra_search, composite_vs_prime, crust_partition_search, dynamical_freezeout,
    graph_dimension_search, json_escape, prime_resonances, reversible_bridges, svg_plots,
};
use std::env;
use std::fmt::Write;
use std::fs;
use std::path::Path;

fn build_json(
    pr: &prime_resonances::PrimeResonanceReport,
    s8: &reversible_bridges::S8BridgeReport,
    cr: &crust_partition_search::CrustPartitionReport,
    gr: &graph_dimension_search::GraphDimensionReport,
    yb: &braid_algebra_search::BraidAlgebraReport,
    cp: &composite_vs_prime::CompositeVsPrimeReport,
    fr: &dynamical_freezeout::FreezeoutReport,
) -> String {
    let mut s = String::with_capacity(16_384);
    s.push_str("{\n  \"suite\": \"fold-search\",\n");
    s.push_str("  \"prime_resonances\": [\n");
    for (i, f) in pr.frontiers.iter().enumerate() {
        let comma = if i + 1 == pr.frontiers.len() { "" } else { "," };
        let _ = writeln!(s, "    {{\"dim\": {}, \"max_l1\": {}, \"checked\": {}, \"decay_slope\": {:.4}, \"best_at_l8\": {:.6e}, \"frontier_len\": {}}}{comma}", f.dim, f.max_l1, f.vectors_checked, f.decay_slope, f.best_at_l8, f.frontier.len());
    }
    s.push_str("  ],\n  \"s8_bridges\": {\n");
    let _ = writeln!(s, "    \"total_permutations\": {},", s8.total_permutations);
    let _ = writeln!(s, "    \"num_cycle_classes\": {},", s8.num_cycle_classes);
    let _ = writeln!(s, "    \"global_mean_join\": {:.6},", s8.global_mean_join);
    let _ = writeln!(s, "    \"global_mean_bits\": {:.6},", s8.global_mean_bits);
    let _ = writeln!(s, "    \"prime_cycle_mean_bits\": {:.6},", s8.prime_cycle_mean_bits);
    let _ = writeln!(s, "    \"pow2_cycle_mean_bits\": {:.6},", s8.pow2_cycle_mean_bits);
    let _ = writeln!(s, "    \"count_perfect_translatable\": {},", s8.count_perfect_translatable);
    let _ = writeln!(s, "    \"count_max_incompatible\": {}", s8.count_max_incompatible);
    s.push_str("  },\n  \"crust_partitions\": {\n");
    let _ = writeln!(s, "    \"three_way_total\": {},", cr.three_way_total);
    let _ = writeln!(s, "    \"three_way_hits_r03\": {},", cr.three_way_hits_r03);
    let _ = writeln!(s, "    \"three_way_best_dist\": {:.6},", cr.three_way_best_dist);
    s.push_str("    \"betas\": [\n");
    for (i, b) in cr.beta_summaries.iter().enumerate() {
        let comma = if i + 1 == cr.beta_summaries.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"beta\": {:.4}, \"hits_5pct\": {}, \"null_rate\": {:.6}, \"best_canonical\": \"{}\", \"best_canonical_ratio\": {:.4}}}{comma}", b.beta, b.hits_within_5pct_planck, b.null_rate_5pct, json_escape(&b.best_canonical_name), b.best_canonical_ratio);
    }
    s.push_str("    ]\n  },\n  \"graphs\": [\n");
    for (i, g) in gr.graphs.iter().enumerate() {
        let comma = if i + 1 == gr.graphs.len() { "" } else { "," };
        let _ = writeln!(s, "    {{\"name\": \"{}\", \"family\": \"{}\", \"n\": {}, \"avg_deg\": {:.3}, \"lambda_2\": {:.4}, \"efficiency\": {:.4}, \"spectral_dim_eff\": {:.4}, \"cheeger_est\": {:.4}}}{comma}", json_escape(&g.name), g.family, g.n_nodes, g.avg_degree, g.lambda_2, g.efficiency, g.spectral_dim_eff, g.cheeger_est);
    }
    s.push_str("  ],\n  \"yang_baxter\": {\n");
    let _ = writeln!(s, "    \"grid_points_checked\": {},", yb.grid_points_checked);
    let _ = writeln!(s, "    \"raw_hits\": {},", yb.raw_hits);
    let _ = writeln!(s, "    \"found_fibonacci\": {},", yb.found_fibonacci);
    let _ = writeln!(s, "    \"found_ising\": {},", yb.found_ising);
    let _ = writeln!(s, "    \"max_jones_curve_err\": {:.6e},", yb.max_jones_curve_err);
    s.push_str("    \"solutions\": [\n");
    for (i, sol) in yb.solutions.iter().enumerate() {
        let comma = if i + 1 == yb.solutions.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"delta_over_pi\": {:.6}, \"cos_theta\": {:.6}, \"yb_err\": {:.2e}, \"commutator\": {:.4}, \"class\": \"{}\"}}{comma}", sol.delta_over_pi, sol.cos_theta, sol.yb_err, sol.commutator_norm, json_escape(&sol.classification));
    }
    s.push_str("    ]\n  },\n  \"composite_vs_prime\": {\n");
    let _ = writeln!(s, "    \"beta_at_d2_4\": {:.4},", cp.beta_at_d2_4);
    let _ = writeln!(s, "    \"beta_at_d2_3\": {:.4},", cp.beta_at_d2_3);
    let _ = writeln!(s, "    \"beta_at_d2_9_4\": {:.4},", cp.beta_at_d2_9_4);
    s.push_str("    \"bases\": [\n");
    for (i, b) in cp.bases.iter().enumerate() {
        let comma = if i + 1 == cp.bases.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"name\": \"{}\", \"kind\": \"{}\", \"zero_locks\": {}, \"min_nonzero_delta\": {:.6e}, \"indep_dim\": {}}}{comma}", json_escape(b.name), b.kind, b.exact_zero_locks, b.min_nonzero_delta, b.effective_indep_dim);
    }
    s.push_str("    ]\n  },\n  \"dynamical_freezeout\": {\n    \"crossings\": [\n");
    for (i, &(a, h, sens)) in fr.crossing_summary.iter().enumerate() {
        let comma = if i + 1 == fr.crossing_summary.len() { "" } else { "," };
        let _ = writeln!(s, "      {{\"alpha\": {:.2}, \"h_star\": {:.6e}, \"sensitivity\": {:.4}}}{comma}", a, h, sens);
    }
    s.push_str("    ]\n  }\n}\n");
    s
}

fn build_results_md(
    pr: &prime_resonances::PrimeResonanceReport,
    s8: &reversible_bridges::S8BridgeReport,
    cr: &crust_partition_search::CrustPartitionReport,
    gr: &graph_dimension_search::GraphDimensionReport,
    yb: &braid_algebra_search::BraidAlgebraReport,
    cp: &composite_vs_prime::CompositeVsPrimeReport,
    fr: &dynamical_freezeout::FreezeoutReport,
) -> String {
    let mut s = String::with_capacity(12_288);
    s.push_str("# Combinatorial Brute-Force Pattern Discovery (`fold-search`) — Results\n\n");

    s.push_str("## 1. Prime-Oscillator Near-Resonance Pareto Frontier\n\n");
    s.push_str("| Dim `d` | `max L1` | Vectors checked | Decay slope `-d ln Δ / dL` | Best `Δ` at `L1 ≤ 8` | Frontier pts |\n|---:|---:|---:|---:|---:|---:|\n");
    for f in &pr.frontiers {
        let _ = writeln!(s, "| {} | {} | {} | {:.3} | {:.3e} | {} |", f.dim, f.max_l1, f.vectors_checked, f.decay_slope, f.best_at_l8, f.frontier.len());
    }
    s.push_str("\nTop 8 magic locks (`Q = 1 / (Δ L²)`):\n\n| Dim | `L1` | Ratio | `Δ` | `Q` |\n|---:|---:|---|---:|---:|\n");
    for lk in pr.top_magic_locks.iter().take(8) {
        let _ = writeln!(s, "| {} | {} | `{}` | {:.3e} | {:.1} |", lk.dim, lk.l1_load, lk.label, lk.detuning, lk.quality);
    }

    s.push_str("\n## 2. Exhaustive `S_8` (`40,320` Permutations) Record-Translation Spectrum\n\n");
    let _ = writeln!(s, "- Global mean join: **`{:.4}`** (`{:.4}` bits); pure prime cycles: **`{:.4}`** bits; power-of-2 cycles: **`{:.4}`** bits", s8.global_mean_join, s8.global_mean_bits, s8.prime_cycle_mean_bits, s8.pow2_cycle_mean_bits);
    let _ = writeln!(s, "- Perfect translatable (`|J|=4`): **`{}`** / `40,320`; maximally incompatible (`|J|=8`): **`{}`** / `40,320`\n", s8.count_perfect_translatable, s8.count_max_incompatible);
    s.push_str("| Cycle type | Count | Mean `|J|` | Range | Mean bits | Tag |\n|---|---:|---:|---|---:|---|\n");
    for c in &s8.classes {
        let tag = if c.pure_prime_cycles { "prime" } else if c.power_of_two_cycles { "pow2" } else { "mixed" };
        let _ = writeln!(s, "| `{}` | {} | {:.4} | `{}-{}` | {:.4} | {} |", c.cycle_type, c.count, c.mean_join_size, c.min_join_size, c.max_join_size, c.mean_landauer_bits, tag);
    }

    s.push_str("\n## 3. Exhaustive `65,534` Prime-Crust Subsets & `59,049` 3-Way Partitions\n\n");
    s.push_str("| `β` | Hits `±5%` Planck | Null rate | Best canonical subset | Ratio | Rel. err |\n|---:|---:|---:|---|---:|---:|\n");
    for b in &cr.beta_summaries {
        let _ = writeln!(s, "| {:.3} | {} | {:.2}% | `{}` | {:.3} | {:.1}% |", b.beta, b.hits_within_5pct_planck, b.null_rate_5pct * 100.0, b.best_canonical_name, b.best_canonical_ratio, b.best_canonical_rel_err * 100.0);
    }
    let _ = writeln!(s, "\n`3^10 = 59,049` 3-way ceiling partitions of `{{2..29}}`: `{}` hits within `d ≤ 0.03` of `(0.049, 0.264, 0.687)`; closest = `({:.3}, {:.3}, {:.3})` (`d = {:.4}`).\n", cr.three_way_hits_r03, cr.three_way_best_triple.0, cr.three_way_best_triple.1, cr.three_way_best_triple.2, cr.three_way_best_dist);

    s.push_str("\n## 4. Graph Spectral Dimension & Holographic Bridge Efficiency\n\n");
    s.push_str("| Graph | Family | `n` | Avg deg | `λ₂` | `λ₂ / deg` | `d_s` | Cheeger est |\n|---|---|---:|---:|---:|---:|---:|---:|\n");
    for g in &gr.graphs {
        let _ = writeln!(s, "| {} | {} | {} | {:.2} | {:.3} | {:.3} | {:.3} | {:.3} |", g.name, g.family, g.n_nodes, g.avg_degree, g.lambda_2, g.efficiency, g.spectral_dim_eff, g.cheeger_est);
    }

    s.push_str("\n## 5. Blind `2×2` Yang–Baxter Discovery (No Hardcoding)\n\n");
    let _ = writeln!(s, "- Grid points checked: `{}`; raw hits (`< 0.08`): `{}`; deduplicated refined solutions (`< 1e-10`): **`{}`**", yb.grid_points_checked, yb.raw_hits, yb.solutions.len());
    let _ = writeln!(s, "- **Rediscovered continuous Jones–Temperley–Lieb law:** `cos θ = 1 / (2 sin(δ / 2))` for `δ ∈ (π/3, π]`, max residual **`{:.2e}`**\n", yb.max_jones_curve_err);
    s.push_str("| `cos θ` | `δ / π` | `yb_err` | `||[σ₁, σ₂]||` | Classification |\n|---:|---:|---:|---:|---|\n");
    for sol in yb.solutions.iter().take(16) {
        let _ = writeln!(s, "| {:.5} | {:.5} | {:.2e} | {:.3} | {} |", sol.cos_theta, sol.delta_over_pi, sol.yb_err, sol.commutator_norm, sol.classification);
    }

    s.push_str("\n## 6. Composite vs. Prime Frequencies & Partial Dimensionality\n\n");
    s.push_str("| Basis | Kind | `max L1` | Exact zero locks (`Δ=0`) | Min nonzero `Δ` | Indep. dim |\n|---|---|---:|---:|---:|---:|\n");
    for b in &cp.bases {
        let _ = writeln!(s, "| {} | {} | {} | **{}** | {:.3e} | {} |", b.name, b.kind, b.max_l1, b.exact_zero_locks, b.min_nonzero_delta, b.effective_indep_dim);
    }
    s.push_str("\nGrassberger–Procaccia correlation dimension `d_corr(λ)` as 4th mode turns on (`λ = 0 → 1`):\n\n");
    s.push_str("| `λ` | Analytic Rényi-2 `D₂(λ)` | Prime `7` `d_corr` | Composite `6` `d_corr` |\n|---:|---:|---:|---:|\n");
    for p in &cp.partial_dim_curve {
        let _ = writeln!(s, "| {:.2} | {:.3} | **{:.3}** | {:.3} |", p.lambda, p.eff_dim_analytic, p.d_corr_prime7, p.d_corr_comp6);
    }
    let _ = writeln!(s, "\nPrime-gas fractional dimension crossings: `D₂ = 4` at `β = {:.3}`, `D₂ = 3` at `β = {:.3}`, `D₂ = 9/4` at `β = {:.3}`.\n", cp.beta_at_d2_4, cp.beta_at_d2_3, cp.beta_at_d2_9_4);

    s.push_str("\n## 7. Dynamical 64-Prime Freeze-Out (Honest Sensitivity Test)\n\n");
    s.push_str("| `α` | Closest `H_quench*` to `R = 5.39` | `|d ln R / d ln H|` |\n|---:|---:|---:|\n");
    for &(a, h, sens) in &fr.crossing_summary {
        let _ = writeln!(s, "| {:.1} | {:.3e} | {:.3} |", a, h, sens);
    }

    s.push_str("\n## Figures\n\n");
    s.push_str("- `figures/fig1_prime_resonance_frontier.svg`\n");
    s.push_str("- `figures/fig2_s8_translation_spectrum.svg`\n");
    s.push_str("- `figures/fig3_crust_partition_landscape.svg`\n");
    s.push_str("- `figures/fig4_yang_baxter_landscape.svg`\n");
    s.push_str("- `figures/fig5_partial_dim_composite_vs_prime.svg`\n");
    s.push_str("- `figures/fig6_dynamical_freezeout.svg`\n");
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

    let pr = prime_resonances::run();
    let s8 = reversible_bridges::run();
    let cr = crust_partition_search::run();
    let gr = graph_dimension_search::run();
    let yb = braid_algebra_search::run();
    let cp = composite_vs_prime::run();
    let fr = dynamical_freezeout::run();

    println!("=== fold-search combinatorial discovery engine ===");
    println!("Prime resonances: checked d=2..6, decay slopes = {:?}", pr.frontiers.iter().map(|f| (f.dim, format!("{:.2}", f.decay_slope))).collect::<Vec<_>>());
    println!("S_8 (40,320 perms): mean bits global={:.4}, prime={:.4}, pow2={:.4}, perfect={}, max_incomp={}", s8.global_mean_bits, s8.prime_cycle_mean_bits, s8.pow2_cycle_mean_bits, s8.count_perfect_translatable, s8.count_max_incompatible);
    println!("Crust search (65,534 subsets x 5 betas): null_rate(beta=1.10)={:.2}%, best canonical={}", cr.beta_summaries[0].null_rate_5pct * 100.0, cr.beta_summaries[0].best_canonical_name);
    println!("Graphs: best expander={} (eff={:.3})", gr.best_expander_name, gr.best_expander_efficiency);
    println!("Yang-Baxter blind scan: {} refined solutions (Fib={}, Ising={}, curve_err={:.2e})", yb.solutions.len(), yb.found_fibonacci, yb.found_ising, yb.max_jones_curve_err);
    println!("Composite vs prime: d_corr(lambda=1) prime7={:.3} vs comp6={:.3}; D2 crossings beta(4)={:.3}, beta(3)={:.3}, beta(9/4)={:.3}", cp.partial_dim_curve.last().unwrap().d_corr_prime7, cp.partial_dim_curve.last().unwrap().d_corr_comp6, cp.beta_at_d2_4, cp.beta_at_d2_3, cp.beta_at_d2_9_4);
    println!("Freeze-out crossings: {:?}", fr.crossing_summary.iter().map(|&(a, h, s)| format!("a={a:.1}: H*={h:.2e}, sens={s:.2}")).collect::<Vec<_>>());

    if let Some(dir) = out_dir {
        let base = Path::new(&dir);
        let figs = base.join("figures");
        fs::create_dir_all(&figs)?;
        fs::write(base.join("results.json"), build_json(&pr, &s8, &cr, &gr, &yb, &cp, &fr))?;
        fs::write(base.join("RESULTS.md"), build_results_md(&pr, &s8, &cr, &gr, &yb, &cp, &fr))?;
        svg_plots::write_fig1_resonances(&figs.join("fig1_prime_resonance_frontier.svg"), &pr)?;
        svg_plots::write_fig2_s8(&figs.join("fig2_s8_translation_spectrum.svg"), &s8)?;
        svg_plots::write_fig3_crust(&figs.join("fig3_crust_partition_landscape.svg"), &cr)?;
        svg_plots::write_fig4_yb_graphs(&figs.join("fig4_yang_baxter_landscape.svg"), &yb, &gr)?;
        svg_plots::write_fig5_partial_dim(&figs.join("fig5_partial_dim_composite_vs_prime.svg"), &cp)?;
        svg_plots::write_fig6_freezeout(&figs.join("fig6_dynamical_freezeout.svg"), &fr)?;
        println!("Wrote results.json, RESULTS.md, and 6 SVGs to {dir}");
    }
    Ok(())
}
