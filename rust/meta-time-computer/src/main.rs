//! Parallel runner for `meta-time-computer` (Pass 18).

use std::fs;
use std::path::PathBuf;

use meta_time_computer::hysteresis_compiler::run_hysteresis_compiler_experiment;
use meta_time_computer::hysteresis_memory::run_hysteresis_memory_experiment;
use meta_time_computer::meta_time_dilation::run_meta_time_dilation_experiment;
use meta_time_computer::reversible_register::run_reversible_register_experiment;
use meta_time_computer::svg_plots::{
    render_fig1_reversible, render_fig2_hysteresis, render_fig3_dilation,
    render_fig4_compiler_scaling,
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
    PathBuf::from("rust/meta-time-computer")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (rev, hys, dil, cmp) = std::thread::scope(|s| {
        let h1 = s.spawn(run_reversible_register_experiment);
        let h2 = s.spawn(run_hysteresis_memory_experiment);
        let h3 = s.spawn(run_meta_time_dilation_experiment);
        let h4 = s.spawn(run_hysteresis_compiler_experiment);
        (
            h1.join().expect("rev thread"),
            h2.join().expect("hys thread"),
            h3.join().expect("dil thread"),
            h4.join().expect("cmp thread"),
        )
    });

    fs::write(fig_dir.join("fig1_reversible_fidelity_landauer.svg"), render_fig1_reversible(&rev)).expect("write fig1");
    fs::write(fig_dir.join("fig2_hysteresis_program_loops.svg"), render_fig2_hysteresis(&hys)).expect("write fig2");
    fs::write(fig_dir.join("fig3_meta_time_dilation_depth.svg"), render_fig3_dilation(&dil)).expect("write fig3");
    fs::write(fig_dir.join("fig4_hysteresis_compiler_scaling.svg"), render_fig4_compiler_scaling(&cmp)).expect("write fig4");

    let rev_json: Vec<String> = rev
        .rows
        .iter()
        .map(|r| {
            format!(
                "{{\"n_rev\":{},\"fidelity\":{:.6},\"entropy_drift\":{:.6e},\"landauer_1bit\":{:.6},\"landauer_4bit\":{:.6}}}",
                r.n_rev, r.roundtrip_fidelity, r.entropy_drift_nats, r.landauer_commit_1bit, r.landauer_commit_4bit
            )
        })
        .collect();
    let dil_json: Vec<String> = dil
        .points
        .iter()
        .map(|p| {
            format!(
                "{{\"n_rev\":{},\"f_anchor\":{:.8},\"tau_ratio\":{:.2},\"rev_ops_per_ln2\":{:.4}}}",
                p.n_rev, p.f_anchor, p.tau_ratio, p.rev_ops_per_ln2
            )
        })
        .collect();
    let cmp_d_json: Vec<String> = cmp
        .depth_rows
        .iter()
        .map(|r| {
            format!(
                "{{\"depth\":{},\"roundtrip_ok\":{},\"unique_outputs\":{},\"entropy_drift\":{:.6e},\"ops_per_ln2\":{:.4},\"distinct_perms_l4\":{}}}",
                r.depth, r.roundtrip_ok, r.unique_outputs, r.entropy_drift, r.ops_per_ln2, r.distinct_perms_l4
            )
        })
        .collect();
    let cmp_l_json: Vec<String> = cmp
        .latch_rows
        .iter()
        .map(|r| {
            format!(
                "{{\"latches\":{},\"expected\":{},\"distinct\":{},\"all_bijective\":{}}}",
                r.latches, r.expected_branches, r.distinct_perms, r.all_bijective
            )
        })
        .collect();
    let json = format!(
        "{{\n\
  \"reversible_register\": {{\"n_bits\":{},\"n_states\":{},\"max_entropy_drift\":{:.6e},\"rows\":[{}]}},\n\
  \"hysteresis_memory\": {{\"n_latches\":{},\"loop_area\":{:.6},\"hamming_path_sep\":{},\"hamming_frac\":{:.4},\"max_branches_12\":{}}},\n\
  \"meta_time_dilation\": {{\"strictly_decreasing\":{},\"points\":[{}]}},\n\
  \"hysteresis_compiler\": {{\"n_bits\":{},\"n_states\":{},\"max_entropy_drift\":{:.6e},\"depths\":[{}],\"latches\":[{}]}}\n\
}}\n",
        rev.n_bits, rev.n_states, rev.max_entropy_drift, rev_json.join(","),
        hys.n_latches, hys.loop_area, hys.hamming_path_sep, hys.hamming_frac, hys.max_branches_12,
        dil.strictly_decreasing_rate, dil_json.join(","),
        cmp.n_bits, cmp.n_states, cmp.max_entropy_drift, cmp_d_json.join(","), cmp_l_json.join(",")
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Programmable Meta-Time & Reversible Hysteresis Computer\n\n");
    md.push_str("## 1. 12-Bit (`4,096`-State) Reversible Fredkin/Toffoli Circuit\n\n");
    md.push_str(&format!("- Max Shannon entropy drift: `{:.2e}` nats\n\n", rev.max_entropy_drift));
    md.push_str("| `N_rev` | Fidelity | Entropy Drift | 1-bit `ln 2` | 4-bit `4 ln 2` |\n|---:|---:|---:|---:|---:|\n");
    for r in &rev.rows {
        md.push_str(&format!("| {} | {:.6} | {:.2e} | {:.4} | {:.4} |\n", r.n_rev, r.roundtrip_fidelity, r.entropy_drift_nats, r.landauer_commit_1bit, r.landauer_commit_4bit));
    }

    md.push_str("\n## 2. 64-Latch Coupled Hysteresis Memory\n\n");
    md.push_str(&format!("- Hysteresis loop area: **`{:.4}`**\n", hys.loop_area));
    md.push_str(&format!("- Path-history separation at `h = 0`: **`{}/{}` (`{:.1}%`)**\n", hys.hamming_path_sep, hys.n_latches, hys.hamming_frac * 100.0));
    md.push_str(&format!("- 12-latch branch capacity: **`{}`**\n", hys.max_branches_12));

    md.push_str("\n## 3. Entangled Anchor Tick Dilation\n\n");
    md.push_str("| `N_rev` | `f_anchor` | `τ / τ_0` | Ops per `ln 2` |\n|---:|---:|---:|---:|\n");
    for p in &dil.points {
        if matches!(p.n_rev, 1 | 8 | 64 | 256 | 1024) {
            md.push_str(&format!("| {} | {:.6} | {:.1} | {:.1} |\n", p.n_rev, p.f_anchor, p.tau_ratio, p.rev_ops_per_ln2));
        }
    }
    md.push_str("\n## 4. Compiled Reversible Hysteresis Gate-Depth Scaling (`4,096` States)\n\n");
    md.push_str(&format!("- Max entropy drift across all compiled programs: `{:.2e}` nats\n\n", cmp.max_entropy_drift));
    md.push_str("| Depth `d` | Roundtrip OK | Unique | Drift | Ops per `ln 2` | Distinct (`L=4`) |\n|---:|---:|---:|---:|---:|---:|\n");
    for r in &cmp.depth_rows {
        md.push_str(&format!("| {} | {}/{} | {} | {:.2e} | {:.1} | {} |\n", r.depth, r.roundtrip_ok, cmp.n_states, r.unique_outputs, r.entropy_drift, r.ops_per_ln2, r.distinct_perms_l4));
    }
    md.push_str("\n| Latches `L` | Expected `2^L` | Distinct Perms | All Bijective |\n|---:|---:|---:|---|\n");
    for r in &cmp.latch_rows {
        md.push_str(&format!("| {} | {} | {} | `{}` |\n", r.latches, r.expected_branches, r.distinct_perms, r.all_bijective));
    }
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "meta-time-computer complete: max_drift={:.2e}, loop_area={:.4}, sep={}/{}, f_anchor(1024)={:.6}, cmp_max_ops={:.1}, l8_perms={}",
        rev.max_entropy_drift, hys.loop_area, hys.hamming_path_sep, hys.n_latches,
        dil.points.last().unwrap().f_anchor,
        cmp.depth_rows.last().unwrap().ops_per_ln2,
        cmp.latch_rows.last().unwrap().distinct_perms
    );
}
