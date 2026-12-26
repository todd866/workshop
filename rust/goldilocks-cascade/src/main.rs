//! Parallel runner for `goldilocks-cascade` (Pass 19).

use std::fs;
use std::path::PathBuf;

use goldilocks_cascade::bubble_contest::run_bubble_contest_experiment;
use goldilocks_cascade::cascade_domains::run_cascade_experiment;
use goldilocks_cascade::svg_plots::{render_fig1_v_curve, render_fig2_cascade, render_fig3_contest};
use goldilocks_cascade::v_curve_mediator::run_v_curve_experiment;

fn parse_out_dir() -> PathBuf {
    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out-dir" && i + 1 < args.len() {
            return PathBuf::from(&args[i + 1]);
        }
        i += 1;
    }
    PathBuf::from("rust/goldilocks-cascade")
}

fn main() {
    let out_dir = parse_out_dir();
    let fig_dir = out_dir.join("figures");
    fs::create_dir_all(&fig_dir).expect("create figures dir");

    let (vc, cas, bc) = std::thread::scope(|s| {
        let h1 = s.spawn(run_v_curve_experiment);
        let h2 = s.spawn(run_cascade_experiment);
        let h3 = s.spawn(run_bubble_contest_experiment);
        (
            h1.join().expect("v_curve thread"),
            h2.join().expect("cascade thread"),
            h3.join().expect("contest thread"),
        )
    });

    fs::write(fig_dir.join("fig1_goldilocks_v_curve.svg"), render_fig1_v_curve(&vc)).expect("write fig1");
    fs::write(fig_dir.join("fig2_four_domain_cascade.svg"), render_fig2_cascade(&cas)).expect("write fig2");
    fs::write(fig_dir.join("fig3_sa_bubble_contest.svg"), render_fig3_contest(&bc)).expect("write fig3");

    let bc_json: Vec<String> = bc
        .rows
        .iter()
        .map(|r| format!("{{\"d_b\":{},\"delta_d\":{},\"win_rate_b\":{:.4},\"branch_ratio\":{:.4}}}", r.d_b, r.delta_d, r.win_rate_b, r.branch_ratio))
        .collect();
    let json = format!(
        "{{\n\
  \"v_curve\": {{\"m_source\":{},\"argmin_k\":{},\"min_cost\":{:.4},\"cost_at_3\":{:.4},\"cost_at_16\":{:.4}}},\n\
  \"cascade\": {{\"end_fixed3\":{:.4},\"end_lifted8\":{:.4},\"lift_gain\":{:.4}}},\n\
  \"bubble_contest\": {{\"d_a\":{},\"n_ticks\":{},\"strictly_monotonic\":{},\"rows\":[{}]}}\n\
}}\n",
        vc.m_source, vc.argmin_k, vc.min_cost, vc.cost_at_3, vc.cost_at_16,
        cas.end_fixed3, cas.end_lifted8, cas.lift_gain,
        bc.d_a, bc.n_ticks, bc.strictly_monotonic, bc_json.join(",")
    );
    fs::write(out_dir.join("results.json"), json).expect("write results.json");

    let mut md = String::new();
    md.push_str("# Goldilocks Translator & 4-Domain Cascade Results\n\n");
    md.push_str(&format!("- Unique Goldilocks minimum: **`k = {}` (`V = {:.2}`)** vs `k=3` (`{:.2}`) and `k=16` (`{:.2}`)\n", vc.argmin_k, vc.min_cost, vc.cost_at_3, vc.cost_at_16));
    md.push_str(&format!("- 4-domain cascade end-to-end fidelity: lifted `k=8` **`{:.3}`** vs fixed-3D **`{:.3}`**\n", cas.end_lifted8, cas.end_fixed3));
    md.push_str(&format!("- SA-bubble contest (`d_A=3`, `2,000` ticks): strictly monotonic **`{}`**\n", bc.strictly_monotonic));
    fs::write(out_dir.join("RESULTS.md"), md).expect("write RESULTS.md");

    println!(
        "goldilocks-cascade complete: argmin_k={}, lifted={:.3} vs fixed3={:.3}, mono={}",
        vc.argmin_k, cas.end_lifted8, cas.end_fixed3, bc.strictly_monotonic
    );
}
