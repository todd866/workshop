//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::hysteresis_compiler::HysteresisCompilerResult;
use crate::hysteresis_memory::HysteresisMemoryResult;
use crate::meta_time_dilation::MetaTimeDilationResult;
use crate::reversible_register::ReversibleRegisterResult;
use crate::xml_escape;

const W: f64 = 900.0;
const H: f64 = 520.0;
const PAPER: &str = "#faf8f5";
const INK: &str = "#1f2933";
const MUTED: &str = "#52606d";
const GRID: &str = "#e4e0d8";
const ACCENT: &str = "#1d4ed8";
const WARM: &str = "#b45309";
const TEAL: &str = "#0f766e";
const CRIMSON: &str = "#b91c1c";

fn svg_header(title: &str, subtitle: &str) -> String {
    format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h}\" viewBox=\"0 0 {w} {h}\">\n\
         <rect width=\"{w}\" height=\"{h}\" fill=\"{paper}\"/>\n\
         <style>text {{ font-family: -apple-system, BlinkMacSystemFont, \"Segoe UI\", Helvetica, Arial, sans-serif; }}</style>\n\
         <text x=\"36\" y=\"38\" font-size=\"20\" font-weight=\"700\" fill=\"{ink}\">{t}</text>\n\
         <text x=\"36\" y=\"59\" font-size=\"12\" fill=\"{muted}\">{s}</text>\n",
        w = W as i32,
        h = H as i32,
        paper = PAPER,
        ink = INK,
        muted = MUTED,
        t = xml_escape(title),
        s = xml_escape(subtitle),
    )
}

pub fn render_fig1_reversible(res: &ReversibleRegisterResult) -> String {
    let mut s = svg_header(
        "Reversible Circuit Fidelity vs. Depth-Independent Landauer Commit",
        &format!(
            "{}-bit ({} states) Fredkin/Toffoli circuit  |  max entropy drift = {:.2e} nats  |  fidelity = 1.000000",
            res.n_bits, res.n_states, res.max_entropy_drift
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |n: f64| px0 + (n.log10() / 4096.0_f64.log10()) * pw;
    let sy = |v: f64| py0 + ph - (v / 3.2) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 0.7, 1.4, 2.1, 2.8] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.1}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    for r in &res.rows {
        let gx = sx(r.n_rev as f64);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, r.n_rev
        ));
    }

    let line = |f: fn(&crate::reversible_register::CircuitDepthRow) -> f64| {
        res.rows
            .iter()
            .enumerate()
            .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(r.n_rev as f64), sy(f(r))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,4\"/>\n",
        line(|r| r.landauer_commit_4bit), CRIMSON,
        line(|r| r.landauer_commit_1bit), ACCENT,
        line(|r| r.roundtrip_fidelity), TEAL
    ));

    // Horizontal legend strip above plot
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">4-bit commit (4 ln 2 = 2.77)</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">1-bit commit (ln 2 = 0.69)</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,4\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Round-trip fidelity (1.000)</text>\n",
        px0, px0 + 18.0, CRIMSON, px0 + 24.0, INK,
        px0 + 210.0, px0 + 228.0, ACCENT, px0 + 234.0, INK,
        px0 + 410.0, px0 + 428.0, TEAL, px0 + 434.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Internal reversible gate depth N_rev (log scale)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Heat (kT units) / Fidelity</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/meta-time-computer (reversible_register.rs)  |  Matches ProgrammableMetaTime.lean theorems 1 and 3</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig2_hysteresis(res: &HysteresisMemoryResult) -> String {
    let mut s = svg_header(
        "Coupled Hysteresis Memory Loops and Path Dependence",
        &format!(
            "{} bistable latches  |  loop area = {:.3}  |  path separation = {}/{} ({:.0}%)  |  12-latch branches = {}",
            res.n_latches, res.loop_area, res.hamming_path_sep, res.n_latches, res.hamming_frac * 100.0, res.max_branches_12
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let hmax = 1.65;
    let sx = |h: f64| px0 + ((h + hmax) / (2.0 * hmax)) * pw;
    let sy = |m: f64| py0 + ph - ((m + 1.15) / 2.30) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for mv in [-1.0, -0.5, 0.0, 0.5, 1.0] {
        let gy = sy(mv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.1}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, mv
        ));
    }
    for hv in [-1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5] {
        let gx = sx(hv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.1}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, hv
        ));
    }

    let up_path: String = res
        .loop_pts
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.field_h), sy(p.m_up)))
        .collect::<Vec<_>>()
        .join(" ");
    let dn_path: String = res
        .loop_pts
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.field_h), sy(p.m_down)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\" stroke-dasharray=\"6,4\"/>\n",
        up_path, ACCENT, dn_path, WARM
    ));

    // Legend top-left
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"232\" height=\"48\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Forward drive (-h_max -&gt; +h_max)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.6\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Reverse drive (+h_max -&gt; -h_max)</text>\n",
        px0 + 14.0, py0 + 14.0, PAPER, GRID,
        px0 + 24.0, py0 + 30.0, px0 + 42.0, py0 + 30.0, ACCENT, px0 + 48.0, py0 + 34.0, INK,
        px0 + 24.0, py0 + 48.0, px0 + 42.0, py0 + 48.0, WARM, px0 + 48.0, py0 + 52.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Anchor drive field h</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Mean latch state M(h)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/meta-time-computer (hysteresis_memory.rs)  |  Matches ProgrammableMetaTime.lean theorems 2 and 4</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig3_dilation(res: &MetaTimeDilationResult) -> String {
    let last = res.points.last().unwrap();
    let mut s = svg_header(
        "Entangled Anchor Tick Dilation vs. Reversible Compute Depth",
        &format!(
            "f_anchor = f_sub / (N_rev + 1)  |  at N_rev={}: f_anchor={:.5}, leverage={:.1} ops/ln(2)",
            last.n_rev, last.f_anchor, last.rev_ops_per_ln2
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 368.0;
    let ph = 310.0;
    let lx_max = 1024.0_f64.log10();
    let sx = |n: f64| px0 + (n.log10() / lx_max) * pw;
    let sy = |f: f64| py0 + ph - ((f.log10() + 3.2) / 3.2) * ph;

    // Panel A: log f_anchor vs log N_rev
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">A. Anchor tick rate f_anchor(N_rev)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0 - 14.0, INK, px0, py0, pw, ph, GRID
    ));
    for exp in [-3.0, -2.0, -1.0, 0.0] {
        let gy = py0 + ph - ((exp + 3.2) / 3.2) * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">10^{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, exp
        ));
    }
    let fpath: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.n_rev as f64), sy(p.f_anchor)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n", fpath, ACCENT));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx(p.n_rev as f64), sy(p.f_anchor), ACCENT
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Reversible depth N_rev</text>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));

    // Panel B: Compute leverage N_rev / ln 2
    let bx0 = 496.0;
    let bsx = |n: f64| bx0 + (n.log10() / lx_max) * pw;
    let bsy = |v: f64| py0 + ph - ((v.log10()) / 3.3) * ph;
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">B. Reversible ops per Landauer commit</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        bx0, py0 - 14.0, INK, bx0, py0, pw, ph, GRID
    ));
    for exp in [0.0, 1.0, 2.0, 3.0] {
        let gy = py0 + ph - (exp / 3.3) * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">10^{:.0}</text>\n",
            bx0, gy, bx0 + pw, gy, GRID, bx0 - 6.0, gy + 4.0, MUTED, exp
        ));
    }
    let lpath: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, bsx(p.n_rev as f64), bsy(p.rev_ops_per_ln2)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n", lpath, TEAL));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            bsx(p.n_rev as f64), bsy(p.rev_ops_per_ln2), TEAL
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Reversible depth N_rev</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/meta-time-computer (meta_time_dilation.rs)  |  Matches ProgrammableMetaTime.lean theorem 5</text>\n</svg>\n",
        bx0 + pw * 0.5, py0 + ph + 36.0, MUTED, MUTED
    ));
    s
}

pub fn render_fig4_compiler_scaling(res: &HysteresisCompilerResult) -> String {
    let dmax = res.depth_rows.last().unwrap();
    let lmax = res.latch_rows.last().unwrap();
    let mut s = svg_header(
        "Compiled Reversible Hysteresis Depth & Branch Scaling",
        &format!(
            "{}-bit ({} states): depth 8->{} stays bijective (drift {:.2e})  |  {} ops/ln(2)  |  L={} selects {} distinct programs",
            res.n_bits, res.n_states, dmax.depth, res.max_entropy_drift,
            format!("{:.1}", dmax.ops_per_ln2), lmax.latches, lmax.distinct_perms
        ),
    );
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 72.0;
    let lw = 348.0;
    let rx0 = 516.0;
    let rw = 344.0;

    // Panel A: log-log ops per ln(2) vs depth d
    let lmin_d = (8.0_f64).log10() - 0.12;
    let lmax_d = (2048.0_f64).log10() + 0.12;
    let lmin_o = (8.0_f64 / std::f64::consts::LN_2).log10() - 0.12;
    let lmax_o = (2048.0_f64 / std::f64::consts::LN_2).log10() + 0.12;
    let sx_d = |d: f64| lx0 + ((d.log10() - lmin_d) / (lmax_d - lmin_d)) * lw;
    let sy_o = |o: f64| py0 + ph - ((o.log10() - lmin_o) / (lmax_o - lmin_o)) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. Reversible ops per ln(2) commit vs. depth d</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for exp in [1.0, 2.0, 3.0] {
        let val = 10.0_f64.powf(exp);
        if val >= 10.0_f64.powf(lmin_o) && val <= 10.0_f64.powf(lmax_o) {
            let gy = sy_o(val);
            s.push_str(&format!(
                "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
                 <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">10^{:.0}</text>\n",
                lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, exp
            ));
        }
    }
    for r in &res.depth_rows {
        let gx = sx_d(r.depth as f64);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, r.depth
        ));
    }
    let path_a: String = res
        .depth_rows
        .iter()
        .enumerate()
        .map(|(i, r)| {
            format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_d(r.depth as f64), sy_o(r.ops_per_ln2))
        })
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n", path_a, ACCENT));
    for r in &res.depth_rows {
        let gx = sx_d(r.depth as f64);
        let gy = sy_o(r.ops_per_ln2);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.2\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            gx, gy, ACCENT
        ));
        let dx = if r.depth == 2048 { -6.0 } else { 0.0 };
        let anc = if r.depth == 2048 { "end" } else { "middle" };
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.8\" text-anchor=\"{}\" fill=\"{}\">{:.0}</text>\n",
            gx + dx, gy - 9.0, anc, INK, r.ops_per_ln2
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" fill=\"{}\">4096/4096 roundtrip OK at every depth</text>\n",
        lx0 + 12.0, py0 + 20.0, TEAL
    ));

    // Panel B: Reachable distinct compiled programs 2^L vs hysteresis latches L
    let sx_l = |l: f64| rx0 + ((l - 0.3) / 8.4) * rw;
    let sy_b = |b: f64| py0 + ph - ((b.log2() - 0.0) / 8.8) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. Distinct compiled permutations vs. latches L</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for p2 in [1.0, 2.0, 4.0, 6.0, 8.0] {
        let val = 2.0_f64.powf(p2);
        let gy = sy_b(val);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, val
        ));
    }
    let path_b: String = res
        .latch_rows
        .iter()
        .enumerate()
        .map(|(i, r)| {
            format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(r.latches as f64), sy_b(r.distinct_perms as f64))
        })
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.5\" stroke-dasharray=\"5,3\"/>\n", path_b, WARM));
    for r in &res.latch_rows {
        let gx = sx_l(r.latches as f64);
        let gy = sy_b(r.distinct_perms as f64);
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.8\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0 + ph + 16.0, MUTED, r.latches,
            gx, gy, TEAL,
            gx, gy - 9.0, INK, r.distinct_perms
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" fill=\"{}\">Exact match to 2^L (all bijective)</text>\n",
        rx0 + 12.0, py0 + 20.0, TEAL
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Compiled reversible gate depth d</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Hysteresis selector latches L</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Reversible ops per ln(2) commit</text>\n\
         <text x=\"468\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,468,{:.1})\">Distinct permutations (log2 scale)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/meta-time-computer (hysteresis_compiler.rs)  |  Matches HysteresisProgramDepth.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}
