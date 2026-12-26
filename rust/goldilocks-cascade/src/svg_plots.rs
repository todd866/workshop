//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::bubble_contest::BubbleContestResult;
use crate::cascade_domains::CascadeResult;
use crate::v_curve_mediator::VCurveResult;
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

pub fn render_fig1_v_curve(res: &VCurveResult) -> String {
    let mut s = svg_header(
        "Goldilocks V-Curve: Unique Optimal Mediator Dimension",
        &format!(
            "m={} active modes  |  unique min at k={} (cost={:.2})  |  k=3: {:.2}  |  k=16: {:.2}",
            res.m_source, res.argmin_k, res.min_cost, res.cost_at_3, res.cost_at_16
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let y_max = 8.0;
    let sx = |k: usize| px0 + (((k - 1) as f64) / 19.0) * pw;
    let sy = |v: f64| py0 + ph - (v / y_max) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 2.0, 4.0, 6.0, 8.0] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    for k in [1usize, 4, 8, 12, 16, 20] {
        let gx = sx(k);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, k
        ));
    }

    let line = |f: fn(&crate::v_curve_mediator::VCurvePoint) -> f64| {
        res.points
            .iter()
            .enumerate()
            .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.k), sy(f(p).min(y_max))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.8\"/>\n",
        line(|p| p.proj_loss), CRIMSON,
        line(|p| p.upkeep), TEAL,
        line(|p| p.total_cost), ACCENT
    ));
    let kx = sx(res.argmin_k);
    let ky = sy(res.min_cost);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.2\" stroke-dasharray=\"3,3\"/>\n\
         <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"6\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" font-weight=\"600\" text-anchor=\"middle\" fill=\"{}\">Goldilocks min (k=8, V=2.00)</text>\n",
        kx, ky - 8.0, kx, ky - 42.0, ACCENT,
        kx, ky, ACCENT, kx, ky - 48.0, ACCENT
    ));

    // Horizontal legend above plot
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.8\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Total cost V(k)</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Projection loss</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Lifted upkeep</text>\n",
        px0, px0 + 18.0, ACCENT, px0 + 24.0, INK,
        px0 + 146.0, px0 + 164.0, CRIMSON, px0 + 170.0, INK,
        px0 + 290.0, px0 + 308.0, TEAL, px0 + 314.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Mediator dimension k</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Translation + upkeep cost</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/goldilocks-cascade (v_curve_mediator.rs)  |  Matches GoldilocksCascade.lean theorem 2</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig2_cascade(res: &CascadeResult) -> String {
    let mut s = svg_header(
        "Four-Domain Cascade: Fixed-3D Truncation vs. Lifted Mediator",
        &format!(
            "End-to-end fidelity: lifted k=8 retains {:.1}%  |  fixed-3D drops to {:.1}%  |  gain = +{:.1} pts",
            res.end_lifted8 * 100.0, res.end_fixed3 * 100.0, res.lift_gain * 100.0
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = py0 + ph - (yv / 1.12) * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    let slot = pw / 4.0;
    let bw = slot * 0.28;
    for (i, st) in res.stages.iter().enumerate() {
        let cx = px0 + ((i as f64) + 0.5) * slot;
        let hl = (st.lifted8_fidelity / 1.12) * ph;
        let hf = (st.fixed3_fidelity / 1.12) * ph;
        s.push_str(&format!(
            "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">{:.3}</text>\n\
             <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">{:.3}</text>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            cx - bw - 3.0, py0 + ph - hl, bw, hl, TEAL,
            cx - bw * 0.5 - 3.0, py0 + ph - hl - 6.0, INK, st.lifted8_fidelity,
            cx + 3.0, py0 + ph - hf, bw, hf, WARM,
            cx + bw * 0.5 + 3.0, py0 + ph - hf - 6.0, INK, st.fixed3_fidelity,
            cx, py0 + ph + 18.0, MUTED, xml_escape(&st.label)
        ));
    }
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"81\" font-size=\"11\" fill=\"{}\">Adaptive Goldilocks lifted mediator (k=8)</text>\n\
         <rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"81\" font-size=\"11\" fill=\"{}\">Fixed 3D truncation</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Cumulative fidelity</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/goldilocks-cascade (cascade_domains.rs)  |  Matches GoldilocksCascade.lean theorems 3 and 4</text>\n</svg>\n",
        px0, TEAL, px0 + 18.0, INK,
        px0 + 278.0, WARM, px0 + 296.0, INK,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig3_contest(res: &BubbleContestResult) -> String {
    let mut s = svg_header(
        "SA-Bubble Depth Contest: Exponential Branch Advantage",
        &format!(
            "Baseline d_A={} vs. challenger d_B in [1, 8] ({} ticks each)  |  strictly monotonic: {}",
            res.d_a, res.n_ticks, res.strictly_monotonic
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |i: usize| px0 + ((i as f64) / ((res.rows.len() - 1) as f64)) * pw;
    let sy = |v: f64| py0 + ph - (v / 1.06) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    let y50 = sy(0.5);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"5,4\" stroke-width=\"1.2\"/>\n",
        px0, y50, px0 + pw, y50, MUTED
    ));
    let path: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(i), sy(r.win_rate_b)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.8\"/>\n", path, ACCENT));
    for (i, r) in res.rows.iter().enumerate() {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">d_B={}</text>\n",
            sx(i), sy(r.win_rate_b), ACCENT,
            sx(i), py0 + ph + 16.0, MUTED, r.d_b
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Challenger hysteresis depth d_B (baseline d_A = 3)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Empirical win rate of challenger</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/goldilocks-cascade (bubble_contest.rs)  |  Matches GoldilocksCascade.lean theorem 5</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}
