//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::bost_connes_zeta::BostConnesResult;
use crate::disjoint_mixture_beats::DisjointMixturesResult;
use crate::holder_purification::HolderPurificationResult;
use crate::microcanonical_bc::MicroBcResult;
use crate::mixture_dephasing::MixtureDephasingResult;
use crate::record_axis_spectrum::RecordAxisResult;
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

pub fn render_fig1_dephasing(res: &MixtureDephasingResult) -> String {
    let mut s = svg_header(
        "Parseval Dephasing of Multi-Prime Mixtures",
        &format!(
            "T_max = {:.0}, {} samples  |  max |empirical - sum w_p^2| = {:.4}  |  k>=2 uniform <= 0.50",
            res.t_max, res.n_samples, res.max_abs_err
        ),
    );
    let px0 = 78.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let ks = [1.0, 2.0, 3.0, 5.0, 8.0, 12.0];
    let sx = |k: f64| px0 + ((k - 0.5) / 12.0) * pw;
    let sy = |v: f64| py0 + ph - (v / 1.08) * ph;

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
    for &kv in &ks {
        let gx = sx(kv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">k={:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 18.0, MUTED, kv
        ));
    }
    // 1/2 ceiling marker for k >= 2 uniform
    let yh = sy(0.5);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"5,4\" stroke-width=\"1.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">k>=2 uniform floor (0.50)</text>\n",
        px0, yh, px0 + pw, yh, CRIMSON, px0 + pw - 154.0, yh - 6.0, CRIMSON
    ));

    let uni: Vec<_> = res.rows.iter().filter(|r| r.family == "uniform").collect();
    let skew: Vec<_> = res.rows.iter().filter(|r| r.family == "skewed").collect();
    let line_of = |rows: &[&crate::mixture_dephasing::DephasingRow], f: fn(&crate::mixture_dephasing::DephasingRow) -> f64| {
        rows.iter()
            .enumerate()
            .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(r.k as f64), sy(f(r))))
            .collect::<Vec<_>>()
            .join(" ")
    };

    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,4\"/>\n",
        line_of(&uni, |r| r.theory_purity), ACCENT,
        line_of(&skew, |r| r.theory_purity), TEAL
    ));
    for r in &uni {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx(r.k as f64), sy(r.empirical_mean), ACCENT
        ));
    }
    for r in &skew {
        s.push_str(&format!(
            "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"8\" height=\"8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx(r.k as f64) - 4.0, sy(r.empirical_mean) - 4.0, TEAL
        ));
    }

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"230\" height=\"66\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.2\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Uniform mixture (theory 1/k)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"8\" height=\"8\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Skewed mixture (r=0.55 geom.)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Exact Parseval sum w_p^2</text>\n",
        px0 + pw - 244.0, py0 + 14.0, PAPER, GRID,
        px0 + pw - 228.0, py0 + 30.0, ACCENT, px0 + pw - 216.0, py0 + 34.0, INK,
        px0 + pw - 232.0, py0 + 44.0, TEAL, px0 + pw - 216.0, py0 + 52.0, INK,
        px0 + pw - 236.0, py0 + 66.0, px0 + pw - 220.0, py0 + 66.0, MUTED, px0 + pw - 216.0, py0 + 70.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Number of mixed prime modes k</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Time-averaged coherence &lt;|mix(t)|^2&gt;</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (mixture_dephasing.rs)  |  Matches PrimeHolderRigidity.lean theorems 1-3</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig2_purification(res: &HolderPurificationResult) -> String {
    let mut s = svg_header(
        "Competitive Holder Purification Under Coherence Selection",
        &format!(
            "{} holders across {} prime modes  |  eta=0.0 locks {:.0}% pure  |  eta=0.40 locks {:.0}% pure",
            res.n_holders,
            res.n_modes,
            res.curves[0].final_locked_frac * 100.0,
            res.curves.last().unwrap().final_locked_frac * 100.0
        ),
    );
    let px0 = 78.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |step: usize| px0 + ((step as f64) / (res.n_steps as f64)) * pw;
    let sy = |p: f64| py0 + ph - (p / 1.06) * ph;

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
    for st in [0usize, 40, 80, 120, 160] {
        let gx = sx(st);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 18.0, MUTED, st
        ));
    }

    let colors = [ACCENT, TEAL, WARM, CRIMSON];
    for (i, c) in res.curves.iter().enumerate() {
        let path: String = c
            .purity_trace
            .iter()
            .enumerate()
            .map(|(st, &p)| format!("{}{:.1},{:.1}", if st == 0 { "M" } else { "L" }, sx(st), sy(p)))
            .collect::<Vec<_>>()
            .join(" ");
        s.push_str(&format!(
            "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n",
            path, colors[i % colors.len()]
        ));
    }

    // Legend top-left (completely clear of all four trajectories)
    let lx = px0 + 14.0;
    let ly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"214\" height=\"86\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n",
        lx, ly, PAPER, GRID
    ));
    for (i, c) in res.curves.iter().enumerate() {
        let ry = ly + 19.0 + (i as f64) * 18.0;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">eta={:.2}  (locked {:.0}%, P={:.2})</text>\n",
            lx + 10.0, ry - 4.0, lx + 28.0, ry - 4.0, colors[i % colors.len()],
            lx + 34.0, ry, INK, c.noise_eta, c.final_locked_frac * 100.0, c.final_mean_purity
        ));
    }

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Replicator step (dt = 0.25)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Mean holder purity &lt;sum w_p^2&gt;</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (holder_purification.rs)  |  Pure single-prime lock breaks under mixing noise</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig3_axis_spectrum(res: &RecordAxisResult) -> String {
    let mut s = svg_header(
        "Record-Axis Rigidity: Prime Independence vs. Composite Collapse",
        &format!(
            "{} phase samples per dimension m in [2, 6]  |  primes keep lambda_min/lambda_max > 0.97; composites collapse for m>=3",
            res.n_samples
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

    let slot = pw / (res.rows.len() as f64);
    let bw = slot * 0.28;
    for (i, r) in res.rows.iter().enumerate() {
        let cx = px0 + ((i as f64) + 0.5) * slot;
        let hp = (r.prime_cond_ratio / 1.12) * ph;
        let hc = (r.comp_cond_ratio / 1.12) * ph;
        s.push_str(&format!(
            "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.3}</text>\n\
             <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.3}</text>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">m = {}</text>\n",
            cx - bw - 3.0, py0 + ph - hp, bw, hp.max(2.0), ACCENT,
            cx - bw * 0.5 - 3.0, py0 + ph - hp - 6.0, INK, r.prime_cond_ratio,
            cx + 3.0, py0 + ph - hc, bw, hc.max(2.0), CRIMSON,
            cx + bw * 0.5 + 3.0, py0 + ph - hc - 6.0, INK, r.comp_cond_ratio,
            cx, py0 + ph + 18.0, MUTED, r.m
        ));
    }

    // Horizontal legend strip cleanly above the bars
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"81\" font-size=\"11\" fill=\"{}\">Independent prime generators</text>\n\
         <rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"81\" font-size=\"11\" fill=\"{}\">Last axis replaced by composite (theta_0 + theta_1)</text>\n",
        px0, ACCENT, px0 + 18.0, INK,
        px0 + 218.0, CRIMSON, px0 + 236.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Condition ratio lambda_min / lambda_max</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (record_axis_spectrum.rs)  |  Matches PrimeHolderRigidity.lean theorem 4</text>\n</svg>\n",
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig4_bost_connes(res: &BostConnesResult) -> String {
    let mut s = svg_header(
        "Bost-Connes Prime Partition Function & Phase Freezing (beta -> 1+)",
        &format!(
            "First {} primes (2..{})  |  U_1000(1.05)/U_1000(2.0) = {:.1}x  |  f_top3(3.0) = {:.1}% vs f_top3(1.05) = {:.1}%",
            res.n_total_primes,
            res.max_prime,
            res.u_ratio_105_to_200,
            res.f_top3_at_300 * 100.0,
            res.f_top3_at_105 * 100.0
        ),
    );

    // Two clean side-by-side panels inside 900 x 520
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 68.0;
    let lw = 352.0;
    let rx0 = 508.0;
    let rw = 352.0;
    let beta_min = 0.96_f64;
    let beta_max = 4.08_f64;
    let sx_l = |b: f64| lx0 + ((b - beta_min) / (beta_max - beta_min)) * lw;
    let sx_r = |b: f64| rx0 + ((b - beta_min) / (beta_max - beta_min)) * rw;

    // --- Left panel: ln Z_N(beta) across truncations N = 10, 50, 200, 1000 ---
    let max_lnz = res
        .rows
        .iter()
        .flat_map(|r| r.stats.iter().map(|st| st.ln_z))
        .fold(1.0_f64, f64::max)
        * 1.08;
    let sy_l = |v: f64| py0 + ph - (v / max_lnz) * ph;

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. Truncated log partition function ln Z_N(beta)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    let ystep = if max_lnz > 2.5 { 0.5 } else { 0.4 };
    let mut yv = 0.0_f64;
    while yv <= max_lnz + 1e-9 {
        let gy = sy_l(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.1}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, yv
        ));
        yv += ystep;
    }
    for bv in [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0] {
        let gx = sx_l(bv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.1}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, bv
        ));
    }
    // Critical pole line beta = 1.0
    let xc_l = sx_l(1.0);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"4,4\" stroke-width=\"1.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9\" fill=\"{}\">beta=1 pole</text>\n",
        xc_l, py0, xc_l, py0 + ph, CRIMSON, xc_l + 4.0, py0 + 13.0, CRIMSON
    ));

    let colors_n = [MUTED, TEAL, WARM, ACCENT];
    for (ti, &n_p) in res.truncations.iter().enumerate() {
        let path: String = res
            .rows
            .iter()
            .enumerate()
            .map(|(ri, r)| {
                format!(
                    "{}{:.1},{:.1}",
                    if ri == 0 { "M" } else { "L" },
                    sx_l(r.beta),
                    sy_l(r.stats[ti].ln_z)
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        s.push_str(&format!(
            "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.3\"/>\n",
            path, colors_n[ti]
        ));
        for r in &res.rows {
            s.push_str(&format!(
                "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"2.8\" fill=\"{}\"/>\n",
                sx_l(r.beta), sy_l(r.stats[ti].ln_z), colors_n[ti]
            ));
        }
        // Horizontal legend strip above panel A
        let leg_x = lx0 + (ti as f64) * 86.0;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.3\"/>\n\
             <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">N={}</text>\n",
            leg_x, leg_x + 15.0, colors_n[ti], leg_x + 20.0, INK, n_p
        ));
    }

    // --- Right panel: f_top3(beta) & normalized U_1000(beta) ---
    let sy_r = |v: f64| py0 + ph - (v / 1.06) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. Low-D freezing: f_top3(beta) vs. U_1000/U_max</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for yv_r in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = sy_r(yv_r);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, yv_r
        ));
    }
    for bv in [1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0] {
        let gx = sx_r(bv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.1}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, bv
        ));
    }
    let xc_r = sx_r(1.0);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"4,4\" stroke-width=\"1.4\"/>\n",
        xc_r, py0, xc_r, py0 + ph, CRIMSON
    ));

    let path_f: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.beta), sy_r(r.f_top3)))
        .collect::<Vec<_>>()
        .join(" ");
    let path_u: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.beta), sy_r(r.u_norm_1000)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n",
        path_f, ACCENT, path_u, WARM
    ));
    for r in &res.rows {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.2\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"0.8\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.0\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"0.8\"/>\n",
            sx_r(r.beta), sy_r(r.f_top3), ACCENT,
            sx_r(r.beta), sy_r(r.u_norm_1000), WARM
        ));
    }
    // Horizontal legend strip above panel B
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">f_top3 = U_{{2,3,5}} / U_1000</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">U_1000(beta) / U_1000(1.05)</text>\n",
        rx0, rx0 + 16.0, ACCENT, rx0 + 21.0, INK,
        rx0 + 178.0, rx0 + 194.0, WARM, rx0 + 199.0, INK
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Inverse temperature beta</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Inverse temperature beta</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">ln Z_N(beta)</text>\n\
         <text x=\"468\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,468,{:.1})\">Dimensionless fraction</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (bost_connes_zeta.rs)  |  Matches BostConnesPhase.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}

pub fn render_fig5_disjoint_mixtures(res: &DisjointMixturesResult) -> String {
    let c0 = &res.cases[0];
    let c1 = &res.cases[1];
    let mut s = svg_header(
        "Disjoint-Support Prime Mixtures: Coherent Gap vs. Attenuated Crossings",
        &format!(
            "200k samples, t in [5, {:.0}]  |  pair_2 mean |S_A| at delta<0.08: {:.3}  |  min delta at |S_A|>0.99: {:.3}",
            c0.t_max, c0.mean_modulus_at_near_triple, c0.min_delta_at_coherent_peak
        ),
    );

    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 68.0;
    let lw = 352.0;
    let rx0 = 516.0;
    let rw = 344.0;

    // --- Panel A: (delta(t), |S_A(t)|) envelope for pair_2 & forbidden corner ---
    let d_max = 3.2_f64;
    let sx_l = |d: f64| lx0 + (d.clamp(0.0, d_max) / d_max) * lw;
    let sy_l = |m: f64| py0 + ph - (m.clamp(0.0, 1.06) / 1.06) * ph;

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. pair_2 ({{2,5}}, {{3,7}}, {{11,13}}): delta vs. |S_A|</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = sy_l(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, yv
        ));
    }
    for dv in [0.0, 0.8, 1.6, 2.4, 3.2] {
        let gx = sx_l(dv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.1}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, dv
        ));
    }
    // Highlight forbidden coherent-triple corner (delta < 0.08, |S_A| > 0.99)
    s.push_str(&format!(
        "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"11\" fill=\"{}\" fill-opacity=\"0.16\" stroke=\"{}\" stroke-dasharray=\"3,2\"/>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"136\" height=\"16\" rx=\"3\" fill=\"#ffffff\" fill-opacity=\"0.92\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.2\" font-weight=\"600\" fill=\"{}\">Forbidden (no coherent triple)</text>\n",
        sx_l(0.0), sy_l(1.0), CRIMSON, CRIMSON,
        sx_l(0.14), sy_l(1.0) - 8.0,
        sx_l(0.18), sy_l(1.0) + 3.0, CRIMSON
    ));
    for &(d, m) in &c0.envelope_points {
        let col = if d < 0.08 { WARM } else { ACCENT };
        let op = if d < 0.08 { "0.85" } else { "0.42" };
        let rad = if d < 0.08 { "2.8" } else { "2.1" };
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"{}\" fill=\"{}\" fill-opacity=\"{}\"/>\n",
            sx_l(d), sy_l(m), rad, col, op
        ));
    }
    s.push_str(&format!(
        "<circle cx=\"{:.1}\" cy=\"101\" r=\"3.2\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">Sampled t</text>\n\
         <circle cx=\"{:.1}\" cy=\"101\" r=\"3.2\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">Attenuated hit (delta&lt;0.08)</text>\n",
        lx0 + 6.0, ACCENT, lx0 + 13.0, INK,
        lx0 + 96.0, WARM, lx0 + 103.0, INK
    ));

    // --- Panel B: Parseval separation <|S_A - S_B|^2> + max |S_A| at near-triple ---
    let sy_r = |v: f64| py0 + ph - (v / 1.15) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. Parseval Separation &amp; Near-Triple Modulus</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = sy_r(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, yv
        ));
    }
    let cases = [c0, c1];
    let slot = rw / 2.0;
    let bw = 34.0;
    for (i, c) in cases.iter().enumerate() {
        let cx = rx0 + ((i as f64) + 0.5) * slot;
        let bars = [
            (c.theory_sep_sq, MUTED, -1.55),
            (c.empirical_sep_sq, ACCENT, -0.50),
            (c.mean_modulus_at_near_triple, WARM, 0.55),
        ];
        for (val, col, shift) in bars {
            let bx = cx + shift * bw;
            let bh = (val / 1.15) * ph;
            s.push_str(&format!(
                "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
                 <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9\" text-anchor=\"middle\" fill=\"{}\">{:.3}</text>\n",
                bx, py0 + ph - bh, bw, bh.max(2.0), col,
                bx + bw * 0.5, py0 + ph - bh - 5.0, INK, val
            ));
        }
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            cx, py0 + ph + 16.0, MUTED, c.label
        ));
    }
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"96\" width=\"10\" height=\"8\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"104\" font-size=\"9.2\" fill=\"{}\">Theory P_A+P_B</text>\n\
         <rect x=\"{:.1}\" y=\"96\" width=\"10\" height=\"8\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"104\" font-size=\"9.2\" fill=\"{}\">Empirical sep^2</text>\n\
         <rect x=\"{:.1}\" y=\"96\" width=\"10\" height=\"8\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"104\" font-size=\"9.2\" fill=\"{}\">mean |S_A| (hit)</text>\n",
        rx0, MUTED, rx0 + 14.0, INK,
        rx0 + 114.0, ACCENT, rx0 + 128.0, INK,
        rx0 + 224.0, WARM, rx0 + 238.0, INK
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Triple mismatch delta = |S_A-S_B| + |S_B-S_C|</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Disjoint holder family</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Mixture modulus |S_A(t)|</text>\n\
         <text x=\"476\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,476,{:.1})\">Value</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (disjoint_mixture_beats.rs)  |  Matches DisjointMixtureRigidity.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}

pub fn render_fig6_microcanonical_bc(res: &MicroBcResult) -> String {
    let hot = &res.rows[0];
    let cold = res.rows.iter().find(|r| (r.energy_e - 0.08).abs() < 1e-9).unwrap();
    let mut s = svg_header(
        "Microcanonical Bost-Connes: Self-Tuned beta*(E) & Active Dimension",
        &format!(
            "First {} primes (2..{})  |  E=6.5: beta*={:.3}, D_eff={:.1}  |  E=0.08: beta*={:.2}, D_eff={:.2} (f_top3={:.1}%)",
            res.n_primes, res.max_prime, hot.beta_star, hot.d_eff_active,
            cold.beta_star, cold.d_eff_active, cold.f_top3 * 100.0
        ),
    );
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 68.0;
    let lw = 352.0;
    let rx0 = 516.0;
    let rw = 344.0;

    let emin = 0.04_f64.log10();
    let emax = 6.5_f64.log10();
    let sx_l = |e: f64| lx0 + ((e.log10() - emin) / (emax - emin)) * lw;
    let sx_r = |e: f64| rx0 + ((e.log10() - emin) / (emax - emin)) * rw;

    // Panel A: Self-tuned beta*(E) vs log10(E)
    let bmax = res.rows.iter().map(|r| r.beta_star).fold(4.0_f64, f64::max) * 1.12;
    let sy_l = |b: f64| py0 + ph - (b / bmax) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. Self-tuned inverse temperature beta*(E)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.1}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, f * bmax
        ));
    }
    for ev in [0.05, 0.2, 1.0, 5.0] {
        let gx = sx_l(ev);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.2}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, ev
        ));
    }
    let y1 = sy_l(1.0);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"5,4\" stroke-width=\"1.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.2\" fill=\"{}\">beta = 1 critical line</text>\n",
        lx0, y1, lx0 + lw, y1, CRIMSON, lx0 + 8.0, y1 + 12.0, CRIMSON
    ));
    let pb: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(r.energy_e), sy_l(r.beta_star)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n",
        pb, ACCENT
    ));
    for r in &res.rows {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.4\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"0.9\"/>\n",
            sx_l(r.energy_e), sy_l(r.beta_star), ACCENT
        ));
    }

    // Panel B: Active prime dimension D_eff(E) (left-ish log scale) via normalized plot
    let dmax = res.rows.iter().map(|r| r.d_eff_active).fold(10.0_f64, f64::max) * 1.10;
    let sy_r = |d: f64| py0 + ph - (d / dmax) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. Effective active prime dimension D_eff(E)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, f * dmax
        ));
    }
    for ev in [0.05, 0.2, 1.0, 5.0] {
        let gx = sx_r(ev);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.2}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, ev
        ));
    }
    let pd: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.energy_e), sy_r(r.d_eff_active)))
        .collect::<Vec<_>>()
        .join(" ");
    let pf: String = res
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.energy_e), sy_r(r.f_top3 * dmax)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"6,4\"/>\n",
        pd, TEAL, pf, WARM
    ));
    for r in &res.rows {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.3\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"0.9\"/>\n",
            sx_r(r.energy_e), sy_r(r.d_eff_active), TEAL
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">D_eff(E) = exp(H)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">f_top3(E) (scaled 0..max)</text>\n",
        rx0, rx0 + 16.0, TEAL, rx0 + 21.0, INK,
        rx0 + 126.0, rx0 + 142.0, WARM, rx0 + 147.0, INK
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Total energy budget E (log scale)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Total energy budget E (log scale)</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Inverse temperature beta*</text>\n\
         <text x=\"476\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,476,{:.1})\">Active prime dimension</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/prime-holder-rigidity (microcanonical_bc.rs)  |  Matches MicrocanonicalBostConnes.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}
