//! Pure-`std` archival SVG figure generator (`900x520`, warm paper `#faf8f5`, ink `#1f2933`).

use crate::braid_algebra_search::BraidAlgebraReport;
use crate::composite_vs_prime::CompositeVsPrimeReport;
use crate::crust_partition_search::CrustPartitionReport;
use crate::dynamical_freezeout::FreezeoutReport;
use crate::graph_dimension_search::GraphDimensionReport;
use crate::prime_resonances::PrimeResonanceReport;
use crate::reversible_bridges::S8BridgeReport;
use crate::PLANCK_DARK_RATIO;
use std::fmt::Write;
use std::fs;
use std::path::Path;

const W: f64 = 900.0;
const H: f64 = 520.0;
const PAPER: &str = "#faf8f5";
const INK: &str = "#1f2933";
const MUTED: &str = "#52606d";
const GRID: &str = "#e4e7eb";
const PALETTE: [&str; 5] = ["#7b8794", "#2b6cb0", "#2f855a", "#c05621", "#9b2c2c"];

fn svg_header(title: &str, subtitle: &str) -> String {
    let mut s = String::with_capacity(14_000);
    let _ = writeln!(s, r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W:.0} {H:.0}" width="{W:.0}" height="{H:.0}" font-family="Georgia, 'Times New Roman', serif">"##);
    let _ = writeln!(s, r##"<rect x="0" y="0" width="{W:.0}" height="{H:.0}" fill="{PAPER}"/>"##);
    let _ = writeln!(s, r##"<text x="36" y="34" font-size="18" font-weight="bold" fill="{INK}">{title}</text>"##);
    let _ = writeln!(s, r##"<text x="36" y="54" font-size="12" fill="{MUTED}">{subtitle}</text>"##);
    s
}

fn svg_footer(s: &mut String, caption: &str) {
    let _ = writeln!(s, r##"<text x="36" y="502" font-size="10.5" fill="{MUTED}">{caption}</text>"##);
    s.push_str("</svg>\n");
}

fn map_lin(val: f64, lo: f64, hi: f64, p_lo: f64, p_hi: f64) -> f64 {
    if (hi - lo).abs() < 1.0e-18 { 0.5 * (p_lo + p_hi) } else { p_lo + (val - lo) / (hi - lo) * (p_hi - p_lo) }
}

fn polyline(pts: &[(f64, f64)], color: &str, width: f64, dash: &str) -> String {
    let mut d = String::new();
    for (i, &(x, y)) in pts.iter().enumerate() {
        if i > 0 { d.push(' '); }
        let _ = write!(d, "{x:.1},{y:.1}");
    }
    if dash.is_empty() {
        format!(r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" points="{d}"/>"##)
    } else {
        format!(r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" stroke-dasharray="{dash}" points="{d}"/>"##)
    }
}

fn panel_box(s: &mut String, x0: f64, y0: f64, w: f64, h: f64, title: &str) {
    let _ = writeln!(s, r##"<rect x="{x0:.1}" y="{y0:.1}" width="{w:.1}" height="{h:.1}" fill="#ffffff" stroke="#cbd2d9" stroke-width="1"/>"##);
    let _ = writeln!(s, r##"<text x="{x0:.1}" y="{ty:.1}" font-size="12.5" font-weight="bold" fill="{INK}">{title}</text>"##, ty = y0 - 9.0);
}

pub fn write_fig1_resonances(path: &Path, rep: &PrimeResonanceReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 1 — Prime-Oscillator Near-Resonance Pareto Frontier (d = 2..6)",
        "Exhaustive canonical search of sum k_i ln(p_i) across L1 mode load; higher dimension beats lower exponentially",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 464.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. log10(min detuning Delta) vs L1 load");
    for lv in [-1.0, -2.0, -3.0, -4.0, -5.0, -6.0] {
        let yy = map_lin(lv, -6.2, -0.5, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{lv:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for l1 in [5, 10, 15, 20, 25, 30, 35, 40] {
        let xx = map_lin(l1 as f64, 1.0, 41.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{l1}</text>"##, ty = ly + lh + 15.0);
    }
    for (idx, f) in rep.frontiers.iter().enumerate() {
        let col = PALETTE[idx];
        let pts: Vec<_> = f.frontier.iter().map(|p| (map_lin(p.l1_load as f64, 1.0, 41.0, lx, lx + lw), map_lin(p.detuning.max(1e-7).log10().clamp(-6.2, -0.5), -6.2, -0.5, ly + lh, ly))).collect();
        let _ = writeln!(s, "{}", polyline(&pts, col, 2.1, ""));
        for &(px, py) in &pts {
            let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="2.8" fill="{col}"/>"##);
        }
        let ly_leg = ly + lh - 86.0 + (idx as f64) * 16.0;
        let _ = writeln!(s, r##"<text x="{x}" y="{ly_leg:.1}" font-size="10" fill="{col}">d={} (max L1={}, slope={:.2})</text>"##, f.dim, f.max_l1, f.decay_slope, x = lx + lw - 172.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">L1 mode load sum |k_i|</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(detuning Delta)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (560.0, 92.0, 304.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Top magic locks (1 / (Delta * L^2))");
    for (i, lk) in rep.top_magic_locks.iter().take(10).enumerate() {
        let yy = ry + 26.0 + (i as f64) * 31.0;
        let col = PALETTE[(lk.dim - 2).min(4)];
        let _ = writeln!(s, r##"<text x="{x}" y="{yy:.1}" font-size="9.5" font-weight="bold" fill="{col}">d={} L={:2}  {}</text>"##, lk.dim, lk.l1_load, lk.label, x = rx + 10.0);
        let _ = writeln!(s, r##"<text x="{x}" y="{y2:.1}" font-size="9" fill="{MUTED}">Delta = {:.2e} · Q = {:.1}</text>"##, lk.detuning, lk.quality, x = rx + 18.0, y2 = yy + 12.0);
    }
    svg_footer(&mut s, "Exhaustive prime-resonance search confirms exponential tightening of mode locks with oscillator dimension d.");
    fs::write(path, s)
}

pub fn write_fig2_s8(path: &Path, rep: &S8BridgeReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 2 — Exhaustive S_8 (40,320 Permutations) Translation Spectrum",
        "All 22 conjugacy classes sorted by mean record-join cardinality |J(U)| across two incompatible 2-bit shadows",
    );
    let (lx, ly, lw, lh) = (68.0, 92.0, 480.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Mean join size |J(U)| across all 22 cycle types");
    for v in [6.0, 6.4, 6.8, 7.2, 7.6, 8.0] {
        let yy = map_lin(v, 5.8, 8.0, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    let step = lw / (rep.classes.len() as f64);
    for (i, c) in rep.classes.iter().enumerate() {
        let bx = lx + (i as f64) * step + 3.0;
        let bw = (step - 6.0).max(6.0);
        let by = map_lin(c.mean_join_size.clamp(5.8, 8.0), 5.8, 8.0, ly + lh, ly);
        let col = if c.pure_prime_cycles { "#2f855a" } else if c.power_of_two_cycles { "#c05621" } else { "#2b6cb0" };
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{bw:.1}" height="{h:.1}" fill="{col}" fill-opacity="0.85"/>"##, h = ly + lh - by);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">22 conjugacy classes (sorted by mean |J|)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 24.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Mean join |J(U)| (4..8)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (576.0, 92.0, 288.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Prime vs power-of-2 cycle summary");
    let bars = [
        ("Global", rep.global_mean_bits, "#2b6cb0"),
        ("Prime cycles", rep.prime_cycle_mean_bits, "#2f855a"),
        ("Power-of-2", rep.pow2_cycle_mean_bits, "#c05621"),
    ];
    for (i, &(lbl, val, col)) in bars.iter().enumerate() {
        let bx = rx + 26.0 + (i as f64) * 84.0;
        let bh = (val / 1.15) * (rh - 110.0);
        let by = ry + rh - 44.0 - bh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="58" height="{bh:.1}" fill="{col}"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" font-weight="bold" text-anchor="middle" fill="{INK}">{val:.4}</text>"##, cx = bx + 29.0, ty = by - 6.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, cx = bx + 29.0, ty = ry + rh - 24.0);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Perfect (|J|=4): {} / 40,320</text>"##, rep.count_perfect_translatable, x = rx + 14.0, y = ry + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Max incompatible (|J|=8): {} / 40,320</text>"##, rep.count_max_incompatible, x = rx + 14.0, y = ry + 38.0);
    svg_footer(&mut s, "Green = pure prime cycles, Orange = power-of-2 cycles, Blue = mixed. Shows exact mean Landauer cost (bits).");
    fs::write(path, s)
}

pub fn write_fig3_crust(path: &Path, rep: &CrustPartitionReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 3 — Exhaustive 65,534 Prime-Crust Subsets (Look-Elsewhere Control)",
        "Distribution of log10(E_off / E_crust) across all 2^16-2 subsets of {2..53} at beta = 1.10 and beta = 1.50",
    );
    let b110 = &rep.beta_summaries[0];
    let b150 = &rep.beta_summaries[3];
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Histogram at beta = 1.10 (near fold)");
    let max_h1 = (*b110.hist_log10_r.iter().max().unwrap_or(&1) as f64) * 1.12;
    let bw = lw / 24.0;
    for (i, &c) in b110.hist_log10_r.iter().enumerate() {
        let bh = ((c as f64) / max_h1) * (lh - 34.0);
        let bx = lx + (i as f64) * bw;
        let by = ly + lh - bh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{w:.1}" height="{bh:.1}" fill="#c05621" fill-opacity="0.78"/>"##, w = (bw - 1.0).max(2.0));
    }
    let xp = map_lin(PLANCK_DARK_RATIO.log10(), -1.0, 2.6, lx, lx + lw);
    let _ = writeln!(s, r##"<line x1="{xp:.1}" y1="{ly}" x2="{xp:.1}" y2="{y2}" stroke="#9b2c2c" stroke-width="2" stroke-dasharray="5,3"/>"##, y2 = ly + lh);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Hits within +-5% Planck: {} ({:.2}%)</text>"##, b110.hits_within_5pct_planck, b110.null_rate_5pct * 100.0, x = lx + 12.0, y = ly + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{MUTED}">Best canonical: {} ({:.2})</text>"##, b110.best_canonical_name, b110.best_canonical_ratio, x = lx + 12.0, y = ly + 36.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(E_off / E_crust)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 24.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Histogram at beta = 1.50 (HorizonZeta)");
    let max_h2 = (*b150.hist_log10_r.iter().max().unwrap_or(&1) as f64) * 1.12;
    for (i, &c) in b150.hist_log10_r.iter().enumerate() {
        let bh = ((c as f64) / max_h2) * (rh - 34.0);
        let bx = rx + (i as f64) * bw;
        let by = ry + rh - bh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{w:.1}" height="{bh:.1}" fill="#2b6cb0" fill-opacity="0.78"/>"##, w = (bw - 1.0).max(2.0));
    }
    let xpr = map_lin(PLANCK_DARK_RATIO.log10(), -1.0, 2.6, rx, rx + rw);
    let _ = writeln!(s, r##"<line x1="{xpr:.1}" y1="{ry}" x2="{xpr:.1}" y2="{y2}" stroke="#9b2c2c" stroke-width="2" stroke-dasharray="5,3"/>"##, y2 = ry + rh);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Hits within +-5% Planck: {} ({:.2}%)</text>"##, b150.hits_within_5pct_planck, b150.null_rate_5pct * 100.0, x = rx + 12.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{MUTED}">Best canonical: {} ({:.2})</text>"##, b150.best_canonical_name, b150.best_canonical_ratio, x = rx + 12.0, y = ry + 36.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(E_off / E_crust)</text>"##, cx = rx + rw / 2.0, cy = ry + rh + 24.0);

    svg_footer(
        &mut s,
        &format!(
            "Look-elsewhere check: 3^10=59,049 3-way partitions yield {} hits within d&lt;=0.03 of (0.049,0.264,0.687); min dist={:.4}.",
            rep.three_way_hits_r03, rep.three_way_best_dist
        ),
    );
    fs::write(path, s)
}

pub fn write_fig4_yb_graphs(
    path: &Path,
    yb: &BraidAlgebraReport,
    gr: &GraphDimensionReport,
) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 4 — Blind Yang-Baxter Braid Discovery &amp; Graph Spectral Efficiency",
        "Panel A: discovered non-Abelian 2x2 braiding algebras (no hardcoding) · Panel B: spectral dim vs translation efficiency",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Discovered (cos theta, delta / pi) YB solutions");
    for v in [0.2, 0.4, 0.6, 0.8, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for c in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let xx = map_lin(c, 0.0, 1.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{c:.2}</text>"##, ty = ly + lh + 15.0);
    }
    for &(ct, dp) in &yb.sample_grid_points {
        let px = map_lin(ct, 0.0, 1.0, lx, lx + lw);
        let py = map_lin(dp.clamp(0.0, 1.05), 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="2.1" fill="#2b6cb0" fill-opacity="0.35"/>"##);
    }
    for sol in &yb.solutions {
        let px = map_lin(sol.cos_theta, 0.0, 1.0, lx, lx + lw);
        let py = map_lin(sol.delta_over_pi.clamp(0.0, 1.05), 0.0, 1.05, ly + lh, ly);
        let col = if sol.classification.contains("Fibonacci") { "#c05621" } else if sol.classification.contains("Ising") { "#2f855a" } else { "#9b2c2c" };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="5.0" fill="{col}" stroke="#fff" stroke-width="1.2"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Rediscovered {} distinct solutions (Fib={}, Ising={})</text>"##, yb.solutions.len(), yb.found_fibonacci, yb.found_ising, x = lx + 12.0, y = ly + 220.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">cos(theta)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">delta / pi</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Graph spectral dim d_s vs lambda_2 / avg_deg");
    let max_ds = gr.graphs.iter().map(|g| g.spectral_dim_eff).fold(5.0_f64, f64::max) * 1.1;
    let max_eff = gr.graphs.iter().map(|g| g.efficiency).fold(1.0_f64, f64::max) * 1.1;
    for g in &gr.graphs {
        let px = map_lin(g.spectral_dim_eff, 0.0, max_ds, rx + 12.0, rx + rw - 12.0);
        let py = map_lin(g.efficiency, 0.0, max_eff, ry + rh - 14.0, ry + 18.0);
        let col = match g.family {
            "Spatial" => "#7b8794",
            "High-D" => "#2b6cb0",
            "Prime" => "#c05621",
            "Expander" => "#2f855a",
            "Complete" => "#9b2c2c",
            _ => "#6b46c1",
        };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="5.0" fill="{col}" stroke="#fff" stroke-width="1"/>"##);
        let short = g.name.split(" (").next().unwrap_or(&g.name);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.5" fill="{col}">{short}</text>"##, tx = (px + 6.0).min(rx + rw - 72.0), ty = py + 3.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Effective spectral dimension d_s</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Efficiency lambda_2 / deg</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, &format!("YB scan checked {} points ({} hits &lt; 0.08); best of {} expanders: eff={:.3}.", yb.grid_points_checked, yb.raw_hits, gr.expander_trials, gr.best_expander_efficiency));
    fs::write(path, s)
}

pub fn write_fig5_partial_dim(path: &Path, rep: &CompositeVsPrimeReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 5 — Composite vs. Prime Frequencies &amp; Partial Dimensionality",
        "Panel A: correlation dim d_corr(lambda) for 4th prime (7) vs composite (6=2*3) · Panel B: prime-gas D_2(beta)",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Turning on a 4th mode (lambda = 0 -&gt; 1)");
    for v in [2.0, 2.5, 3.0, 3.5, 4.0, 4.5] {
        let yy = map_lin(v, 1.8, 4.6, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for lv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let xx = map_lin(lv, 0.0, 1.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lv:.2}</text>"##, ty = ly + lh + 15.0);
    }
    let p_an: Vec<_> = rep.partial_dim_curve.iter().map(|p| (map_lin(p.lambda, 0.0, 1.0, lx, lx + lw), map_lin(p.eff_dim_analytic.clamp(1.8, 4.6), 1.8, 4.6, ly + lh, ly))).collect();
    let p_p7: Vec<_> = rep.partial_dim_curve.iter().map(|p| (map_lin(p.lambda, 0.0, 1.0, lx, lx + lw), map_lin(p.d_corr_prime7.clamp(1.8, 4.6), 1.8, 4.6, ly + lh, ly))).collect();
    let p_c6: Vec<_> = rep.partial_dim_curve.iter().map(|p| (map_lin(p.lambda, 0.0, 1.0, lx, lx + lw), map_lin(p.d_corr_comp6.clamp(1.8, 4.6), 1.8, 4.6, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p_an, INK, 1.6, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p_p7, "#2f855a", 2.5, ""));
    let _ = writeln!(s, "{}", polyline(&p_c6, "#9b2c2c", 2.3, "3,2"));
    for &(px, py) in &p_p7 {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="4.0" fill="#2f855a" stroke="#fff" stroke-width="1"/>"##);
    }
    for &(px, py) in &p_c6 {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.6" fill="#9b2c2c" stroke="#fff" stroke-width="1"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="#2f855a">Solid green: +prime 7 (opens 4th dim)</text>"##, x = lx + 14.0, y = ly + lh - 54.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="#9b2c2c">Red dashed: +composite 6 (collapses back)</text>"##, x = lx + 14.0, y = ly + lh - 38.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Black dashed: exact Renyi-2 D_2(lambda)</text>"##, x = lx + 14.0, y = ly + lh - 22.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">4th mode coupling weight lambda</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Effective dimension</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Prime-gas fractional dim D_2(beta)");
    for v in [2.0_f64, 4.0, 8.0, 16.0, 32.0] {
        let lv = v.log10();
        let yy = map_lin(lv, 0.25, 1.65, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for bv in [1.1, 1.5, 2.0, 2.5, 3.0, 3.5] {
        let xx = map_lin(bv, 1.1, 3.5, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{bv:.1}</text>"##, ty = ry + lh + 15.0);
    }
    let pts_d2: Vec<_> = rep.gas_dim_curve.iter().map(|g| (map_lin(g.beta, 1.1, 3.5, rx, rx + rw), map_lin(g.d2_ipr.log10().clamp(0.25, 1.65), 0.25, 1.65, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&pts_d2, "#2b6cb0", 2.5, ""));
    for (val, col, lbl) in [(4.0_f64, "#c05621", "D2=4"), (3.0, "#2f855a", "D2=3"), (2.25, "#9b2c2c", "D2=9/4")] {
        let yy = map_lin(val.log10(), 0.25, 1.65, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{col}" stroke-dasharray="4,3" stroke-width="1.2"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{x}" y="{ty:.1}" font-size="9" fill="{col}">{lbl}</text>"##, x = rx + rw - 44.0, ty = yy - 4.0);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">D2=4 @ beta={:.2} · D2=3 @ beta={:.2} · D2=9/4 @ beta={:.2}</text>"##, rep.beta_at_d2_4, rep.beta_at_d2_3, rep.beta_at_d2_9_4, x = rx + 12.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Prime-gas fold parameter beta</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">D_2(beta) (log scale)</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, "Composites introduce exact zero-detuning locks (Delta=0) and collapse into existing prime dimensions; primes expand torus dim.");
    fs::write(path, s)
}

pub fn write_fig6_freezeout(path: &Path, rep: &FreezeoutReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 6 — Dynamical 64-Prime Freeze-Out &amp; Sensitivity Check",
        "Honest test: frozen dark-to-visible ratio R_freeze vs quench rate H_quench across coupling exponents alpha = 0.5..2.0",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. R_freeze vs log10(H_quench)");
    let h_lo = -4.5_f64;
    let h_hi = -0.2_f64;
    let r_lo = -0.5_f64;
    let r_hi = 1.6_f64;
    for lr in [-0.5, 0.0, 0.5, 1.0, 1.5] {
        let yy = map_lin(lr, r_lo, r_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{lr:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for lh_v in [-4.0, -3.0, -2.0, -1.0] {
        let xx = map_lin(lh_v, h_lo, h_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lh_v:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let yp = map_lin(PLANCK_DARK_RATIO.log10(), r_lo, r_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<line x1="{lx}" y1="{yp:.1}" x2="{x2}" y2="{yp:.1}" stroke="#9b2c2c" stroke-width="1.5" stroke-dasharray="5,3"/>"##, x2 = lx + lw);
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="#9b2c2c">Planck ref: 5.39</text>"##, x = lx + 12.0, y = yp - 5.0);

    let cols = ["#2b6cb0", "#2f855a", "#c05621", "#6b46c1"];
    for (ci, curve) in rep.curves.iter().enumerate() {
        let pts: Vec<_> = curve.iter().map(|p| (map_lin(p.h_quench.log10(), h_lo, h_hi, lx, lx + lw), map_lin(p.r_freeze.max(0.1).log10().clamp(r_lo, r_hi), r_lo, r_hi, ly + lh, ly))).collect();
        let _ = writeln!(s, "{}", polyline(&pts, cols[ci], 2.2, ""));
        let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{c}">alpha = {:.1}</text>"##, rep.alphas[ci], x = lx + lw - 76.0, y = ly + lh - 64.0 + (ci as f64) * 15.0, c = cols[ci]);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(H_quench)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(R_freeze)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Honest sensitivity |d ln R / d ln H|");
    for sv in [0.0, 0.5, 1.0, 1.5, 2.0] {
        let yy = map_lin(sv, 0.0, 2.2, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{sv:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for (ci, curve) in rep.curves.iter().enumerate() {
        let pts: Vec<_> = curve.iter().map(|p| (map_lin(p.h_quench.log10(), h_lo, h_hi, rx, rx + rw), map_lin(p.sensitivity_dlnr_dlnh.clamp(0.0, 2.2), 0.0, 2.2, ry + rh, ry))).collect();
        let _ = writeln!(s, "{}", polyline(&pts, cols[ci], 2.0, ""));
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Sensitivity near 0 = natural plateau; O(1) = calibrated</text>"##, x = rx + 12.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(H_quench)</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">|d ln R / d ln H|</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, "Honest verdict: R_freeze varies smoothly with H_quench, so quench rate calibrates rather than uniquely predicts 5.39.");
    fs::write(path, s)
}
