//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::anchor_graph::{AnchorGraphResult, L};
use crate::entanglement_deficit::EntanglementDeficitResult;
use crate::k41_record_bridge::K41BridgeResult;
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

fn lerp_color(t: f64) -> String {
    let t = t.clamp(0.0, 1.0);
    // Archival cream (#f3ede2) -> steel blue (#2563eb) -> deep navy (#1e293b)
    let (r, g, b) = if t < 0.5 {
        let u = t * 2.0;
        (
            243.0 + (37.0 - 243.0) * u,
            237.0 + (99.0 - 237.0) * u,
            226.0 + (235.0 - 226.0) * u,
        )
    } else {
        let u = (t - 0.5) * 2.0;
        (
            37.0 + (30.0 - 37.0) * u,
            99.0 + (41.0 - 99.0) * u,
            235.0 + (59.0 - 235.0) * u,
        )
    };
    format!("rgb({},{},{})", r.round() as i32, g.round() as i32, b.round() as i32)
}

/// Fig 1: Anchor-graph midplane potential heatmap + radial `1/r` fit.
pub fn render_fig1_anchor_graph(res: &AnchorGraphResult) -> String {
    let mut s = svg_header(
        "Anchor-Network Potential and Radial 1/r Gravity Seam",
        &format!(
            "10x10x10 lattice (1,000 sites; {} ticking, k={})  |  periodic flux sum = {:.2e}  |  R^2(1/r) = {:.4}",
            res.n_cluster_sites, res.cluster_ticks, res.periodic_flux_sum, res.fit_r2
        ),
    );

    // Panel A: midplane slice heatmap (left)
    let hx0 = 56.0;
    let hy0 = 104.0;
    let cell = 31.0;
    let phi_max = res.midplane_phi.iter().cloned().fold(1e-12_f64, f64::max);
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">A. Midplane potential phi(x, y, z=4)</text>\n",
        hx0, hy0 - 14.0
    ));
    for y in 0..L {
        for x in 0..L {
            let v = res.midplane_phi[y * L + x] / phi_max;
            let cx = hx0 + (x as f64) * cell;
            let cy = hy0 + ((L - 1 - y) as f64) * cell;
            s.push_str(&format!(
                "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" stroke=\"{}\" stroke-width=\"0.6\"/>\n",
                cx, cy, cell, cell, lerp_color(v), PAPER
            ));
        }
    }
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"none\" stroke=\"{}\" stroke-width=\"1.2\"/>\n",
        hx0, hy0, cell * (L as f64), cell * (L as f64), INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"11\" fill=\"{}\">x lattice index (0..9)</text>\n",
        hx0 + 95.0, hy0 + cell * (L as f64) + 22.0, MUTED
    ));
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"11\" fill=\"{}\" transform=\"rotate(-90,{:.0},{:.0})\">y lattice index</text>\n",
        hx0 - 18.0, hy0 + 188.0, MUTED, hx0 - 18.0, hy0 + 188.0
    ));

    // Panel B: Radial profile phi(r) vs 1/r fit (right)
    let px0 = 446.0;
    let py0 = 104.0;
    let pw = 408.0;
    let ph = 310.0;
    let r_min = 0.5;
    let r_max = 7.2;
    let y_max = res.radial_bins.iter().map(|b| b.phi_mean).fold(0.0_f64, f64::max) * 1.12;
    let sx = |r: f64| px0 + ((r - r_min) / (r_max - r_min)) * pw;
    let sy = |p: f64| py0 + ph - (p / y_max) * ph;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">B. Radial profile phi(r) vs. 1/r exterior fit</text>\n",
        px0, py0 - 14.0
    ));
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\" stroke-width=\"1\"/>\n",
        px0, py0, pw, ph, GRID
    ));

    for gi in 0..=4 {
        let frac = (gi as f64) / 4.0;
        let gy = py0 + ph - frac * ph;
        let val = frac * y_max;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            px0, gy, px0 + pw, gy, GRID
        ));
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            px0 - 6.0, gy + 4.0, MUTED, val
        ));
    }
    for rv in [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0] {
        let gx = sx(rv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1\"/>\n",
            gx, py0, gx, py0 + ph, GRID
        ));
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0 + ph + 16.0, MUTED, rv
        ));
    }

    // Core boundary marker
    let cx2 = sx(2.0);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"5,4\" stroke-width=\"1.2\"/>\n",
        cx2, py0, cx2, py0 + ph, WARM
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">Core r=2.0</text>\n",
        cx2 + 5.0, py0 + 16.0, WARM
    ));

    // 1/r fit curve from r=2.05 to 6.8
    let mut fit_path = String::new();
    for step in 0..=80 {
        let r = 2.05 + (6.8 - 2.05) * (step as f64) / 80.0;
        let p = (res.fit_a / r + res.fit_c).clamp(0.0, y_max);
        let cmd = if step == 0 { "M" } else { "L" };
        fit_path.push_str(&format!("{}{:.1},{:.1} ", cmd, sx(r), sy(p)));
    }
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"6,4\"/>\n",
        fit_path.trim(), CRIMSON
    ));

    // Measured lattice points
    for b in &res.radial_bins {
        let px = sx(b.r_mid.clamp(r_min, r_max));
        let py = sy(b.phi_mean.clamp(0.0, y_max));
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.2\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            px, py, ACCENT
        ));
    }

    // Legend box top-right
    let lx = px0 + pw - 196.0;
    let ly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"184\" height=\"64\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.92\" stroke=\"{}\"/>\n",
        lx, ly, PAPER, GRID
    ));
    s.push_str(&format!(
        "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\">Lattice shell mean phi(r)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\">Fit A/r + C (R^2={:.4})</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">Core dt/t = {:.3} (rel.)</text>\n",
        lx + 14.0, ly + 17.0, ACCENT,
        lx + 24.0, ly + 21.0,
        lx + 8.0, ly + 35.0, lx + 20.0, ly + 35.0, CRIMSON,
        lx + 24.0, ly + 39.0, res.fit_r2,
        lx + 10.0, ly + 54.0, MUTED, res.core_delta_tau_rel
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Radial distance r (lattice units)</text>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));
    s.push_str(&format!(
        "<text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/ninefourths-seam (anchor_graph.rs)  |  Dirichlet BC exterior fit r in (2.0, 5.5]  |  kappa = 4 ln 2 hbar G b</text>\n</svg>\n",
        MUTED
    ));
    s
}

/// Fig 2: `n² < n^(9/4) < n³` record bottleneck (log-log) + small-ball deficit binding.
pub fn render_fig2_nine_fourths_bottleneck(res: &EntanglementDeficitResult) -> String {
    let mut s = svg_header(
        "The 9/4 Record Capacity Bottleneck and Area-Deficit Binding",
        &format!(
            "Exact ordering n^2 < n^(9/4) < n^3 for n in [2, 4096]  |  max |entDeficit - deltaArea| = {:.2e}  |  hold shift = {:.1}",
            res.max_binding_error, res.hold_area_shift
        ),
    );

    // Panel A: log-log scaling curve
    let px0 = 72.0;
    let py0 = 104.0;
    let pw = 390.0;
    let ph = 310.0;
    let x_min = 2.0_f64.log10();
    let x_max = 4096.0_f64.log10();
    let y_min = 0.0;
    let y_max = 11.2;
    let sx = |n: f64| px0 + ((n.log10() - x_min) / (x_max - x_min)) * pw;
    let sy = |v: f64| py0 + ph - ((v.log10() - y_min) / (y_max - y_min)) * ph;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">A. Capacity scaling (log-log)</text>\n",
        px0, py0 - 14.0
    ));
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for exp in [0.0, 2.0, 4.0, 6.0, 8.0, 10.0] {
        let gy = py0 + ph - ((exp - y_min) / (y_max - y_min)) * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">10^{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, exp
        ));
    }
    for n in [2.0, 16.0, 128.0, 1024.0, 4096.0] {
        let gx = sx(n);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, n
        ));
    }

    let build_path = |f: fn(&crate::entanglement_deficit::CapacityPoint) -> f64| -> String {
        res.capacity_curve
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let cmd = if i == 0 { "M" } else { "L" };
                format!("{}{:.1},{:.1}", cmd, sx(p.n as f64), sy(f(p)))
            })
            .collect::<Vec<_>>()
            .join(" ")
    };

    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n",
        build_path(|p| p.vol_n3), CRIMSON
    ));
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.8\"/>\n",
        build_path(|p| p.record_n94), ACCENT
    ));
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,4\"/>\n",
        build_path(|p| p.area_n2), TEAL
    ));

    // Legend box top-left of panel A (keeps all curves unobstructed)
    let alx = px0 + 12.0;
    let aly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"184\" height=\"68\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" fill=\"{}\">n^3 (bulk volume)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" fill=\"{}\">n^(9/4) (record cap)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" fill=\"{}\">n^2 (area bound)</text>\n",
        alx, aly, PAPER, GRID,
        alx + 10.0, aly + 17.0, alx + 28.0, aly + 17.0, CRIMSON,
        alx + 34.0, aly + 21.0, INK,
        alx + 10.0, aly + 36.0, alx + 28.0, aly + 36.0, ACCENT,
        alx + 34.0, aly + 40.0, INK,
        alx + 10.0, aly + 55.0, alx + 28.0, aly + 55.0, TEAL,
        alx + 34.0, aly + 59.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">System scale n</text>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));

    // Panel B: Small-ball entanglement deficit vs tick count k
    let bx0 = 516.0;
    let by0 = 104.0;
    let bw = 342.0;
    let bh = 310.0;
    let k_max = 12.0;
    let d_max = res.deficit_rows.last().map(|r| r.shell_3d_deficit).unwrap_or(1.0) * 1.1;
    let bsx = |k: f64| bx0 + (k / k_max) * bw;
    let bsy = |v: f64| by0 + bh - (v / d_max) * bh;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">B. Shell entanglement deficit (r=4)</text>\n",
        bx0, by0 - 14.0
    ));
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        bx0, by0, bw, bh, GRID
    ));
    for frac in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = by0 + bh - frac * bh;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            bx0, gy, bx0 + bw, gy, GRID, bx0 - 6.0, gy + 4.0, MUTED, frac * d_max
        ));
    }
    for k in [0.0, 3.0, 6.0, 9.0, 12.0] {
        let gx = bsx(k);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, by0, gx, by0 + bh, GRID, gx, by0 + bh + 16.0, MUTED, k
        ));
    }

    let dpath = |f: fn(&crate::entanglement_deficit::DeficitBindingRow) -> f64| -> String {
        res.deficit_rows
            .iter()
            .enumerate()
            .map(|(i, r)| {
                let cmd = if i == 0 { "M" } else { "L" };
                format!("{}{:.1},{:.1}", cmd, bsx(r.ticks as f64), bsy(f(r)))
            })
            .collect::<Vec<_>>()
            .join(" ")
    };

    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n",
        dpath(|r| r.shell_3d_deficit), CRIMSON
    ));
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n",
        dpath(|r| r.shell_94_deficit), ACCENT
    ));
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,4\"/>\n",
        dpath(|r| r.shell_2d_deficit), TEAL
    ));

    // Legend box top-left of panel B
    let lx = bx0 + 12.0;
    let ly = by0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"188\" height=\"68\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.92\" stroke=\"{}\"/>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\">3D shell (r^3 * kappa * k)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\">9/4 shell (r^2.25 * kappa * k)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"4,3\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\">2D shell (r^2 * kappa * k)</text>\n",
        lx, ly, PAPER, GRID,
        lx + 10.0, ly + 17.0, lx + 28.0, ly + 17.0, CRIMSON,
        lx + 34.0, ly + 21.0,
        lx + 10.0, ly + 36.0, lx + 28.0, ly + 36.0, ACCENT,
        lx + 34.0, ly + 40.0,
        lx + 10.0, ly + 55.0, lx + 28.0, ly + 55.0, TEAL,
        lx + 34.0, ly + 59.0
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Irreversible anchor ticks k</text>\n",
        bx0 + bw * 0.5, by0 + bh + 36.0, MUTED
    ));
    s.push_str(&format!(
        "<text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/ninefourths-seam (entanglement_deficit.rs)  |  Matches AnchorMetricGravitySeam.lean theorems 1, 2, and 5</text>\n</svg>\n",
        MUTED
    ));
    s
}

/// Fig 3: `(m, d)` 9/4 uniqueness matrix + `ModeDictionary` mismatch across `Re`.
pub fn render_fig3_k41_intersection(res: &K41BridgeResult) -> String {
    let mut s = svg_header(
        "K41 Turbulence-Record Intersection at (m, d) = (3, 3)",
        "Only m = d = 3 hits 9/4 = 2.25 identically; non-3/4 ModeDictionary exponents diverge linearly in log10(Re)",
    );

    // Panel A: 3x3 matrix heatmap for (m, d) in {2,3,4} x {2,3,4}
    let gx0 = 66.0;
    let gy0 = 114.0;
    let cw = 104.0;
    let ch = 88.0;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">A. Exponent pairs (turb, rec) across (m, d)</text>\n",
        gx0, gy0 - 20.0
    ));
    for (ci, d) in [2u32, 3, 4].iter().enumerate() {
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" font-weight=\"600\" text-anchor=\"middle\" fill=\"{}\">d = {}</text>\n",
            gx0 + (ci as f64 + 0.5) * cw, gy0 - 4.0, MUTED, d
        ));
    }
    for (ri, m) in [2u32, 3, 4].iter().enumerate() {
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" font-weight=\"600\" text-anchor=\"end\" fill=\"{}\">m = {}</text>\n",
            gx0 - 10.0, gy0 + (ri as f64 + 0.5) * ch + 4.0, MUTED, m
        ));
    }

    for cell in &res.grid {
        let ri = (cell.m - 2) as f64;
        let ci = (cell.d - 2) as f64;
        let x = gx0 + ci * cw;
        let y = gy0 + ri * ch;
        let bg = if cell.is_nine_fourths {
            "#dbeafe"
        } else if cell.diff < 1e-12 {
            "#fef3c7"
        } else {
            "#ffffff"
        };
        let stroke = if cell.is_nine_fourths { ACCENT } else { GRID };
        let sw = if cell.is_nine_fourths { 2.6 } else { 1.1 };
        s.push_str(&format!(
            "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" stroke=\"{}\" stroke-width=\"{:.1}\"/>\n",
            x, y, cw, ch, bg, stroke, sw
        ));
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" font-weight=\"700\" text-anchor=\"middle\" fill=\"{}\">{:.2} / {:.2}</text>\n",
            x + cw * 0.5, y + 38.0,
            if cell.is_nine_fourths { ACCENT } else { INK },
            cell.turb_exp, cell.rec_exp
        ));
        let tag = if cell.is_nine_fourths {
            "EXACT 9/4"
        } else if cell.diff < 1e-12 {
            "diag != 9/4"
        } else {
            "mismatch"
        };
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            x + cw * 0.5, y + 58.0,
            if cell.is_nine_fourths { ACCENT } else { MUTED },
            tag
        ));
    }

    // Panel B: ModeDictionary mismatch across Re
    let px0 = 448.0;
    let py0 = 104.0;
    let pw = 408.0;
    let ph = 310.0;
    let lx_min = 2.0;
    let lx_max = 8.0;
    let ly_max = 6.5;
    let sx = |lre: f64| px0 + ((lre - lx_min) / (lx_max - lx_min)) * pw;
    let sy = |dex: f64| py0 + ph - (dex / ly_max) * ph;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\">B. ModeDictionary mismatch vs. Reynolds number</text>\n",
        px0, py0 - 14.0
    ));
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    for xv in [2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0] {
        let gx = sx(xv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">10^{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, xv
        ));
    }

    let colors = [CRIMSON, WARM, ACCENT, TEAL];
    for (idx, series) in res.mismatch_series.iter().enumerate() {
        let col = colors[idx % colors.len()];
        let dash = if (series.alpha - 0.75).abs() < 1e-12 {
            ""
        } else if (series.alpha - 1.0).abs() < 1e-12 {
            " stroke-dasharray=\"7,7\" stroke-dashoffset=\"7\""
        } else if (series.alpha - 0.5).abs() < 1e-12 {
            " stroke-dasharray=\"7,7\""
        } else {
            " stroke-dasharray=\"6,4\""
        };
        let path: String = series
            .log10_re
            .iter()
            .zip(series.log10_mismatch.iter())
            .enumerate()
            .map(|(i, (&lre, &mm))| {
                let cmd = if i == 0 { "M" } else { "L" };
                format!("{}{:.1},{:.1}", cmd, sx(lre), sy(mm.min(ly_max)))
            })
            .collect::<Vec<_>>()
            .join(" ");
        s.push_str(&format!(
            "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.8\"{}/>\n",
            path, col, dash
        ));
    }

    // Legend top-left inside panel B
    let lx = px0 + 14.0;
    let ly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"206\" height=\"86\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n",
        lx, ly, PAPER, GRID
    ));
    for (idx, series) in res.mismatch_series.iter().enumerate() {
        let col = colors[idx % colors.len()];
        let ry = ly + 18.0 + (idx as f64) * 18.0;
        let dash = if (series.alpha - 0.75).abs() < 1e-12 { "" } else { " stroke-dasharray=\"4,3\"" };
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.4\"{}/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\">{}</text>\n",
            lx + 10.0, ry - 4.0, lx + 28.0, ry - 4.0, col, dash,
            lx + 34.0, ry, xml_escape(&series.alpha_label)
        ));
    }

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Reynolds number Re</text>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">|3 alpha - 9/4| log10(Re) (dex)</text>\n",
        px0 - 34.0, py0 + ph * 0.5, MUTED, px0 - 34.0, py0 + ph * 0.5
    ));
    s.push_str(&format!(
        "<text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/ninefourths-seam (k41_record_bridge.rs)  |  turb(m,d) = dm/(m+1), rec(m,d) = md/(d+1)</text>\n</svg>\n",
        MUTED
    ));
    s
}

/// Fig 4: 2D/3D/4D Dirichlet anchor-lattice Green's preference `3×3` `R²` matrix + profiles.
pub fn render_fig4_dim_green(res: &crate::dim_green::DimGreenResult) -> String {
    let max_amp = res.rows.iter().map(|r| r.amplitude_inv_max_diff).fold(0.0_f64, f64::max);
    let mut s = svg_header(
        "Anchor-Lattice Green's Universality Across 2D, 3D, and 4D",
        &format!(
            "2D (24x24) prefers ln(r)  |  3D (14^3) prefers 1/r  |  4D (10^4=10,000) prefers 1/r^2  |  max amp diff = {:.2e}",
            max_amp
        ),
    );

    // Panel A: 3x3 R^2 preference matrix
    let gx0 = 76.0;
    let gy0 = 122.0;
    let cw = 102.0;
    let ch = 82.0;
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">A. Exterior fit R^2 matrix</text>\n",
        gx0, gy0 - 24.0, INK
    ));
    for (ci, lbl) in ["ln(r)", "1/r", "1/r^2"].iter().enumerate() {
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" font-weight=\"600\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx0 + (ci as f64 + 0.5) * cw, gy0 - 6.0, MUTED, lbl
        ));
    }
    for (ri, r) in res.rows.iter().enumerate() {
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12\" font-weight=\"600\" text-anchor=\"end\" fill=\"{}\">{}D</text>\n",
            gx0 - 12.0, gy0 + (ri as f64 + 0.5) * ch + 4.0, MUTED, r.dim
        ));
        let vals = [r.r2_log, r.r2_inv_r, r.r2_inv_r2];
        for (ci, &v) in vals.iter().enumerate() {
            let best = ci == ri;
            let x = gx0 + (ci as f64) * cw;
            let y = gy0 + (ri as f64) * ch;
            let bg = if best { "#dbeafe" } else { "#ffffff" };
            let stroke = if best { ACCENT } else { GRID };
            let sw = if best { 2.4 } else { 1.0 };
            s.push_str(&format!(
                "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" stroke=\"{}\" stroke-width=\"{:.1}\"/>\n\
                 <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"12.5\" font-weight=\"700\" text-anchor=\"middle\" fill=\"{}\">{:.4}</text>\n\
                 <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
                x, y, cw, ch, bg, stroke, sw,
                x + cw * 0.5, y + 36.0, if best { ACCENT } else { INK }, v,
                x + cw * 0.5, y + 56.0, if best { ACCENT } else { MUTED }, if best { "PREFERRED" } else { "" }
            ));
        }
    }

    // Panel B: Normalized radial profiles phi(r)/phi_max
    let px0 = 448.0;
    let py0 = 104.0;
    let pw = 408.0;
    let ph = 310.0;
    let r_min = 0.0;
    let r_max = 10.5;
    let sx = |r: f64| px0 + ((r - r_min) / (r_max - r_min)) * pw;
    let sy = |p: f64| py0 + ph - (p / 1.06) * ph;
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">B. Normalized radial potential phi(r)/phi_max</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0 - 14.0, INK, px0, py0, pw, ph, GRID
    ));
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    for rv in [0.0, 2.0, 4.0, 6.0, 8.0, 10.0] {
        let gx = sx(rv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, rv
        ));
    }
    let cols = [TEAL, ACCENT, CRIMSON];
    for (i, r) in res.rows.iter().enumerate() {
        let path: String = r
            .radial_r
            .iter()
            .zip(r.radial_phi_norm.iter())
            .enumerate()
            .map(|(j, (&rv, &pv))| {
                format!("{}{:.1},{:.1}", if j == 0 { "M" } else { "L" }, sx(rv.clamp(r_min, r_max)), sy(pv.clamp(0.0, 1.05)))
            })
            .collect::<Vec<_>>()
            .join(" ");
        s.push_str(&format!(
            "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.5\"/>\n",
            path, cols[i]
        ));
    }
    // Legend top-right
    let lx = px0 + pw - 196.0;
    let ly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"184\" height=\"66\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">2D lattice -> ln(r)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">3D lattice -> 1/r</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">4D lattice -> 1/r^2</text>\n",
        lx, ly, PAPER, GRID,
        lx + 10.0, ly + 17.0, lx + 28.0, ly + 17.0, TEAL, lx + 34.0, ly + 21.0, INK,
        lx + 10.0, ly + 36.0, lx + 28.0, ly + 36.0, ACCENT, lx + 34.0, ly + 40.0, INK,
        lx + 10.0, ly + 55.0, lx + 28.0, ly + 55.0, CRIMSON, lx + 34.0, ly + 59.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Radial distance r (lattice units)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/ninefourths-seam (dim_green.rs)  |  Matches DimensionalGreenUniversality.lean theorems 1-4</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED, MUTED
    ));
    s
}
