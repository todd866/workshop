//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::anharmonic_hartree_cut::Phi4HartreeResult;
use crate::continuum_3d_mutual::Continuum3DResult;
use crate::dim_cut_scaling::DimCutResult;
use crate::exact_phi4_ed::ExactPhi4Result;
use crate::modular_vacuum::ModularVacuumResult;
use crate::srednicki_sphere::SrednickiResult;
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

pub fn render_fig1_srednicki(res: &SrednickiResult) -> String {
    let mut s = svg_header(
        "Srednicki 3D Scalar-Field Area-Law Entanglement",
        &format!(
            "N={} radial shells, l<= {}  |  area fit c={:.3}, R^2={:.5}  |  volume fit R^2={:.5}  |  min nu={:.6}",
            res.n_shells, res.l_max, res.c_area, res.r2_area, res.r2_vol, res.min_symplectic_eig
        ),
    );

    // Panel A: S(R) vs Area & Volume fits
    let px0 = 66.0;
    let py0 = 104.0;
    let pw = 396.0;
    let ph = 310.0;
    let x_min = 1.0;
    let x_max = 17.0;
    let y_max = res.points.iter().map(|p| p.entropy).fold(0.0_f64, f64::max) * 1.14;
    let sx = |r: f64| px0 + ((r - x_min) / (x_max - x_min)) * pw;
    let sy = |v: f64| py0 + ph - (v / y_max) * ph;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">A. Entropy S(R) vs. area and volume fits</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0 - 14.0, INK, px0, py0, pw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, f * y_max
        ));
    }
    for rv in [2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0] {
        let gx = sx(rv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, rv
        ));
    }

    let area_path: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.radius as f64), sy(p.area_fit.clamp(0.0, y_max))))
        .collect::<Vec<_>>()
        .join(" ");
    let vol_path: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.radius as f64), sy(p.vol_fit.clamp(0.0, y_max))))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"6,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n",
        vol_path, CRIMSON, area_path, ACCENT
    ));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.3\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx(p.radius as f64), sy(p.entropy), ACCENT
        ));
    }
    let lx = px0 + 12.0;
    let ly = py0 + 14.0;
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"198\" height=\"66\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Measured S(R)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Area R^2 fit (R^2={:.4})</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Volume R^3 fit (R^2={:.4})</text>\n",
        lx, ly, PAPER, GRID,
        lx + 15.0, ly + 16.0, ACCENT, lx + 26.0, ly + 20.0, INK,
        lx + 8.0, ly + 35.0, lx + 22.0, ly + 35.0, ACCENT, lx + 26.0, ly + 39.0, INK, res.r2_area,
        lx + 8.0, ly + 53.0, lx + 22.0, ly + 53.0, CRIMSON, lx + 26.0, ly + 57.0, INK, res.r2_vol
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Cut radius R (shells)</text>\n",
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));

    // Panel B: Partial-wave convergence (2l+1) S_l at R=10
    let bx0 = 516.0;
    let by0 = 104.0;
    let bw = 342.0;
    let bh = 310.0;
    let l_max_plot = 60.0;
    let p_max = res.partial_wave_tail_r10.iter().map(|&(_, v)| v).fold(1e-6_f64, f64::max) * 1.15;
    let bsx = |l: f64| bx0 + (l / l_max_plot) * bw;
    let bsy = |v: f64| by0 + bh - (v / p_max) * bh;
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">B. Partial-wave contribution at R=10</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        bx0, by0 - 14.0, INK, bx0, by0, bw, bh, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = by0 + bh - f * bh;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            bx0, gy, bx0 + bw, gy, GRID, bx0 - 6.0, gy + 4.0, MUTED, f * p_max
        ));
    }
    for lv in [0.0, 15.0, 30.0, 45.0, 60.0] {
        let gx = bsx(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, by0, gx, by0 + bh, GRID, gx, by0 + bh + 16.0, MUTED, lv
        ));
    }
    let lpath: String = res
        .partial_wave_tail_r10
        .iter()
        .enumerate()
        .map(|(i, &(l, v))| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, bsx(l as f64), bsy(v)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Angular momentum l</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (srednicki_sphere.rs)  |  Matches FieldCutAreaBound.lean theorems 1 and 2</text>\n</svg>\n",
        lpath, TEAL, bx0 + bw * 0.5, by0 + bh + 36.0, MUTED, MUTED
    ));
    s
}

pub fn render_fig2_vacuum(res: &ModularVacuumResult) -> String {
    let mut s = svg_header(
        "Vacuum Minimizes Entropy Room Under the Area Cap",
        &format!(
            "1D coupled chain (N={}, cut={})  |  vacuum D(rho||rho_vac) = {:.2e}  |  all excitations strictly positive: {}",
            res.n_sites, res.cut, res.vac_rel_entropy, res.all_non_vac_positive
        ),
    );

    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let max_d = res.probes.iter().map(|p| p.rel_entropy).fold(0.1_f64, f64::max) * 1.15;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, f * max_d
        ));
    }

    let n = res.probes.len() as f64;
    let slot = pw / n;
    let bar_w = slot * 0.62;
    for (i, p) in res.probes.iter().enumerate() {
        let cx = px0 + ((i as f64) + 0.5) * slot;
        let bh = (p.rel_entropy / max_d) * ph;
        let col = match p.family.as_str() {
            "vacuum" => ACCENT,
            "thermal" => WARM,
            _ => TEAL,
        };
        let val_lbl = if p.rel_entropy > 0.0 && p.rel_entropy < 0.05 {
            format!("{:.3}", p.rel_entropy)
        } else {
            format!("{:.2}", p.rel_entropy)
        };
        s.push_str(&format!(
            "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"{}\" rx=\"2\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            cx - bar_w * 0.5, py0 + ph - bh, bar_w, bh.max(2.0), col,
            cx, (py0 + ph - bh - 6.0).max(py0 + 12.0), INK, val_lbl
        ));
        let lbl = match p.family.as_str() {
            "vacuum" => "vac".to_string(),
            "thermal" => format!("T={:.1}", p.param),
            _ => format!("s={:.2}", p.param),
        };
        s.push_str(&format!(
            "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            cx, py0 + ph + 18.0, MUTED, lbl
        ));
    }

    // Legend top-left
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"210\" height=\"66\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Vacuum (D = 0 minimum)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Thermal excitation (T)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"12\" height=\"10\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Local squeezed kick (s)</text>\n",
        px0 + 14.0, py0 + 14.0, PAPER, GRID,
        px0 + 24.0, py0 + 24.0, ACCENT, px0 + 42.0, py0 + 33.0, INK,
        px0 + 24.0, py0 + 42.0, WARM, px0 + 42.0, py0 + 51.0, INK,
        px0 + 24.0, py0 + 60.0, TEAL, px0 + 42.0, py0 + 69.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Relative entropy D(rho || rho_vac) = dK - dS</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (modular_vacuum.rs)  |  Matches FieldCutAreaBound.lean theorems 3 and 4</text>\n</svg>\n",
        px0 - 46.0, py0 + ph * 0.5, MUTED, px0 - 46.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig3_dim_cut(res: &DimCutResult, sred: &SrednickiResult) -> String {
    let mut s = svg_header(
        "Dimensional Cut Scaling: 1D Log Law vs. 3D Area Law",
        &format!(
            "1D open chain (N={}, c_eff={:.3}, R^2={:.5}) vs. 3D radial sphere (R^2={:.5})",
            res.n_sites, res.c_eff, res.r2_log, sred.r2_area
        ),
    );

    // Panel A: 1D Cardy–Calabrese
    let px0 = 72.0;
    let py0 = 104.0;
    let pw = 390.0;
    let ph = 310.0;
    let xmin = res.points.iter().map(|p| p.chord_ln).fold(f64::INFINITY, f64::min) - 0.15;
    let xmax = res.points.iter().map(|p| p.chord_ln).fold(f64::NEG_INFINITY, f64::max) + 0.15;
    let ymin = res.points.iter().map(|p| p.entropy_1d).fold(f64::INFINITY, f64::min) - 0.08;
    let ymax = res.points.iter().map(|p| p.entropy_1d).fold(f64::NEG_INFINITY, f64::max) + 0.10;
    let sx = |x: f64| px0 + ((x - xmin) / (xmax - xmin)) * pw;
    let sy = |y: f64| py0 + ph - ((y - ymin) / (ymax - ymin)) * ph;

    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">A. 1D critical chain: S(L) vs. ln(chord)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0 - 14.0, INK, px0, py0, pw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        let yv = ymin + f * (ymax - ymin);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    let fpath: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.chord_ln), sy(p.fit_1d)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,4\"/>\n",
        fpath, CRIMSON
    ));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.2\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx(p.chord_ln), sy(p.entropy_1d), TEAL
        ));
    }
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"186\" height=\"46\" rx=\"4\" fill=\"{}\" fill-opacity=\"0.94\" stroke=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">Slope = c_eff/6 = {:.4}</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" fill=\"{}\">c_eff = {:.3} (CFT c=1)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">ln((2N/pi) sin(pi L / N))</text>\n",
        px0 + 12.0, py0 + 14.0, PAPER, GRID,
        px0 + 22.0, py0 + 32.0, INK, res.slope_chord,
        px0 + 22.0, py0 + 49.0, INK, res.c_eff,
        px0 + pw * 0.5, py0 + ph + 36.0, MUTED
    ));

    // Panel B: 3D S(R)/R^2 plateau vs R
    let bx0 = 516.0;
    let by0 = 104.0;
    let bw = 342.0;
    let bh = 310.0;
    let rmin = 1.0;
    let rmax = 17.0;
    let ymax_b = sred.points.iter().map(|p| p.s_over_r2).fold(0.0_f64, f64::max) * 1.25;
    let bsx = |r: f64| bx0 + ((r - rmin) / (rmax - rmin)) * bw;
    let bsy = |v: f64| by0 + bh - (v / ymax_b) * bh;
    s.push_str(&format!(
        "<text x=\"{:.0}\" y=\"{:.0}\" font-size=\"13\" font-weight=\"600\" fill=\"{}\">B. 3D sphere: S(R) / R^2 plateau</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        bx0, by0 - 14.0, INK, bx0, by0, bw, bh, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = by0 + bh - f * bh;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            bx0, gy, bx0 + bw, gy, GRID, bx0 - 6.0, gy + 4.0, MUTED, f * ymax_b
        ));
    }
    let yref = bsy(sred.c_area);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-width=\"1.8\" stroke-dasharray=\"6,4\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">area coeff c={:.3}</text>\n",
        bx0, yref, bx0 + bw, yref, WARM, bx0 + 12.0, yref + 15.0, WARM, sred.c_area
    ));
    let bpath: String = sred
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, bsx(p.radius as f64), bsy(p.s_over_r2)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!("<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n", bpath, ACCENT));
    for p in &sred.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.0\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            bsx(p.radius as f64), bsy(p.s_over_r2), ACCENT
        ));
    }
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Cut radius R (shells)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (dim_cut_scaling.rs, srednicki_sphere.rs)  |  Boundary dimension d-1 controls entanglement cap</text>\n</svg>\n",
        bx0 + bw * 0.5, by0 + bh + 36.0, MUTED, MUTED
    ));
    s
}

pub fn render_fig4_uv_continuum(res: &crate::uv_continuum_limit::UvContinuumResult) -> String {
    let mut s = svg_header(
        "UV-Cutoff Continuum Approach: Bare S(A) vs. Finite I(A:B) and D",
        &format!(
            "Fixed physical m_phys={:.2}, T={:.2}  |  S(A) grows +{:.3}  |  I(A:B) drift (36->60)={:.1}%  |  D drift={:.1}%",
            res.m_phys, res.t_shift, res.sa_growth, res.mi_rel_drift_pct, res.rel_ent_drift_pct
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let ymax = res.points.iter().map(|p| p.s_a.max(p.mutual_info).max(p.rel_entropy_t)).fold(0.5_f64, f64::max) * 1.18;
    let sx = |n: usize| px0 + ((n as f64 - 20.0) / 44.0) * pw;
    let sy = |v: f64| py0 + ph - (v / ymax) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, f * ymax
        ));
    }
    for p in &res.points {
        let gx = sx(p.n_sites);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">N={}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 18.0, MUTED, p.n_sites
        ));
    }

    let line = |f: fn(&crate::uv_continuum_limit::ContinuumPoint) -> f64| {
        res.points
            .iter()
            .enumerate()
            .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.n_sites), sy(f(p))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n",
        line(|p| p.s_a), CRIMSON,
        line(|p| p.mutual_info), ACCENT,
        line(|p| p.rel_entropy_t), TEAL
    ));
    for p in &res.points {
        let gx = sx(p.n_sites);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.5\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.2\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            gx, sy(p.s_a), CRIMSON,
            gx, sy(p.mutual_info), ACCENT,
            gx, sy(p.rel_entropy_t), TEAL
        ));
    }

    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Bare S(A) (UV-divergent)</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Mutual info I(A:B) (finite)</text>\n\
         <line x1=\"{:.1}\" y1=\"78\" x2=\"{:.1}\" y2=\"78\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"82\" font-size=\"10.5\" fill=\"{}\">Rel. entropy D(rho_T||rho_vac) (finite)</text>\n",
        px0, px0 + 18.0, CRIMSON, px0 + 24.0, INK,
        px0 + 206.0, px0 + 224.0, ACCENT, px0 + 230.0, INK,
        px0 + 416.0, px0 + 434.0, TEAL, px0 + 440.0, INK
    ));
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Lattice resolution N (fixed physical box &amp; intervals)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Entropy / Information (nats)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (uv_continuum_limit.rs)  |  Matches ContinuumCutoffApproach.lean theorems 1-4</text>\n</svg>\n",
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig5_3d_continuum(res: &Continuum3DResult) -> String {
    let mut s = svg_header(
        "3+1D Spherical-Shell Cut: Quadratic S(A) vs. UV-Finite I(A:B) and D",
        &format!(
            "m_phys={:.2}, T_phys={:.1}  |  S_3D(40)/S_3D(16) = {:.2}x  |  I_3D drift (24->40) = {:.1}%  |  D_3D drift = {:.1}%",
            res.m_phys, res.t_phys, res.sa_ratio_max_to_min, res.mi_drift_24_to_40_pct, res.rel_ent_drift_24_to_40_pct
        ),
    );
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 72.0;
    let lw = 348.0;
    let rx0 = 516.0;
    let rw = 344.0;
    let sx_l = |n: f64| lx0 + ((n - 12.0) / 32.0) * lw;
    let sx_r = |n: f64| rx0 + ((n - 12.0) / 32.0) * rw;

    // Panel A: Bare S_3D(A) vs quadratic reference
    let sa_max = res.points.iter().map(|p| p.s_a).fold(1.0_f64, f64::max) * 1.12;
    let sy_l = |v: f64| py0 + ph - (v / sa_max) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. Bare 3D ball entropy S_3D(A) (UV-divergent)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        let yv = f * sa_max;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, yv
        ));
    }
    for p in &res.points {
        let gx = sx_l(p.n_r as f64);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">N={}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, p.n_r
        ));
    }
    let sa0 = res.points[0].s_a;
    let n0 = res.points[0].n_r as f64;
    let path_quad: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let v = sa0 * ((p.n_r as f64) / n0).powi(2);
            format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(p.n_r as f64), sy_l(v))
        })
        .collect::<Vec<_>>()
        .join(" ");
    let path_sa: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(p.n_r as f64), sy_l(p.s_a)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"1.8\" stroke-dasharray=\"5,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n",
        path_quad, MUTED, path_sa, CRIMSON
    ));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.0\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9\" text-anchor=\"middle\" fill=\"{}\">{:.1}</text>\n",
            sx_l(p.n_r as f64), sy_l(p.s_a), CRIMSON,
            sx_l(p.n_r as f64), sy_l(p.s_a) - 8.0, INK, p.s_a
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">Measured S_3D(A)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"1.8\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">Pure (N/16)^2 ref</text>\n",
        lx0, lx0 + 16.0, CRIMSON, lx0 + 21.0, INK,
        lx0 + 132.0, lx0 + 148.0, MUTED, lx0 + 153.0, INK
    ));

    // Panel B: UV-finite I_3D(A:B) and D_3D(rho_T || rho_vac)
    let r_max = res
        .points
        .iter()
        .flat_map(|p| [p.mutual_info_3d, p.rel_entropy_3d])
        .fold(1e-4_f64, f64::max)
        * 1.25;
    let sy_r = |v: f64| py0 + ph - (v / r_max) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. UV-finite I_3D(A:B) &amp; D_3D(rho_T || rho_vac)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        let yv = f * r_max;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.3}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, yv
        ));
    }
    for p in &res.points {
        let gx = sx_r(p.n_r as f64);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">N={}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, p.n_r
        ));
    }
    let path_mi: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(p.n_r as f64), sy_r(p.mutual_info_3d)))
        .collect::<Vec<_>>()
        .join(" ");
    let path_d: String = res
        .points
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(p.n_r as f64), sy_r(p.rel_entropy_3d)))
        .collect::<Vec<_>>()
        .join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n",
        path_mi, ACCENT, path_d, TEAL
    ));
    for p in &res.points {
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"4.0\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.8\" fill=\"{}\" stroke=\"#ffffff\" stroke-width=\"1\"/>\n",
            sx_r(p.n_r as f64), sy_r(p.mutual_info_3d), ACCENT,
            sx_r(p.n_r as f64), sy_r(p.rel_entropy_3d), TEAL
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">I_3D(A:B)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.5\" fill=\"{}\">D_3D(rho_T || rho_vac)</text>\n",
        rx0, rx0 + 16.0, ACCENT, rx0 + 21.0, INK,
        rx0 + 96.0, rx0 + 112.0, TEAL, rx0 + 117.0, INK
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Radial shells N_r (fixed physical A, buffer, B)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Radial shells N_r (fixed physical A, buffer, B)</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Bare S_3D(A) (nats)</text>\n\
         <text x=\"468\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,468,{:.1})\">I_3D / D_3D (nats)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (continuum_3d_mutual.rs)  |  Matches Continuum3DCut.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}

pub fn render_fig6_phi4_hartree(res: &Phi4HartreeResult) -> String {
    let r0 = &res.rows_1d[0];
    let rmax = res.rows_1d.last().unwrap();
    let c0 = &res.curves_3d[0];
    let c8 = res.curves_3d.last().unwrap();
    let mut s = svg_header(
        "Interacting lambda*phi^4 Hartree-Fock Cut & 3D Area-Law Persistence",
        &format!(
            "1D N={} (m0={:.2}): S(A) {:.3}->{:.3}  |  3D c_area: {:.3} (lam=0) -> {:.3} (lam=8), R^2 >= {:.4}",
            res.n_1d, res.m0, r0.s_a, rmax.s_a, c0.c_area, c8.c_area,
            res.curves_3d.iter().map(|c| c.r2_area).fold(1.0_f64, f64::min)
        ),
    );
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 72.0;
    let lw = 348.0;
    let rx0 = 516.0;
    let rw = 344.0;

    // Panel A: 1D S(A), I(A:B), D(rho(lam) || rho(0)) vs lambda
    let lmax = 8.4_f64;
    let sx_l = |lam: f64| lx0 + ((lam + 0.2) / (lmax + 0.2)) * lw;
    let y_max_l = res
        .rows_1d
        .iter()
        .flat_map(|r| [r.s_a, r.mutual_info, r.rel_entropy_vs_free])
        .fold(0.5_f64, f64::max)
        * 1.15;
    let sy_l = |v: f64| py0 + ph - (v / y_max_l) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. 1D Hartree-Fock cut observables vs. lambda</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, f * y_max_l
        ));
    }
    for lv in [0.0, 2.0, 4.0, 6.0, 8.0] {
        let gx = sx_l(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, lv
        ));
    }
    let path_of = |f: fn(&crate::anharmonic_hartree_cut::Hartree1DRow) -> f64| {
        res.rows_1d
            .iter()
            .enumerate()
            .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(r.lambda), sy_l(f(r))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.3\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.3\" stroke-dasharray=\"6,4\"/>\n",
        path_of(|r| r.s_a), CRIMSON,
        path_of(|r| r.mutual_info), ACCENT,
        path_of(|r| r.rel_entropy_vs_free), TEAL
    ));
    for r in &res.rows_1d {
        let gx = sx_l(r.lambda);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.2\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.0\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.0\" fill=\"{}\"/>\n",
            gx, sy_l(r.s_a), CRIMSON,
            gx, sy_l(r.mutual_info), ACCENT,
            gx, sy_l(r.rel_entropy_vs_free), TEAL
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">S(A)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">I(A:B)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.3\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">D(rho(lam)||rho(0))</text>\n",
        lx0, lx0 + 15.0, CRIMSON, lx0 + 20.0, INK,
        lx0 + 62.0, lx0 + 77.0, ACCENT, lx0 + 82.0, INK,
        lx0 + 132.0, lx0 + 147.0, TEAL, lx0 + 152.0, INK
    ));

    // Panel B: 3D S(R) vs R^2 across lambda = 0, 0.5, 2, 8
    let s3_max = res
        .curves_3d
        .iter()
        .flat_map(|c| c.points.iter().map(|p| p.1))
        .fold(1.0_f64, f64::max)
        * 1.12;
    let sx_r = |r2: f64| rx0 + ((r2 - 0.0) / 152.0) * rw;
    let sy_r = |v: f64| py0 + ph - (v / s3_max) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. 3D S(R) vs. R^2 (area law preserved)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.0}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, f * s3_max
        ));
    }
    for r2v in [0.0, 36.0, 72.0, 108.0, 144.0] {
        let gx = sx_r(r2v);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, r2v
        ));
    }
    let cols = [CRIMSON, WARM, TEAL, ACCENT];
    for (ci, c) in res.curves_3d.iter().enumerate() {
        let path: String = c
            .points
            .iter()
            .enumerate()
            .map(|(i, &(r, sv))| {
                format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r((r * r) as f64), sy_r(sv))
            })
            .collect::<Vec<_>>()
            .join(" ");
        s.push_str(&format!(
            "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.3\"/>\n",
            path, cols[ci % cols.len()]
        ));
        for &(r, sv) in &c.points {
            s.push_str(&format!(
                "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.1\" fill=\"{}\"/>\n",
                sx_r((r * r) as f64), sy_r(sv), cols[ci % cols.len()]
            ));
        }
        let lx_leg = rx0 + (ci as f64) * 84.0;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.3\"/>\n\
             <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">lam={:.1}</text>\n",
            lx_leg, lx_leg + 13.0, cols[ci % cols.len()], lx_leg + 17.0, INK, c.lambda
        ));
    }

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Quartic coupling lambda</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Boundary area proxy R^2</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Entropy / Information (nats)</text>\n\
         <text x=\"468\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,468,{:.1})\">3D S(R) (nats)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (anharmonic_hartree_cut.rs)  |  Matches InteractingFieldCut.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}

pub fn render_fig7_exact_phi4(res: &ExactPhi4Result) -> String {
    let r0 = &res.rows[0];
    let rmax = res.rows.last().unwrap();
    let mut s = svg_header(
        "Exact Two-Site lambda*phi^4 Cut & Gaussian Extremality",
        &format!(
            "Exact {}x{} Fock ED (omega={:.1}, g={:.1}): S_exact {:.3}->{:.3}  |  kappa_4: {:.3}->{:.3}  |  max(S_gauss - S_exact) = {:.4}",
            res.hilbert_dim, res.hilbert_dim, res.omega, res.coupling_g,
            r0.s_exact, rmax.s_exact, r0.excess_kurtosis, rmax.excess_kurtosis,
            res.rows.iter().map(|r| r.ext_gap).fold(0.0_f64, f64::max)
        ),
    );
    let py0 = 114.0;
    let ph = 298.0;
    let lx0 = 72.0;
    let lw = 348.0;
    let rx0 = 516.0;
    let rw = 344.0;
    let lmax = 16.6_f64;
    let sx_l = |lam: f64| lx0 + ((lam + 0.4) / (lmax + 0.4)) * lw;
    let sx_r = |lam: f64| rx0 + ((lam + 0.4) / (lmax + 0.4)) * rw;

    // Panel A: S_exact vs S_gauss vs S_hf
    let y_max_s = res
        .rows
        .iter()
        .flat_map(|r| [r.s_exact, r.s_gauss, r.s_hf])
        .fold(0.10_f64, f64::max)
        * 1.15;
    let sy_s = |v: f64| py0 + ph - (v / y_max_s) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. Exact vs. Gaussian &amp; Hartree-Fock entropy</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, f * y_max_s
        ));
    }
    for lv in [0.0, 4.0, 8.0, 12.0, 16.0] {
        let gx = sx_l(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, lv
        ));
    }
    let path_l = |f: fn(&crate::exact_phi4_ed::ExactPhi4Row) -> f64| {
        res.rows
            .iter()
            .enumerate()
            .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_l(r.lambda), sy_s(f(r))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"6,4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"2,3\"/>\n",
        path_l(|r| r.s_exact), CRIMSON,
        path_l(|r| r.s_gauss), ACCENT,
        path_l(|r| r.s_hf), WARM
    ));
    for r in &res.rows {
        let gx = sx_l(r.lambda);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.2\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"2.8\" fill=\"{}\"/>\n",
            gx, sy_s(r.s_exact), CRIMSON, gx, sy_s(r.s_gauss), ACCENT
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.5\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">S_exact</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">S_gauss</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"2,2\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">S_HF</text>\n",
        lx0, lx0 + 15.0, CRIMSON, lx0 + 20.0, INK,
        lx0 + 72.0, lx0 + 87.0, ACCENT, lx0 + 92.0, INK,
        lx0 + 148.0, lx0 + 163.0, WARM, lx0 + 168.0, INK
    ));

    // Panel B: Excess kurtosis kappa_4 (negative) and extremality gap (positive)
    let k_min = res.rows.iter().map(|r| r.excess_kurtosis).fold(-0.055_f64, f64::min) * 1.18;
    let g_max = res.rows.iter().map(|r| r.ext_gap).fold(0.006_f64, f64::max) * 1.8;
    let y_lo = k_min;
    let y_hi = g_max.max(0.012);
    let sy_r = |v: f64| py0 + ph - ((v - y_lo) / (y_hi - y_lo)) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. Sub-Gaussian kurtosis &amp; extremality gap</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let val = y_lo + f * (y_hi - y_lo);
        let gy = sy_r(val);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.3}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, val
        ));
    }
    let y0 = sy_r(0.0);
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"4,3\"/>\n",
        rx0, y0, rx0 + rw, y0, MUTED
    ));
    for lv in [0.0, 4.0, 8.0, 12.0, 16.0] {
        let gx = sx_r(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, lv
        ));
    }
    let path_r = |f: fn(&crate::exact_phi4_ed::ExactPhi4Row) -> f64| {
        res.rows
            .iter()
            .enumerate()
            .map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.lambda), sy_r(f(r))))
            .collect::<Vec<_>>()
            .join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n",
        path_r(|r| r.excess_kurtosis), TEAL,
        path_r(|r| r.ext_gap), ACCENT
    ));
    for r in &res.rows {
        let gx = sx_r(r.lambda);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.1\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.1\" fill=\"{}\"/>\n",
            gx, sy_r(r.excess_kurtosis), TEAL, gx, sy_r(r.ext_gap), ACCENT
        ));
    }
    s.push_str(&format!(
        "<line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">kappa_4 (sub-Gaussian)</text>\n\
         <line x1=\"{:.1}\" y1=\"101\" x2=\"{:.1}\" y2=\"101\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <text x=\"{:.1}\" y=\"105\" font-size=\"9.2\" fill=\"{}\">S_gauss - S_exact (&gt;=0)</text>\n",
        rx0, rx0 + 15.0, TEAL, rx0 + 20.0, INK,
        rx0 + 148.0, rx0 + 163.0, ACCENT, rx0 + 168.0, INK
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Quartic coupling lambda</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Quartic coupling lambda</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Entanglement entropy (nats)</text>\n\
         <text x=\"468\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,468,{:.1})\">kappa_4 / Extremality gap</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (exact_phi4_ed.rs)  |  Matches ExactAnharmonicCut.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}

/// Fig 8: Pass 43 — Multi-site periodic `lambda phi^4` chains (N=4, N=6): S1 sandwich & I(0:d).
pub fn render_fig8_multisite_phi4(res: &crate::multisite_phi4_ed::MultiSitePhi4Result) -> String {
    let mut s = svg_header(
        "Multi-Site Non-Gaussian lambda phi^4 Chains (N = 4, 6; Exact Lanczos)",
        &format!(
            "Periodic omega={:.1}, g={:.1}, dim=625 (N=4) & 15,625 (N=6, d=5)  |  max residual={:.1e}",
            res.omega, res.coupling_g, res.max_residual
        ),
    );
    let (lx0, py0, lw, ph) = (68.0, 102.0, 366.0, 314.0);
    let (rx0, rw) = (500.0, 366.0);
    let sx = |lam: f64| lx0 + (lam / 8.0) * lw;
    let sx_r = |lam: f64| rx0 + (lam / 8.0) * rw;

    // Panel A: N=6 single-site S_hf vs S_exact vs S_gauss (+ kappa_4 inset note)
    let y_min_a = 0.045_f64;
    let y_max_a = 0.112_f64;
    let sy_a = |v: f64| py0 + ph - ((v.clamp(y_min_a, y_max_a) - y_min_a) / (y_max_a - y_min_a)) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">A. N=6 single-site entropy: HF vs Exact vs Gauss</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        lx0, INK, lx0, py0, lw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        let val = y_min_a + f * (y_max_a - y_min_a);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.3}</text>\n",
            lx0, gy, lx0 + lw, gy, GRID, lx0 - 6.0, gy + 3.5, MUTED, val
        ));
    }
    for lv in [0.0, 2.0, 4.0, 6.0, 8.0] {
        let gx = sx(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, lv
        ));
    }
    let mk_a = |f: fn(&crate::multisite_phi4_ed::MultiSiteRow) -> f64| {
        res.rows_n6.iter().enumerate().map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(r.lambda), sy_a(f(r)))).collect::<Vec<_>>().join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.2\" stroke-dasharray=\"5,3\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.1\" stroke-dasharray=\"3,3\"/>\n",
        mk_a(|r| r.s1_gauss), CRIMSON,
        mk_a(|r| r.s1_exact), ACCENT,
        mk_a(|r| r.s1_hf), WARM
    ));
    for r in &res.rows_n6 {
        let gx = sx(r.lambda);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.3\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.5\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.0\" fill=\"{}\"/>\n",
            gx, sy_a(r.s1_gauss), CRIMSON, gx, sy_a(r.s1_exact), ACCENT, gx, sy_a(r.s1_hf), WARM
        ));
    }
    let k8 = res.rows_n6.last().map(|r| r.excess_kurtosis).unwrap_or(0.0);
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"212\" height=\"42\" rx=\"3\" fill=\"#ffffff\" fill-opacity=\"0.92\" stroke=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.8\" fill=\"{}\">Red=S_gauss  Blue=S_exact  Org=S_HF</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.4\" fill=\"{}\">kurtosis kappa_4(lambda=8) = {:.4}</text>\n",
        lx0 + 140.0, py0 + 12.0, GRID,
        lx0 + 148.0, py0 + 28.0, INK,
        lx0 + 148.0, py0 + 44.0, MUTED, k8
    ));

    // Panel B: Spatial decay of separated non-Gaussian mutual info I(0:d) on N=6
    let y_max_b = res.rows_n6.iter().map(|r| r.mi_d1_gauss.max(r.mi_d1_exact)).fold(0.05_f64, f64::max) * 1.25;
    let sy_b = |v: f64| py0 + ph - (v / y_max_b) * ph;
    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"86\" font-size=\"12\" font-weight=\"700\" fill=\"{}\">B. N=6 separated mutual info I_exact(0:d)</text>\n\
         <rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        rx0, INK, rx0, py0, rw, ph, GRID
    ));
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = py0 + ph - f * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"end\" fill=\"{}\">{:.3}</text>\n",
            rx0, gy, rx0 + rw, gy, GRID, rx0 - 6.0, gy + 3.5, MUTED, f * y_max_b
        ));
    }
    for lv in [0.0, 2.0, 4.0, 6.0, 8.0] {
        let gx = sx_r(lv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"9.5\" text-anchor=\"middle\" fill=\"{}\">{:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, lv
        ));
    }
    let mk_b = |f: fn(&crate::multisite_phi4_ed::MultiSiteRow) -> f64| {
        res.rows_n6.iter().enumerate().map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx_r(r.lambda), sy_b(f(r)))).collect::<Vec<_>>().join(" ")
    };
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.0\" stroke-dasharray=\"5,3\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.1\"/>\n",
        mk_b(|r| r.mi_d1_exact), ACCENT,
        mk_b(|r| r.mi_d1_gauss), CRIMSON,
        mk_b(|r| r.mi_d2_exact), TEAL,
        mk_b(|r| r.mi_d3_exact.unwrap_or(0.0)), WARM
    ));
    for r in &res.rows_n6 {
        let gx = sx_r(r.lambda);
        s.push_str(&format!(
            "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.4\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.2\" fill=\"{}\"/>\n\
             <circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"3.0\" fill=\"{}\"/>\n",
            gx, sy_b(r.mi_d1_exact), ACCENT,
            gx, sy_b(r.mi_d2_exact), TEAL,
            gx, sy_b(r.mi_d3_exact.unwrap_or(0.0)), WARM
        ));
    }
    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"202\" height=\"42\" rx=\"3\" fill=\"#ffffff\" fill-opacity=\"0.92\" stroke=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.8\" fill=\"{}\">Blue=d=1  Teal=d=2  Org=d=3</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"8.4\" fill=\"{}\">Dashed red = I_gauss(0:1) proxy</text>\n",
        rx0 + 150.0, py0 + 12.0, GRID,
        rx0 + 158.0, py0 + 28.0, INK,
        rx0 + 158.0, py0 + 44.0, CRIMSON
    ));

    s.push_str(&format!(
        "<text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Quartic coupling lambda</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\">Quartic coupling lambda</text>\n\
         <text x=\"24\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,24,{:.1})\">Single-site entropy S_1 (nats)</text>\n\
         <text x=\"452\" y=\"{:.1}\" font-size=\"10.5\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,452,{:.1})\">Mutual information I(0:d) (nats)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/field-cut-area (multisite_phi4_ed.rs)  |  Matches MultiSiteAnharmonicCut.lean theorems 1-5</text>\n</svg>\n",
        lx0 + lw * 0.5, py0 + ph + 36.0, MUTED,
        rx0 + rw * 0.5, py0 + ph + 36.0, MUTED,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        py0 + ph * 0.5, MUTED, py0 + ph * 0.5,
        MUTED
    ));
    s
}
