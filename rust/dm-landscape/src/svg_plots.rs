//! Pure-`std` archival SVG figure generator (`900x520`, warm paper `#faf8f5`, ink `#1f2933`).

use crate::bullet_architectures::BulletArchitecturesReport;
use crate::bullet_reckoning::BulletReckoningReport;
use crate::highz_btfr::HighzBtfrReport;
use crate::highz_per_galaxy::{a_h_of_z, v_btfr_floor_kms, HighzPerGalaxyReport};
use crate::patch_alignment::PatchAlignmentReport;
use crate::patch_halo_3d::PatchHalo3DReport;
use crate::patch_merger_2048::PatchMerger2048Report;
use crate::scaling_tournament::ScalingTournamentReport;
use crate::shell_lensing_2d::{ShellLensing2DReport, NX, NY, X_MAX, X_MIN, Y_MAX, Y_MIN};
use crate::sparc_efe_udg::SparcEfeUdgReport;
use crate::sparc_galaxy_radial::GalaxyRadialReport;
use crate::sparc_matched_controls::SparcControlsReport;
use crate::sparc_matched_sb::MatchedSbReport;
use crate::sparc_rar_full::{rar_pred, SparcRarReport};
use crate::sparc_real_test::SparcRealReport;
use crate::sparc_sb_profile::{rar_d_pred, SparcSbMdarReport};
use crate::transient_dim::TransientDimReport;
use crate::{A_H0_SI, SPARC_ALPHA, SPARC_D_RAD};
use std::fmt::Write;
use std::fs;
use std::path::Path;

const W: f64 = 900.0;
const H: f64 = 520.0;
const PAPER: &str = "#faf8f5";
const INK: &str = "#1f2933";
const MUTED: &str = "#52606d";
const GRID: &str = "#e4e7eb";
const C_BLUE: &str = "#2b6cb0";
const C_ORANGE: &str = "#c05621";
const C_GREEN: &str = "#2f855a";
const C_RED: &str = "#9b2c2c";
const C_GREY: &str = "#7b8794";

fn svg_header(title: &str, subtitle: &str) -> String {
    let mut s = String::with_capacity(12_288);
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

fn panel_box(s: &mut String, x0: f64, y0: f64, w: f64, h: f64, title: &str) {
    let _ = writeln!(s, r##"<rect x="{x0:.1}" y="{y0:.1}" width="{w:.1}" height="{h:.1}" fill="#ffffff" stroke="#cbd2d9" stroke-width="1"/>"##);
    let _ = writeln!(s, r##"<text x="{x0:.1}" y="{ty:.1}" font-size="12.5" font-weight="bold" fill="{INK}">{title}</text>"##, ty = y0 - 9.0);
}

fn map_lin(val: f64, lo: f64, hi: f64, p_lo: f64, p_hi: f64) -> f64 {
    if (hi - lo).abs() < 1.0e-18 {
        0.5 * (p_lo + p_hi)
    } else {
        p_lo + (val - lo) / (hi - lo) * (p_hi - p_lo)
    }
}

fn polyline(pts: &[(f64, f64)], color: &str, width: f64, dash: &str) -> String {
    let mut d = String::new();
    for (i, &(x, y)) in pts.iter().enumerate() {
        if i > 0 {
            d.push(' ');
        }
        let _ = write!(d, "{x:.1},{y:.1}");
    }
    if dash.is_empty() {
        format!(r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" points="{d}"/>"##)
    } else {
        format!(r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" stroke-dasharray="{dash}" points="{d}"/>"##)
    }
}

pub fn write_fig1_transient_dim(path: &Path, rep: &TransientDimReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 1 — Off-Prime ln(6 + delta) Transient Dimension &amp; Sync Laws",
        "Exact ln 6 stays 2D forever while detuned ln 6.01 climbs from ~2D toward 3D with observation window T",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Correlation dim D_eff vs. log10(T)");
    for v in [1.8, 2.0, 2.2, 2.4, 2.6, 2.8, 3.0] {
        let yy = map_lin(v, 1.75, 3.15, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for lt in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.4] {
        let xx = map_lin(lt, 1.2, 4.5, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lt:.1}</text>"##, ty = ly + lh + 15.0);
    }
    let series = [
        (0.0_f64, C_GREEN, "delta=0 (ln 6)"),
        (0.001, C_BLUE, "delta=0.001"),
        (0.01, C_ORANGE, "delta=0.01 (ln 6.01)"),
        (0.05, C_RED, "delta=0.05"),
    ];
    for &(d, col, _) in &series {
        let pts: Vec<_> = rep
            .cells
            .iter()
            .filter(|c| (c.delta - d).abs() < 1.0e-9)
            .map(|c| (map_lin(c.window_t.log10(), 1.2, 4.5, lx, lx + lw), map_lin(c.d_eff.clamp(1.75, 3.15), 1.75, 3.15, ly + lh, ly)))
            .collect();
        let _ = writeln!(s, "{}", polyline(&pts, col, 2.3, if d == 0.0 { "5,3" } else { "" }));
        for &(px, py) in &pts {
            let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.0" fill="{col}"/>"##);
        }
    }
    for (i, &(_, col, lbl)) in series.iter().enumerate() {
        let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{col}">{lbl}</text>"##, x = lx + 12.0, y = ly + 18.0 + (i as f64) * 14.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(observation window T)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Correlation dimension D_eff</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. 4-law synchronization (N = 40 triples)");
    let labels = ["Drift", "Kuramoto", "Harmonic", "Harm+Kick"];
    let gw = rw / 4.0;
    for v in [1.8, 2.0, 2.2, 2.4, 2.6, 2.8, 3.0] {
        let yy = map_lin(v, 1.75, 3.15, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    let y2 = map_lin(2.0, 1.75, 3.15, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y2:.1}" x2="{x2}" y2="{y2:.1}" stroke="{C_GREY}" stroke-dasharray="4,3"/>"##, x2 = rx + rw);
    for (i, law) in rep.sync_laws.iter().enumerate() {
        let cx = rx + (i as f64 + 0.5) * gw;
        let he = (map_lin(1.75, 1.75, 3.15, ry + rh, ry) - map_lin(law.mean_d_eff_early.clamp(1.75, 3.15), 1.75, 3.15, ry + rh, ry)).max(2.0);
        let hl = (map_lin(1.75, 1.75, 3.15, ry + rh, ry) - map_lin(law.mean_d_eff_late.clamp(1.75, 3.15), 1.75, 3.15, ry + rh, ry)).max(2.0);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="20" height="{he:.1}" fill="{C_GREY}"/>"##, x = cx - 22.0, y = ry + rh - he);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="20" height="{hl:.1}" fill="{C_BLUE}"/>"##, x = cx + 2.0, y = ry + rh - hl);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty}" font-size="9.5" text-anchor="middle" fill="{INK}">{lbl}</text>"##, ty = ry + lh + 16.0, lbl = labels[i]);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREY}">Grey: early T=120</text>"##, x = rx + 12.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Blue: late T=4000</text>"##, x = rx + 118.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Mean D_eff</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, &format!("ln 6 @ T=25k: D_eff={:.2}; ln 6.01 climbs {:.2} -&gt; {:.2} -&gt; {:.2}. Settled harmonic lock pulls to 2D; mergers inflate D_eff.", rep.d_eff_exact6_max_t, rep.d_eff_601_short, rep.d_eff_601_mid, rep.d_eff_601_long));
    fs::write(path, s)
}

pub fn write_fig2_scaling(path: &Path, rep: &ScalingTournamentReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 2 — Automated 8-Mechanism Scaling Tournament vs. SPARC (149 Galaxies)",
        "Zero hand-coded verdicts: every mechanism graded strictly by z-scores against alpha_DM = 0.520 +- 0.012 &amp; D_rad = 1.95 +- 0.03",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 800.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "Measured (alpha_DM, D_rad) plane — 2-sigma SPARC target box shaded green");
    let (x_lo, x_hi, y_lo, y_hi) = (0.44_f64, 1.04_f64, 1.55_f64, 3.10_f64);
    // Target 2-sigma box.
    let bx1 = map_lin(SPARC_ALPHA - 0.024, x_lo, x_hi, lx, lx + lw);
    let bx2 = map_lin(SPARC_ALPHA + 0.024, x_lo, x_hi, lx, lx + lw);
    let by1 = map_lin(SPARC_D_RAD + 0.06, y_lo, y_hi, ly + lh, ly);
    let by2 = map_lin(SPARC_D_RAD - 0.06, y_lo, y_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{bx1:.1}" y="{by1:.1}" width="{bw:.1}" height="{bh:.1}" fill="{C_GREEN}" fill-opacity="0.18" stroke="{C_GREEN}" stroke-width="1.5"/>"##, bw = bx2 - bx1, bh = by2 - by1);
    for xv in [0.5, 0.6, 0.7, 0.8, 0.9, 1.0] {
        let xx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{xx:.1}" y1="{ly}" x2="{xx:.1}" y2="{y2}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{xv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    for yv in [1.75, 2.0, 2.25, 2.5, 2.75, 3.0] {
        let yy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{yv:.2}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    let short_names = [
        ("Prime-mode", 14.0, -4.0),
        ("Gauss 2D", 14.0, 16.0),
        ("Soft-core", 14.0, -24.0),
        ("Closed S2", 14.0, -44.0),
        ("Horizon a_H", 12.0, -10.0),
        ("NFW CDM", 12.0, -6.0),
        ("Gauss 3D", -104.0, 4.0),
        ("Bulk 5.39x", -116.0, -10.0),
    ];
    for (i, m) in rep.mechanisms.iter().enumerate() {
        let px = map_lin(m.alpha_dm.clamp(x_lo, x_hi), x_lo, x_hi, lx, lx + lw);
        let py = map_lin(m.d_rad.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let col = match m.verdict {
            "PASS" => C_GREEN,
            "TENSION" => C_ORANGE,
            _ => C_RED,
        };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="5.5" fill="{col}" stroke="#fff" stroke-width="1.2"/>"##);
        let (lbl, dx, dy) = if let Some(pair) = short_names.iter().find(|(k, _, _)| m.name.contains(k)) {
            *pair
        } else if m.name.contains("High-D") {
            ("Bulk 5.39x", -116.0, -10.0)
        } else {
            (m.family, 8.0, 4.0 + (i as f64) * 2.0)
        };
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{col}">{lbl} ({:.2}, {:.2})</text>"##, m.alpha_dm, m.d_rad, tx = px + dx, ty = py + dy);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Mass scaling exponent alpha_DM = d ln M_DM / d ln M_b</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Radial dimension D_rad</text>"##, cy = ly + lh / 2.0);

    svg_footer(&mut s, &format!("Automated grading: {} / {} mechanisms PASS both SPARC bounds (&lt;=2 sigma). Green=PASS, Orange=TENSION, Red=FAIL.", rep.n_pass_both, rep.mechanisms.len()));
    fs::write(path, s)
}

pub fn write_fig3_bullet_archs(path: &Path, rep: &BulletArchitecturesReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 3 — Bullet Cluster 6-Architecture &amp; Hybrid Pareto Tournament",
        "Automated grading against Clowe/Bradac lensing ratio (5.0-7.5x gas), offset (&gt;=120 kpc), and SPARC alpha_DM",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Lensing/gas ratio vs. peak offset (kpc)");
    let (x_lo, x_hi, y_lo, y_hi) = (0.0_f64, 680.0_f64, 1.0_f64, 7.6_f64);
    let bx1 = map_lin(120.0, x_lo, x_hi, lx, lx + lw);
    let by1 = map_lin(7.5, y_lo, y_hi, ly + lh, ly);
    let by2 = map_lin(5.0, y_lo, y_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{bx1:.1}" y="{by1:.1}" width="{bw:.1}" height="{bh:.1}" fill="{C_GREEN}" fill-opacity="0.16" stroke="{C_GREEN}" stroke-width="1.2"/>"##, bw = lx + lw - bx1, bh = by2 - by1);
    for xv in [0.0, 150.0, 300.0, 450.0, 600.0] {
        let xx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{xv:.0}</text>"##, ty = ly + lh + 15.0);
    }
    for yv in [2.0, 3.0, 4.0, 5.0, 6.0, 7.0] {
        let yy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{yv:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    let tags = ["Pure B", "Pure A", "S2 shell", "Hyst wake", "Hyb 0.6", "Fold+Bulk"];
    let offs = [(8.0, -6.0), (10.0, -6.0), (10.0, 14.0), (-58.0, -10.0), (10.0, 4.0), (-72.0, 4.0)];
    for (i, a) in rep.architectures.iter().enumerate() {
        let px = map_lin(a.peak_offset_kpc.clamp(x_lo, x_hi), x_lo, x_hi, lx, lx + lw);
        let py = map_lin(a.lens_to_gas_ratio.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let col = match a.joint_verdict {
            "PASS" => C_GREEN,
            "PARTIAL" => C_ORANGE,
            _ => C_RED,
        };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="5.0" fill="{col}" stroke="#fff" stroke-width="1.1"/>"##);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9" fill="{col}">{}</text>"##, tags[i], tx = px + offs[i].0, ty = py + offs[i].1);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Peak lensing-gas offset (kpc)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">M_lens / M_gas</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Hybrid A+B Pareto trade-off vs. f_bulk");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let xx = map_lin(v, 0.0, 1.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{v:.2}</text>"##, ty = ry + rh + 15.0);
    }
    let (py_lo, py_hi) = (0.25_f64, 1.05_f64);
    for v in [0.3, 0.5, 0.7, 0.9, 1.0] {
        let yy = map_lin(v, py_lo, py_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    let pa: Vec<_> = rep.hybrid_pareto.iter().map(|p| (map_lin(p.f_bulk, 0.0, 1.0, rx, rx + rw), map_lin(p.sparc_alpha, py_lo, py_hi, ry + rh, ry))).collect();
    let pl: Vec<_> = rep.hybrid_pareto.iter().map(|p| (map_lin(p.f_bulk, 0.0, 1.0, rx, rx + rw), map_lin(p.lens_to_gas / 7.0, py_lo, py_hi, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&pa, C_RED, 2.3, ""));
    let _ = writeln!(s, "{}", polyline(&pl, C_BLUE, 2.3, "5,3"));
    let y_sp = map_lin(SPARC_ALPHA, py_lo, py_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y_sp:.1}" x2="{x2}" y2="{y_sp:.1}" stroke="{C_GREEN}" stroke-dasharray="3,3"/>"##, x2 = rx + rw);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_RED}">Red: implied SPARC alpha_DM</text>"##, x = rx + 14.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Blue: (M_lens/M_gas) / 7</text>"##, x = rx + 14.0, y = ry + 36.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{C_GREEN}">SPARC target 0.520</text>"##, x = rx + 14.0, y = y_sp - 6.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Bulk fraction f_bulk</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">alpha_DM / scaled ratio</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, &format!("N={} collision (seed 0x{:X}): {} pass Bullet, {} pass joint Bullet+SPARC. Pure B fails; simple linear A+B cannot satisfy both.", rep.n_particles, rep.seed, rep.n_pass_bullet, rep.n_pass_joint));
    fs::write(path, s)
}

pub fn write_fig4_patches(path: &Path, rep: &PatchAlignmentReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 4 — 2D Patch Orientation Phase Transitions (N = 128 Normals on S^2)",
        "Maier-Saupe self-alignment collapses into flat sheets; differential precession, frustration, or closed S^2 shells restore round halos",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Order S_2 vs. precession Gamma / J");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for g in [0.0, 2.0, 4.0, 6.0, 8.0] {
        let xx = map_lin(g, 0.0, 8.2, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{g:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let y_rd = map_lin(0.25, 0.0, 1.05, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{lx}" y="{y_rd:.1}" width="{lw}" height="{hh:.1}" fill="{C_GREEN}" fill-opacity="0.14"/>"##, hh = ly + lh - y_rd);
    let p_pts: Vec<_> = rep.precession_sweep.iter().map(|p| (map_lin(p.gamma_over_j, 0.0, 8.2, lx, lx + lw), map_lin(p.s2_order, 0.0, 1.05, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p_pts, C_BLUE, 2.5, ""));
    for &(px, py) in &p_pts {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.4" fill="{C_BLUE}"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">Round-halo zone (S_2 &lt; 0.25)</text>"##, x = lx + 14.0, y = ly + lh - 12.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Gamma_c ~ {:.2} J</text>"##, rep.critical_gamma_over_j, x = lx + 230.0, y = ly + 22.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Precession ratio Gamma / J</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Nematic order S_2</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. 5-mechanism roundness comparison (S_2)");
    let short = ["Control", "Prec=8", "Frust", "S2 shell", "T/J=1.1"];
    let bw = 46.0;
    let gap = (rw - 5.0 * bw) / 6.0;
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for (i, m) in rep.mechanisms.iter().enumerate() {
        let bx = rx + gap + (i as f64) * (bw + gap);
        let bh = (m.mean_s2 / 1.05) * rh;
        let by = ry + rh - bh.max(2.0);
        let col = if m.mean_s2 < 0.25 { C_GREEN } else if m.mean_s2 < 0.50 { C_ORANGE } else { C_RED };
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{bw:.1}" height="{h:.1}" fill="{col}"/>"##, h = bh.max(2.0));
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{INK}">{:.2}</text>"##, m.mean_s2, cx = bx + bw / 2.0, ty = by - 5.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, cx = bx + bw / 2.0, ty = ry + lh + 16.0, lbl = short[i]);
    }
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Nematic order S_2</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, &format!("Critical precession Gamma_c ~ {:.2} J; thermal transition T_c ~ {:.2} J. Closed S^2 shells achieve exact S_2 = 0.", rep.critical_gamma_over_j, rep.critical_t_over_j));
    fs::write(path, s)
}

fn heat_color(norm: f64) -> String {
    let t = norm.clamp(0.0, 1.0);
    let (r, g, b) = if t < 0.35 {
        let u = t / 0.35;
        (250.0 - 95.0 * u, 248.0 - 70.0 * u, 245.0 - 40.0 * u)
    } else if t < 0.72 {
        let u = (t - 0.35) / 0.37;
        (155.0 - 112.0 * u, 178.0 - 70.0 * u, 205.0 - 29.0 * u)
    } else {
        let u = (t - 0.72) / 0.28;
        (43.0 + 112.0 * u, 108.0 - 64.0 * u, 176.0 - 132.0 * u)
    };
    format!("#{:02x}{:02x}{:02x}", r.round() as u8, g.round() as u8, b.round() as u8)
}

pub fn write_fig5_sparc_morphology(path: &Path, rep: &SparcRealReport) -> std::io::Result<()> {
    let mut s = svg_header(
        &format!("Fig. 5 — SPARC BTFR &amp; Morphology Split ({}, n = {})", rep.source_label, rep.n_vflat_kept),
        "Testing whether disturbed/irregular galaxies sit further from D = 2 than settled spirals (with 1,000-resample bootstrap errors)",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. log10(V_flat) vs. log10(M_b / M_sun)");
    let (x_lo, x_hi, y_lo, y_hi) = (7.2_f64, 11.8_f64, 1.3_f64, 2.55_f64);
    for xv in [8.0, 9.0, 10.0, 11.0] {
        let xx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{xx:.1}" y1="{ly}" x2="{xx:.1}" y2="{y2}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{xv:.0}</text>"##, ty = ly + lh + 15.0);
    }
    for yv in [1.4, 1.7, 2.0, 2.3] {
        let yy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{yv:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for g in &rep.galaxies {
        let px = map_lin(g.m_b_msun.log10().clamp(x_lo, x_hi), x_lo, x_hi, lx, lx + lw);
        let py = map_lin(g.v_flat_kms.log10().clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let col = if g.hubble_t <= 5 { C_BLUE } else if g.hubble_t >= 8 { C_ORANGE } else { C_GREY };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.0" fill="{col}" fill-opacity="0.72"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Blue: Settled spirals (T&lt;=5, n={})</text>"##, rep.morph_split.settled.count, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ORANGE}">Orange: Irregular/dwarf (T&gt;=8, n={})</text>"##, rep.morph_split.disturbed.count, x = lx + 12.0, y = ly + 32.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(M_b / M_sun)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(V_flat / km s^-1)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Effective D_btfr = 1 / (2 beta) by group");
    let (d_lo, d_hi) = (1.4_f64, 2.7_f64);
    for dv in [1.6, 1.8, 2.0, 2.2, 2.4, 2.6] {
        let yy = map_lin(dv, d_lo, d_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{dv:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    let y2 = map_lin(2.0, d_lo, d_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y2:.1}" x2="{x2}" y2="{y2:.1}" stroke="{C_GREEN}" stroke-width="1.5" stroke-dasharray="5,3"/>"##, x2 = rx + rw);
    let items = [
        ("All", &rep.all_fit, INK),
        ("T&lt;=5", &rep.morph_split.settled, C_BLUE),
        ("T&gt;=8", &rep.morph_split.disturbed, C_ORANGE),
        ("Q=1", &rep.quality_split.settled, C_BLUE),
        ("Q&gt;=2", &rep.quality_split.disturbed, C_RED),
    ];
    for (i, &(lbl, fit, col)) in items.iter().enumerate() {
        let cx = rx + (i as f64 + 0.5) * (rw / 5.0);
        let ym = map_lin(fit.d_btfr.clamp(d_lo, d_hi), d_lo, d_hi, ry + rh, ry);
        let ylo = map_lin((fit.d_btfr - fit.d_btfr_err).clamp(d_lo, d_hi), d_lo, d_hi, ry + rh, ry);
        let yhi = map_lin((fit.d_btfr + fit.d_btfr_err).clamp(d_lo, d_hi), d_lo, d_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{ylo:.1}" x2="{cx:.1}" y2="{yhi:.1}" stroke="{col}" stroke-width="2.2"/>"##);
        let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{ym:.1}" r="5.0" fill="{col}" stroke="#fff" stroke-width="1.0"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9" text-anchor="middle" fill="{col}">{:.2}</text>"##, fit.d_btfr, ty = yhi - 8.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty}" font-size="9.5" text-anchor="middle" fill="{INK}">{lbl}</text>"##, ty = ry + rh + 16.0);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{C_GREEN}">D = 2.0 reference</text>"##, x = rx + 10.0, y = y2 - 6.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">D_btfr = 1 / (2 beta)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "All: D={:.2}+-{:.2}; Morph delta={:+.2} (z={:+.2}); Quality delta={:+.2} (z={:+.2}).",
            rep.all_fit.d_btfr, rep.all_fit.d_btfr_err, rep.morph_split.delta_d, rep.morph_split.z_score, rep.quality_split.delta_d, rep.quality_split.z_score
        ),
    );
    fs::write(path, s)
}

pub fn write_fig6_bullet_2d_map(path: &Path, rep: &ShellLensing2DReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 6 — 80x48 2D Bullet Cluster Convergence Maps (kappa)",
        "Direct grid comparison: baryon-pinned Regime B (left, offset ~0) vs. Detached S^2 Horizon Shells (right, round &amp; offset)",
    );
    let max_k = rep
        .kappa_s2
        .iter()
        .chain(rep.kappa_b.iter())
        .copied()
        .fold(0.0_f64, f64::max)
        .max(1.0e-6);

    let panels = [
        (64.0, 92.0, 368.0, 290.0, "A. Pure Regime B (baryon-pinned)", &rep.kappa_b, &rep.metrics[0]),
        (496.0, 92.0, 368.0, 290.0, "B. Detached S^2 Horizon Shells", &rep.kappa_s2, &rep.metrics[1]),
    ];
    for &(px, py, pw, ph, title, grid, met) in &panels {
        panel_box(&mut s, px, py, pw, ph, title);
        let cw = pw / (NX as f64);
        let ch = ph / (NY as f64);
        for iy in 0..NY {
            for ix in 0..NX {
                let v = (grid[iy * NX + ix] / max_k).sqrt(); // sqrt stretch reveals faint halos
                let col = heat_color(v);
                let rx = px + (ix as f64) * cw;
                let ry = py + ((NY - 1 - iy) as f64) * ch;
                let _ = writeln!(s, r##"<rect x="{rx:.1}" y="{ry:.1}" width="{w:.2}" height="{h:.2}" fill="{col}"/>"##, w = cw + 0.3, h = ch + 0.3);
            }
        }
        // Mark shocked X-ray gas peak (white x) and lensing peak (gold circle).
        let gx = map_lin(rep.gas_sub_x_kpc, X_MIN, X_MAX, px, px + pw);
        let gy = map_lin(0.0, Y_MIN, Y_MAX, py + ph, py);
        let lx = map_lin(met.peak_x_kpc, X_MIN, X_MAX, px, px + pw);
        let ly = map_lin(met.peak_y_kpc, Y_MIN, Y_MAX, py + ph, py);
        let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{y1:.1}" x2="{x2:.1}" y2="{y2:.1}" stroke="#ffffff" stroke-width="2.0"/>"##, x1 = gx - 5.0, y1 = gy - 5.0, x2 = gx + 5.0, y2 = gy + 5.0);
        let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{y1:.1}" x2="{x2:.1}" y2="{y2:.1}" stroke="#ffffff" stroke-width="2.0"/>"##, x1 = gx - 5.0, y1 = gy + 5.0, x2 = gx + 5.0, y2 = gy - 5.0);
        let _ = writeln!(s, r##"<circle cx="{lx:.1}" cy="{ly:.1}" r="5.0" fill="#ecc94b" stroke="#1f2933" stroke-width="1.2"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{INK}">offset = {:.0} kpc · M_L/M_g = {:.2}x · e = {:.3}</text>"##, met.offset_from_gas_kpc, met.aperture_lens_to_gas, met.subcluster_ellipticity, cx = px + pw / 2.0, ty = py + ph + 20.0);
    }

    let _ = writeln!(s, r##"<text x="450" y="446" font-size="10.5" text-anchor="middle" fill="{MUTED}">White x: shocked X-ray subcluster gas peak (+70 kpc) · Gold dot: lensing convergence peak (R = 250 kpc aperture)</text>"##);
    svg_footer(
        &mut s,
        &format!(
            "Grid 80x48 (x in [-800, 800], y in [-480, 480] kpc). Detached S^2 hits {:.0} kpc offset &amp; {:.2}x lensing/gas with e={:.3}.",
            rep.metrics[1].offset_from_gas_kpc, rep.metrics[1].aperture_lens_to_gas, rep.metrics[1].subcluster_ellipticity
        ),
    );
    fs::write(path, s)
}

pub fn write_fig7_patch_halo_3d(path: &Path, rep: &PatchHalo3DReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 7 — 512-Patch 3D Spatial Halo with Orbital Precession Omega(r) = v_c / r",
        "Locally coupled Maier-Saupe alignment vs. radius-dependent precession across inner (2-12), mid (12-28), and outer (28-50 kpc) shells",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Radial order S_2 vs. coupling J_0");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for jv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5] {
        let xx = map_lin(jv, 0.0, 2.7, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{jv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    let y_rd = map_lin(0.25, 0.0, 1.05, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{lx}" y="{y_rd:.1}" width="{lw}" height="{hh:.1}" fill="{C_GREEN}" fill-opacity="0.14"/>"##, hh = ly + lh - y_rd);
    let p_in: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.7, lx, lx + lw), map_lin(r.s2_inner, 0.0, 1.05, ly + lh, ly))).collect();
    let p_mid: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.7, lx, lx + lw), map_lin(r.s2_mid, 0.0, 1.05, ly + lh, ly))).collect();
    let p_out: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.7, lx, lx + lw), map_lin(r.s2_outer, 0.0, 1.05, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p_in, C_GREEN, 2.4, ""));
    let _ = writeln!(s, "{}", polyline(&p_mid, C_BLUE, 2.2, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p_out, C_RED, 2.4, ""));
    for &(px, py) in &p_in { let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.4" fill="{C_GREEN}"/>"##); }
    for &(px, py) in &p_out { let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.4" fill="{C_RED}"/>"##); }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">Inner (2-12 kpc, fast Omega)</text>"##, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Mid (12-28 kpc)</text>"##, x = lx + 12.0, y = ly + 32.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_RED}">Outer (28-50 kpc, slow Omega)</text>"##, x = lx + 12.0, y = ly + 46.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Local alignment coupling J_0</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Nematic order S_2</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Strong coupling J_0 = 2.5: Omega=0 vs Omega(r)");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    let strong = rep.sweep.last().unwrap();
    let bars = [
        ("No prec", rep.control_no_prec.s2_global, C_RED),
        ("Inner", strong.s2_inner, C_GREEN),
        ("Mid", strong.s2_mid, C_BLUE),
        ("Outer", strong.s2_outer, C_ORANGE),
    ];
    let bw = 54.0;
    let gap = (rw - 4.0 * bw) / 5.0;
    for (i, &(lbl, val, col)) in bars.iter().enumerate() {
        let bx = rx + gap + (i as f64) * (bw + gap);
        let bh = (val / 1.05) * rh;
        let by = ry + rh - bh.max(2.0);
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{bw:.1}" height="{h:.1}" fill="{col}"/>"##, h = bh.max(2.0));
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{INK}">{val:.2}</text>"##, cx = bx + bw / 2.0, ty = by - 5.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, cx = bx + bw / 2.0, ty = ry + rh + 16.0);
    }
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Nematic order S_2</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "N={} patches, {} steps. At J_0=2.5: no-precession control S_2={:.2} vs. inner={:.2}, outer={:.2}.",
            rep.n_patches, rep.n_steps, rep.control_no_prec.s2_global, strong.s2_inner, strong.s2_outer
        ),
    );
    fs::write(path, s)
}

pub fn write_fig8_sparc_rar(path: &Path, rep: &SparcRarReport) -> std::io::Result<()> {
    let mut s = svg_header(
        &format!("Fig. 8 — Full SPARC Radial Acceleration Relation ({}, n = {})", rep.source_label, rep.n_points_kept),
        "Parameter-free a_H(0) = c H_0 / (2pi) vs. 1-param RAR, Fold+Bulk, and Pure Linear 3D Bulk across high-g and deep-2D regimes",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. log10(g_obs) vs. log10(g_bar) [m/s^2]");
    let (lo, hi) = (-12.7_f64, -8.5_f64);
    for v in [-12.0, -11.0, -10.0, -9.0] {
        let xx = map_lin(v, lo, hi, lx, lx + lw);
        let yy = map_lin(v, lo, hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{xx:.1}" y1="{ly}" x2="{xx:.1}" y2="{y2}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{v:.0}</text>"##, ty = ly + lh + 15.0);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    // Plot every 3rd point when dense so SVG stays fast & crisp (~900 dots for real SPARC).
    let step = (rep.points.len() / 900).max(1);
    for (i, p) in rep.points.iter().enumerate() {
        if i % step != 0 {
            continue;
        }
        let px = map_lin(p.g_bar_si.log10().clamp(lo, hi), lo, hi, lx, lx + lw);
        let py = map_lin(p.g_obs_si.log10().clamp(lo, hi), lo, hi, ly + lh, ly);
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="1.8" fill="{C_GREY}" fill-opacity="0.45"/>"##);
    }
    let diag: Vec<_> = (0..=20).map(|i| { let v = lo + (hi - lo) * (i as f64) / 20.0; (map_lin(v, lo, hi, lx, lx + lw), map_lin(v, lo, hi, ly + lh, ly)) }).collect();
    let ah_pts: Vec<_> = (0..=40).map(|i| { let lg = lo + (hi - lo) * (i as f64) / 40.0; let lo_p = rar_pred(10.0_f64.powf(lg), A_H0_SI).log10(); (map_lin(lg, lo, hi, lx, lx + lw), map_lin(lo_p.clamp(lo, hi), lo, hi, ly + lh, ly)) }).collect();
    let fit_pts: Vec<_> = (0..=40).map(|i| { let lg = lo + (hi - lo) * (i as f64) / 40.0; let lo_p = rar_pred(10.0_f64.powf(lg), rep.best_g_dag_si).log10(); (map_lin(lg, lo, hi, lx, lx + lw), map_lin(lo_p.clamp(lo, hi), lo, hi, ly + lh, ly)) }).collect();
    let _ = writeln!(s, "{}", polyline(&diag, INK, 1.3, "4,3"));
    let _ = writeln!(s, "{}", polyline(&fit_pts, C_ORANGE, 2.0, "6,3"));
    let _ = writeln!(s, "{}", polyline(&ah_pts, C_BLUE, 2.3, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Blue: a_H(0) = 1.042e-10 (0 params)</text>"##, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ORANGE}">Orange: 1-param fit g_dag = {:.2e}</text>"##, rep.best_g_dag_si, x = lx + 12.0, y = ly + 32.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Dashed: 1:1 Newton line</text>"##, x = lx + 12.0, y = ly + 46.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(g_bar / m s^-2)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(g_obs / m s^-2)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Model RMS scatter (dex): all / high-g / low-g");
    let max_r = rep.models.iter().map(|m| m.rms_dex.max(m.rms_low_g)).fold(0.30_f64, f64::max) * 1.15;
    for v in [0.0, 0.1, 0.2, 0.3, 0.4] {
        if v <= max_r {
            let yy = map_lin(v, 0.0, max_r, ry + rh, ry);
            let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
            let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
        }
    }
    let short = ["a_H(0)", "RAR 1p", "Fold+Bulk", "Lin Bulk"];
    let gw = rw / 4.0;
    for (i, m) in rep.models.iter().enumerate() {
        let cx = rx + (i as f64 + 0.5) * gw;
        let bw = 18.0;
        let h_all = (m.rms_dex / max_r) * rh;
        let h_hi = (m.rms_high_g / max_r) * rh;
        let h_lo = (m.rms_low_g / max_r) * rh;
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{h_all:.1}" fill="{C_BLUE}"/>"##, x = cx - 28.0, y = ry + rh - h_all);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{h_hi:.1}" fill="{C_GREEN}"/>"##, x = cx - 9.0, y = ry + rh - h_hi);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{h_lo:.1}" fill="{C_ORANGE}"/>"##, x = cx + 10.0, y = ry + rh - h_lo);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9" text-anchor="middle" fill="{INK}">{:.3}</text>"##, m.rms_dex, ty = ry + rh - h_all.max(h_hi).max(h_lo) - 6.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty}" font-size="9.5" text-anchor="middle" fill="{INK}">{lbl}</text>"##, ty = ry + lh + 16.0, lbl = short[i]);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Blue: All (n={})</text>"##, rep.n_points_kept, x = rx + 12.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">Green: High-g ({})</text>"##, rep.n_high_g, x = rx + 114.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ORANGE}">Orange: Low-g ({})</text>"##, rep.n_low_g, x = rx + 226.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">RMS residual (dex)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "2-param fit forces f_bulk = {:.2}. Settled (T&lt;=5) RMS = {:.3} dex vs. irregular (T&gt;=8) = {:.3} dex.",
            rep.best_f_bulk, rep.rms_settled_t5, rep.rms_irreg_t8
        ),
    );
    fs::write(path, s)
}

pub fn write_fig9_merger_2048(path: &Path, rep: &PatchMerger2048Report) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 9 — 2,048-Patch 3D Spatial Halo &amp; Post-Merger Relaxation",
        "Equilibrium radial phase separation (left) and coherent tidal merger kick relaxation at J_0 = 0.8 (right)",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Equilibrium S_2 vs. coupling J_0 (N = 2048)");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for jv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5] {
        let xx = map_lin(jv, 0.0, 2.65, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{jv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    let y_rd = map_lin(0.25, 0.0, 1.05, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{lx}" y="{y_rd:.1}" width="{lw}" height="{hh:.1}" fill="{C_GREEN}" fill-opacity="0.14"/>"##, hh = ly + lh - y_rd);
    let p_in: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.65, lx, lx + lw), map_lin(r.s2_inner, 0.0, 1.05, ly + lh, ly))).collect();
    let p_mid: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.65, lx, lx + lw), map_lin(r.s2_mid, 0.0, 1.05, ly + lh, ly))).collect();
    let p_out: Vec<_> = rep.sweep.iter().map(|r| (map_lin(r.j0, 0.0, 2.65, lx, lx + lw), map_lin(r.s2_outer, 0.0, 1.05, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p_in, C_GREEN, 2.4, ""));
    let _ = writeln!(s, "{}", polyline(&p_mid, C_BLUE, 2.2, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p_out, C_RED, 2.4, ""));
    for &(px, py) in &p_in { let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.2" fill="{C_GREEN}"/>"##); }
    for &(px, py) in &p_out { let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.2" fill="{C_RED}"/>"##); }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">Inner (2-12 kpc)</text>"##, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Mid (12-28 kpc)</text>"##, x = lx + 12.0, y = ly + 32.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_RED}">Outer (28-50 kpc)</text>"##, x = lx + 12.0, y = ly + 46.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Local alignment coupling J_0</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Nematic order S_2</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Tidal merger kick &amp; relaxation (J_0 = 0.8)");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for st in [0, 100, 200, 300, 400] {
        let xx = map_lin(st as f64, 0.0, 450.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{st}</text>"##, ty = ry + rh + 15.0);
    }
    let x_k = map_lin(rep.kick_step as f64, 0.0, 450.0, rx, rx + rw);
    let _ = writeln!(s, r##"<line x1="{x_k:.1}" y1="{ry:.1}" x2="{x_k:.1}" y2="{y2:.1}" stroke="{C_GREY}" stroke-dasharray="4,3" stroke-width="1.4"/>"##, y2 = ry + rh);
    let t_in: Vec<_> = rep.merger_trace.iter().map(|p| (map_lin(p.step as f64, 0.0, 450.0, rx, rx + rw), map_lin(p.s2_inner, 0.0, 1.05, ry + rh, ry))).collect();
    let t_out: Vec<_> = rep.merger_trace.iter().map(|p| (map_lin(p.step as f64, 0.0, 450.0, rx, rx + rw), map_lin(p.s2_outer, 0.0, 1.05, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&t_out, C_RED, 2.3, ""));
    let _ = writeln!(s, "{}", polyline(&t_in, C_GREEN, 2.3, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">Inner tau_1/2 = {} steps</text>"##, rep.tau_half_inner_steps, x = rx + 136.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_RED}">Outer tau_1/2 = {} steps</text>"##, rep.tau_half_outer_steps, x = rx + 136.0, y = ry + 34.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{y}" font-size="9" text-anchor="end" fill="{MUTED}">Merger kick</text>"##, tx = x_k - 6.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Timestep</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Nematic order S_2(t)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "N=2,048 patches: inner core heals faster (tau_1/2 = {} steps) than outer halo ({} steps) after coherent tidal alignment.",
            rep.tau_half_inner_steps, rep.tau_half_outer_steps
        ),
    );
    fs::write(path, s)
}

pub fn write_fig10_sparc_loocv_ml(path: &Path, rep: &crate::sparc_cv_ml::SparcCvMlReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "SPARC Leave-One-Galaxy-Out CV and Stellar M/L Sensitivity",
        &format!(
            "{} ({} gal, {} pts)  |  paired dRMS = {:.5} [{:.5}, {:.5}]  |  CI crosses 0: {}",
            rep.source_label, rep.n_galaxies, rep.n_points,
            rep.paired_delta_mean, rep.paired_ci_low, rep.paired_ci_high, rep.ci_crosses_zero
        ),
    );

    // Panel A: LOO-CV RMS comparison at Upsilon_disk = 0.5
    let lx = 68.0;
    let ly = 104.0;
    let lw = 368.0;
    let lh = 310.0;
    panel_box(&mut s, lx, ly, lw, lh, "A. Out-of-sample LOO-CV RMS (Upsilon_disk=0.5)");
    let bars = [
        ("a_H(0) (0p)", rep.loocv_rms_ah0, C_GREEN),
        ("1p g_dag", rep.loocv_rms_1p, C_BLUE),
        ("2p Fold+Bulk", rep.loocv_rms_2p, C_ORANGE),
    ];
    let ymax = bars.iter().map(|b| b.1).fold(0.18_f64, f64::max) * 1.2;
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = ly + lh - f * lh;
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.3}</text>"##, tx = lx - 6.0, ty = gy + 4.0, v = f * ymax);
    }
    let slot = lw / 3.0;
    let bw = slot * 0.56;
    for (i, (lbl, val, col)) in bars.iter().enumerate() {
        let cx = lx + ((i as f64) + 0.5) * slot;
        let bh = (val / ymax) * lh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{bw:.1}" height="{bh:.1}" fill="{col}" rx="2"/>"##, bx = cx - bw * 0.5, by = ly + lh - bh);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="11" text-anchor="middle" fill="{INK}">{val:.4}</text>"##, ty = ly + lh - bh - 6.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, ty = ly + lh + 18.0);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{cy:.1}" font-size="11" text-anchor="middle" fill="{MUTED}">Model (matched 21-point g_dag grid)</text>"##, cx = lx + lw * 0.5, cy = ly + lh + 38.0);

    // Panel B: Fitted f_bulk vs stellar M/L (Upsilon_disk = 0.3, 0.5, 0.7)
    let rx = 496.0;
    let ry = 104.0;
    let rw = 368.0;
    let rh = 310.0;
    panel_box(&mut s, rx, ry, rw, rh, "B. Fitted f_bulk across stellar M/L (Upsilon_disk)");
    let fmax = rep.ml_sweep.iter().map(|m| m.best_f_bulk).fold(0.4_f64, f64::max) * 1.25;
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = ry + rh - f * rh;
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = gy + 4.0, v = f * fmax);
    }
    let rslot = rw / (rep.ml_sweep.len() as f64);
    let rbw = rslot * 0.52;
    for (i, m) in rep.ml_sweep.iter().enumerate() {
        let cx = rx + ((i as f64) + 0.5) * rslot;
        let bh = (m.best_f_bulk / fmax) * rh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{rbw:.1}" height="{bh:.1}" fill="{C_RED}" rx="2"/>"##, bx = cx - rbw * 0.5, by = ry + rh - bh);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="11" text-anchor="middle" fill="{INK}">{v:.2}</text>"##, ty = (ry + rh - bh - 6.0).max(ry + 14.0), v = m.best_f_bulk);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">{u:.1}</text>"##, ty = ry + rh + 18.0, u = m.upsilon_disk);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{cy:.1}" font-size="11" text-anchor="middle" fill="{MUTED}">Upsilon_disk (Upsilon_bul = 1.4 x Upsilon_disk)</text>"##, cx = rx + rw * 0.5, cy = ry + rh + 38.0);

    svg_footer(
        &mut s,
        &format!(
            "Morphology joined before V_flat cut ({} catalog Hubble types, {} pts with T). f_bulk trades directly against stellar M/L.",
            rep.n_catalog_hubble, rep.n_with_hubble
        ),
    );
    fs::write(path, s)
}

pub fn write_fig11_btfr_lelli2019(
    path: &Path,
    rep: &crate::sparc_btfr_lelli2019::Btfr2019Report,
) -> std::io::Result<()> {
    let vf = &rep.fits[0];
    let mut s = svg_header(
        "Lelli+ (2019) BTFR Dimensionality Across 7 Velocity Definitions",
        &format!(
            "{} ({} rows)  |  Vf: beta={:.3}+/-{:.3}, D={:.3}+/-{:.3}, RMS={:.3} dex",
            rep.source_label, rep.n_total_parsed, vf.beta_orth, vf.beta_orth_err, vf.d_eff, vf.d_eff_err, vf.rms_orth_dex
        ),
    );

    // Panel A: Implied D_eff = beta / (beta - 2) with bootstrap error bars
    let lx = 68.0;
    let ly = 104.0;
    let lw = 388.0;
    let lh = 310.0;
    panel_box(&mut s, lx, ly, lw, lh, "A. Implied dimension D_eff = beta / (beta - 2)");
    let dmin = 1.4;
    let dmax = 3.4;
    for dv in [1.5, 2.0, 2.5, 3.0] {
        let gy = map_lin(dv, dmin, dmax, ly + lh, ly);
        let dash = if (dv - 2.0).abs() < 1e-6 || (dv - 3.0).abs() < 1e-6 { "4,3" } else { "" };
        let col = if (dv - 2.0).abs() < 1e-6 { C_BLUE } else if (dv - 3.0).abs() < 1e-6 { C_RED } else { GRID };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}" stroke-dasharray="{dash}" stroke-width="1.2"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{dv:.1}</text>"##, tx = lx - 6.0, ty = gy + 4.0);
    }
    let slot = lw / (rep.fits.len() as f64);
    for (i, f) in rep.fits.iter().enumerate() {
        let cx = lx + ((i as f64) + 0.5) * slot;
        let cy = map_lin(f.d_eff.clamp(dmin, dmax), dmin, dmax, ly + lh, ly);
        let y_lo = map_lin((f.d_eff - f.d_eff_err).clamp(dmin, dmax), dmin, dmax, ly + lh, ly);
        let y_hi = map_lin((f.d_eff + f.d_eff_err).clamp(dmin, dmax), dmin, dmax, ly + lh, ly);
        let col = if i <= 1 { C_BLUE } else if i <= 3 { C_ORANGE } else { C_GREEN };
        let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{y_lo:.1}" x2="{cx:.1}" y2="{y_hi:.1}" stroke="{col}" stroke-width="2"/>"##);
        let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="4.5" fill="{col}" stroke="#ffffff" stroke-width="1"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, ty = ly + lh + 16.0, lbl = f.label);
    }
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{C_BLUE}">D=2 (flat plateau)</text>"##, tx = lx + lw - 102.0, ty = map_lin(2.0, dmin, dmax, ly + lh, ly) + 12.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{C_RED}">D=3 (Newtonian core)</text>"##, tx = lx + 6.0, ty = map_lin(3.0, dmin, dmax, ly + lh, ly) - 5.0);

    // Panel B: Vertical scatter RMS (dex)
    let rx = 498.0;
    let ry = 104.0;
    let rw = 368.0;
    let rh = 310.0;
    panel_box(&mut s, rx, ry, rw, rh, "B. BTFR vertical scatter RMS (dex)");
    let rmax = rep.fits.iter().map(|f| f.rms_orth_dex).fold(0.25_f64, f64::max) * 1.25;
    for i in 0..=4 {
        let frac = (i as f64) / 4.0;
        let gy = ry + rh - frac * rh;
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = gy + 4.0, v = frac * rmax);
    }
    let rslot = rw / (rep.fits.len() as f64);
    let bw = rslot * 0.58;
    for (i, f) in rep.fits.iter().enumerate() {
        let cx = rx + ((i as f64) + 0.5) * rslot;
        let bh = (f.rms_orth_dex / rmax) * rh;
        let col = if i <= 1 { C_BLUE } else if i <= 3 { C_ORANGE } else { C_GREEN };
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{bw:.1}" height="{bh:.1}" fill="{col}" rx="2"/>"##, bx = cx - bw * 0.5, by = ry + rh - bh);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{INK}">{v:.2}</text>"##, ty = ry + rh - bh - 5.0, v = f.rms_orth_dex);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, ty = ry + rh + 16.0, lbl = f.label);
    }

    svg_footer(
        &mut s,
        "Deming-orthogonal fits with 150-resample bootstrap errors. Outer flat/max speeds sit near D=2; inner radii trend shallower toward D=3.",
    );
    fs::write(path, s)
}

pub fn write_fig12_sparc_sb_mdar(path: &Path, rep: &SparcSbMdarReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "SPARC Mass-Discrepancy Relation: HSB vs. LSB &amp; Local RAR Slope",
        &format!(
            "{} | {} gal ({} HSB / {} LSB), {} pts | d(HSB-LSB)={:+.4} dex (z={:+.2}) | a_H(0) RMS={:.4}",
            rep.source_label, rep.n_galaxies, rep.n_hsb_gal, rep.n_lsb_gal, rep.n_points,
            rep.delta_hsb_minus_lsb, rep.welch_z, rep.rms_ah0_dex
        ),
    );

    // Panel A: log10(g_obs/g_bar) vs log10(g_bar)
    let lx = 68.0;
    let ly = 104.0;
    let lw = 382.0;
    let lh = 310.0;
    panel_box(&mut s, lx, ly, lw, lh, "A. Mass discrepancy D = g_obs / g_bar (HSB vs. LSB)");
    let (xmin, xmax) = (-12.4_f64, -8.3_f64);
    let (ymin, ymax) = (-0.25_f64, 1.55_f64);
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = ly + lh - f * lh;
        let yv = ymin + f * (ymax - ymin);
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{MUTED}">{yv:.2}</text>"##, tx = lx - 6.0, ty = gy + 3.5);
    }
    for xv in [-12.0, -11.0, -10.0, -9.0] {
        let gx = map_lin(xv, xmin, xmax, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ly:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{xv:.0}</text>"##, ty = ly + lh + 15.0);
    }
    for &(lg, lm, is_hsb) in &rep.scatter {
        if lg < xmin || lg > xmax || lm < ymin || lm > ymax {
            continue;
        }
        let cx = map_lin(lg, xmin, xmax, lx, lx + lw);
        let cy = map_lin(lm, ymin, ymax, ly + lh, ly);
        let col = if is_hsb { C_ORANGE } else { C_BLUE };
        let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="2.0" fill="{col}" fill-opacity="0.48"/>"##);
    }
    let mut curve = String::new();
    for k in 0..=80 {
        let lg = xmin + ((k as f64) / 80.0) * (xmax - xmin);
        let ld = rar_d_pred(10.0_f64.powf(lg), A_H0_SI).log10();
        let cx = map_lin(lg, xmin, xmax, lx, lx + lw);
        let cy = map_lin(ld.clamp(ymin, ymax), ymin, ymax, ly + lh, ly);
        let _ = write!(curve, "{}{cx:.1},{cy:.1} ", if k == 0 { "M" } else { "L" });
    }
    let _ = writeln!(s, r##"<path d="{curve}" fill="none" stroke="{INK}" stroke-width="2.3"/>"##);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.2" fill="{C_ORANGE}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{INK}">HSB (SB >= {sb:.0})</text>"##, x = lx + lw - 134.0, y = ly + 18.0, tx = lx + lw - 126.0, ty = ly + 22.0, sb = rep.median_sb_eff);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.2" fill="{C_BLUE}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{INK}">LSB (SB &lt; {sb:.0})</text>"##, x = lx + lw - 134.0, y = ly + 34.0, tx = lx + lw - 126.0, ty = ly + 38.0, sb = rep.median_sb_eff);
    let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{y:.1}" x2="{x2:.1}" y2="{y:.1}" stroke="{INK}" stroke-width="2.3"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{INK}">Zero-param a_H(0)</text>"##, x1 = lx + lw - 140.0, x2 = lx + lw - 124.0, y = ly + 50.0, tx = lx + lw - 118.0, ty = ly + 54.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">log10(g_bar / m s^-2)</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);

    // Panel B: Local RAR slope s_RAR = d log10(g_obs) / d log10(g_bar)
    let rx = 498.0;
    let ry = 104.0;
    let rw = 368.0;
    let rh = 310.0;
    panel_box(&mut s, rx, ry, rw, rh, "B. Local RAR slope d log g_obs / d log g_bar");
    let (smin, smax) = (0.35_f64, 1.15_f64);
    for sv in [0.4, 0.5, 0.6, 0.8, 1.0] {
        let gy = map_lin(sv, smin, smax, ry + rh, ry);
        let dash = if (sv - 0.5).abs() < 1e-6 || (sv - 1.0).abs() < 1e-6 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if (sv - 0.5).abs() < 1e-6 { C_BLUE } else if (sv - 1.0).abs() < 1e-6 { C_RED } else { GRID };
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{MUTED}">{sv:.2}</text>"##, tx = rx - 6.0, ty = gy + 3.5);
    }
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.2" fill="{C_BLUE}">s = 0.50 (2D pinned)</text>"##, tx = rx + 6.0, ty = map_lin(0.50, smin, smax, ry + rh, ry) + 12.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.2" fill="{C_RED}">s = 1.00 (3D Newtonian)</text>"##, tx = rx + 6.0, ty = map_lin(1.00, smin, smax, ry + rh, ry) - 5.0);

    let slot = rw / (rep.bins.len() as f64);
    let mut bpath = String::new();
    let mut first = true;
    for (i, b) in rep.bins.iter().enumerate() {
        let cx = rx + ((i as f64) + 0.5) * slot;
        let lbl_esc = b.label.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;");
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.2" text-anchor="middle" fill="{MUTED}">{lbl_esc}</text>"##, ty = ry + rh + 15.0);
        if b.s_rar.is_finite() {
            let cy = map_lin(b.s_rar.clamp(smin, smax), smin, smax, ry + rh, ry);
            let _ = write!(bpath, "{}{cx:.1},{cy:.1} ", if first { "M" } else { "L" });
            first = false;
        }
    }
    let _ = writeln!(s, r##"<path d="{bpath}" fill="none" stroke="{C_GREEN}" stroke-width="2.4"/>"##);
    for (i, b) in rep.bins.iter().enumerate() {
        if b.s_rar.is_finite() {
            let cx = rx + ((i as f64) + 0.5) * slot;
            let cy = map_lin(b.s_rar.clamp(smin, smax), smin, smax, ry + rh, ry);
            let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="4.2" fill="{C_GREEN}" stroke="#ffffff" stroke-width="1"/>"##);
            let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="middle" fill="{INK}">{v:.2}</text>"##, ty = cy - 8.0, v = b.s_rar);
        }
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">g_bar / a_H(0) bin</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 34.0);

    svg_footer(
        &mut s,
        "SPARC MassModels (Upsilon_disk=0.50, Upsilon_bul=0.70) joined with SBeff. Zero-parameter a_H(0) vs McGaugh a0 reported in RESULTS.md §12.",
    );
    fs::write(path, s)
}

pub fn write_fig13_sparc_galaxy_radial(path: &Path, rep: &GalaxyRadialReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Within-Galaxy Radial Discrepancy &amp; Bridge-Galaxy RAR Slope Shift",
        &format!(
            "{} | {} gal ({:.0}% rise outward) | tilt={:+.4} (z={:+.2}) | {} bridge gal: s_in {:.2} vs s_out {:.2}",
            rep.source_label, rep.n_qualifying, rep.frac_delta_d_pos * 100.0,
            rep.mean_tilt_ah0, rep.tilt_z, rep.n_bridge, rep.mean_s_inner, rep.mean_s_outer
        ),
    );

    // Panel A: Paired histogram of delta log10 D vs a_H(0) radial tilt
    let lx = 68.0;
    let ly = 104.0;
    let lw = 382.0;
    let lh = 310.0;
    panel_box(&mut s, lx, ly, lw, lh, "A. Paired outer - inner shifts per galaxy");
    let (xmin, xmax) = (-0.45_f64, 0.85_f64);
    let nbins = 20usize;
    let bw = (xmax - xmin) / (nbins as f64);
    let mut h_d = vec![0usize; nbins];
    let mut h_t = vec![0usize; nbins];
    for &v in &rep.delta_log_d_vals {
        let idx = ((v - xmin) / bw).floor().clamp(0.0, (nbins - 1) as f64) as usize;
        h_d[idx] += 1;
    }
    for &v in &rep.tilt_vals {
        let idx = ((v - xmin) / bw).floor().clamp(0.0, (nbins - 1) as f64) as usize;
        h_t[idx] += 1;
    }
    let hmax = h_d.iter().chain(h_t.iter()).copied().max().unwrap_or(1).max(1) as f64 * 1.15;
    for i in 0..=4 {
        let f = (i as f64) / 4.0;
        let gy = ly + lh - f * lh;
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = gy + 3.5, v = f * hmax);
    }
    let px_bw = lw / (nbins as f64);
    for b in 0..nbins {
        let bx = lx + (b as f64) * px_bw;
        let hd = ((h_d[b] as f64) / hmax) * lh;
        let ht = ((h_t[b] as f64) / hmax) * lh;
        if hd > 0.0 {
            let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{w:.1}" height="{hd:.1}" fill="{C_ORANGE}" fill-opacity="0.58"/>"##, by = ly + lh - hd, w = px_bw - 1.0);
        }
        if ht > 0.0 {
            let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{w:.1}" height="{ht:.1}" fill="{C_BLUE}" fill-opacity="0.55"/>"##, by = ly + lh - ht, w = px_bw - 1.0);
        }
    }
    let x0 = map_lin(0.0, xmin, xmax, lx, lx + lw);
    let _ = writeln!(s, r##"<line x1="{x0:.1}" y1="{ly:.1}" x2="{x0:.1}" y2="{y2:.1}" stroke="{INK}" stroke-dasharray="4,3"/>"##, y2 = ly + lh);
    for xv in [-0.4, 0.0, 0.4, 0.8] {
        let gx = map_lin(xv, xmin, xmax, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{xv:+.1}</text>"##, ty = ly + lh + 15.0);
    }
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="10" height="8" fill="{C_ORANGE}" fill-opacity="0.7"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.2" fill="{INK}">d log10 D (out-in)</text>"##, x = lx + lw - 142.0, y = ly + 14.0, tx = lx + lw - 128.0, ty = ly + 22.0);
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="10" height="8" fill="{C_BLUE}" fill-opacity="0.7"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.2" fill="{INK}">a_H(0) residual tilt</text>"##, x = lx + lw - 142.0, y = ly + 29.0, tx = lx + lw - 128.0, ty = ly + 37.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">Within-galaxy shift (dex)</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);

    // Panel B: Bridge-galaxy paired slope comparison (s_outer vs s_inner)
    let rx = 498.0;
    let ry = 104.0;
    let rw = 368.0;
    let rh = 310.0;
    panel_box(&mut s, rx, ry, rw, rh, "B. Bridge galaxies: s_outer (&lt;a_H) vs s_inner (&gt;a_H)");
    let (smin, smax) = (0.0_f64, 1.5_f64);
    for sv in [0.0, 0.5, 1.0, 1.5] {
        let gy = map_lin(sv, smin, smax, ry + rh, ry);
        let dash = if (sv - 0.5).abs() < 1e-6 || (sv - 1.0).abs() < 1e-6 { r#" stroke-dasharray="4,4""# } else { "" };
        let col = if (sv - 0.5).abs() < 1e-6 { C_BLUE } else if (sv - 1.0).abs() < 1e-6 { C_RED } else { GRID };
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{MUTED}">{sv:.1}</text>"##, tx = rx - 6.0, ty = gy + 3.5);
    }
    let xo = rx + rw * 0.28;
    let xi = rx + rw * 0.72;
    for bp in &rep.bridge_pairs {
        let yo = map_lin(bp.s_outer.clamp(smin, smax), smin, smax, ry + rh, ry);
        let yi = map_lin(bp.s_inner.clamp(smin, smax), smin, smax, ry + rh, ry);
        let col = if bp.s_inner > bp.s_outer { C_GREEN } else { C_RED };
        let _ = writeln!(s, r##"<line x1="{xo:.1}" y1="{yo:.1}" x2="{xi:.1}" y2="{yi:.1}" stroke="{col}" stroke-opacity="0.38" stroke-width="1.2"/>"##);
        let _ = writeln!(s, r##"<circle cx="{xo:.1}" cy="{yo:.1}" r="2.6" fill="{C_BLUE}"/>"##);
        let _ = writeln!(s, r##"<circle cx="{xi:.1}" cy="{yi:.1}" r="2.6" fill="{C_ORANGE}"/>"##);
    }
    let ymo = map_lin(rep.mean_s_outer.clamp(smin, smax), smin, smax, ry + rh, ry);
    let ymi = map_lin(rep.mean_s_inner.clamp(smin, smax), smin, smax, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{xo:.1}" y1="{ymo:.1}" x2="{xi:.1}" y2="{ymi:.1}" stroke="{INK}" stroke-width="3.0"/>"##);
    let _ = writeln!(s, r##"<circle cx="{xo:.1}" cy="{ymo:.1}" r="5.0" fill="{INK}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{INK}">{v:.2}</text>"##, tx = xo - 8.0, ty = ymo + 3.5, v = rep.mean_s_outer);
    let _ = writeln!(s, r##"<circle cx="{xi:.1}" cy="{ymi:.1}" r="5.0" fill="{INK}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="start" fill="{INK}">{v:.2}</text>"##, tx = xi + 8.0, ty = ymi + 3.5, v = rep.mean_s_inner);
    let _ = writeln!(s, r##"<text x="{xo:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{MUTED}">Outer (g_bar &lt; a_H)</text>"##, ty = ry + rh + 16.0);
    let _ = writeln!(s, r##"<text x="{xi:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{MUTED}">Inner (g_bar &gt;= a_H)</text>"##, ty = ry + rh + 16.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">Within-galaxy region ({pct:.0}% steeper inside)</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 34.0, pct = rep.frac_inner_steeper * 100.0);

    svg_footer(
        &mut s,
        "Paired within-galaxy radial test (>=8 pts; bridge >=3 pts below 0.7 a_H and >=3 above 1.3 a_H). See RESULTS.md §13.",
    );
    fs::write(path, s)
}

pub fn write_fig14_sparc_matched_sb(path: &Path, rep: &MatchedSbReport) -> std::io::Result<()> {
    let w1 = &rep.windows[0];
    let w2 = &rep.windows[1];
    let mut s = svg_header(
        "Fig. 14 — Matched-Acceleration HSB vs. LSB Invariance (SPARC)",
        &format!(
            "0.03 &lt;= g_bar/a_H(0) &lt;= 0.30: {nh} HSB / {nl} LSB pts  |  delta = {d:+.4} dex (z = {z:+.2}, CI crosses 0: {cz})  |  RMS ratio = {rr:.2}x",
            nh = w2.n_hsb_pts, nl = w2.n_lsb_pts, d = w2.delta_hsb_minus_lsb,
            z = w2.welch_z, cz = w2.ci_crosses_zero, rr = w2.scatter_ratio_hsb_lsb
        ),
    );

    // Panel A: Residual vs log10(g_bar) in matched band 0.03..=0.30 a_H(0)
    let (lx, ly, lw, lh) = (66.0, 104.0, 396.0, 310.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Residuals inside 0.03 &lt;= g_bar/a_H(0) &lt;= 0.30");
    let x_lo = (0.03 * A_H0_SI).log10() - 0.06;
    let x_hi = (0.30 * A_H0_SI).log10() + 0.06;
    let (y_lo, y_hi) = (-0.70_f64, 0.55_f64);
    for yv in [-0.6, -0.4, -0.2, 0.0, 0.2, 0.4] {
        let gy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let dash = if yv.abs() < 1e-9 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if yv.abs() < 1e-9 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{MUTED}">{yv:+.1}</text>"##, tx = lx - 6.0, ty = gy + 3.5);
    }
    for xv in [-11.5, -11.2, -10.9, -10.6] {
        let gx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ly:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{xv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    for &(lgb, res, is_hsb) in &rep.scatter_w2 {
        let px = map_lin(lgb.clamp(x_lo, x_hi), x_lo, x_hi, lx, lx + lw);
        let py = map_lin(res.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let col = if is_hsb { C_ORANGE } else { C_BLUE };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="2.6" fill="{col}" fill-opacity="0.58"/>"##);
    }
    let yh = map_lin(w2.hsb_mean_resid.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
    let yl = map_lin(w2.lsb_mean_resid.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{yh:.1}" x2="{x2:.1}" y2="{yh:.1}" stroke="{C_ORANGE}" stroke-width="2.2"/>"##, x2 = lx + lw);
    let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{yl:.1}" x2="{x2:.1}" y2="{yl:.1}" stroke="{C_BLUE}" stroke-width="2.2" stroke-dasharray="4,3"/>"##, x2 = lx + lw);
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="160" height="36" rx="3" fill="#ffffff" fill-opacity="0.90" stroke="#e4e7eb" stroke-width="0.8"/>"##, x = lx + 6.0, y = ly + 5.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.5" fill="{C_ORANGE}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{INK}">HSB (med SBeff &gt;= {m:.0})</text>"##, x = lx + 14.0, y = ly + 16.0, tx = lx + 22.0, ty = ly + 19.5, m = rep.median_sb_eff);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.5" fill="{C_BLUE}"/><text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{INK}">LSB (&lt; {m:.0} L_sun/pc^2)</text>"##, x = lx + 14.0, y = ly + 31.0, tx = lx + 22.0, ty = ly + 34.5, m = rep.median_sb_eff);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">log10(g_bar [m s^-2])</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,20,{cy:.1})">log10(D_obs / D_aH0) (dex)</text>"##, cy = ly + lh * 0.5);

    // Panel B: Paired bootstrap CI forest plot + window comparison
    let (rx, ry, rw, rh) = (514.0, 104.0, 352.0, 310.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. HSB - LSB residual offset &amp; 95% CI");
    let (dx_lo, dx_hi) = (-0.18_f64, 0.18_f64);
    for xv in [-0.15, -0.10, -0.05, 0.0, 0.05, 0.10, 0.15] {
        let gx = map_lin(xv, dx_lo, dx_hi, rx, rx + rw);
        let dash = if xv.abs() < 1e-9 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if xv.abs() < 1e-9 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ry:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{col}"{dash}/>"##, y2 = ry + rh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="middle" fill="{MUTED}">{xv:+.2}</text>"##, ty = ry + rh + 15.0);
    }
    for (idx, w) in [w1, w2].iter().enumerate() {
        let cy = ry + 86.0 + (idx as f64) * 118.0;
        let x_lo_ci = map_lin(w.boot_ci_low.clamp(dx_lo, dx_hi), dx_lo, dx_hi, rx, rx + rw);
        let x_hi_ci = map_lin(w.boot_ci_high.clamp(dx_lo, dx_hi), dx_lo, dx_hi, rx, rx + rw);
        let x_pt = map_lin(w.delta_hsb_minus_lsb.clamp(dx_lo, dx_hi), dx_lo, dx_hi, rx, rx + rw);
        let col = if w.ci_crosses_zero { C_GREEN } else { C_RED };
        let lbl = if idx == 0 { "Window 1: g_bar/a_H &lt; 0.30" } else { "Window 2: 0.03 &lt;= g_bar/a_H &lt;= 0.30" };
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="228" height="16" fill="#ffffff" fill-opacity="0.92"/>"##, x = rx + 10.0, y = cy - 38.0);
        let _ = writeln!(s, r##"<text x="{x:.1}" y="{y:.1}" font-size="10.2" font-weight="bold" fill="{INK}">{lbl}</text>"##, x = rx + 14.0, y = cy - 26.0);
        let _ = writeln!(s, r##"<line x1="{x_lo_ci:.1}" y1="{cy:.1}" x2="{x_hi_ci:.1}" y2="{cy:.1}" stroke="{col}" stroke-width="3.2"/>"##);
        let _ = writeln!(s, r##"<circle cx="{x_pt:.1}" cy="{cy:.1}" r="5.5" fill="{col}" stroke="#ffffff" stroke-width="1.2"/>"##);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="234" height="31" fill="#ffffff" fill-opacity="0.92"/>"##, x = rx + 10.0, y = cy + 9.0);
        let _ = writeln!(s, r##"<text x="{x:.1}" y="{y:.1}" font-size="9.2" fill="{MUTED}">delta={d:+.4} [{lo:+.4}, {hi:+.4}]  |  z={z:+.2}</text>"##, x = rx + 14.0, y = cy + 20.0, d = w.delta_hsb_minus_lsb, lo = w.boot_ci_low, hi = w.boot_ci_high, z = w.welch_z);
        let sh = if w.s_rar_hsb.is_finite() { format!("{:.2}", w.s_rar_hsb) } else { "n/a".to_string() };
        let sl = if w.s_rar_lsb.is_finite() { format!("{:.2}", w.s_rar_lsb) } else { "n/a".to_string() };
        let _ = writeln!(s, r##"<text x="{x:.1}" y="{y:.1}" font-size="9.2" fill="{MUTED}">RMS H/L={rh_:.3}/{rl_:.3}  |  s_RAR H/L={sh}/{sl}</text>"##, x = rx + 14.0, y = cy + 35.0, rh_ = w.rms_hsb, rl_ = w.rms_lsb);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">Per-galaxy mean delta(HSB - LSB) (dex)</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 34.0);

    svg_footer(
        &mut s,
        "Matched-acceleration HSB vs. LSB invariance test (300 bootstrap resamples). See RESULTS.md §14 &amp; MatchedAccelerationSplit.lean.",
    );
    fs::write(path, s)
}

pub fn write_fig15_sparc_sb_controls(path: &Path, rep: &SparcControlsReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 15 — Controls for Pass 34 HSB vs. LSB Offset (W2: 0.03–0.30 a_H)",
        &format!(
            "Raw W2 delta = {rd:+.4} dex (shift {rs:+.2})  |  Fine-bin = {fd:+.4} ({fv})  |  OLS = {od:+.4} (z={oz:+.2}, R^2={r2:.2})",
            rd = rep.raw_w2_delta, rs = rep.raw_w2_gbar_shift,
            fd = rep.fine_bin_w2.delta_dex, fv = rep.fine_bin_w2.verdict,
            od = rep.ols.beta[1], oz = rep.ols.z[1], r2 = rep.ols.r2
        ),
    );

    // Panel A: Forest plot of controls + M/L sweep
    let (lx, ly, lw, lh) = (176.0, 102.0, 316.0, 318.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. HSB - LSB delta &amp; 95% CI by control");
    let (dx_lo, dx_hi) = (-0.16_f64, 0.22_f64);
    for xv in [-0.15, -0.10, -0.05, 0.0, 0.05, 0.10, 0.15, 0.20] {
        let gx = map_lin(xv, dx_lo, dx_hi, lx, lx + lw);
        let dash = if xv.abs() < 1e-9 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if xv.abs() < 1e-9 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ly:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{col}"{dash}/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="8.8" text-anchor="middle" fill="{MUTED}">{xv:+.2}</text>"##, ty = ly + lh + 15.0);
    }
    let rows: Vec<(&str, f64, f64, f64, bool, &str)> = vec![
        ("Fine-bin W2 (0.05)", rep.fine_bin_w2.delta_dex, rep.fine_bin_w2.ci_low, rep.fine_bin_w2.ci_high, rep.fine_bin_w2.crosses_zero, rep.fine_bin_w2.verdict),
        ("OLS covariate ctrl", rep.ols.beta[1], rep.ols.hsb_ci_low, rep.ols.hsb_ci_high, rep.ols.hsb_crosses_zero, if !rep.ols.hsb_crosses_zero { "SURVIVES" } else if rep.ols.z[1].abs() < 1.0 { "VANISHES" } else { "WEAKENS" }),
        ("Q==1 &amp; Inc&gt;=45", rep.clean_q1_inc45.delta_dex, rep.clean_q1_inc45.ci_low, rep.clean_q1_inc45.ci_high, rep.clean_q1_inc45.crosses_zero, rep.clean_q1_inc45.verdict),
        ("Direct dist (f_D&gt;=2)", rep.direct_dist_fd2.delta_dex, rep.direct_dist_fd2.ci_low, rep.direct_dist_fd2.ci_high, rep.direct_dist_fd2.crosses_zero, rep.direct_dist_fd2.verdict),
        ("Hubble-flow (f_D==1)", rep.hubble_dist_fd1.delta_dex, rep.hubble_dist_fd1.ci_low, rep.hubble_dist_fd1.ci_high, rep.hubble_dist_fd1.crosses_zero, rep.hubble_dist_fd1.verdict),
        ("M/L disk = 0.30", rep.ml_sweep[0].delta_dex, rep.ml_sweep[0].ci_low, rep.ml_sweep[0].ci_high, rep.ml_sweep[0].crosses_zero, rep.ml_sweep[0].verdict),
        ("M/L disk = 0.50", rep.ml_sweep[1].delta_dex, rep.ml_sweep[1].ci_low, rep.ml_sweep[1].ci_high, rep.ml_sweep[1].crosses_zero, rep.ml_sweep[1].verdict),
        ("M/L disk = 0.70", rep.ml_sweep[2].delta_dex, rep.ml_sweep[2].ci_low, rep.ml_sweep[2].ci_high, rep.ml_sweep[2].crosses_zero, rep.ml_sweep[2].verdict),
    ];
    for (i, (lbl, d, lo, hi, cz, _v)) in rows.iter().enumerate() {
        let cy = ly + 26.0 + (i as f64) * 37.5;
        let x1 = map_lin(lo.clamp(dx_lo, dx_hi), dx_lo, dx_hi, lx, lx + lw);
        let x2 = map_lin(hi.clamp(dx_lo, dx_hi), dx_lo, dx_hi, lx, lx + lw);
        let xp = map_lin(d.clamp(dx_lo, dx_hi), dx_lo, dx_hi, lx, lx + lw);
        let col = if *cz { C_GREEN } else { C_RED };
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="end" fill="{INK}">{lbl}</text>"##, tx = lx - 8.0, ty = cy + 3.5);
        let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{cy:.1}" x2="{x2:.1}" y2="{cy:.1}" stroke="{col}" stroke-width="2.8"/>"##);
        let _ = writeln!(s, r##"<circle cx="{xp:.1}" cy="{cy:.1}" r="4.5" fill="{col}" stroke="#ffffff" stroke-width="1"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.2" text-anchor="middle" fill="{MUTED}">HSB - LSB residual offset (dex)</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);

    // Panel B: Per-bin Δ_b across 0.05-dex bins of log10(g_bar)
    let (rx, ry, rw, rh) = (534.0, 102.0, 332.0, 318.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Fine-bin delta(HSB - LSB) across W2");
    let x_lo = (0.03 * A_H0_SI).log10() - 0.04;
    let x_hi = (0.30 * A_H0_SI).log10() + 0.04;
    let max_abs = rep.bins_w2.iter().map(|b| b.delta_dex.abs()).fold(0.14_f64, f64::max) * 1.25;
    let (y_lo, y_hi) = (-max_abs, max_abs);
    for f in [-0.75, -0.5, -0.25, 0.0, 0.25, 0.5, 0.75] {
        let yv = f * max_abs;
        let gy = map_lin(yv, y_lo, y_hi, ry + rh, ry);
        let dash = if f == 0.0 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if f == 0.0 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = rx + rw);
        if (f * 2.0 - (f * 2.0).round()).abs() < 1e-6 {
            let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.8" text-anchor="end" fill="{MUTED}">{yv:+.2}</text>"##, tx = rx - 5.0, ty = gy + 3.5);
        }
    }
    let zero_y = map_lin(0.0, y_lo, y_hi, ry + rh, ry);
    let max_w = rep.bins_w2.iter().map(|b| b.weight).fold(1.0_f64, f64::max);
    for (bi, b) in rep.bins_w2.iter().enumerate() {
        let cx = map_lin(b.center_log_gbar, x_lo, x_hi, rx, rx + rw);
        let cy = map_lin(b.delta_dex.clamp(y_lo, y_hi), y_lo, y_hi, ry + rh, ry);
        let bw = 11.0;
        let top = cy.min(zero_y);
        let bh = (cy - zero_y).abs().max(1.5);
        let col = if b.delta_dex >= 0.0 { C_ORANGE } else { C_BLUE };
        let op = 0.35 + 0.60 * (b.weight / max_w);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{top:.1}" width="{bw:.1}" height="{bh:.1}" fill="{col}" fill-opacity="{op:.2}"/>"##, x = cx - bw * 0.5);
        if bi % 4 == 0 {
            let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="middle" fill="{MUTED}">{c:.2}</text>"##, ty = ry + rh + 14.0, c = b.center_log_gbar);
        }
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.2" text-anchor="middle" fill="{MUTED}">Bin center log10(g_bar [m s^-2])</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 34.0);

    svg_footer(
        &mut s,
        "Pass 37 controls (red = CI excludes 0, green = CI crosses 0; opacity tracks min(n_H, n_L)). See RESULTS.md §15.",
    );
    fs::write(path, s)
}

pub fn write_fig16_bullet_reckoning(path: &Path, rep: &BulletReckoningReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 16 — Bullet Cluster Aperture Reckoning (Bradac+ 2006 &amp; Clowe+ 2006)",
        &format!(
            "z = {z:.3}, a_H(z) = {ah:.3e} m s^-2  |  0-param core M_obs/M_pred = {mn:.2}x–{mx:.2}x  |  ACS MOND = {mr:.2}x",
            z = rep.z, ah = rep.a_hz_si, mn = rep.core_ratio_min, mx = rep.core_ratio_max, mr = rep.acs_mond_ratio
        ),
    );

    // Panel A: Grouped shortfall ratios M_obs / M_pred across all 5 apertures
    let (lx, ly, lw, lh) = (70.0, 102.0, 480.0, 318.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Observed / predicted lensing mass ratio (1.0 = exact match)");
    let max_r = rep
        .apertures
        .iter()
        .flat_map(|a| [a.ratio_ahz, a.ratio_mond, a.ratio_lag, a.ratio_proj2])
        .fold(6.0_f64, f64::max)
        * 1.12;
    let y_max = max_r.ceil().max(6.0);
    for tick in [0.0, 1.0, 2.0, 4.0, 6.0, 8.0, 10.0, 12.0] {
        if tick > y_max {
            continue;
        }
        let gy = map_lin(tick, 0.0, y_max, ly + lh, ly);
        let dash = if (tick - 1.0).abs() < 1e-9 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if (tick - 1.0).abs() < 1e-9 { C_GREEN } else { GRID };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="end" fill="{MUTED}">{tick:.0}x</text>"##, tx = lx - 6.0, ty = gy + 3.5);
    }
    let y0 = map_lin(0.0, 0.0, y_max, ly + lh, ly);
    let slot_w = lw / (rep.apertures.len() as f64);
    let bw = 15.0;
    let cols = [C_RED, C_GREY, C_ORANGE, C_BLUE];
    for (i, a) in rep.apertures.iter().enumerate() {
        let cx = lx + (i as f64 + 0.5) * slot_w;
        let vals = [a.ratio_ahz, a.ratio_mond, a.ratio_lag, a.ratio_proj2];
        for (j, &v) in vals.iter().enumerate() {
            let bx = cx - 2.0 * bw + (j as f64) * bw + 1.0;
            let by = map_lin(v.clamp(0.0, y_max), 0.0, y_max, ly + lh, ly);
            let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="{w:.1}" height="{h:.1}" fill="{c}" fill-opacity="0.88"/>"##, w = bw - 2.0, h = (y0 - by).max(1.0), c = cols[j]);
        }
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="middle" fill="{INK}">{n}</text>"##, ty = ly + lh + 15.0, n = a.name);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.2" text-anchor="middle" fill="{C_RED}">{r:.1}x</text>"##, ty = map_lin(a.ratio_ahz.clamp(0.0, y_max), 0.0, y_max, ly + lh, ly) - 4.0, r = a.ratio_ahz);
    }
    // Legend inside Panel A top-right
    let leg_x = lx + lw - 165.0;
    let leg_y = ly + 8.0;
    let _ = writeln!(s, r##"<rect x="{leg_x:.1}" y="{leg_y:.1}" width="157" height="62" rx="3" fill="#ffffff" fill-opacity="0.92" stroke="#cbd2d9" stroke-width="0.8"/>"##);
    for (j, lbl) in ["a_H(z) (0 params)", "MOND a_0 (0 params)", "Lag memory (1 choice)", "LOS proj 2x (1 param)"].iter().enumerate() {
        let yy = leg_y + 13.0 + (j as f64) * 14.0;
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="9" height="9" fill="{c}"/>"##, x = leg_x + 8.0, y = yy - 7.5, c = cols[j]);
        let _ = writeln!(s, r##"<text x="{x:.1}" y="{yy:.1}" font-size="8.6" fill="{INK}">{lbl}</text>"##, x = leg_x + 22.0);
    }

    // Panel B: Clowe+ (2006) Table 2 convergence contrast (gas vs BCG peaks)
    let (rx, ry, rw, rh) = (590.0, 102.0, 276.0, 318.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Clowe+ 2006 Table 2 convergence");
    let c_data: [(&str, f64, f64, f64, f64); 4] = [
        ("Main BCG", 0.36, 0.06, 6.04, 0.0),
        ("Main gas", 0.05, 0.06, 6.83, 0.0),
        ("Sub BCG", 0.20, 0.05, 3.28, 0.0),
        ("Sub gas", 0.02, 0.06, 5.92, 0.0),
    ];
    let (ky_lo, ky_hi) = (-0.08_f64, 0.48_f64);
    for kv in [0.0, 0.1, 0.2, 0.3, 0.4] {
        let gy = map_lin(kv, ky_lo, ky_hi, ry + rh, ry);
        let dash = if kv == 0.0 { r#" stroke-dasharray="4,3""# } else { "" };
        let col = if kv == 0.0 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.8" text-anchor="end" fill="{MUTED}">{kv:.1}</text>"##, tx = rx - 5.0, ty = gy + 3.5);
    }
    for (i, (nm, k, ek, mb, _)) in c_data.iter().enumerate() {
        let cx = rx + 40.0 + (i as f64) * 65.0;
        let yc = map_lin(*k, ky_lo, ky_hi, ry + rh, ry);
        let y1 = map_lin(*k - *ek, ky_lo, ky_hi, ry + rh, ry);
        let y2 = map_lin(*k + *ek, ky_lo, ky_hi, ry + rh, ry);
        let col = if i % 2 == 0 { C_ORANGE } else { C_BLUE };
        let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{y1:.1}" x2="{cx:.1}" y2="{y2:.1}" stroke="{col}" stroke-width="2.4"/>"##);
        let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{yc:.1}" r="5.0" fill="{col}" stroke="#ffffff" stroke-width="1"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.5" text-anchor="middle" fill="{INK}">{nm}</text>"##, ty = ry + rh + 14.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="7.8" text-anchor="middle" fill="{MUTED}">{mb:.1}e12</text>"##, ty = ry + rh + 26.0);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">100 kpc peak (M_X + M_*)</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 40.0);

    svg_footer(
        &mut s,
        "Shortfall persists at every peak (BCGs hold less gas yet far more lensing mass). See docs/BULLET_CLUSTER.md &amp; RESULTS.md §16.",
    );
    fs::write(path, s)
}

pub fn write_fig17_highz_btfr(path: &Path, rep: &HighzBtfrReport) -> std::io::Result<()> {
    let z0 = &rep.zero_points[0];
    let z1 = &rep.zero_points[1];
    let mut s = svg_header(
        "Fig. 17 — High-z BTFR Test vs. Ubler+ 2017 Published Summary (KMOS3D)",
        &format!(
            "bTFR delta_b: z=0.9 obs {o0:+.2} (a_H pred {p0:+.2})  |  z=2.3 obs {o1:+.2} (a_H pred {p1:+.2})  |  Verdict: MIXED / INCONCLUSIVE",
            o0 = z0.obs_btfr, p0 = z0.pred_ahz, o1 = z1.obs_btfr, p1 = z1.pred_ahz
        ),
    );

    // Panel A: Zero-point offset delta_b vs redshift z
    let (lx, ly, lw, lh) = (66.0, 102.0, 384.0, 318.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. bTFR zero-point offset vs. Lelli+ 2016");
    let (x_lo, x_hi) = (-0.1_f64, 2.6_f64);
    let (y_lo, y_hi) = (-0.70_f64, 0.12_f64);
    for yv in [-0.6, -0.4, -0.2, 0.0] {
        let gy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let dash = if yv == 0.0 { r#" stroke-dasharray="5,4""# } else { "" };
        let col = if yv == 0.0 { INK } else { GRID };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{col}"{dash}/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="end" fill="{MUTED}">{yv:+.1}</text>"##, tx = lx - 6.0, ty = gy + 3.5);
    }
    for xv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5] {
        let gx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ly:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="middle" fill="{MUTED}">{xv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    // Smooth curve -log10(H(z)/H0)
    let mut curve = Vec::new();
    for i in 0..=52 {
        let zv = (i as f64) * 0.05;
        let db = -crate::bullet_reckoning::h_ratio_lcdm(zv).log10();
        curve.push((map_lin(zv, x_lo, x_hi, lx, lx + lw), map_lin(db, y_lo, y_hi, ly + lh, ly)));
    }
    let _ = writeln!(s, "{}", polyline(&curve, C_BLUE, 2.5, ""));
    let y_fix = map_lin(0.0, y_lo, y_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{y_fix:.1}" x2="{x2:.1}" y2="{y_fix:.1}" stroke="{C_GREY}" stroke-width="2.0" stroke-dasharray="6,4"/>"##, x2 = lx + lw);
    for zp in &rep.zero_points {
        let gx = map_lin(zp.z, x_lo, x_hi, lx, lx + lw);
        let yc = map_lin(zp.obs_btfr, y_lo, y_hi, ly + lh, ly);
        let y1 = map_lin(zp.obs_btfr - zp.err_combined, y_lo, y_hi, ly + lh, ly);
        let y2 = map_lin(zp.obs_btfr + zp.err_combined, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{y1:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{C_RED}" stroke-width="2.6"/>"##);
        let _ = writeln!(s, r##"<circle cx="{gx:.1}" cy="{yc:.1}" r="5.5" fill="{C_RED}" stroke="#ffffff" stroke-width="1.2"/>"##);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="middle" fill="{C_RED}">{v:+.2} (n={n})</text>"##, tx = gx, ty = y1 + 13.0, v = zp.obs_btfr, n = zp.n_gal);
        // Stellar TFR diamond marker for reference
        let ys = map_lin(zp.obs_stfr, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="6" height="6" fill="{C_ORANGE}" transform="rotate(45,{gx:.1},{ys:.1})"/>"##, x = gx - 3.0, y = ys - 3.0);
    }
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="176" height="58" rx="3" fill="#ffffff" fill-opacity="0.92" stroke="#cbd2d9" stroke-width="0.8"/>"##, x = lx + 10.0, y = ly + lh - 68.0);
    let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{y:.1}" x2="{x2:.1}" y2="{y:.1}" stroke="{C_BLUE}" stroke-width="2.4"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.6" fill="{INK}">a_H(z) = -log10(H/H0)</text>"##, x1 = lx + 18.0, x2 = lx + 34.0, y = ly + lh - 53.0, tx = lx + 39.0, ty = ly + lh - 50.0);
    let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{y:.1}" x2="{x2:.1}" y2="{y:.1}" stroke="{C_GREY}" stroke-width="2.0" stroke-dasharray="5,3"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.6" fill="{INK}">Fixed a_H(0) (0.00)</text>"##, x1 = lx + 18.0, x2 = lx + 34.0, y = ly + lh - 38.0, tx = lx + 39.0, ty = ly + lh - 35.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="4.0" fill="{C_RED}"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.6" fill="{INK}">Ubler+17 bTFR (diamond=sTFR)</text>"##, x = lx + 26.0, y = ly + lh - 22.0, tx = lx + 39.0, ty = ly + lh - 19.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.2" text-anchor="middle" fill="{MUTED}">Redshift z</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy:.1}" font-size="10.2" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,20,{cy:.1})">Zero-point offset delta_b (dex)</text>"##, cy = ly + lh * 0.5);

    // Panel B: Median-disk Freeman (r = 2.2 R_d) rotation velocity comparison
    let (rx, ry, rw, rh) = (496.0, 102.0, 370.0, 318.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Median disk v_c at r=2.2 R_d (baryon-dominated)");
    let (vy_lo, vy_hi) = (120.0_f64, 380.0_f64);
    for vv in [150.0, 200.0, 250.0, 300.0, 350.0] {
        let gy = map_lin(vv, vy_lo, vy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.0" text-anchor="end" fill="{MUTED}">{vv:.0}</text>"##, tx = rx - 6.0, ty = gy + 3.5);
    }
    for (i, m) in rep.median_disks.iter().enumerate() {
        let cx = rx + 70.0 + (i as f64) * 115.0;
        // Observed 68% range
        let yo = map_lin(m.v_obs_kms, vy_lo, vy_hi, ry + rh, ry);
        let yo1 = map_lin(m.v_obs_lo, vy_lo, vy_hi, ry + rh, ry);
        let yo2 = map_lin(m.v_obs_hi, vy_lo, vy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{x:.1}" y1="{yo1:.1}" x2="{x:.1}" y2="{yo2:.1}" stroke="{INK}" stroke-width="2.4"/>"##, x = cx - 18.0);
        let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{yo:.1}" r="5.0" fill="{INK}"/>"##, x = cx - 18.0);
        // a_H(z) with +/-0.2 dex IMF sweep
        let ya = map_lin(m.v_ahz_kms, vy_lo, vy_hi, ry + rh, ry);
        let ya1 = map_lin(m.v_ahz_imf_lo, vy_lo, vy_hi, ry + rh, ry);
        let ya2 = map_lin(m.v_ahz_imf_hi, vy_lo, vy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{x:.1}" y1="{ya1:.1}" x2="{x:.1}" y2="{ya2:.1}" stroke="{C_BLUE}" stroke-width="2.8"/>"##, x = cx + 2.0);
        let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{ya:.1}" r="4.6" fill="{C_BLUE}"/>"##, x = cx + 2.0);
        // a_H(0) with +/-0.2 dex IMF sweep
        let yb = map_lin(m.v_ah0_kms, vy_lo, vy_hi, ry + rh, ry);
        let yb1 = map_lin(m.v_ah0_imf_lo, vy_lo, vy_hi, ry + rh, ry);
        let yb2 = map_lin(m.v_ah0_imf_hi, vy_lo, vy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{x:.1}" y1="{yb1:.1}" x2="{x:.1}" y2="{yb2:.1}" stroke="{C_GREY}" stroke-width="2.4"/>"##, x = cx + 20.0);
        let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{yb:.1}" r="4.2" fill="{C_GREY}"/>"##, x = cx + 20.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{INK}">z ~ {z:.1}</text>"##, ty = ry + rh + 16.0, z = m.z);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.2" text-anchor="middle" fill="{MUTED}">n={n}</text>"##, ty = ry + rh + 28.0, n = m.n_gal);
    }
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.0" fill="{INK}">Black=obs (68%)  |  Blue=a_H(z)  |  Grey=a_H(0) (±0.2 dex)</text>"##, cx = rx + 12.0, ty = ry + 18.0);
    let _ = writeln!(s, r##"<text x="466" y="{cy:.1}" font-size="10.2" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,466,{cy:.1})">Circular velocity v_c (km/s)</text>"##, cy = ry + rh * 0.5);

    svg_footer(
        &mut s,
        "Published summary comparison (NOT per-galaxy raw data). Inner radii &amp; pressure support limit separation of a_H(z) vs a_H(0). See RESULTS.md §17.",
    );
    fs::write(path, s)
}

/// Fig 18: Pass 41 — Real SPARC EFE by Chae+2020 `e_env` quartiles + 5 real UDGs/dSphs.
pub fn write_fig18_sparc_efe_udg(path: &Path, rep: &SparcEfeUdgReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "External Field Effect: Real SPARC (Chae+2020, 153 Galaxies) &amp; 5 UDGs/dSphs",
        &format!(
            "SPARC EFE: {}  |  chi2 (5 primary): Newt={:.1}, Iso={:.1}, EFE={:.1}",
            rep.sparc_efe_verdict, rep.chi2_newt, rep.chi2_iso, rep.chi2_efe
        ),
    );

    // Panel A: SPARC low-g RAR residual by Chae+2020 e_env quartile
    let (lx, ly, lw, lh) = (66.0, 102.0, 366.0, 318.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. SPARC low-g RAR residual vs e_env quartile");
    let (y_lo, y_hi) = (-0.16_f64, 0.16_f64);
    for &yv in &[-0.15, -0.10, -0.05, 0.0, 0.05, 0.10, 0.15] {
        let gy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let stroke = if yv.abs() < 1.0e-9 { "#9aa5b1" } else { GRID };
        let dash = if yv.abs() < 1.0e-9 { r#" stroke-dasharray="4,3""# } else { "" };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{stroke}"{dash}/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.8" text-anchor="end" fill="{MUTED}">{yv:+.2}</text>"##, tx = lx - 6.0, ty = gy + 3.2);
    }
    let colors = [C_BLUE, C_RED];
    for (wi, w) in rep.env_windows.iter().enumerate() {
        let col = colors[wi.min(1)];
        let dx = if wi == 0 { -10.0 } else { 10.0 };
        let mut pts_str = String::new();
        for (qi, q) in w.quartiles.iter().enumerate() {
            let cx = lx + 48.0 + (qi as f64) * 90.0 + dx;
            let cy = map_lin(q.mean_resid_dex.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
            let y1 = map_lin((q.mean_resid_dex - q.se_dex).clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
            let y2 = map_lin((q.mean_resid_dex + q.se_dex).clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
            let _ = write!(pts_str, "{cx:.1},{cy:.1} ");
            let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{y1:.1}" x2="{cx:.1}" y2="{y2:.1}" stroke="{col}" stroke-width="2.0"/>"##);
            let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="4.5" fill="{col}" stroke="#ffffff" stroke-width="1.0"/>"##);
            if wi == 0 {
                let xbase = lx + 48.0 + (qi as f64) * 90.0;
                let _ = writeln!(s, r##"<text x="{xbase:.1}" y="{ty:.1}" font-size="8.4" text-anchor="middle" fill="{INK}">Q{qnum}</text>"##, qnum = qi + 1, ty = ly + lh + 14.0);
                let _ = writeln!(s, r##"<text x="{xbase:.1}" y="{ty:.1}" font-size="7.6" text-anchor="middle" fill="{MUTED}">e={em:.3}</text>"##, em = q.e_mean, ty = ly + lh + 25.0);
            }
        }
        let _ = writeln!(s, r##"<polyline points="{pts_str}" fill="none" stroke="{col}" stroke-width="1.8" stroke-opacity="0.75"/>"##);
    }
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="188" height="44" rx="3" fill="#ffffff" fill-opacity="0.92" stroke="#cbd2d9" stroke-width="0.8"/>"##, x = lx + 10.0, y = ly + 10.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.8" fill="{C_BLUE}"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.4" fill="{INK}">g_bar &lt; 0.30 a_H(0)</text>"##, x = lx + 20.0, y = ly + 24.0, tx = lx + 29.0, ty = ly + 27.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.8" fill="{C_RED}"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.4" fill="{INK}">g_bar &lt; 0.10 a_H(0) (deep)</text>"##, x = lx + 20.0, y = ly + 40.0, tx = lx + 29.0, ty = ly + 43.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.8" text-anchor="middle" fill="{MUTED}">Chae+2020 e_env quartile (Q1 isolated -> Q4 strong)</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 40.0);
    let _ = writeln!(s, r##"<text x="19" y="{cy:.1}" font-size="10.0" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,19,{cy:.1})">Mean log10(g_obs / g_pred(a_H0))</text>"##, cy = ly + lh * 0.5);

    // Panel B: 5 Real UDGs & dSphs (plus DF2 close-host alt) sigma comparison
    let (rx, ry, rw, rh) = (496.0, 102.0, 376.0, 318.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. UDGs &amp; dSphs: sigma_obs vs Newt / Iso / EFE");
    let (sy_lo, sy_hi) = (0.0_f64, 42.0_f64);
    for sv in [0.0, 10.0, 20.0, 30.0, 40.0] {
        let gy = map_lin(sv, sy_lo, sy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.8" text-anchor="end" fill="{MUTED}">{sv:.0}</text>"##, tx = rx - 6.0, ty = gy + 3.2);
    }
    let short_labels = ["DF2(80)", "DF2(22M)", "DF4", "DF44", "CraII", "AntII"];
    let step = rw / (rep.udg_rows.len().max(1) as f64);
    for (i, u) in rep.udg_rows.iter().enumerate() {
        let cx = rx + step * (i as f64 + 0.5);
        // Obs bar
        let yo = map_lin(u.sigma_obs.clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let y1 = map_lin((u.sigma_obs - u.e_sigma_sym).clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let y2 = map_lin((u.sigma_obs + u.e_sigma_sym).clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{x:.1}" y1="{y1:.1}" x2="{x:.1}" y2="{y2:.1}" stroke="{INK}" stroke-width="2.2"/>"##, x = cx - 15.0);
        let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{yo:.1}" r="4.2" fill="{INK}"/>"##, x = cx - 15.0);
        // Newtonian
        let yn = map_lin(u.sigma_newt.clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="6" height="6" fill="{C_GREY}"/>"##, x = cx - 6.0, y = yn - 3.0);
        // Isolated a_H(0)
        let yi = map_lin(u.sigma_iso.clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<polygon points="{x:.1},{yt:.1} {xl:.1},{yb:.1} {xr:.1},{yb:.1}" fill="{C_RED}"/>"##, x = cx + 6.0, xl = cx + 2.0, xr = cx + 10.0, yt = yi - 4.5, yb = yi + 3.5);
        // EFE a_H(0)
        let ye = map_lin(u.sigma_efe.clamp(sy_lo, sy_hi), sy_lo, sy_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{ye:.1}" r="4.2" fill="{C_BLUE}" stroke="#ffffff" stroke-width="0.9"/>"##, x = cx + 16.0);
        let lbl = short_labels.get(i).copied().unwrap_or(u.name);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="8.0" text-anchor="middle" fill="{INK}">{lbl}</text>"##, ty = ry + rh + 14.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="7.2" text-anchor="middle" fill="{MUTED}">e={e:.2}</text>"##, e = u.e_ext_ah0, ty = ry + rh + 25.0);
    }
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="212" height="22" rx="3" fill="#ffffff" fill-opacity="0.92" stroke="#cbd2d9" stroke-width="0.8"/>"##, x = rx + 8.0, y = ry + 8.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.0" fill="{INK}">Blk=obs  Grey=Newt  Red=Iso  Blue=EFE</text>"##, tx = rx + 16.0, ty = ry + 22.0);
    let _ = writeln!(s, r##"<text x="466" y="{cy:.1}" font-size="10.0" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,466,{cy:.1})">LOS velocity dispersion (km/s)</text>"##, cy = ry + rh * 0.5);

    svg_footer(
        &mut s,
        "Chae+2020 (arXiv:2009.11525) Eq. 5 AQUAL EFE + Table 2; UDGs from Danieli+19, van Dokkum+19, Shen+21, Caldwell+17, Torrealba+19. See RESULTS.md §18.",
    );
    fs::write(path, s)
}

/// Fig 19: Pass 42 — Per-galaxy high-z BTFR (n=25, z=0.81-4.77) vs a_H(z), a_H(0), a_Lambda.
pub fn write_fig19_highz_per_galaxy(path: &Path, rep: &HighzPerGalaxyReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Per-Galaxy High-Redshift BTFR Test (z = 0.81–4.77, n = 25 Individual Disks)",
        &format!(
            "z~0.9 med={:.2}x (gas={:.2}x) vs pred {:.2}x  |  z~4.5 med={:.2}x vs pred {:.2}x",
            rep.med_ratio_z09_star, rep.med_ratio_z09_gas, rep.pred_ratio_z09, rep.med_ratio_z45, rep.pred_ratio_z45
        ),
    );

    // Panel A: log10(M_bar) vs log10(V_flat)
    let (lx, ly, lw, lh) = (66.0, 102.0, 366.0, 318.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Individual disks vs BTFR floor lines");
    let (x_lo, x_hi) = (9.4_f64, 11.3_f64);
    let (y_lo, y_hi) = (1.85_f64, 2.75_f64);
    for xv in [9.5, 10.0, 10.5, 11.0] {
        let gx = map_lin(xv, x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ly:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y2 = ly + lh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="middle" fill="{MUTED}">{xv:.1}</text>"##, ty = ly + lh + 15.0);
    }
    for yv in [1.9, 2.1, 2.3, 2.5, 2.7] {
        let gy = map_lin(yv, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="end" fill="{MUTED}">{yv:.1}</text>"##, tx = lx - 6.0, ty = gy + 3.2);
    }
    // Draw theoretical BTFR floor lines
    let line_specs = [
        (rep.a_lambda, C_GREY, "3,3", "a_Lambda"),
        (rep.a_h0, "#486581", "6,3", "a_H(0)"),
        (a_h_of_z(0.9), C_ORANGE, "", "a_H(0.9)"),
        (a_h_of_z(4.5), C_BLUE, "", "a_H(4.5)"),
    ];
    for &(acc, col, dash, _lbl) in &line_specs {
        let v1 = v_btfr_floor_kms(10.0_f64.powf(x_lo), acc).log10();
        let v2 = v_btfr_floor_kms(10.0_f64.powf(x_hi), acc).log10();
        let py1 = map_lin(v1.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let py2 = map_lin(v2.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let da = if dash.is_empty() { String::new() } else { format!(r#" stroke-dasharray="{dash}""#) };
        let _ = writeln!(s, r##"<line x1="{lx:.1}" y1="{py1:.1}" x2="{x2:.1}" y2="{py2:.1}" stroke="{col}" stroke-width="2.0"{da}/>"##, x2 = lx + lw);
    }
    // Plot points
    for p in &rep.plot_pts {
        let px = map_lin(p.log_mbar.clamp(x_lo, x_hi), x_lo, x_hi, lx, lx + lw);
        let lv = p.v_flat.log10();
        let py = map_lin(lv.clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly);
        let col = if p.is_alma { C_RED } else { C_GREEN };
        let rad = if p.is_alma { 4.8 } else { 3.7 };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="{rad:.1}" fill="{col}" fill-opacity="0.88" stroke="#ffffff" stroke-width="0.9"/>"##);
    }
    let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="178" height="62" rx="3" fill="#ffffff" fill-opacity="0.93" stroke="#cbd2d9" stroke-width="0.8"/>"##, x = lx + 10.0, y = ly + 10.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.5" fill="{C_GREEN}"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.2" fill="{INK}">EdT+16 z~0.9 (M*+0.55M* gas)</text>"##, x = lx + 20.0, y = ly + 23.0, tx = lx + 28.0, ty = ly + 26.0);
    let _ = writeln!(s, r##"<circle cx="{x:.1}" cy="{y:.1}" r="4.0" fill="{C_RED}"/><text x="{tx:.1}" y="{ty:.1}" font-size="8.2" fill="{INK}">ALMA z~4.5 (direct M_bar)</text>"##, x = lx + 20.0, y = ly + 38.0, tx = lx + 28.0, ty = ly + 41.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="7.8" fill="{MUTED}">Lines: a_L, a_H(0), a_H(0.9), a_H(4.5)</text>"##, tx = lx + 16.0, ty = ly + 57.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.8" text-anchor="middle" fill="{MUTED}">log10(M_bar / M_sun)</text>"##, cx = lx + lw * 0.5, ty = ly + lh + 34.0);
    let _ = writeln!(s, r##"<text x="19" y="{cy:.1}" font-size="10.0" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,19,{cy:.1})">log10(V_flat / km/s)</text>"##, cy = ly + lh * 0.5);

    // Panel B: V_obs / V_floor(a_H0) vs 1 + z
    let (rx, ry, rw, rh) = (496.0, 102.0, 376.0, 318.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Velocity boost V / V_BTFR(z=0) vs redshift");
    let (zx_lo, zx_hi) = (0.9_f64, 6.1_f64);
    let (ry_lo, ry_hi) = (0.65_f64, 2.50_f64);
    for xv in [1.0, 2.0, 3.0, 4.0, 5.0, 6.0] {
        let gx = map_lin(xv, zx_lo, zx_hi, rx, rx + rw);
        let _ = writeln!(s, r##"<line x1="{gx:.1}" y1="{ry:.1}" x2="{gx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y2 = ry + rh);
        let _ = writeln!(s, r##"<text x="{gx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="middle" fill="{MUTED}">{xv:.0}</text>"##, ty = ry + rh + 15.0);
    }
    for yv in [0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2, 2.4] {
        let gy = map_lin(yv, ry_lo, ry_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{gy:.1}" x2="{x2:.1}" y2="{gy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.6" text-anchor="end" fill="{MUTED}">{yv:.1}</text>"##, tx = rx - 6.0, ty = gy + 3.2);
    }
    // Fixed a_H(0) = 1.0 and fixed a_Lambda
    let y_one = map_lin(1.0, ry_lo, ry_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{y_one:.1}" x2="{x2:.1}" y2="{y_one:.1}" stroke="#486581" stroke-width="2.0" stroke-dasharray="6,3"/>"##, x2 = rx + rw);
    let y_lam = map_lin((rep.a_lambda / rep.a_h0).powf(0.25), ry_lo, ry_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx:.1}" y1="{y_lam:.1}" x2="{x2:.1}" y2="{y_lam:.1}" stroke="{C_GREY}" stroke-width="1.8" stroke-dasharray="3,3"/>"##, x2 = rx + rw);
    // Evolving a_H(z) curve
    let mut curve = String::new();
    for k in 0..=50usize {
        let opz = 1.0 + (k as f64) * 5.0 / 50.0;
        let ratio = (a_h_of_z(opz - 1.0) / rep.a_h0).powf(0.25);
        let px = map_lin(opz.clamp(zx_lo, zx_hi), zx_lo, zx_hi, rx, rx + rw);
        let py = map_lin(ratio.clamp(ry_lo, ry_hi), ry_lo, ry_hi, ry + rh, ry);
        let _ = write!(curve, "{px:.1},{py:.1} ");
    }
    let _ = writeln!(s, r##"<polyline points="{curve}" fill="none" stroke="{C_BLUE}" stroke-width="2.5"/>"##);
    // Individual galaxies
    for p in &rep.plot_pts {
        let vf0 = v_btfr_floor_kms(10.0_f64.powf(p.log_mbar), rep.a_h0);
        let ratio = p.v_flat / vf0;
        let px = map_lin((1.0 + p.z).clamp(zx_lo, zx_hi), zx_lo, zx_hi, rx, rx + rw);
        let py = map_lin(ratio.clamp(ry_lo, ry_hi), ry_lo, ry_hi, ry + rh, ry);
        let col = if p.is_alma { C_RED } else { C_GREEN };
        let rad = if p.is_alma { 4.2 } else { 3.0 };
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="{rad:.1}" fill="{col}" fill-opacity="0.72"/>"##);
    }
    // Medians (z=0 SPARC anchor, z=0.9 gas, z=4.5 ALMA)
    let meds = [(1.0, 1.0, INK), (1.90, rep.med_ratio_z09_gas, C_GREEN), (5.48, rep.med_ratio_z45, C_RED)];
    for &(opz, mr, col) in &meds {
        let px = map_lin(opz, zx_lo, zx_hi, rx, rx + rw);
        let py = map_lin(mr.clamp(ry_lo, ry_hi), ry_lo, ry_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="8" height="8" fill="{col}" stroke="#ffffff" stroke-width="1.2" transform="rotate(45,{px:.1},{py:.1})"/>"##, x = px - 4.0, y = py - 4.0);
    }
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.4" fill="{C_BLUE}">(H(z)/H_0)^(1/4)</text>"##, tx = rx + 146.0, ty = ry + 156.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="8.0" fill="#486581">fixed a_H(0) = 1.00 (dots: a_Lambda = 0.95)</text>"##, tx = rx + 146.0, ty = y_one + 22.0);
    let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.8" text-anchor="middle" fill="{MUTED}">1 + z (SPARC z=0, EdT+16 z~0.9, ALMA z~4.5)</text>"##, cx = rx + rw * 0.5, ty = ry + rh + 34.0);
    let _ = writeln!(s, r##"<text x="466" y="{cy:.1}" font-size="10.0" text-anchor="middle" fill="{MUTED}" transform="rotate(-90,466,{cy:.1})">V_flat / V_BTFR(a_H0)</text>"##, cy = ry + rh * 0.5);

    svg_footer(
        &mut s,
        "Sources: Di Teodoro+16 (arXiv:1602.04942), Rizzo+20/21 (2009.01251, 2102.05671), Lelli+21 (2102.05957). Diamonds = sample medians. See RESULTS.md §19.",
    );
    fs::write(path, s)
}
