//! Pure-`std` archival SVG figure generator (`900x520`, warm paper `#faf8f5`, ink `#1f2933`).

use crate::anyon_2d::AnyonReport;
use crate::bell_non3d::BellReport;
use crate::neutrinos::NeutrinoReport;
use crate::page_curve::PageCurveReport;
use crate::quantum_second_law::QuantumSecondLawReport;
use crate::vacuum_horizon::VacuumHorizonReport;
use std::f64::consts::PI;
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
    let _ = writeln!(
        s,
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W:.0} {H:.0}" width="{W:.0}" height="{H:.0}" font-family="Georgia, 'Times New Roman', serif">"##
    );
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
    if (hi - lo).abs() < 1.0e-18 {
        return 0.5 * (p_lo + p_hi);
    }
    p_lo + (val - lo) / (hi - lo) * (p_hi - p_lo)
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

fn panel_box(s: &mut String, x0: f64, y0: f64, w: f64, h: f64, title: &str) {
    let _ = writeln!(s, r##"<rect x="{x0:.1}" y="{y0:.1}" width="{w:.1}" height="{h:.1}" fill="#ffffff" stroke="#cbd2d9" stroke-width="1"/>"##);
    let _ = writeln!(s, r##"<text x="{x0:.1}" y="{ty:.1}" font-size="12.5" font-weight="bold" fill="{INK}">{title}</text>"##, ty = y0 - 9.0);
}

pub fn write_fig1_neutrinos(path: &Path, rep: &NeutrinoReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 1 — &gt;3D Reversible Neutrino Oscillations vs. 3D Decoherence",
        "Exact 3-flavor NuFIT 5.2 PMNS unitary evolution compared to partial damping and flat classical shadow",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. P(nu_e -&gt; nu_e) vs L / E");
    for v in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for le in [0.0, 10_000.0, 20_000.0, 30_000.0] {
        let xx = map_lin(le, 0.0, 30_000.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{:.0}k</text>"##, le / 1000.0, ty = ly + lh + 15.0);
    }
    let pc: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, lx, lx + lw), map_lin(p.p_ee_coherent, 0.0, 1.05, ly + lh, ly))).collect();
    let pp: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, lx, lx + lw), map_lin(p.p_ee_partial, 0.0, 1.05, ly + lh, ly))).collect();
    let ps: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, lx, lx + lw), map_lin(p.p_ee_classical, 0.0, 1.05, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&ps, C_GREY, 1.6, "5,4"));
    let _ = writeln!(s, "{}", polyline(&pc, C_BLUE, 1.8, ""));
    let _ = writeln!(s, "{}", polyline(&pp, C_ORANGE, 2.2, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_BLUE}">Blue: coherent &gt;3D (S = 0)</text>"##, x = lx + 12.0, y = ly + lh - 26.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_ORANGE}">Orange: partial 3D decoherence · Grey: classical shadow ({:.3})</text>"##, rep.p_ee_classical_shadow, x = lx + 12.0, y = ly + lh - 10.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">L / E (km / GeV)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Survival probability P(nu_e -&gt; nu_e)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Purity Tr(rho^2) &amp; entropy S(rho)");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.15, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for le in [0.0, 10_000.0, 20_000.0, 30_000.0] {
        let xx = map_lin(le, 0.0, 30_000.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{:.0}k</text>"##, le / 1000.0, ty = ry + rh + 15.0);
    }
    let pur_c: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, rx, rx + rw), map_lin(p.purity_coherent, 0.0, 1.15, ry + rh, ry))).collect();
    let pur_p: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, rx, rx + rw), map_lin(p.purity_partial, 0.0, 1.15, ry + rh, ry))).collect();
    let ent_p: Vec<_> = rep.points.iter().map(|p| (map_lin(p.l_over_e, 0.0, 30_000.0, rx, rx + rw), map_lin(p.entropy_partial, 0.0, 1.15, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&pur_c, C_BLUE, 2.0, "4,3"));
    let _ = writeln!(s, "{}", polyline(&pur_p, C_GREEN, 2.4, ""));
    let _ = writeln!(s, "{}", polyline(&ent_p, C_RED, 2.3, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_GREEN}">Purity (end={:.3})</text>"##, rep.purity_partial_end, x = rx + 14.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_RED}">Entropy S(rho) (end={:.3} nats)</text>"##, rep.entropy_partial_end, x = rx + 14.0, y = ry + 36.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">L / E (km / GeV)</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Purity / Entropy (nats)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "PMNS unitarity err {:.2e}; (m_nu/m_e)^2 ~ {:.2e}. Mixing angles &amp; masses are empirical inputs, NOT derived.",
            rep.unitarity_err, rep.crust_coupling_suppression
        ),
    );
    fs::write(path, s)
}

pub fn write_fig2_bell(path: &Path, rep: &BellReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 2 — Bell/CHSH Nonlocality as an Undivided &gt;3D State",
        "Tsirelson entangled correlation exceeds all 16 deterministic 3D local records with exact zero 3D signaling",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. CHSH |S(v)| vs Werner visibility v");
    let y_two = map_lin(2.0, 0.0, 3.1, ly + lh, ly);
    let _ = writeln!(s, r##"<rect x="{lx}" y="{y_two:.1}" width="{lw}" height="{hh:.1}" fill="#edf2f7" fill-opacity="0.8"/>"##, hh = ly + lh - y_two);
    for v in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0] {
        let yy = map_lin(v, 0.0, 3.1, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for vv in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let xx = map_lin(vv, 0.0, 1.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{vv:.2}</text>"##, ty = ly + lh + 15.0);
    }
    let pts: Vec<_> = rep.werner_sweep.iter().map(|w| (map_lin(w.visibility, 0.0, 1.0, lx, lx + lw), map_lin(w.chsh_abs, 0.0, 3.1, ly + lh, ly))).collect();
    let _ = writeln!(s, r##"<line x1="{lx}" y1="{y_two:.1}" x2="{x2}" y2="{y_two:.1}" stroke="{C_RED}" stroke-width="1.8" stroke-dasharray="5,3"/>"##, x2 = lx + lw);
    let _ = writeln!(s, "{}", polyline(&pts, C_BLUE, 2.5, ""));
    let xc = map_lin(rep.critical_visibility, 0.0, 1.0, lx, lx + lw);
    let _ = writeln!(s, r##"<circle cx="{xc:.1}" cy="{y_two:.1}" r="4.5" fill="{C_ORANGE}" stroke="#fff" stroke-width="1.2"/>"##);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">3D local polytope: |S| &lt;= 2</text>"##, x = lx + 185.0, y = ly + lh - 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_BLUE}">v_crit = 1/sqrt(2) = {:.3} · Max = 2sqrt(2)</text>"##, rep.critical_visibility, x = lx + 12.0, y = ly + 22.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Visibility v</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">CHSH |S|</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Undivided singlet information budget");
    let bars = [
        ("Joint S(AB)", rep.s_joint, C_GREEN),
        ("Local S(A)", rep.s_local_a, C_ORANGE),
        ("Mutual I(A:B)", rep.mutual_info_ab, C_BLUE),
        ("3D signaling", rep.signaling_err, C_GREY),
    ];
    let max_b = 1.6_f64;
    for (i, &(lbl, val, col)) in bars.iter().enumerate() {
        let bx = rx + 34.0 + (i as f64) * 82.0;
        let bh = (val / max_b) * (rh - 80.0);
        let by = ry + rh - 42.0 - bh;
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="52" height="{bh:.1}" fill="{col}"/>"##);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10" text-anchor="middle" fill="{INK}">{val:.3}</text>"##, cx = bx + 26.0, ty = by - 6.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="9.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, cx = bx + 26.0, ty = ry + rh - 24.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{y}" font-size="10" text-anchor="middle" fill="{MUTED}">Units: nats (ln 2 = 0.693, 2 ln 2 = 1.386)</text>"##, cx = rx + rw / 2.0, y = ry + 24.0);

    svg_footer(
        &mut s,
        &format!(
            "Checked {} LHV states (max |S| = {:.1}); singlet |S| = {:.6}; signaling err = {:.1e}.",
            rep.lhv_assignments_checked, rep.max_abs_lhv_chsh, rep.singlet_chsh_abs, rep.signaling_err
        ),
    );
    fs::write(path, s)
}

pub fn write_fig3_vacuum(path: &Path, rep: &VacuumHorizonReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 3 — 2D Horizon Area Cap &amp; the 10^122 Vacuum Energy Gap",
        "Replacing 3D volumetric QFT cutoff counting with a 2D horizon-area cap eliminates 122 orders of magnitude",
    );
    let (lx, ly, lw, lh) = (68.0, 92.0, 364.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. log10(rho / rho_P) vs horizon scale");
    let x_hi = rep.rh_over_lp.log10();
    for lv in [0.0, -30.0, -60.0, -90.0, -120.0] {
        let yy = map_lin(lv, -130.0, 10.0, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{lv:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for lr in [0.0, 15.0, 30.0, 45.0, 60.0] {
        let xx = map_lin(lr, 0.0, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lr:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let p3: Vec<_> = rep.scale_sweep.iter().map(|p| (map_lin(p.log10_r_over_lp, 0.0, x_hi, lx, lx + lw), map_lin(p.log10_rho3d_over_rhop, -130.0, 10.0, ly + lh, ly))).collect();
    let p2: Vec<_> = rep.scale_sweep.iter().map(|p| (map_lin(p.log10_r_over_lp, 0.0, x_hi, lx, lx + lw), map_lin(p.log10_rho2d_over_rhop.max(-130.0), -130.0, 10.0, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p3, C_RED, 2.3, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p2, C_GREEN, 2.5, ""));
    let y_obs = map_lin((rep.rho_lambda_obs_si / rep.rho_planck_si).log10(), -130.0, 10.0, ly + lh, ly);
    let _ = writeln!(s, r##"<circle cx="{x2:.1}" cy="{y_obs:.1}" r="5" fill="{C_BLUE}" stroke="#fff" stroke-width="1.2"/>"##, x2 = lx + lw);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_RED}">3D volumetric QFT: flat at 10^0</text>"##, x = lx + 14.0, y = ly + 42.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_GREEN}">2D horizon cap: ~ R^-2</text>"##, x = lx + 14.0, y = ly + lh - 18.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(R / l_P)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(rho / rho_P)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Discrepancy log10(rho_pred / rho_obs)");
    let bars = [
        ("3D QFT cutoff", rep.log10_gap_3d, C_RED),
        ("2D horizon cap", rep.log10_gap_2d_cap, C_GREEN),
    ];
    for (i, &(lbl, val, col)) in bars.iter().enumerate() {
        let bx = rx + 70.0 + (i as f64) * 140.0;
        let bh = (val / 135.0) * (rh - 80.0);
        let by = ry + rh - 42.0 - bh.max(3.0);
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="84" height="{h:.1}" fill="{col}"/>"##, h = bh.max(3.0));
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="11" font-weight="bold" text-anchor="middle" fill="{INK}">+{val:.2} dec</text>"##, cx = bx + 42.0, ty = by - 8.0);
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty:.1}" font-size="10.5" text-anchor="middle" fill="{MUTED}">{lbl}</text>"##, cx = bx + 42.0, ty = ry + rh - 22.0);
    }

    svg_footer(
        &mut s,
        &format!(
            "R_H / l_P = {:.2e}; 2D cap / rho_obs = {:.2}x. Exact Omega_Lambda = 0.685 &amp; w0-wa microphysics NOT DERIVED.",
            rep.rh_over_lp, rep.ratio_2d_cap_to_obs
        ),
    );
    fs::write(path, s)
}

pub fn write_fig4_anyons(path: &Path, rep: &AnyonReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 4 — 2D Topological Anyon Braiding vs. 3D Boson/Fermion Collapse",
        "Exact 2x2 Fibonacci anyons obey Yang-Baxter unitarity while escaping 3D sigma^2 = I (non-Abelian braid orbit)",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Exchange phases on the unit circle");
    let cx = lx + lw / 2.0;
    let cy = ly + lh / 2.0 - 6.0;
    let r = 104.0;
    let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="{r:.1}" fill="none" stroke="{GRID}" stroke-width="1.5"/>"##);
    let _ = writeln!(s, r##"<line x1="{x1:.1}" y1="{cy:.1}" x2="{x2:.1}" y2="{cy:.1}" stroke="{GRID}"/>"##, x1 = cx - r - 18.0, x2 = cx + r + 18.0);
    let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{y1:.1}" x2="{cx:.1}" y2="{y2:.1}" stroke="{GRID}"/>"##, y1 = cy - r - 18.0, y2 = cy + r + 18.0);
    let markers = [
        (0.0, "3D boson (+1)", C_GREY, 6.0, 12.0, -8.0),
        (PI, "3D fermion (-1)", C_GREY, 6.0, -10.0, -10.0),
        (0.5 * PI, "2D semion (i)", C_ORANGE, 6.0, 12.0, -6.0),
        (rep.eigen_phases_rad[0], "Fib e^-4pi i/5", C_BLUE, 6.5, -24.0, 20.0),
        (rep.eigen_phases_rad[1], "Fib e^3pi i/5", C_GREEN, 6.5, -68.0, -10.0),
    ];
    for &(ang, lbl, col, mr, dx, dy) in &markers {
        let px = cx + r * ang.cos();
        let py = cy - r * ang.sin();
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="{mr:.1}" fill="{col}" stroke="#fff" stroke-width="1.2"/>"##);
        let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{col}">{lbl}</text>"##, tx = px + dx, ty = py + dy);
    }

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Non-Abelian braid orbit |&lt;0|U_k|0&gt;|^2");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.05, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for k in [0, 6, 12, 18, 24] {
        let xx = map_lin(k as f64, 0.0, 24.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{k}</text>"##, ty = ry + rh + 15.0);
    }
    let pts: Vec<_> = rep.trajectory.iter().map(|b| (map_lin(b.step as f64, 0.0, 24.0, rx, rx + rw), map_lin(b.prob_state0, 0.0, 1.05, ry + rh, ry))).collect();
    let y1 = map_lin(1.0, 0.0, 1.05, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y1:.1}" x2="{x2}" y2="{y1:.1}" stroke="{C_GREY}" stroke-dasharray="5,3" stroke-width="1.5"/>"##, x2 = rx + rw);
    let _ = writeln!(s, "{}", polyline(&pts, C_BLUE, 2.3, ""));
    for &(px, py) in &pts {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.2" fill="{C_BLUE}"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Braid step k</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">|&lt;0|U_k|0&gt;|^2</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Yang-Baxter err = {:.2e}; ||sigma1^2 - I|| = {:.3}; ||[sigma1, sigma2]|| = {:.3} (non-Abelian, impossible in 3D).",
            rep.yang_baxter_err, rep.sigma1_sq_minus_id, rep.commutator_norm
        ),
    );
    fs::write(path, s)
}

pub fn write_fig5_quantum_second_law(
    path: &Path,
    rep: &QuantumSecondLawReport,
) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 5 — Quantum Second Law: Coherence Loss &amp; Finite-Time Dissipation",
        "Exact 4x4 partial-SWAP Reeb-Wolf balance, qubit dephasing to Shannon entropy, and 1/tau friction tail",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Dephasing: Purity drops &amp; S_vN rises");
    for v in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let yy = map_lin(v, 0.0, 1.08, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for f in [0.0, 0.25, 0.5, 0.75, 1.0] {
        let xx = map_lin(f, 0.0, 1.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{f:.2}</text>"##, ty = ly + lh + 15.0);
    }
    let y_sh = map_lin(rep.shannon_limit, 0.0, 1.08, ly + lh, ly);
    let _ = writeln!(s, r##"<line x1="{lx}" y1="{y_sh:.1}" x2="{x2}" y2="{y_sh:.1}" stroke="{C_GREY}" stroke-width="1.5" stroke-dasharray="5,3"/>"##, x2 = lx + lw);
    let pur_pts: Vec<_> = rep
        .dephasing
        .iter()
        .map(|d| {
            (
                map_lin(d.dephase_frac, 0.0, 1.0, lx, lx + lw),
                map_lin(d.purity, 0.0, 1.08, ly + lh, ly),
            )
        })
        .collect();
    let ent_pts: Vec<_> = rep
        .dephasing
        .iter()
        .map(|d| {
            (
                map_lin(d.dephase_frac, 0.0, 1.0, lx, lx + lw),
                map_lin(d.vn_entropy, 0.0, 1.08, ly + lh, ly),
            )
        })
        .collect();
    let _ = writeln!(s, "{}", polyline(&pur_pts, C_BLUE, 2.4, ""));
    let _ = writeln!(s, "{}", polyline(&ent_pts, C_ORANGE, 2.4, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_BLUE}">Purity Tr(rho^2) (1.00 -&gt; 0.545)</text>"##, x = lx + 176.0, y = ly + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_ORANGE}">von Neumann S_vN(rho) (nats)</text>"##, x = lx + 176.0, y = ly + 38.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{MUTED}">Shannon H({:.2}) = {:.3}</text>"##, rep.pop_p, rep.shannon_limit, x = lx + 12.0, y = y_sh - 6.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Dephasing fraction (1 - c / c_max)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Purity / Entropy (nats)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Finite-time heat Q(tau) = Q_min + kappa / tau");
    let q_hi = 1.35_f64;
    for v in [0.0, 0.3, 0.6, 0.9, 1.2] {
        let yy = map_lin(v, 0.0, q_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for t in [0.0, 5.0, 10.0, 15.0, 20.0] {
        let xx = map_lin(t, 0.0, 20.5, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{t:.0}</text>"##, ty = ry + rh + 15.0);
    }
    let y_floor = map_lin(rep.q_min_floor, 0.0, q_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y_floor:.1}" x2="{x2}" y2="{y_floor:.1}" stroke="{C_GREEN}" stroke-width="1.8" stroke-dasharray="5,3"/>"##, x2 = rx + rw);
    let ft_pts: Vec<_> = rep
        .finite_time
        .iter()
        .map(|p| {
            (
                map_lin(p.tau, 0.0, 20.5, rx, rx + rw),
                map_lin(p.heat, 0.0, q_hi, ry + rh, ry),
            )
        })
        .collect();
    let _ = writeln!(s, "{}", polyline(&ft_pts, C_RED, 2.5, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="10" fill="{C_GREEN}">Coherence floor Q_min = {:.3} (beta = 1)</text>"##, rep.q_min_floor, x = rx + 12.0, y = y_floor + 16.0);
    let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{by:.1}" width="244" height="44" fill="#edf2f7" stroke="#cbd2d9" rx="3"/>"##, bx = rx + 112.0, by = ry + 14.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" font-weight="bold" fill="{INK}">Reeb-Wolf exact check (n = {})</text>"##, rep.sweep_count, tx = rx + 122.0, ty = ry + 30.0);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="{MUTED}">max |err| = {:.2e} · min LHS = {:.2e}</text>"##, rep.max_reeb_wolf_err, rep.min_clausius_lhs, tx = rx + 122.0, ty = ry + 46.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Protocol duration tau (arb. units)</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Heat cost Q (nats / beta)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Partial-SWAP unitarity err = {:.2e}; Reeb-Wolf max err = {:.2e} across {} (c, theta, beta) states. Friction kappa = {:.2} is illustrative.",
            rep.unitarity_err, rep.max_reeb_wolf_err, rep.sweep_count, rep.kappa
        ),
    );
    fs::write(path, s)
}

pub fn write_fig6_page_curve(path: &Path, rep: &PageCurveReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 6 — Black-Hole Page Curve as a Finite-Horizon Dimensional Fold",
        "Exact N = 10 qubit Haar-random pure states (12 samples, C^1024) vs. Page 1993 formula and Hawking thermal shadow",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, lx, ly, lw, lh, "A. Entanglement entropy S_vN(k) vs cut k");
    let y_hi = 7.4_f64;
    for v in [0.0, 1.5, 3.0, 4.5, 6.0] {
        let yy = map_lin(v, 0.0, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for k in [0, 2, 4, 5, 6, 8, 10] {
        let xx = map_lin(k as f64, 0.0, 10.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{k}</text>"##, ty = ly + lh + 15.0);
    }
    let x_page = map_lin(5.0, 0.0, 10.0, lx, lx + lw);
    let _ = writeln!(s, r##"<line x1="{x_page:.1}" y1="{ly:.1}" x2="{x_page:.1}" y2="{y2:.1}" stroke="#cbd2d9" stroke-width="1.3" stroke-dasharray="3,3"/>"##, y2 = ly + lh);
    let hawk_pts: Vec<_> = rep
        .points
        .iter()
        .map(|p| (map_lin(p.k as f64, 0.0, 10.0, lx, lx + lw), map_lin(p.hawking_thermal, 0.0, y_hi, ly + lh, ly)))
        .collect();
    let tent_pts: Vec<_> = rep
        .points
        .iter()
        .map(|p| (map_lin(p.k as f64, 0.0, 10.0, lx, lx + lw), map_lin(p.unitary_tent, 0.0, y_hi, ly + lh, ly)))
        .collect();
    let page_pts: Vec<_> = rep
        .points
        .iter()
        .map(|p| (map_lin(p.k as f64, 0.0, 10.0, lx, lx + lw), map_lin(p.page_1993, 0.0, y_hi, ly + lh, ly)))
        .collect();
    let _ = writeln!(s, "{}", polyline(&hawk_pts, C_RED, 2.0, "6,3"));
    let _ = writeln!(s, "{}", polyline(&tent_pts, C_GREY, 1.5, "3,3"));
    let _ = writeln!(s, "{}", polyline(&page_pts, C_BLUE, 2.4, ""));
    for p in &rep.points {
        let px = map_lin(p.k as f64, 0.0, 10.0, lx, lx + lw);
        let y_lo = map_lin(p.min_svn, 0.0, y_hi, ly + lh, ly);
        let y_hi_p = map_lin(p.max_svn, 0.0, y_hi, ly + lh, ly);
        let y_m = map_lin(p.mean_svn, 0.0, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{px:.1}" y1="{y_lo:.1}" x2="{px:.1}" y2="{y_hi_p:.1}" stroke="{C_ORANGE}" stroke-width="1.6"/>"##);
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{y_m:.1}" r="3.4" fill="{C_ORANGE}" stroke="#fff" stroke-width="0.9"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_RED}">Hawking thermal k ln 2</text>"##, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_BLUE}">Page 1993 exact formula</text>"##, x = lx + 12.0, y = ly + 33.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ORANGE}">12 Haar states (mean + range)</text>"##, x = lx + 12.0, y = ly + 48.0);
    let _ = writeln!(s, r##"<text x="{x:.1}" y="{y:.1}" font-size="9" text-anchor="middle" fill="{MUTED}">Page time</text>"##, x = x_page, y = ly + lh - 8.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Radiation qubits k (of N = {})</text>"##, rep.n_qubits, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Entanglement entropy S_vN (nats)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    panel_box(&mut s, rx, ry, rw, rh, "B. Accessible radiation information I_rad(k)");
    let i_hi = 7.4_f64;
    for v in [0.0, 1.5, 3.0, 4.5, 6.0] {
        let yy = map_lin(v, 0.0, i_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for k in [0, 2, 4, 5, 6, 8, 10] {
        let xx = map_lin(k as f64, 0.0, 10.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{k}</text>"##, ty = ry + rh + 15.0);
    }
    let x_page_r = map_lin(5.0, 0.0, 10.0, rx, rx + rw);
    let _ = writeln!(s, r##"<line x1="{x_page_r:.1}" y1="{ry:.1}" x2="{x_page_r:.1}" y2="{y2:.1}" stroke="#cbd2d9" stroke-width="1.3" stroke-dasharray="3,3"/>"##, y2 = ry + rh);
    let ideal_pts: Vec<_> = rep
        .points
        .iter()
        .map(|p| {
            let ideal = p.hawking_thermal - p.unitary_tent;
            (map_lin(p.k as f64, 0.0, 10.0, rx, rx + rw), map_lin(ideal, 0.0, i_hi, ry + rh, ry))
        })
        .collect();
    let obs_pts: Vec<_> = rep
        .points
        .iter()
        .map(|p| (map_lin(p.k as f64, 0.0, 10.0, rx, rx + rw), map_lin(p.rad_info, 0.0, i_hi, ry + rh, ry)))
        .collect();
    let _ = writeln!(s, "{}", polyline(&ideal_pts, C_GREY, 1.8, "5,3"));
    let _ = writeln!(s, "{}", polyline(&obs_pts, C_GREEN, 2.5, ""));
    for &(px, py) in &obs_pts {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.4" fill="{C_GREEN}"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREEN}">k ln 2 - S_vN(k) (recovers after k = 5)</text>"##, x = rx + 12.0, y = ry + 20.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_GREY}">Asymptotic slope 2 ln 2 after Page time</text>"##, x = rx + 12.0, y = ry + 36.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Radiation qubits k (of N = {})</text>"##, rep.n_qubits, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">I_rad = k ln 2 - S_vN (nats)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Peak mean S_vN(5) = {:.3} nats; max |mean - Page 1993| = {:.4} nats; swap symmetry err = {:.1e}. Seed 0x{:X}.",
            rep.peak_svn, rep.max_err_vs_page_1993, rep.swap_sym_err, rep.seed
        ),
    );
    fs::write(path, s)
}
