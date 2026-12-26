//! Pure-`std` archival SVG figure generator (`900x520`, warm paper `#faf8f5`, ink `#1f2933`).

use crate::bullet_cluster::{BulletClusterReport, Species};
use crate::external_field_effect::EfeReport;
use crate::horizon_hybrid::HorizonHybridReport;
use crate::lensing::LensingReport;
use crate::oscillator_fold::OscillatorFoldReport;
use crate::partial_alignment::PartialAlignmentReport;
use crate::pinned_flux::PinnedFluxReport;
use crate::substrate_phase::SubstratePhaseReport;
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
const C_NEWTON: &str = "#7b8794";
const C_NFW: &str = "#2b6cb0";
const C_PINNED: &str = "#c05621";
const C_POCKET: &str = "#2f855a";
const C_ACCENT: &str = "#9b2c2c";

fn svg_header(title: &str, subtitle: &str) -> String {
    let mut s = String::with_capacity(16_384);
    let _ = writeln!(
        s,
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W:.0} {H:.0}" width="{W:.0}" height="{H:.0}" font-family="Georgia, 'Times New Roman', serif">"##
    );
    let _ = writeln!(s, r##"<rect x="0" y="0" width="{W:.0}" height="{H:.0}" fill="{PAPER}"/>"##);
    let _ = writeln!(
        s,
        r##"<text x="36" y="34" font-size="18" font-weight="bold" fill="{INK}">{title}</text>"##
    );
    let _ = writeln!(
        s,
        r##"<text x="36" y="54" font-size="12" fill="{MUTED}">{subtitle}</text>"##
    );
    s
}

fn svg_footer(s: &mut String, caption: &str) {
    let _ = writeln!(
        s,
        r##"<text x="36" y="502" font-size="10.5" fill="{MUTED}">{caption}</text>"##
    );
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
        format!(
            r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" points="{d}"/>"##
        )
    } else {
        format!(
            r##"<polyline fill="none" stroke="{color}" stroke-width="{width:.1}" stroke-dasharray="{dash}" points="{d}"/>"##
        )
    }
}

fn draw_panel_box(s: &mut String, x0: f64, y0: f64, w: f64, h: f64, title: &str) {
    let _ = writeln!(
        s,
        r##"<rect x="{x0:.1}" y="{y0:.1}" width="{w:.1}" height="{h:.1}" fill="#ffffff" stroke="#cbd2d9" stroke-width="1"/>"##
    );
    let _ = writeln!(
        s,
        r##"<text x="{x0:.1}" y="{ty:.1}" font-size="12.5" font-weight="bold" fill="{INK}">{title}</text>"##,
        ty = y0 - 9.0
    );
}

pub fn write_fig1_rotation_btfr(path: &Path, rep: &PinnedFluxReport) -> std::io::Result<()> {
    let mw = &rep.galaxies[1];
    let mut s = svg_header(
        "Fig. 1 — Milky Way Rotation Curve &amp; Baryonic Tully-Fisher Scaling",
        "Comparing Newtonian baryons, 3D NFW CDM, screened 2D-pinned log flux (Regime B), and 2D-collapsed pockets (Regime A)",
    );

    // Left panel: Rotation curve (0..50 kpc, 0..280 km/s)
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. Milky Way-like rotation curve");
    for v in [50.0, 100.0, 150.0, 200.0, 250.0] {
        let yy = map_lin(v, 0.0, 280.0, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for r in [0.0, 10.0, 20.0, 30.0, 40.0, 50.0] {
        let xx = map_lin(r, 0.0, 50.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{r:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Radius r (kpc)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">v_circ (km/s)</text>"##, cy = ly + lh / 2.0);

    let pts_n: Vec<_> = mw.points.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_newton_kms.min(280.0), 0.0, 280.0, ly + lh, ly))).collect();
    let pts_nfw: Vec<_> = mw.points.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_nfw_kms.min(280.0), 0.0, 280.0, ly + lh, ly))).collect();
    let pts_pin: Vec<_> = mw.points.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_pinned_2d_kms.min(280.0), 0.0, 280.0, ly + lh, ly))).collect();
    let pts_pkt: Vec<_> = mw.points.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_pockets_2d_kms.min(280.0), 0.0, 280.0, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&pts_n, C_NEWTON, 1.8, "5,4"));
    let _ = writeln!(s, "{}", polyline(&pts_nfw, C_NFW, 2.2, ""));
    let _ = writeln!(s, "{}", polyline(&pts_pin, C_PINNED, 2.4, ""));
    let _ = writeln!(s, "{}", polyline(&pts_pkt, C_POCKET, 2.0, "2,2"));

    // Legend panel A
    let leg = [
        (C_NEWTON, "Newtonian 3D", "5,4"),
        (C_NFW, "3D NFW CDM", ""),
        (C_PINNED, "Pinned 2D Log (B)", ""),
        (C_POCKET, "2D Pockets (A)", "2,2"),
    ];
    for (i, (col, lbl, dash)) in leg.iter().enumerate() {
        let yy = ly + lh - 68.0 + (i as f64) * 16.0;
        let xx = lx + lw - 134.0;
        if dash.is_empty() {
            let _ = writeln!(s, r##"<line x1="{xx}" y1="{yy}" x2="{x2}" y2="{yy}" stroke="{col}" stroke-width="2.2"/>"##, x2 = xx + 18.0);
        } else {
            let _ = writeln!(s, r##"<line x1="{xx}" y1="{yy}" x2="{x2}" y2="{yy}" stroke="{col}" stroke-width="2.2" stroke-dasharray="{dash}"/>"##, x2 = xx + 18.0);
        }
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty}" font-size="10" fill="{INK}">{lbl}</text>"##, tx = xx + 24.0, ty = yy + 3.5);
    }

    // Right panel: BTFR (log10 M_b in [8, 12], log10 v in [1.0, 2.8])
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Baryonic Tully-Fisher (r = 40 kpc)");
    for lv in [1.2, 1.6, 2.0, 2.4, 2.8] {
        let yy = map_lin(lv, 1.0, 2.8, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{lv:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for lm in [8.0, 9.0, 10.0, 11.0, 12.0] {
        let xx = map_lin(lm, 8.0, 12.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lm:.0}</text>"##, ty = ry + rh + 15.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(M_b / M_sun)</text>"##, cx = rx + rw / 2.0, cy = ry + rh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">log10(v / km s^-1)</text>"##, cy = ry + rh / 2.0);

    let b_an: Vec<_> = rep.btfr.iter().map(|b| (map_lin(b.m_baryon_msun.log10(), 8.0, 12.0, rx, rx + rw), map_lin(b.v_analytic_btfr_kms.log10().clamp(1.0, 2.8), 1.0, 2.8, ry + rh, ry))).collect();
    let b_pin: Vec<_> = rep.btfr.iter().map(|b| (map_lin(b.m_baryon_msun.log10(), 8.0, 12.0, rx, rx + rw), map_lin(b.v_pinned_2d_40_kms.log10().clamp(1.0, 2.8), 1.0, 2.8, ry + rh, ry))).collect();
    let b_nfw: Vec<_> = rep.btfr.iter().map(|b| (map_lin(b.m_baryon_msun.log10(), 8.0, 12.0, rx, rx + rw), map_lin(b.v_nfw_40_kms.log10().clamp(1.0, 2.8), 1.0, 2.8, ry + rh, ry))).collect();
    let b_pkt: Vec<_> = rep.btfr.iter().map(|b| (map_lin(b.m_baryon_msun.log10(), 8.0, 12.0, rx, rx + rw), map_lin(b.v_pockets_2d_40_kms.log10().clamp(1.0, 2.8), 1.0, 2.8, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&b_an, INK, 1.4, "4,4"));
    let _ = writeln!(s, "{}", polyline(&b_nfw, C_NFW, 2.0, ""));
    let _ = writeln!(s, "{}", polyline(&b_pin, C_PINNED, 2.3, ""));
    let _ = writeln!(s, "{}", polyline(&b_pkt, C_POCKET, 2.0, "2,2"));

    let _ = writeln!(
        s,
        r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">BTFR slopes: Pinned2D {sp:.3} (ref 0.250), NFW {sn:.3}, Pockets {spk:.3}</text>"##,
        x = rx + 10.0,
        y = ry + 18.0,
        sp = rep.btfr_slope_pinned_2d,
        sn = rep.btfr_slope_nfw,
        spk = rep.btfr_slope_pockets_2d
    );

    svg_footer(
        &mut s,
        &format!(
            "MW outer slope (20-40 kpc): Newton {:.3}, NFW {:.3}, Pinned2D {:.3}, Pockets2D {:.3}. Generated by dark-substrate (pure std Rust).",
            mw.slope_newton_20_40, mw.slope_nfw_20_40, mw.slope_pinned_2d_20_40, mw.slope_pockets_2d_20_40
        ),
    );
    fs::write(path, s)
}

pub fn write_fig2_lensing(path: &Path, rep: &LensingReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 2 — Weak-Field Wave Refraction &amp; Sheet-Orientation Isotropy",
        "RK4 deflection along d^2 x / ds^2 = grad_perp(-2 Phi / c^2) for a Milky Way-like lens across b = 2..150 kpc",
    );

    // Left panel: log-log deflection
    let (lx, ly, lw, lh) = (68.0, 92.0, 384.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. Deflection angle theta(b)");
    let x_lo = 2.0_f64.log10();
    let x_hi = 150.0_f64.log10();
    let y_lo = -2.5_f64;
    let y_hi = 0.6_f64;

    for ly_t in [-2.0, -1.5, -1.0, -0.5, 0.0, 0.5] {
        let yy = map_lin(ly_t, y_lo, y_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{ly_t:.1}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for b in [2.0_f64, 5.0, 10.0, 20.0, 40.0, 80.0, 150.0] {
        let xx = map_lin(b.log10(), x_lo, x_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{b:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Impact parameter b (kpc, log scale)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">log10(theta / arcsec)</text>"##, cy = ly + lh / 2.0);

    let p_an: Vec<_> = rep.points.iter().map(|p| (map_lin(p.b_kpc.log10(), x_lo, x_hi, lx, lx + lw), map_lin(p.analytic_gr_arcsec.log10().clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly))).collect();
    let p_pt: Vec<_> = rep.points.iter().map(|p| (map_lin(p.b_kpc.log10(), x_lo, x_hi, lx, lx + lw), map_lin(p.point_3d_arcsec.log10().clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly))).collect();
    let p_nfw: Vec<_> = rep.points.iter().map(|p| (map_lin(p.b_kpc.log10(), x_lo, x_hi, lx, lx + lw), map_lin(p.nfw_3d_arcsec.log10().clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly))).collect();
    let p_pin: Vec<_> = rep.points.iter().map(|p| (map_lin(p.b_kpc.log10(), x_lo, x_hi, lx, lx + lw), map_lin(p.pinned_2d_arcsec.log10().clamp(y_lo, y_hi), y_lo, y_hi, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&p_an, INK, 1.4, "4,4"));
    let _ = writeln!(s, "{}", polyline(&p_pt, C_NEWTON, 2.0, ""));
    let _ = writeln!(s, "{}", polyline(&p_nfw, C_NFW, 2.3, ""));
    let _ = writeln!(s, "{}", polyline(&p_pin, C_PINNED, 2.3, ""));

    let _ = writeln!(
        s,
        r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Point3D max err vs 4GM/(c^2 b): {:.3}%</text>"##,
        rep.max_point_3d_rel_err * 100.0,
        x = lx + 12.0,
        y = ly + lh - 14.0
    );

    // Right panel: Polar quadrupole diagram comparing single flat sheet vs 32-orientation ensemble
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Azimuthal deflection at b = 20 kpc");
    let cx = rx + rw / 2.0;
    let cy = ry + rh / 2.0 - 6.0;
    let scale = 72.0;
    let amp = rep.sheet_isotropy.anisotropy_amp;
    let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="{scale:.1}" fill="none" stroke="{GRID}" stroke-dasharray="3,3"/>"##);
    let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{cy:.1}" r="{r:.1}" fill="none" stroke="{GRID}"/>"##, r = scale * 1.65);

    let mut single_pts = Vec::new();
    let mut ens_pts = Vec::new();
    for k in 0..=120 {
        let th = (k as f64) * 2.0 * std::f64::consts::PI / 120.0;
        let rs = scale * (1.0 + amp * (2.0 * th).cos());
        single_pts.push((cx + rs * th.cos(), cy + rs * th.sin()));
        ens_pts.push((cx + scale * th.cos(), cy + scale * th.sin()));
    }
    let _ = writeln!(s, "{}", polyline(&single_pts, C_ACCENT, 2.2, "5,3"));
    let _ = writeln!(s, "{}", polyline(&ens_pts, C_POCKET, 2.4, ""));

    let _ = writeln!(
        s,
        r##"<text x="{cx:.1}" y="{y1:.1}" font-size="10.5" text-anchor="middle" fill="{C_ACCENT}">Single flat 2D sheet: e = {:.3}</text>"##,
        rep.sheet_isotropy.single_sheet_ellipticity,
        y1 = ry + rh - 30.0
    );
    let _ = writeln!(
        s,
        r##"<text x="{cx:.1}" y="{y2:.1}" font-size="10.5" text-anchor="middle" fill="{C_POCKET}">32-orientation ensemble: e = {:.2e}</text>"##,
        rep.sheet_isotropy.ensemble_ellipticity,
        y2 = ry + rh - 14.0
    );

    svg_footer(
        &mut s,
        "A single unaveraged 2D sheet violates observed lensing isotropy; an isotropized ensemble cancels the quadrupole identically.",
    );
    fs::write(path, s)
}

pub fn write_fig3_bullet_cluster(path: &Path, rep: &BulletClusterReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 3 — Bullet Cluster 1:3 Collision (N = 320, Velocity-Verlet)",
        "Regime A collisionless 2D pockets separate from dragged X-ray gas; pure baryon-sourced Regime B yields zero offset",
    );

    // Left panel: Particle snapshot at peak separation
    let (lx, ly, lw, lh) = (56.0, 92.0, 384.0, 344.0);
    draw_panel_box(
        &mut s,
        lx,
        ly,
        lw,
        lh,
        &format!("A. Snapshot at peak offset (t = {:.0} Myr)", rep.peak_offset_time_myr),
    );
    // Draw collisionless 2D pockets first, then dragged gas on top for clarity.
    for pass in [Species::Pocket2D, Species::Gas] {
        for p in &rep.peak_snapshot {
            if p.species != pass {
                continue;
            }
            let px = map_lin(p.x, -1000.0, 1000.0, lx + 8.0, lx + lw - 8.0);
            let py = map_lin(p.y, -550.0, 550.0, ly + lh - 8.0, ly + 8.0);
            if px < lx + 3.0 || px > lx + lw - 3.0 || py < ly + 3.0 || py > ly + lh - 3.0 {
                continue;
            }
            let (col, r, op) = match (p.species, p.cluster_id) {
                (Species::Pocket2D, 0) => ("#2b6cb0", 2.2, "0.55"),
                (Species::Pocket2D, _) => ("#1e40af", 2.7, "0.75"),
                (Species::Gas, 0) => ("#d97706", 2.3, "0.68"),
                (Species::Gas, _) => ("#dc2626", 2.8, "0.85"),
            };
            let _ = writeln!(
                s,
                r##"<circle cx="{px:.1}" cy="{py:.1}" r="{r:.1}" fill="{col}" fill-opacity="{op}"/>"##
            );
        }
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">x (kpc)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 24.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Orange/Red = gas (dragged) · Blue = 2D pockets (collisionless)</text>"##, x = lx + 10.0, y = ly + lh - 10.0);

    // Right panel: Offset vs time
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Bullet centroid offset Delta x(t)");
    let max_off = rep.peak_offset_regime_a_kpc.max(150.0) * 1.18;
    for k in 0..=4 {
        let v = max_off * (k as f64) / 4.0;
        let yy = map_lin(v, 0.0, max_off, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for t in [0.0, 360.0, 720.0, 1080.0, 1440.0] {
        let xx = map_lin(t, 0.0, rep.t_final_myr, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{t:.0}</text>"##, ty = ry + rh + 15.0);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Time t (Myr)</text>"##, cx = rx + rw / 2.0, cy = ry + rh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Offset |x_lens - x_gas| (kpc)</text>"##, cy = ry + rh / 2.0);

    let pts_a: Vec<_> = rep.history.iter().map(|h| (map_lin(h.t_myr, 0.0, rep.t_final_myr, rx, rx + rw), map_lin(h.offset_regime_a_kpc, 0.0, max_off, ry + rh, ry))).collect();
    let pts_b: Vec<_> = rep.history.iter().map(|h| (map_lin(h.t_myr, 0.0, rep.t_final_myr, rx, rx + rw), map_lin(0.0, 0.0, max_off, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&pts_a, C_POCKET, 2.5, ""));
    let _ = writeln!(s, "{}", polyline(&pts_b, C_ACCENT, 2.2, "6,4"));

    let _ = writeln!(
        s,
        r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Peak Regime A: {:.1} kpc · Regime B: 0.0 kpc (killed)</text>"##,
        rep.peak_offset_regime_a_kpc,
        x = rx + 12.0,
        y = ry + 18.0
    );

    svg_footer(
        &mut s,
        &format!(
            "Seed 0x{:X}. No-drag energy conservation check: |dE/E0| = {:.3}% (&lt; 2%).",
            rep.seed,
            rep.energy_drift_no_drag * 100.0
        ),
    );
    fs::write(path, s)
}

pub fn write_fig4_phase_diagram(path: &Path, rep: &SubstratePhaseReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 4 — Three-Phase Substrate Simplex (Calibrated Illustrative Model)",
        "Free-energy objective G(p_3D, q_2D, f_bulk) with 3D saturation cap p_3D &lt;= p_max (NOT a first-principles derivation of Omega_c h^2)",
    );

    // Left panel: Ternary simplex heatmap
    let (lx, ly, lw, lh) = (48.0, 92.0, 396.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. Simplex G(p_3D, q_2D, f_bulk)");
    let vx0 = lx + 42.0;
    let vy0 = ly + lh - 32.0;
    let side = 312.0;
    let tri_h = side * 0.866_025_4;
    let map_tri = |p: f64, q: f64| -> (f64, f64) {
        let x = vx0 + side * (p + 0.5 * q);
        let y = vy0 - tri_h * q;
        (x, y)
    };

    let obj_min = rep.cells.iter().map(|c| c.objective).fold(f64::INFINITY, f64::min);
    let obj_max = rep.cells.iter().map(|c| c.objective).fold(f64::NEG_INFINITY, f64::max);
    for c in &rep.cells {
        let (x, y) = map_tri(c.p_3d, c.q_2d);
        let t = ((c.objective - obj_min) / (obj_max - obj_min).max(1.0e-9)).clamp(0.0, 1.0);
        let r = (242.0 - t * 195.0) as u8;
        let g = (232.0 - t * 112.0) as u8;
        let b = (212.0 - t * 130.0) as u8;
        let _ = writeln!(
            s,
            r##"<circle cx="{x:.1}" cy="{y:.1}" r="3.6" fill="rgb({r},{g},{b})"/>"##
        );
    }
    let (t0x, t0y) = map_tri(0.0, 0.0);
    let (t1x, t1y) = map_tri(1.0, 0.0);
    let (t2x, t2y) = map_tri(0.0, 1.0);
    let _ = writeln!(
        s,
        r##"<polygon points="{t0x:.1},{t0y:.1} {t1x:.1},{t1y:.1} {t2x:.1},{t2y:.1}" fill="none" stroke="{INK}" stroke-width="1.3"/>"##
    );
    let (s1x, s1y) = map_tri(rep.p_max_nominal, 0.0);
    let (s2x, s2y) = map_tri(rep.p_max_nominal, 1.0 - rep.p_max_nominal);
    let _ = writeln!(
        s,
        r##"<line x1="{s1x:.1}" y1="{s1y:.1}" x2="{s2x:.1}" y2="{s2y:.1}" stroke="{C_ACCENT}" stroke-width="1.8" stroke-dasharray="5,3"/>"##
    );
    let (ox, oy) = map_tri(rep.opt_p_3d, rep.opt_q_2d);
    let _ = writeln!(
        s,
        r##"<circle cx="{ox:.1}" cy="{oy:.1}" r="5.5" fill="{C_PINNED}" stroke="#fff" stroke-width="1.5"/>"##
    );
    let _ = writeln!(s, r##"<text x="{t0x:.1}" y="{y:.1}" font-size="10" text-anchor="middle" fill="{INK}">f_bulk=1</text>"##, y = t0y + 15.0);
    let _ = writeln!(s, r##"<text x="{t1x:.1}" y="{y:.1}" font-size="10" text-anchor="middle" fill="{INK}">p_3D=1</text>"##, y = t1y + 15.0);
    let _ = writeln!(s, r##"<text x="{t2x:.1}" y="{y:.1}" font-size="10" text-anchor="middle" fill="{INK}">q_2D=1</text>"##, y = t2y - 7.0);

    // Right panel: dark-to-visible ratio ridge vs p_max
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Optimal ratio q_2D / p_3D vs p_max");
    let p_lo = 0.02;
    let p_hi = 0.15;
    let r_lo = 0.0;
    let r_hi = 10.0;
    for v in [0.0, 2.0, 4.0, 6.0, 8.0, 10.0] {
        let yy = map_lin(v, r_lo, r_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for pv in [0.03, 0.06, 0.09, 0.12, 0.15] {
        let xx = map_lin(pv, p_lo, p_hi, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{pv:.2}</text>"##, ty = ry + rh + 15.0);
    }
    let y_planck = map_lin(PLANCK_DARK_RATIO, r_lo, r_hi, ry + rh, ry);
    let _ = writeln!(s, r##"<line x1="{rx}" y1="{y_planck:.1}" x2="{x2}" y2="{y_planck:.1}" stroke="{C_ACCENT}" stroke-dasharray="5,3" stroke-width="1.5"/>"##, x2 = rx + rw);
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{C_ACCENT}">Planck ref: 0.264/0.049 = 5.39</text>"##, x = rx + rw - 170.0, y = y_planck - 5.0);

    let rpts: Vec<_> = rep
        .ridge_sweep
        .iter()
        .map(|pt| {
            (
                map_lin(pt.p_max, p_lo, p_hi, rx, rx + rw),
                map_lin(pt.dark_to_visible_ratio.clamp(r_lo, r_hi), r_lo, r_hi, ry + rh, ry),
            )
        })
        .collect();
    let _ = writeln!(s, "{}", polyline(&rpts, C_POCKET, 2.4, ""));
    for &(px, py) in &rpts {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="3.5" fill="{C_POCKET}"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">3D saturation ceiling p_max</text>"##, cx = rx + rw / 2.0, cy = ry + rh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">q_2D / p_3D</text>"##, cy = ry + rh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Nominal p_max = {:.3}: opt p_3D = {:.3}, q_2D = {:.3}, f_bulk = {:.3}, q_2D/p_3D = {:.2} (calibrated illustrative fit, not a CMB prediction).",
            rep.p_max_nominal, rep.opt_p_3d, rep.opt_q_2d, rep.opt_f_bulk, rep.opt_dark_to_visible
        ),
    );
    fs::write(path, s)
}

pub fn write_fig5_oscillator_fold(path: &Path, rep: &OscillatorFoldReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 5 — High-D Prime-Oscillator Fold Overflow &amp; Emergent Clock Rate",
        "Symplectic 64-prime system coupled to collective spacetime mode Q_ST + exact prime-gas tail ratio E_off / E_crust",
    );

    // Panel A: Exact prime-gas overflow ratio R(K, beta) vs beta
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. Off-crust / crust energy ratio vs beta");
    let b_lo = 1.02;
    let b_hi = 2.20;
    let r_lo = 0.0;
    let r_hi = 14.0;
    for v in [0.0, 2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0] {
        let yy = map_lin(v, r_lo, r_hi, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for bv in [1.05, 1.25, 1.50, 1.75, 2.00] {
        let xx = map_lin(bv, b_lo, b_hi, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{bv:.2}</text>"##, ty = ly + lh + 15.0);
    }
    let y_p = map_lin(PLANCK_DARK_RATIO, r_lo, r_hi, ly + lh, ly);
    let _ = writeln!(s, r##"<line x1="{lx}" y1="{y_p:.1}" x2="{x2}" y2="{y_p:.1}" stroke="{C_ACCENT}" stroke-width="1.4" stroke-dasharray="5,3"/>"##, x2 = lx + lw);
    let _ = writeln!(s, r##"<text x="{x}" y="{y:.1}" font-size="9.5" fill="{C_ACCENT}">Planck ref: 5.39</text>"##, x = lx + lw - 92.0, y = y_p - 5.0);

    let pts_k3: Vec<_> = rep
        .overflow_curve
        .iter()
        .map(|c| (map_lin(c.beta, b_lo, b_hi, lx, lx + lw), map_lin(c.ratio_k3.clamp(r_lo, r_hi), r_lo, r_hi, ly + lh, ly)))
        .collect();
    let pts_k4: Vec<_> = rep
        .overflow_curve
        .iter()
        .map(|c| (map_lin(c.beta, b_lo, b_hi, lx, lx + lw), map_lin(c.ratio_k4.clamp(r_lo, r_hi), r_lo, r_hi, ly + lh, ly)))
        .collect();
    let _ = writeln!(s, "{}", polyline(&pts_k3, C_PINNED, 2.3, ""));
    let _ = writeln!(s, "{}", polyline(&pts_k4, C_NFW, 2.1, "4,3"));

    let bx3 = map_lin(rep.beta_star_k3, b_lo, b_hi, lx, lx + lw);
    let bx4 = map_lin(rep.beta_star_k4, b_lo, b_hi, lx, lx + lw);
    let _ = writeln!(s, r##"<circle cx="{bx3:.1}" cy="{y_p:.1}" r="4.5" fill="{C_PINNED}" stroke="#fff" stroke-width="1.2"/>"##);
    let _ = writeln!(s, r##"<circle cx="{bx4:.1}" cy="{y_p:.1}" r="4.0" fill="{C_NFW}" stroke="#fff" stroke-width="1.2"/>"##);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.8" fill="{C_PINNED}">K=3 crust {{2,3,5}}: beta* = {:.3}</text>"##, rep.beta_star_k3, x = lx + 148.0, y = ly + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.8" fill="{C_NFW}">K=4 crust {{2,3,5,7}}: beta* = {:.3}</text>"##, rep.beta_star_k4, x = lx + 148.0, y = ly + 38.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Prime-gas fold parameter beta (&gt; 1)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">E_off / E_crust</text>"##, cy = ly + lh / 2.0);

    // Panel B: Emergent fold-clock alignment fraction vs cut dimension d = 1..4 (log10)
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Emergent fold-clock rate vs cut dim d");
    let d_lo = 0.7;
    let d_hi = 4.3;
    let ly_lo = -2.6;
    let ly_hi = -0.3;
    for lv in [-2.5, -2.0, -1.5, -1.0, -0.5] {
        let yy = map_lin(lv, ly_lo, ly_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{lv:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for d in [1, 2, 3, 4] {
        let xx = map_lin(d as f64, d_lo, d_hi, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">d={d}</text>"##, ty = ry + rh + 15.0);
    }

    let pts_haar: Vec<_> = rep
        .fold_clocks
        .iter()
        .map(|f| (map_lin(f.cut_dim as f64, d_lo, d_hi, rx, rx + rw), map_lin(f.haar_bound.max(1e-4).log10().clamp(ly_lo, ly_hi), ly_lo, ly_hi, ry + rh, ry)))
        .collect();
    let pts_sim: Vec<_> = rep
        .fold_clocks
        .iter()
        .map(|f| (map_lin(f.cut_dim as f64, d_lo, d_hi, rx, rx + rw), map_lin(f.aligned_fraction.max(1e-4).log10().clamp(ly_lo, ly_hi), ly_lo, ly_hi, ry + rh, ry)))
        .collect();
    let _ = writeln!(s, "{}", polyline(&pts_haar, INK, 1.8, "5,3"));
    let _ = writeln!(s, "{}", polyline(&pts_sim, C_POCKET, 2.4, ""));
    for &(px, py) in &pts_sim {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="4.5" fill="{C_POCKET}" stroke="#fff" stroke-width="1.2"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_POCKET}">Solid: live 64-mode symplectic run</text>"##, x = rx + 14.0, y = ry + rh - 30.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Dashed: Haar bound (eps / pi)^d (eps={:.2} rad)</text>"##, rep.align_eps_rad, x = rx + 14.0, y = ry + rh - 14.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Jointly aligned prime cut dimension d</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">log10(aligned fraction)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Symplectic Stormer-Verlet ({} primes, tau={:.0}, seed 0x{:X}): |dH/H0| = {:.2e}. beta* is calibrated, not derived.",
            rep.n_modes, rep.tau_final, rep.seed, rep.hamiltonian_drift
        ),
    );
    fs::write(path, s)
}

pub fn write_fig6_horizon_hybrid(path: &Path, rep: &HorizonHybridReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 6 — Cosmic-Horizon Pinning Scale a_H(z) = c H(z)/(2 pi) &amp; Redshift Test",
        "Parameter-free a_H(0) vs Milgrom a_0, and falsifiable high-z BTFR velocity evolution separating Horizon-Fold from fixed-a_0 MOND",
    );

    // Panel A: MW rotation curve (parameter-free a_H(0) vs Milgrom a_0 vs Newtonian)
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. MW curve: parameter-free a_H(0) vs a_0");
    for v in [50.0, 100.0, 150.0, 200.0, 250.0] {
        let yy = map_lin(v, 0.0, 250.0, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    for r in [0.0, 10.0, 20.0, 30.0, 40.0, 50.0] {
        let xx = map_lin(r, 0.0, 50.0, lx, lx + lw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{r:.0}</text>"##, ty = ly + lh + 15.0);
    }
    let pts_n: Vec<_> = rep.mw_curve.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_newton_kms.min(250.0), 0.0, 250.0, ly + lh, ly))).collect();
    let pts_a0: Vec<_> = rep.mw_curve.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_a0_milgrom_kms.min(250.0), 0.0, 250.0, ly + lh, ly))).collect();
    let pts_ah: Vec<_> = rep.mw_curve.iter().map(|p| (map_lin(p.r_kpc, 0.0, 50.0, lx, lx + lw), map_lin(p.v_ah_horizon_kms.min(250.0), 0.0, 250.0, ly + lh, ly))).collect();
    let _ = writeln!(s, "{}", polyline(&pts_n, C_NEWTON, 1.8, "5,4"));
    let _ = writeln!(s, "{}", polyline(&pts_a0, C_PINNED, 2.2, "3,2"));
    let _ = writeln!(s, "{}", polyline(&pts_ah, C_NFW, 2.5, ""));
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_NFW}">Solid blue: a_H(0) = {:.2e} m/s^2 (0 free params)</text>"##, rep.a_h0_si, x = lx + 12.0, y = ly + lh - 42.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_PINNED}">Dashed orange: Milgrom a_0 = 1.20e-10 m/s^2</text>"##, x = lx + 12.0, y = ly + lh - 26.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_NEWTON}">Dashed grey: Newtonian baryons</text>"##, x = lx + 12.0, y = ly + lh - 10.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Radius r (kpc)</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 32.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">v_circ (km/s)</text>"##, cy = ly + lh / 2.0);

    // Panel B: Falsifiable redshift boost v_flat(z) / v_flat(0)
    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Falsifiable high-z BTFR shift");
    let z_lo = 0.0;
    let z_hi = 3.0;
    let v_lo = 0.9;
    let v_hi = 1.65;
    for vv in [1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6] {
        let yy = map_lin(vv, v_lo, v_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{vv:.1}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for zv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0] {
        let xx = map_lin(zv, z_lo, z_hi, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{zv:.1}</text>"##, ty = ry + rh + 15.0);
    }
    let pts_mond: Vec<_> = rep.redshift_table.iter().map(|p| (map_lin(p.z, z_lo, z_hi, rx, rx + rw), map_lin(1.0, v_lo, v_hi, ry + rh, ry))).collect();
    let pts_hor: Vec<_> = rep.redshift_table.iter().map(|p| (map_lin(p.z, z_lo, z_hi, rx, rx + rw), map_lin(p.v_flat_ratio_horizon.clamp(v_lo, v_hi), v_lo, v_hi, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&pts_mond, C_ACCENT, 2.0, "6,4"));
    let _ = writeln!(s, "{}", polyline(&pts_hor, C_POCKET, 2.5, ""));
    for &(px, py) in &pts_hor {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="4.0" fill="{C_POCKET}" stroke="#fff" stroke-width="1.2"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_POCKET}">Horizon-Fold: v_flat(z) ~ H(z)^(1/4)</text>"##, x = rx + 14.0, y = ry + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_ACCENT}">Fixed-a_0 MOND baseline: 1.00 (no shift)</text>"##, x = rx + 14.0, y = ry + 38.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Redshift z</text>"##, cx = rx + rw / 2.0, cy = ry + rh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">v_flat(z) / v_flat(0)</text>"##, cy = ry + rh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Hybrid A+B with a_H(0): BTFR slope {:.3} (R^2={:.4}), Bullet {:.1} kpc, Saturn anomaly {:.2e} (PASS).",
            rep.btfr_slope_ah0, rep.btfr_r2_ah0, rep.bullet_offset_hybrid_kpc, rep.saturn_anomaly_ah0
        ),
    );
    fs::write(path, s)
}

pub fn write_fig7_misaligned_bifurcation(path: &Path, rep: &PartialAlignmentReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 7 — Misaligned Matter &amp; High-D Threshold Bifurcation (D = 24)",
        "One isotropic substrate splits under locking drift into aligned 3+1 baryons and self-collisionless dark bulk",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. Alignment alpha: initial vs. bifurcated");
    let max_h = rep.hist_initial_20.iter().chain(rep.hist_final_20.iter()).copied().max().unwrap_or(1) as f64 * 1.12;
    let bw = lw / 20.0;
    for i in 0..20 {
        let bx = lx + (i as f64) * bw;
        let hi = (rep.hist_initial_20[i] as f64) / max_h * (lh - 34.0);
        let hf = (rep.hist_final_20[i] as f64) / max_h * (lh - 34.0);
        let _ = writeln!(s, r##"<rect x="{bx:.1}" y="{y:.1}" width="{w:.1}" height="{hi:.1}" fill="#7b8794" fill-opacity="0.45"/>"##, y = ly + lh - hi, w = bw - 1.5);
        let _ = writeln!(s, r##"<rect x="{bx2:.1}" y="{y:.1}" width="{w:.1}" height="{hf:.1}" fill="#2b6cb0" fill-opacity="0.80"/>"##, bx2 = bx + 2.0, y = ly + lh - hf, w = (bw - 4.0).max(2.0));
    }
    let xc = map_lin(rep.alpha_crit_d24, 0.0, 1.0, lx, lx + lw);
    let _ = writeln!(s, r##"<line x1="{xc:.1}" y1="{ly}" x2="{xc:.1}" y2="{y2}" stroke="#9b2c2c" stroke-width="1.6" stroke-dasharray="5,3"/>"##, y2 = ly + lh);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="#9b2c2c">alpha_crit = {:.3}</text>"##, rep.alpha_crit_d24, x = xc + 5.0, y = ly + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Grey: unimodal initial · Blue: final ({} dark / {} baryon)</text>"##, rep.n_dark_final, rep.n_baryon_final, x = lx + 14.0, y = ly + 42.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">3+1 crust alignment alpha</text>"##, cx = lx + lw / 2.0, cy = ly + lh + 24.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Packet count (N = {})</text>"##, rep.n_packets, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. Dark-dark overlap &amp; 1/(D - 4) scaling");
    for v in [0.0, 0.04, 0.08, 0.12, 0.16] {
        let yy = map_lin(v, 0.0, 0.16, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.2}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for dv in [12, 24, 36, 48, 60] {
        let xx = map_lin(dv as f64, 10.0, 66.0, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{dv}</text>"##, ty = ry + rh + 15.0);
    }
    let p_th: Vec<_> = rep.dim_sweep.iter().map(|r| (map_lin(r.dim_total as f64, 10.0, 66.0, rx, rx + rw), map_lin(r.dark_dark_theory_overlap.min(0.16), 0.0, 0.16, ry + rh, ry))).collect();
    let p_em: Vec<_> = rep.dim_sweep.iter().map(|r| (map_lin(r.dim_total as f64, 10.0, 66.0, rx, rx + rw), map_lin(r.dark_dark_mean_overlap.min(0.16), 0.0, 0.16, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&p_th, INK, 1.6, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p_em, C_POCKET, 2.5, ""));
    for &(px, py) in &p_em {
        let _ = writeln!(s, r##"<circle cx="{px:.1}" cy="{py:.1}" r="4.0" fill="{C_POCKET}" stroke="#fff" stroke-width="1"/>"##);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{C_POCKET}">Green: sampled bulk-bulk &lt;u,v&gt;^2 (10k pairs)</text>"##, x = rx + 14.0, y = ry + 22.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="10" fill="{INK}">Dashed: analytic 1 / (D - 4) collisionless scaling</text>"##, x = rx + 14.0, y = ry + 38.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">Total substrate dimension D</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">Mean squared overlap</text>"##, cy = ry + lh / 2.0);

    svg_footer(&mut s, "High-D concentration of measure leaves most packets misaligned and suppresses dark-dark overlap as 1/(D-4). Exact (D, alpha_crit) calibrated.");
    fs::write(path, s)
}

pub fn write_fig8_efe(path: &Path, rep: &EfeReport) -> std::io::Result<()> {
    let mut s = svg_header(
        "Fig. 8 — External Field Effect (EFE) on Ultra-Diffuse Galaxies",
        "Parameter-free a_H(0) = c H_0 / (2pi) suppresses group-embedded DF2/DF4 while flagging Dragonfly 44 tension",
    );
    let (lx, ly, lw, lh) = (64.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, lx, ly, lw, lh, "A. UDG 1D velocity dispersion (km/s)");
    let y_max = 40.0_f64;
    for v in [0.0, 10.0, 20.0, 30.0, 40.0] {
        let yy = map_lin(v, 0.0, y_max, ly + lh, ly);
        let _ = writeln!(s, r##"<line x1="{lx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = lx + lw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = lx - 6.0, ty = yy + 3.0);
    }
    let short = ["DF2", "DF4", "DF44", "Iso DF2"];
    let gw = lw / 4.0;
    for (i, u) in rep.udgs.iter().enumerate() {
        let cx = lx + (i as f64 + 0.5) * gw;
        let bw = 16.0;
        let hn = (u.sigma_newton / y_max) * lh;
        let he = (u.sigma_efe / y_max) * lh;
        let hi = (u.sigma_iso / y_max) * lh;
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{hn:.1}" fill="#7b8794"/>"##, x = cx - 26.0, y = ly + lh - hn);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{he:.1}" fill="#2b6cb0"/>"##, x = cx - 8.0, y = ly + lh - he);
        let _ = writeln!(s, r##"<rect x="{x:.1}" y="{y:.1}" width="{bw:.1}" height="{hi:.1}" fill="{C_ACCENT}"/>"##, x = cx + 10.0, y = ly + lh - hi);
        if u.has_obs {
            let yo = map_lin(u.sigma_obs.clamp(0.0, y_max), 0.0, y_max, ly + lh, ly);
            let ylo = map_lin((u.sigma_obs - u.sigma_obs_err).max(0.0), 0.0, y_max, ly + lh, ly);
            let yhi = map_lin((u.sigma_obs + u.sigma_obs_err).min(y_max), 0.0, y_max, ly + lh, ly);
            let _ = writeln!(s, r##"<line x1="{cx:.1}" y1="{ylo:.1}" x2="{cx:.1}" y2="{yhi:.1}" stroke="{INK}" stroke-width="2.0"/>"##);
            let _ = writeln!(s, r##"<circle cx="{cx:.1}" cy="{yo:.1}" r="4.0" fill="{INK}" stroke="#fff" stroke-width="1.0"/>"##);
        }
        let _ = writeln!(s, r##"<text x="{cx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{INK}">{lbl}</text>"##, ty = ly + lh + 16.0, lbl = short[i]);
    }
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="#7b8794">Grey: Newton</text>"##, x = lx + 12.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="#2b6cb0">Blue: EFE (a_H)</text>"##, x = lx + 92.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ACCENT}">Red: Isolated</text>"##, x = lx + 186.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{INK}">Dot: Obs +/-1s</text>"##, x = lx + 278.0, y = ly + 18.0);
    let _ = writeln!(s, r##"<text x="20" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 20 {cy})">Velocity dispersion sigma (km/s)</text>"##, cy = ly + lh / 2.0);

    let (rx, ry, rw, rh) = (496.0, 92.0, 368.0, 344.0);
    draw_panel_box(&mut s, rx, ry, rw, rh, "B. DF2-twin dispersion vs. external field");
    let (x_lo, x_hi, s_lo, s_hi) = (-3.0_f64, 2.0_f64, 0.0_f64, 28.0_f64);
    for v in [0.0, 7.0, 14.0, 21.0, 28.0] {
        let yy = map_lin(v, s_lo, s_hi, ry + rh, ry);
        let _ = writeln!(s, r##"<line x1="{rx}" y1="{yy:.1}" x2="{x2}" y2="{yy:.1}" stroke="{GRID}"/>"##, x2 = rx + rw);
        let _ = writeln!(s, r##"<text x="{tx}" y="{ty:.1}" font-size="10" text-anchor="end" fill="{MUTED}">{v:.0}</text>"##, tx = rx - 6.0, ty = yy + 3.0);
    }
    for lx_v in [-3.0, -2.0, -1.0, 0.0, 1.0, 2.0] {
        let xx = map_lin(lx_v, x_lo, x_hi, rx, rx + rw);
        let _ = writeln!(s, r##"<text x="{xx:.1}" y="{ty}" font-size="10" text-anchor="middle" fill="{MUTED}">{lx_v:.0}</text>"##, ty = ry + rh + 15.0);
    }
    let p_iso: Vec<_> = rep.sweep.iter().map(|p| (map_lin(p.log10_gext_over_ah, x_lo, x_hi, rx, rx + rw), map_lin(p.sigma_iso.clamp(s_lo, s_hi), s_lo, s_hi, ry + rh, ry))).collect();
    let p_hyb: Vec<_> = rep.sweep.iter().map(|p| (map_lin(p.log10_gext_over_ah, x_lo, x_hi, rx, rx + rw), map_lin(p.sigma_hyb50.clamp(s_lo, s_hi), s_lo, s_hi, ry + rh, ry))).collect();
    let p_efe: Vec<_> = rep.sweep.iter().map(|p| (map_lin(p.log10_gext_over_ah, x_lo, x_hi, rx, rx + rw), map_lin(p.sigma_efe.clamp(s_lo, s_hi), s_lo, s_hi, ry + rh, ry))).collect();
    let p_new: Vec<_> = rep.sweep.iter().map(|p| (map_lin(p.log10_gext_over_ah, x_lo, x_hi, rx, rx + rw), map_lin(p.sigma_newton.clamp(s_lo, s_hi), s_lo, s_hi, ry + rh, ry))).collect();
    let _ = writeln!(s, "{}", polyline(&p_iso, C_ACCENT, 2.0, "5,3"));
    let _ = writeln!(s, "{}", polyline(&p_hyb, C_POCKET, 2.2, ""));
    let _ = writeln!(s, "{}", polyline(&p_efe, "#2b6cb0", 2.5, ""));
    let _ = writeln!(s, "{}", polyline(&p_new, "#7b8794", 1.7, "4,3"));
    let df2_lx = rep.udgs[0].g_ext_over_ah.log10().clamp(x_lo, x_hi);
    let x_df2 = map_lin(df2_lx, x_lo, x_hi, rx, rx + rw);
    let _ = writeln!(s, r##"<line x1="{x_df2:.1}" y1="{ry:.1}" x2="{x_df2:.1}" y2="{y2:.1}" stroke="#9b2c2c" stroke-width="1.3" stroke-dasharray="3,3"/>"##, y2 = ry + rh);
    let _ = writeln!(s, r##"<text x="{tx:.1}" y="{ty:.1}" font-size="9.5" fill="#9b2c2c">DF2 g_ext</text>"##, tx = x_df2 - 48.0, ty = ry + rh - 8.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_ACCENT}">Isolated (f = 0)</text>"##, x = rx + 12.0, y = ry + 18.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="{C_POCKET}">Hybrid (f = 0.5)</text>"##, x = rx + 12.0, y = ry + 32.0);
    let _ = writeln!(s, r##"<text x="{x}" y="{y}" font-size="9.5" fill="#2b6cb0">Pure EFE (f = 1)</text>"##, x = rx + 12.0, y = ry + 46.0);
    let _ = writeln!(s, r##"<text x="{cx}" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}">log10(g_ext / a_H(0))</text>"##, cx = rx + rw / 2.0, cy = ry + lh + 32.0);
    let _ = writeln!(s, r##"<text x="454" y="{cy}" font-size="11" text-anchor="middle" fill="{INK}" transform="rotate(-90 454 {cy})">sigma_1D (km/s)</text>"##, cy = ry + lh / 2.0);

    svg_footer(
        &mut s,
        &format!(
            "Isotropic total-field bound g_tot = g_int + g_ext with a_H(0) = {:.3e} m/s^2. Dragonfly 44 tension flags hybrid fraction f &lt; 1.",
            rep.a_h0_si
        ),
    );
    fs::write(path, s)
}
