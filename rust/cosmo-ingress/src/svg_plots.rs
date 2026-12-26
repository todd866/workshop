//! Archival SVG plot generators (`900 × 520`, paper `#faf8f5`, ink `#1f2933`).

use crate::horizon_eos::HorizonEosResult;
use crate::living_ingress::LivingIngressResult;
use crate::redshift_rar_drift::RedshiftDriftResult;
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

pub fn render_fig1_drift(res: &RedshiftDriftResult) -> String {
    let mut s = svg_header(
        "Horizon Acceleration Drift and BTFR Velocity Boost v_flat(z)",
        &format!(
            "a_H(0) = {:.3e} m/s^2  |  z=2 boost: LambdaCDM {:.3}x vs. w0-wa {:.3}x  |  max diff = {:.2}%",
            res.ah0, res.vboost_z2_lcdm, res.vboost_z2_w0wa, res.max_rel_diff_pct
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |z: f64| px0 + (z / 4.0) * pw;
    let sy = |v: f64| py0 + ph - ((v - 0.95) / 0.72) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for yv in [1.0, 1.15, 1.30, 1.45, 1.60] {
        let gy = sy(yv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, yv
        ));
    }
    for zv in [0.0, 1.0, 2.0, 3.0, 4.0] {
        let gx = sx(zv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">z={:.0}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, zv
        ));
    }

    let p_l: String = res.points.iter().enumerate().map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.z), sy(p.vboost_lcdm))).collect::<Vec<_>>().join(" ");
    let p_w: String = res.points.iter().enumerate().map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.z), sy(p.vboost_w0wa))).collect::<Vec<_>>().join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n\
         <rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"3\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"79\" font-size=\"10.5\" fill=\"{}\">Planck LambdaCDM (Omega_m=0.315)</text>\n\
         <line x1=\"{:.1}\" y1=\"74\" x2=\"{:.1}\" y2=\"74\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"79\" font-size=\"10.5\" fill=\"{}\">DESI-like w0-wa (-0.82, -0.75)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Redshift z</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">v_flat(z) / v_flat(0) = (H(z)/H0)^(1/4)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/cosmo-ingress (redshift_rar_drift.rs)  |  Matches CosmologicalIngress.lean theorems 1 and 2</text>\n</svg>\n",
        p_l, ACCENT, p_w, WARM,
        px0, ACCENT, px0 + 18.0, INK,
        px0 + 240.0, px0 + 258.0, WARM, px0 + 264.0, INK,
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig2_ingress(res: &LivingIngressResult) -> String {
    let mut s = svg_header(
        "Living Thermodynamic Ingress: Exponential Leverage & Power Caps",
        &format!(
            "2^0 = 1 (crust trap)  |  at dk=12: 2^12=4,096 states (leverage={:.1}x)  |  caps: {:.0} and {:.0} bits",
            res.leverage_at_12, res.cap_low_bits, res.cap_mid_bits
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |k: usize| px0 + ((k as f64) / 16.0) * pw;
    let sy = |v: f64| py0 + ph - (v.max(1.0).log10() / 5.0) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for exp in [0.0, 1.0, 2.0, 3.0, 4.0, 5.0] {
        let gy = py0 + ph - (exp / 5.0) * ph;
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">10^{:.0}</text>\n",
            px0, gy, px0 + pw, gy, GRID, px0 - 6.0, gy + 4.0, MUTED, exp
        ));
    }
    for k in [0usize, 4, 8, 12, 16] {
        let gx = sx(k);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">{}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, k
        ));
    }
    let p_st: String = res.rows.iter().enumerate().map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(r.dk), sy(r.accessible_states))).collect::<Vec<_>>().join(" ");
    let p_lv: String = res.rows.iter().enumerate().map(|(i, r)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(r.dk), sy(r.leverage_ratio))).collect::<Vec<_>>().join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"4,3\" stroke-width=\"1.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">cell cap ({:.0} bits)</text>\n\
         <line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"4,3\" stroke-width=\"1.5\"/>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" fill=\"{}\">cortex cap ({:.0} bits)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Sustained metabolic depth dk (bits)</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">States / Leverage (log10)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/cosmo-ingress (living_ingress.rs)  |  Matches CosmologicalIngress.lean theorems 3-5</text>\n</svg>\n",
        p_st, ACCENT, p_lv, TEAL,
        sx(4), py0, sx(4), py0 + ph, WARM, sx(4) + 5.0, py0 + 18.0, WARM, res.cap_low_bits,
        sx(10), py0, sx(10), py0 + ph, CRIMSON, sx(10) + 5.0, py0 + 18.0, CRIMSON, res.cap_mid_bits,
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}

pub fn render_fig3_eos(res: &HorizonEosResult) -> String {
    let mut s = svg_header(
        "Deceleration q(z) and Acceleration Transition: LambdaCDM vs. w0-wa",
        &format!(
            "Transition q(z_acc) = 0: LambdaCDM z={:.3}  |  DESI-like w0-wa z={:.3}",
            res.z_acc_lcdm, res.z_acc_w0wa
        ),
    );
    let px0 = 80.0;
    let py0 = 104.0;
    let pw = 770.0;
    let ph = 310.0;
    let sx = |z: f64| px0 + (z / 3.0) * pw;
    let sy = |q: f64| py0 + ph - ((q + 0.7) / 1.3) * ph;

    s.push_str(&format!(
        "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"{:.1}\" height=\"{:.1}\" fill=\"#ffffff\" stroke=\"{}\"/>\n",
        px0, py0, pw, ph, GRID
    ));
    for qv in [-0.5, -0.25, 0.0, 0.25, 0.5] {
        let gy = sy(qv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\" stroke-dasharray=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"end\" fill=\"{}\">{:.2}</text>\n",
            px0, gy, px0 + pw, gy, if qv.abs() < 1e-9 { INK } else { GRID },
            if qv.abs() < 1e-9 { "4,3" } else { "" },
            px0 - 6.0, gy + 4.0, MUTED, qv
        ));
    }
    for zv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0] {
        let gx = sx(zv);
        s.push_str(&format!(
            "<line x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\" stroke=\"{}\"/>\n\
             <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"10\" text-anchor=\"middle\" fill=\"{}\">z={:.1}</text>\n",
            gx, py0, gx, py0 + ph, GRID, gx, py0 + ph + 16.0, MUTED, zv
        ));
    }
    let p_l: String = res.points.iter().enumerate().map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.z), sy(p.q_lcdm.clamp(-0.68, 0.58)))).collect::<Vec<_>>().join(" ");
    let p_w: String = res.points.iter().enumerate().map(|(i, p)| format!("{}{:.1},{:.1}", if i == 0 { "M" } else { "L" }, sx(p.z), sy(p.q_w0wa.clamp(-0.68, 0.58)))).collect::<Vec<_>>().join(" ");
    s.push_str(&format!(
        "<path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.6\"/>\n\
         <path d=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"6,4\"/>\n\
         <rect x=\"{:.1}\" y=\"72\" width=\"12\" height=\"3\" fill=\"{}\"/>\n\
         <text x=\"{:.1}\" y=\"79\" font-size=\"10.5\" fill=\"{}\">LambdaCDM (z_acc={:.3})</text>\n\
         <line x1=\"{:.1}\" y1=\"74\" x2=\"{:.1}\" y2=\"74\" stroke=\"{}\" stroke-width=\"2.4\" stroke-dasharray=\"5,3\"/>\n\
         <text x=\"{:.1}\" y=\"79\" font-size=\"10.5\" fill=\"{}\">DESI-like w0-wa (z_acc={:.3})</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\">Redshift z</text>\n\
         <text x=\"{:.1}\" y=\"{:.1}\" font-size=\"11\" text-anchor=\"middle\" fill=\"{}\" transform=\"rotate(-90,{:.1},{:.1})\">Deceleration parameter q(z)</text>\n\
         <text x=\"36\" y=\"486\" font-size=\"11\" fill=\"{}\">Source: rust/cosmo-ingress (horizon_eos.rs)  |  q &lt; 0 marks cosmic acceleration</text>\n</svg>\n",
        p_l, ACCENT, p_w, CRIMSON,
        px0, ACCENT, px0 + 18.0, INK, res.z_acc_lcdm,
        px0 + 200.0, px0 + 218.0, CRIMSON, px0 + 224.0, INK, res.z_acc_w0wa,
        px0 + pw * 0.5, py0 + ph + 38.0, MUTED,
        px0 - 44.0, py0 + ph * 0.5, MUTED, px0 - 44.0, py0 + ph * 0.5, MUTED
    ));
    s
}
