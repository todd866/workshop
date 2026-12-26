//! Pure-`std` numerical verification of the 9/4ths anchor-network to link-metric
//! gravity seam, matching `DimensionalUnification.Hangs.AnchorMetricGravitySeam`.

pub mod anchor_graph;
pub mod dim_green;
pub mod entanglement_deficit;
pub mod k41_record_bridge;
pub mod svg_plots;

/// Normalized reduced Planck constant.
pub const HBAR: f64 = 1.0;
/// Normalized Newton gravitational constant.
pub const G_N: f64 = 1.0;
/// Normalized bits per irreversible tick.
pub const B_BITS: f64 = 1.0;
/// Bekenstein-Jacobson per-bit area shift coefficient `4 ln 2 * ħ * G * b`.
pub fn kappa() -> f64 {
    4.0 * std::f64::consts::LN_2 * HBAR * G_N * B_BITS
}

/// Escape text safely for JSON string literals.
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/// Escape text safely for XML/SVG element bodies and attributes.
pub fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
