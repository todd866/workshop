//! Pure-`std` combinatorial brute-force pattern discovery engine.
//!
//! Runs five exhaustive/deterministic searches with explicit look-elsewhere controls:
//! 1. Prime-oscillator near-resonance Pareto frontier (`d = 2..6`)
//! 2. Exhaustive `S_8` (`40,320` permutations) record-translation & cycle-type spectrum
//! 3. Exhaustive `65,534` prime-crust subsets & `59,049` 3-way partitions vs. Planck ratio
//! 4. Graph spectral dimension & holographic bridge Pareto frontier (`n = 15..36`)
//! 5. Blind `2x2` Yang-Baxter braiding algebra discovery

pub mod braid_algebra_search;
pub mod composite_vs_prime;
pub mod crust_partition_search;
pub mod dynamical_freezeout;
pub mod graph_dimension_search;
pub mod prime_resonances;
pub mod reversible_bridges;
pub mod svg_plots;

/// Empirical reference dark-to-visible ratio (`Omega_c / Omega_b`).
pub const PLANCK_DARK_RATIO: f64 = 0.264 / 0.049;

/// Minimal exact `f64` complex number helper.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };

    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn exp_i(theta: f64) -> Self {
        Self {
            re: theta.cos(),
            im: theta.sin(),
        }
    }

    pub fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }

    pub fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }

    pub fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }

    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
}

/// Escape a JSON string safely without external crates.
pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
