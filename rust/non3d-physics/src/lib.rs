//! Pure-`std` Non-3D Physics Lab.
//!
//! Models four non-3D physics sectors beyond dark matter through the emergent-spacetime,
//! high-D-oscillatory-fold ontology:
//! - `>3D` neutrinos (PMNS basis rotation vs. 3D decoherence)
//! - `>3D` Bell/CHSH entanglement (undivided state vs. 3D local polytope)
//! - `2D` horizon-capped vacuum energy (`10^122` gap suppression)
//! - `2D` topological Fibonacci anyon braiding (`Yang-Baxter`, `sigma^2 != I`)
//! - Quantum second law under unitary partial-SWAP coupling and dephasing (`Reeb-Wolf`, `1/tau`)
//! - Exact `N = 10` qubit Haar-random Page curve (finite-horizon dimensional fold)

pub mod anyon_2d;
pub mod bell_non3d;
pub mod neutrinos;
pub mod page_curve;
pub mod quantum_second_law;
pub mod svg_plots;
pub mod vacuum_horizon;

/// Minimal exact `f64` complex number type (zero external dependencies).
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

    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }
}

/// Escape a JSON string without external crates.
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
