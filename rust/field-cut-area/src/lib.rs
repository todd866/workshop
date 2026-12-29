//! Pure-`std` linear algebra & formatting utilities for `field-cut-area`.

pub mod anharmonic_hartree_cut;
pub mod continuum_3d_mutual;
pub mod dim_cut_scaling;
pub mod exact_phi4_ed;
pub mod modular_vacuum;
pub mod multisite_phi4_ed;
pub mod lattice2d_phi4_ed;
pub mod srednicki_sphere;
pub mod svg_plots;
pub mod uv_continuum_limit;

/// Single-mode bosonic entanglement entropy for occupation `n >= 0`.
pub fn bosonic_entropy(n: f64) -> f64 {
    if n <= 1e-15 {
        return 0.0;
    }
    (n + 1.0) * (n + 1.0).ln() - n * n.ln()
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

/// Symmetric Jacobi eigendecomposition of an `n × n` real symmetric matrix stored row-major.
/// Returns `(eigenvalues, eigenvectors)` where column `k` of `V` (`eigenvectors[i * n + k]`)
/// corresponds to `eigenvalues[k]`.
pub fn jacobi_eigen(a_in: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = a_in.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    if n <= 1 {
        let evals = if n == 1 { vec![a[0]] } else { vec![] };
        return (evals, v);
    }

    let max_sweeps = 60;
    for _sweep in 0..max_sweeps {
        let mut max_off = 0.0_f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                let abs_apq = apq.abs();
                if abs_apq > max_off {
                    max_off = abs_apq;
                }
                if abs_apq < 1e-13 {
                    continue;
                }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;

                a[p * n + p] = app - t * apq;
                a[q * n + q] = aqq + t * apq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;

                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r * n + p];
                        let arq = a[r * n + q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r * n + p] = nrp;
                        a[p * n + r] = nrp;
                        a[r * n + q] = nrq;
                        a[q * n + r] = nrq;
                    }
                }
                for r in 0..n {
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-12 {
            break;
        }
    }

    let evals: Vec<f64> = (0..n).map(|i| a[i * n + i]).collect();
    (evals, v)
}

/// Apply spectral function `f` to a real symmetric `n × n` matrix via Jacobi decomposition.
pub fn sym_func(a: &[f64], n: usize, f: impl Fn(f64) -> f64) -> Vec<f64> {
    let (evals, v) = jacobi_eigen(a, n);
    let mut out = vec![0.0; n * n];
    for k in 0..n {
        let fk = f(evals[k]);
        for i in 0..n {
            let vik = v[i * n + k] * fk;
            for j in i..n {
                out[i * n + j] += vik * v[j * n + k];
            }
        }
    }
    for i in 0..n {
        for j in 0..i {
            out[i * n + j] = out[j * n + i];
        }
    }
    out
}

/// Extract principal submatrix `0..m` from an `n × n` row-major matrix.
pub fn submatrix_head(a: &[f64], n: usize, m: usize) -> Vec<f64> {
    let mut out = vec![0.0; m * m];
    for i in 0..m {
        for j in 0..m {
            out[i * m + j] = a[i * n + j];
        }
    }
    out
}

/// Multiply two `n × n` matrices `A * B`.
pub fn mat_mul(a: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut c = vec![0.0; n * n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i * n + k];
            for j in 0..n {
                c[i * n + j] += aik * b[k * n + j];
            }
        }
    }
    c
}

/// Given Gaussian covariance blocks `X_A` and `P_A` (`m × m`, symmetric positive definite),
/// return the symplectic eigenvalues `ν_k = sqrt(eig(X_A^{1/2} P_A X_A^{1/2}))`.
pub fn symplectic_eigenvalues(xa: &[f64], pa: &[f64], m: usize) -> Vec<f64> {
    let x_half = sym_func(xa, m, |e| e.max(1e-18).sqrt());
    let tmp = mat_mul(&x_half, pa, m);
    let sym = mat_mul(&tmp, &x_half, m);
    // Symmetrize tiny floating-point asymmetry
    let mut s = vec![0.0; m * m];
    for i in 0..m {
        for j in 0..m {
            s[i * m + j] = 0.5 * (sym[i * m + j] + sym[j * m + i]);
        }
    }
    let (mut evals, _) = jacobi_eigen(&s, m);
    for e in &mut evals {
        *e = e.max(0.25).sqrt();
    }
    evals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    evals
}

/// Compute entanglement entropy `∑ bosonic_entropy(ν_k - 1/2)` and minimum `ν_k`.
pub fn gaussian_entropy(xa: &[f64], pa: &[f64], m: usize) -> (f64, f64) {
    let nus = symplectic_eigenvalues(xa, pa, m);
    let min_nu = nus.iter().cloned().fold(f64::INFINITY, f64::min);
    let s: f64 = nus.iter().map(|&nu| bosonic_entropy((nu - 0.5).max(0.0))).sum();
    (s, min_nu)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jacobi_eigen_recovers_known_symmetric_spectrum() {
        let a = [2.0, -1.0, 0.0, -1.0, 2.0, -1.0, 0.0, -1.0, 2.0];
        let (mut evals, _) = jacobi_eigen(&a, 3);
        evals.sort_by(|x, y| x.partial_cmp(y).unwrap());
        let expected = [2.0 - 2.0_f64.sqrt(), 2.0, 2.0 + 2.0_f64.sqrt()];
        for (got, exp) in evals.iter().zip(expected.iter()) {
            assert!((got - exp).abs() < 1e-10, "got {got}, exp {exp}");
        }
    }
}
