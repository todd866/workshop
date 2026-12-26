//! Search 6: Composite vs. prime frequency bases and continuous partial dimensionality.
//!
//! Directly tests what happens when you add a NON-prime 4th mode (`6 = 2*3`, `4 = 2^2`,
//! `9 = 3^2`) vs. a 4th prime (`7`) or an irrational/transcendental mode (`pi`, `phi`) to
//! the 3D prime crust `{2, 3, 5}`, and measures Grassberger-Procaccia correlation dimension
//! `d_corr(lambda)` as the 4th mode weight turns on from `0` to `1`.

use std::f64::consts::PI;

/// Resonance-search summary for one frequency basis.
#[derive(Debug, Clone)]
pub struct BasisResult {
    pub name: &'static str,
    pub kind: &'static str,
    pub freqs_label: &'static str,
    pub max_l1: i32,
    pub vectors_checked: usize,
    pub exact_zero_locks: usize,
    pub min_nonzero_delta: f64,
    pub effective_indep_dim: usize,
}

/// Live correlation-dimension sample comparing Prime `7` vs Composite `6` at weight `lambda`.
#[derive(Debug, Clone)]
pub struct PartialDimPoint {
    pub lambda: f64,
    pub eff_dim_analytic: f64,
    pub d_corr_prime7: f64,
    pub d_corr_comp6: f64,
}

/// Prime-gas continuous fractional dimension at fold parameter `beta`.
#[derive(Debug, Clone)]
pub struct GasDimPoint {
    pub beta: f64,
    pub d2_ipr: f64,
    pub d1_shannon: f64,
}

/// Complete output of Search 6.
#[derive(Debug, Clone)]
pub struct CompositeVsPrimeReport {
    pub bases: Vec<BasisResult>,
    pub partial_dim_curve: Vec<PartialDimPoint>,
    pub gas_dim_curve: Vec<GasDimPoint>,
    pub beta_at_d2_4: f64,
    pub beta_at_d2_3: f64,
    pub beta_at_d2_9_4: f64,
}

/// Exact Rényi-2 participation dimension `(3 + lambda)^2 / (3 + lambda^2)`.
pub fn eff_dim4(lam: f64) -> f64 {
    (3.0 + lam).powi(2) / (3.0 + lam * lam)
}

fn search_basis(name: &'static str, kind: &'static str, label: &'static str, log_freqs: &[f64], max_l1: i32, indep_dim: usize) -> BasisResult {
    let dim = log_freqs.len();
    let mut checked = 0usize;
    let mut zero_locks = 0usize;
    let mut min_nz = f64::INFINITY;

    fn dfs(
        idx: usize,
        dim: usize,
        rem: i32,
        sum_log: f64,
        first_seen: bool,
        log_freqs: &[f64],
        checked: &mut usize,
        zero_locks: &mut usize,
        min_nz: &mut f64,
    ) {
        if idx == dim {
            if first_seen {
                *checked += 1;
                let det = sum_log.abs();
                if det < 1.0e-12 {
                    *zero_locks += 1;
                } else if det < *min_nz {
                    *min_nz = det;
                }
            }
            return;
        }
        let lo = if first_seen { -rem } else { 0 };
        for v in lo..=rem {
            dfs(
                idx + 1,
                dim,
                rem - v.abs(),
                sum_log + (v as f64) * log_freqs[idx],
                first_seen || v > 0,
                log_freqs,
                checked,
                zero_locks,
                min_nz,
            );
        }
    }

    dfs(0, dim, max_l1, 0.0, false, log_freqs, &mut checked, &mut zero_locks, &mut min_nz);
    BasisResult {
        name,
        kind,
        freqs_label: label,
        max_l1,
        vectors_checked: checked,
        exact_zero_locks: zero_locks,
        min_nonzero_delta: min_nz,
        effective_indep_dim: indep_dim,
    }
}

/// Grassberger-Procaccia correlation dimension on `N` trajectory points in `R^8`.
fn correlation_dim(omega4: f64, lambda: f64) -> f64 {
    let n = 1500usize;
    let w1 = 2.0_f64.ln();
    let w2 = 3.0_f64.ln();
    let w3 = 5.0_f64.ln();
    let dt = 1.732_050_807_568_877_2; // sqrt(3) irrational step avoids stroboscopic aliasing.

    let mut pts = Vec::with_capacity(n);
    for i in 0..n {
        let t = (i as f64) * dt;
        let (s1, c1) = (t * w1).sin_cos();
        let (s2, c2) = (t * w2).sin_cos();
        let (s3, c3) = (t * w3).sin_cos();
        let (s4, c4) = (t * omega4).sin_cos();
        pts.push([c1, s1, c2, s2, c3, s3, lambda * c4, lambda * s4]);
    }

    let r1 = 1.15_f64;
    let r2 = 1.85_f64;
    let r1_sq = r1 * r1;
    let r2_sq = r2 * r2;
    let mut c1 = 0usize;
    let mut c2 = 0usize;
    for i in 0..n {
        let a = &pts[i];
        for j in (i + 1)..n {
            let b = &pts[j];
            let mut d2 = 0.0_f64;
            for k in 0..8 {
                let d = a[k] - b[k];
                d2 += d * d;
            }
            if d2 < r2_sq {
                c2 += 1;
                if d2 < r1_sq {
                    c1 += 1;
                }
            }
        }
    }
    if c1 == 0 || c2 <= c1 {
        return 0.0;
    }
    ((c2 as f64) / (c1 as f64)).ln() / (r2 / r1).ln()
}

fn sieve_primes(limit: usize) -> Vec<usize> {
    let mut is_p = vec![true; limit + 1];
    is_p[0] = false;
    if limit >= 1 {
        is_p[1] = false;
    }
    let mut p = 2usize;
    while p * p <= limit {
        if is_p[p] {
            let mut m = p * p;
            while m <= limit {
                is_p[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    is_p.iter()
        .enumerate()
        .filter_map(|(i, &ok)| if ok { Some(i) } else { None })
        .collect()
}

fn prime_gas_dims(primes: &[usize], beta: f64) -> (f64, f64) {
    let mut es = Vec::with_capacity(primes.len());
    let mut tot = 0.0_f64;
    for &p in primes {
        let pf = p as f64;
        let e = pf.ln() / (pf.powf(beta) - 1.0);
        es.push(e);
        tot += e;
    }
    let mut sum_w2 = 0.0_f64;
    let mut shannon = 0.0_f64;
    for &e in &es {
        let w = e / tot;
        sum_w2 += w * w;
        if w > 1.0e-30 {
            shannon -= w * w.ln();
        }
    }
    (1.0 / sum_w2, shannon.exp())
}

fn bisect_beta_for_d2(primes: &[usize], target_d2: f64) -> f64 {
    let mut lo = 1.05_f64;
    let mut hi = 5.0_f64;
    for _ in 0..48 {
        let mid = 0.5 * (lo + hi);
        let (d2, _) = prime_gas_dims(primes, mid);
        if d2 > target_d2 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

/// Run Search 6: basis comparison, partial-dimension `d_corr(lambda)`, and prime-gas `D_2(beta)`.
pub fn run() -> CompositeVsPrimeReport {
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let b3 = [2.0_f64.ln(), 3.0_f64.ln(), 5.0_f64.ln()];
    let bases = vec![
        search_basis("3D Primes", "prime", "{2,3,5}", &b3, 14, 3),
        search_basis("Composite 6=2*3", "composite", "{2,3,5,6}", &[b3[0], b3[1], b3[2], 6.0_f64.ln()], 12, 3),
        search_basis("Prime Power 4=2^2", "composite", "{2,3,5,4}", &[b3[0], b3[1], b3[2], 4.0_f64.ln()], 12, 3),
        search_basis("Prime Power 9=3^2", "composite", "{2,3,5,9}", &[b3[0], b3[1], b3[2], 9.0_f64.ln()], 12, 3),
        search_basis("4th Prime 7", "prime", "{2,3,5,7}", &[b3[0], b3[1], b3[2], 7.0_f64.ln()], 12, 4),
        search_basis("Transcendental pi", "irrational", "{2,3,5,pi}", &[b3[0], b3[1], b3[2], PI.ln()], 12, 4),
        search_basis("Golden Ratio phi", "irrational", "{2,3,5,phi}", &[b3[0], b3[1], b3[2], phi.ln()], 12, 4),
    ];

    let lambdas = [0.0_f64, 0.15, 0.30, 0.50, 0.75, 1.00];
    let w7 = 7.0_f64.ln();
    let w6 = 6.0_f64.ln();
    let partial_dim_curve: Vec<PartialDimPoint> = lambdas
        .iter()
        .map(|&lam| PartialDimPoint {
            lambda: lam,
            eff_dim_analytic: eff_dim4(lam),
            d_corr_prime7: correlation_dim(w7, lam),
            d_corr_comp6: correlation_dim(w6, lam),
        })
        .collect();

    let primes = sieve_primes(50_000);
    let n_gas = 25usize;
    let gas_dim_curve: Vec<GasDimPoint> = (0..n_gas)
        .map(|i| {
            let beta = 1.10 + (3.50 - 1.10) * (i as f64) / ((n_gas - 1) as f64);
            let (d2, d1) = prime_gas_dims(&primes, beta);
            GasDimPoint {
                beta,
                d2_ipr: d2,
                d1_shannon: d1,
            }
        })
        .collect();

    let beta_at_d2_4 = bisect_beta_for_d2(&primes, 4.0);
    let beta_at_d2_3 = bisect_beta_for_d2(&primes, 3.0);
    let beta_at_d2_9_4 = bisect_beta_for_d2(&primes, 2.25);

    CompositeVsPrimeReport {
        bases,
        partial_dim_curve,
        gas_dim_curve,
        beta_at_d2_4,
        beta_at_d2_3,
        beta_at_d2_9_4,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn composites_create_exact_zero_locks_while_primes_and_irrationals_do_not() {
        let rep = run();
        for b in &rep.bases {
            if b.kind == "composite" {
                assert!(b.exact_zero_locks > 0, "expected zero locks for {}", b.name);
            } else {
                assert_eq!(b.exact_zero_locks, 0, "unexpected zero lock for {}", b.name);
            }
        }
        assert!((eff_dim4(0.0) - 3.0).abs() < 1.0e-12);
        assert!((eff_dim4(1.0) - 4.0).abs() < 1.0e-12);
    }

    #[test]
    fn prime7_opens_4th_dimension_while_composite6_collapses() {
        let rep = run();
        let p0 = &rep.partial_dim_curve[0];
        let p1 = rep.partial_dim_curve.last().unwrap();
        assert!(
            p1.d_corr_prime7 > p0.d_corr_prime7 + 0.35,
            "expected prime7 d_corr to rise: {} -> {}",
            p0.d_corr_prime7,
            p1.d_corr_prime7
        );
        assert!(
            p1.d_corr_prime7 > p1.d_corr_comp6 + 0.25,
            "expected prime7 ({}) > comp6 ({}) at lambda=1",
            p1.d_corr_prime7,
            p1.d_corr_comp6
        );
    }
}
