//! Truncated Bost–Connes bosonic prime gas partition function & `β → 1⁺` phase transition (Pass 23).

/// Exact thermodynamic observables for a finite prime truncation `P_N` at inverse temperature `β`.
#[derive(Debug, Clone)]
pub struct TruncationStats {
    pub n_primes: usize,
    pub ln_z: f64,
    pub energy_u: f64,
    pub entropy_s: f64,
    pub heat_cap_c: f64,
}

/// One row at inverse temperature `β`.
#[derive(Debug, Clone)]
pub struct BetaRow {
    pub beta: f64,
    pub stats: Vec<TruncationStats>, // aligned with `truncations`
    pub f_top3: f64,                // U_3(β) / U_1000(β)
    pub u_norm_1000: f64,           // U_1000(β) / U_1000(β_min)
}

/// Full sweep result.
#[derive(Debug, Clone)]
pub struct BostConnesResult {
    pub truncations: Vec<usize>,
    pub n_total_primes: usize,
    pub max_prime: u32,
    pub rows: Vec<BetaRow>,
    pub u_ratio_105_to_200: f64,
    pub f_top3_at_300: f64,
    pub f_top3_at_105: f64,
}

/// Deterministic Sieve of Eratosthenes returning the first `count` primes.
pub fn first_primes(count: usize) -> Vec<u32> {
    if count == 0 {
        return Vec::new();
    }
    // Rosser-Schoenfeld upper bound for p_n (safe generous factor for small n too).
    let limit = if count < 6 {
        20
    } else {
        let nf = count as f64;
        (nf * (nf.ln() + nf.ln().ln() + 2.0)).ceil() as usize + 64
    };
    let mut is_prime = vec![true; limit + 1];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2;
    while p * p <= limit {
        if is_prime[p] {
            let mut m = p * p;
            while m <= limit {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    let mut out = Vec::with_capacity(count);
    for (n, &flag) in is_prime.iter().enumerate() {
        if flag {
            out.push(n as u32);
            if out.len() == count {
                break;
            }
        }
    }
    assert_eq!(out.len(), count, "sieve upper bound too small");
    out
}

/// Compute exact bosonic prime-gas thermodynamics for `primes[..n]`.
pub fn evaluate_truncation(primes: &[u32], n: usize, beta: f64) -> TruncationStats {
    let mut ln_z = 0.0_f64;
    let mut energy_u = 0.0_f64;
    let mut heat_sum = 0.0_f64;

    for &p in &primes[..n] {
        let pf = p as f64;
        let ln_p = pf.ln();
        let x = (-beta * ln_p).exp(); // p^(-β) in (0, 1)
        let one_minus_x = 1.0 - x;
        ln_z -= (-x).ln_1p(); // -ln(1 - p^(-β))
        // 1 / (p^β - 1) = x / (1 - x)
        let occ = x / one_minus_x;
        energy_u += ln_p * occ;
        // p^β / (p^β - 1)^2 = x / (1 - x)^2
        heat_sum += (ln_p * ln_p) * x / (one_minus_x * one_minus_x);
    }

    let entropy_s = ln_z + beta * energy_u;
    let heat_cap_c = beta * beta * heat_sum;
    TruncationStats {
        n_primes: n,
        ln_z,
        energy_u,
        entropy_s,
        heat_cap_c,
    }
}

pub fn run_bost_connes_experiment() -> BostConnesResult {
    let truncations = vec![10usize, 50, 200, 1000];
    let betas = [
        1.05, 1.10, 1.15, 1.20, 1.30, 1.50, 1.75, 2.00, 2.50, 3.00, 3.50, 4.00,
    ];
    let primes = first_primes(1000);
    let max_prime = *primes.last().unwrap();

    let mut rows = Vec::with_capacity(betas.len());
    let mut u_105 = 0.0_f64;
    let mut u_200 = 0.0_f64;
    let mut f_top3_at_300 = 0.0_f64;
    let mut f_top3_at_105 = 0.0_f64;

    for (idx, &beta) in betas.iter().enumerate() {
        let stats: Vec<TruncationStats> = truncations
            .iter()
            .map(|&n| evaluate_truncation(&primes, n, beta))
            .collect();
        let u3 = evaluate_truncation(&primes, 3, beta).energy_u;
        let u1000 = stats.last().unwrap().energy_u;
        let f_top3 = u3 / u1000;
        if idx == 0 {
            u_105 = u1000;
            f_top3_at_105 = f_top3;
        }
        if (beta - 2.00).abs() < 1e-9 {
            u_200 = u1000;
        }
        if (beta - 3.00).abs() < 1e-9 {
            f_top3_at_300 = f_top3;
        }
        rows.push(BetaRow {
            beta,
            stats,
            f_top3,
            u_norm_1000: u1000 / u_105,
        });
    }

    BostConnesResult {
        truncations,
        n_total_primes: primes.len(),
        max_prime,
        rows,
        u_ratio_105_to_200: u_105 / u_200,
        f_top3_at_300,
        f_top3_at_105,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_first_1000_primes() {
        let primes = first_primes(1000);
        assert_eq!(primes.len(), 1000);
        assert_eq!(primes[0], 2);
        assert_eq!(primes[999], 7919);
    }

    #[test]
    fn test_bost_connes_phase_freezing() {
        let res = run_bost_connes_experiment();
        assert!(
            res.u_ratio_105_to_200 > 5.0,
            "expected U_1000(1.05)/U_1000(2.0) > 5, got {}",
            res.u_ratio_105_to_200
        );
        assert!(
            res.f_top3_at_300 > 0.85,
            "expected f_top3(3.0) > 0.85, got {}",
            res.f_top3_at_300
        );
        for row in &res.rows {
            assert!(row.stats.len() == 4);
            assert!(row.stats[0].ln_z > 0.0);
            assert!(row.stats[1].ln_z > row.stats[0].ln_z);
            assert!(row.stats[2].ln_z > row.stats[1].ln_z);
            assert!(row.stats[3].ln_z > row.stats[2].ln_z);
        }
        let c_105 = res.rows[0].stats[3].heat_cap_c;
        let c_300 = res
            .rows
            .iter()
            .find(|r| (r.beta - 3.0).abs() < 1e-9)
            .unwrap()
            .stats[3]
            .heat_cap_c;
        assert!(
            c_105 > c_300,
            "expected C_1000(1.05) > C_1000(3.0), got {} vs {}",
            c_105,
            c_300
        );
    }
}
