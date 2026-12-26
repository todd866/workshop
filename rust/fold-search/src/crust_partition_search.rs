//! Search 3: Exhaustive `2^16 - 2 = 65,534` prime-crust subsets across 5 fold temperatures
//! and `3^10 = 59,049` 3-way partitions of `{2..29}` with explicit look-elsewhere controls.

use crate::PLANCK_DARK_RATIO;

const SIEVE_MAX: usize = 100_000;
const SUBSET_N: usize = 16;
const THREEWAY_N: usize = 10;

/// Look-elsewhere summary for one fold temperature `beta`.
#[derive(Debug, Clone)]
pub struct BetaSubsetSummary {
    pub beta: f64,
    pub total_subsets: usize,
    pub hits_within_5pct_planck: usize,
    pub null_rate_5pct: f64,
    pub best_canonical_name: String,
    pub best_canonical_ratio: f64,
    pub best_canonical_rel_err: f64,
    pub prefix_ratios: Vec<(usize, f64)>,
    pub hist_log10_r: Vec<usize>,
}

/// Complete output of Search 3.
#[derive(Debug, Clone)]
pub struct CrustPartitionReport {
    pub subset_primes: Vec<usize>,
    pub beta_summaries: Vec<BetaSubsetSummary>,
    pub three_way_total: usize,
    pub three_way_hits_r03: usize,
    pub three_way_best_triple: (f64, f64, f64),
    pub three_way_best_dist: f64,
    pub room_sum_err: f64,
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

fn canonical_subsets(primes: &[usize]) -> Vec<(String, u16)> {
    let mut out = Vec::new();
    for k in 1..=8 {
        let mask = (1u16 << k) - 1;
        out.push((format!("prefix K={k}"), mask));
    }
    for (idx, name) in [(0, "{2}"), (1, "{3}"), (2, "{5}"), (3, "{7}")] {
        out.push((format!("singleton {name}"), 1u16 << idx));
    }
    out.push(("twin {3,5}".to_string(), (1 << 1) | (1 << 2)));
    out.push(("twin {5,7}".to_string(), (1 << 2) | (1 << 3)));
    out.push(("twin {11,13}".to_string(), (1 << 4) | (1 << 5)));
    let mut m1 = 0u16;
    let mut m3 = 0u16;
    for (i, &p) in primes.iter().enumerate() {
        if p % 4 == 1 {
            m1 |= 1u16 << i;
        } else if p % 4 == 3 {
            m3 |= 1u16 << i;
        }
    }
    out.push(("primes 1 mod 4 (first 16)".to_string(), m1));
    out.push(("primes 3 mod 4 (first 16)".to_string(), m3));
    out
}

/// Run Search 3 across 5 distinguished fold temperatures plus `3^10` 3-way ceiling partitions.
pub fn run() -> CrustPartitionReport {
    let all_primes = sieve_primes(SIEVE_MAX);
    let sub_primes: Vec<usize> = all_primes.iter().copied().take(SUBSET_N).collect();
    let canonical = canonical_subsets(&sub_primes);
    let betas = [1.10_f64, 1.25, 4.0 / 3.0, 1.50, 2.00];
    let lo_band = PLANCK_DARK_RATIO * 0.95;
    let hi_band = PLANCK_DARK_RATIO * 1.05;

    let mut beta_summaries = Vec::with_capacity(betas.len());
    let p_max = *all_primes.last().unwrap_or(&2) as f64;

    for &beta in &betas {
        let mut e_tot = 0.0_f64;
        let mut e_sub = [0.0_f64; SUBSET_N];
        for (i, &p) in all_primes.iter().enumerate() {
            let pf = p as f64;
            let term = pf.ln() / (pf.powf(beta) - 1.0);
            e_tot += term;
            if i < SUBSET_N {
                e_sub[i] = term;
            }
        }
        e_tot += p_max.powf(1.0 - beta) / (beta - 1.0);

        let mut hits = 0usize;
        let mut hist = vec![0usize; 24]; // log10(R) in [-1.0, +2.6]
        let total = (1usize << SUBSET_N) - 2;
        for mask in 1..=(total as u32) {
            let mut es = 0.0_f64;
            let mut m = mask;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                es += e_sub[tz];
                m &= m - 1;
            }
            let r = (e_tot - es) / es;
            if r >= lo_band && r <= hi_band {
                hits += 1;
            }
            let lr = r.max(1e-6).log10();
            let bin = (((lr + 1.0) / 3.6) * 24.0).floor() as isize;
            let bu = bin.clamp(0, 23) as usize;
            hist[bu] += 1;
        }

        let mut best_name = String::new();
        let mut best_r = 0.0_f64;
        let mut best_err = f64::INFINITY;
        let mut prefix_ratios = Vec::new();
        for (name, mask) in &canonical {
            let mut es = 0.0_f64;
            for i in 0..SUBSET_N {
                if (mask & (1u16 << i)) != 0 {
                    es += e_sub[i];
                }
            }
            let r = (e_tot - es) / es;
            if name.starts_with("prefix K=") {
                if let Some(k_str) = name.split('=').nth(1) {
                    if let Ok(k) = k_str.parse::<usize>() {
                        prefix_ratios.push((k, r));
                    }
                }
            }
            let err = (r - PLANCK_DARK_RATIO).abs() / PLANCK_DARK_RATIO;
            if err < best_err {
                best_err = err;
                best_r = r;
                best_name = name.clone();
            }
        }

        beta_summaries.push(BetaSubsetSummary {
            beta,
            total_subsets: total,
            hits_within_5pct_planck: hits,
            null_rate_5pct: (hits as f64) / (total as f64),
            best_canonical_name: best_name,
            best_canonical_ratio: best_r,
            best_canonical_rel_err: best_err,
            prefix_ratios,
            hist_log10_r: hist,
        });
    }

    // 3^10 = 59,049 3-way partitions of {2..29} weighted by exact maxModeEnergy p = ln p / (p - 1).
    let rooms: Vec<f64> = all_primes[..THREEWAY_N]
        .iter()
        .map(|&p| {
            let pf = p as f64;
            pf.ln() / (pf - 1.0)
        })
        .collect();
    let room_tot: f64 = rooms.iter().sum();
    let target = (0.049_f64, 0.264_f64, 0.687_f64);
    let total_3 = 3usize.pow(THREEWAY_N as u32);
    let mut hits_r03 = 0usize;
    let mut best_dist = f64::INFINITY;
    let mut best_triple = (0.0, 0.0, 0.0);
    let mut max_sum_err = 0.0_f64;

    for code in 0..total_3 {
        let mut x = code;
        let (mut s0, mut s1, mut s2) = (0.0, 0.0, 0.0);
        for &rm in &rooms {
            match x % 3 {
                0 => s0 += rm,
                1 => s1 += rm,
                _ => s2 += rm,
            }
            x /= 3;
        }
        let (f0, f1, f2) = (s0 / room_tot, s1 / room_tot, s2 / room_tot);
        let se = (f0 + f1 + f2 - 1.0).abs();
        if se > max_sum_err {
            max_sum_err = se;
        }
        let d = ((f0 - target.0).powi(2) + (f1 - target.1).powi(2) + (f2 - target.2).powi(2)).sqrt();
        if d <= 0.03 {
            hits_r03 += 1;
        }
        if d < best_dist {
            best_dist = d;
            best_triple = (f0, f1, f2);
        }
    }

    CrustPartitionReport {
        subset_primes: sub_primes,
        beta_summaries,
        three_way_total: total_3,
        three_way_hits_r03: hits_r03,
        three_way_best_triple: best_triple,
        three_way_best_dist: best_dist,
        room_sum_err: max_sum_err,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_counts_and_conservation() {
        let rep = run();
        assert_eq!(rep.beta_summaries.len(), 5);
        for s in &rep.beta_summaries {
            assert_eq!(s.total_subsets, 65_534);
        }
        assert_eq!(rep.three_way_total, 59_049);
        assert!(rep.room_sum_err < 1.0e-12);
    }
}
