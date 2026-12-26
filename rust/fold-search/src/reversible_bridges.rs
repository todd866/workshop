//! Search 2: Exhaustive enumeration of ALL `8! = 40,320` reversible permutations in `S_8`,
//! grouping record-translation join size `|J(U)|` and Landauer cost by all 22 cycle types.

use std::collections::BTreeMap;

/// Aggregated statistics for one conjugacy class (cycle type) of `S_8`.
#[derive(Debug, Clone)]
pub struct CycleClassStats {
    pub cycle_type: String,
    pub n_cycles: usize,
    pub count: usize,
    pub pure_prime_cycles: bool,
    pub power_of_two_cycles: bool,
    pub mean_join_size: f64,
    pub min_join_size: usize,
    pub max_join_size: usize,
    pub mean_landauer_bits: f64,
}

/// Complete output of Search 2.
#[derive(Debug, Clone)]
pub struct S8BridgeReport {
    pub total_permutations: usize,
    pub num_cycle_classes: usize,
    pub global_mean_join: f64,
    pub global_mean_bits: f64,
    pub prime_cycle_mean_bits: f64,
    pub pow2_cycle_mean_bits: f64,
    pub count_perfect_translatable: usize,
    pub count_max_incompatible: usize,
    pub classes: Vec<CycleClassStats>,
}

/// Incompatible 2-bit shadows on the 3-bit (`0..8`) reversible state space.
#[inline]
fn pi_a(x: usize) -> usize {
    x & 0b11
}

#[inline]
fn pi_c(x: usize) -> usize {
    let msb = (x >> 2) & 1;
    let parity = (x & 1) ^ ((x >> 1) & 1);
    msb | (parity << 1)
}

fn cycle_partition(perm: &[u8; 8]) -> Vec<u8> {
    let mut seen = [false; 8];
    let mut cyc = Vec::new();
    for i in 0..8 {
        if !seen[i] {
            let mut len = 0u8;
            let mut cur = i;
            while !seen[cur] {
                seen[cur] = true;
                cur = perm[cur] as usize;
                len += 1;
            }
            cyc.push(len);
        }
    }
    cyc.sort_unstable_by(|a, b| b.cmp(a));
    cyc
}

fn is_prime_u8(x: u8) -> bool {
    matches!(x, 2 | 3 | 5 | 7)
}

fn is_pow2_u8(x: u8) -> bool {
    matches!(x, 1 | 2 | 4 | 8)
}

fn next_permutation(a: &mut [u8; 8]) -> bool {
    let mut i = 6isize;
    while i >= 0 && a[i as usize] >= a[(i + 1) as usize] {
        i -= 1;
    }
    if i < 0 {
        return false;
    }
    let iu = i as usize;
    let mut j = 7usize;
    while a[j] <= a[iu] {
        j -= 1;
    }
    a.swap(iu, j);
    a[(iu + 1)..].reverse();
    true
}

/// Run Search 2 over all `40,320` permutations in `S_8`.
pub fn run() -> S8BridgeReport {
    let mut perm: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    // Map partition -> (count, sum_join, min_join, max_join, sum_bits)
    let mut map: BTreeMap<Vec<u8>, (usize, usize, usize, usize, f64)> = BTreeMap::new();
    let mut total = 0usize;
    let mut sum_join_all = 0usize;
    let mut sum_bits_all = 0.0_f64;
    let mut count_perfect = 0usize;
    let mut count_max_incomp = 0usize;

    loop {
        let mut counts = [[0u8; 4]; 4];
        for x in 0..8 {
            let a = pi_a(x);
            let c = pi_c(perm[x] as usize);
            counts[a][c] += 1;
        }
        let mut join_size = 0usize;
        let mut h_cond = 0.0_f64;
        for row in &counts {
            let mut row_sum = 0u8;
            for &cnt in row {
                if cnt > 0 {
                    join_size += 1;
                    row_sum += cnt;
                }
            }
            if row_sum > 0 {
                // Each bucket has exact size 2; if split 1+1, conditional entropy = 1 bit * (2/8) = 0.25.
                let mut h_row = 0.0_f64;
                for &cnt in row {
                    if cnt > 0 {
                        let p = (cnt as f64) / (row_sum as f64);
                        h_row -= p * p.log2();
                    }
                }
                h_cond += ((row_sum as f64) / 8.0) * h_row;
            }
        }

        if join_size == 4 {
            count_perfect += 1;
        }
        if join_size == 8 {
            count_max_incomp += 1;
        }
        total += 1;
        sum_join_all += join_size;
        sum_bits_all += h_cond;

        let part = cycle_partition(&perm);
        let entry = map.entry(part).or_insert((0, 0, usize::MAX, 0, 0.0));
        entry.0 += 1;
        entry.1 += join_size;
        if join_size < entry.2 {
            entry.2 = join_size;
        }
        if join_size > entry.3 {
            entry.3 = join_size;
        }
        entry.4 += h_cond;

        if !next_permutation(&mut perm) {
            break;
        }
    }

    let mut classes = Vec::with_capacity(map.len());
    let (mut p_cnt, mut p_bits) = (0usize, 0.0_f64);
    let (mut pow_cnt, mut pow_bits) = (0usize, 0.0_f64);

    for (part, (cnt, sj, min_j, max_j, sb)) in map {
        let pure_prime = part.iter().all(|&x| is_prime_u8(x));
        let pure_pow2 = part.iter().all(|&x| is_pow2_u8(x));
        if pure_prime {
            p_cnt += cnt;
            p_bits += sb;
        }
        if pure_pow2 {
            pow_cnt += cnt;
            pow_bits += sb;
        }
        let label = format!(
            "({})",
            part.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join(",")
        );
        classes.push(CycleClassStats {
            cycle_type: label,
            n_cycles: part.len(),
            count: cnt,
            pure_prime_cycles: pure_prime,
            power_of_two_cycles: pure_pow2,
            mean_join_size: (sj as f64) / (cnt as f64),
            min_join_size: min_j,
            max_join_size: max_j,
            mean_landauer_bits: sb / (cnt as f64),
        });
    }
    classes.sort_by(|a, b| {
        a.mean_join_size
            .partial_cmp(&b.mean_join_size)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    S8BridgeReport {
        total_permutations: total,
        num_cycle_classes: classes.len(),
        global_mean_join: (sum_join_all as f64) / (total as f64),
        global_mean_bits: sum_bits_all / (total as f64),
        prime_cycle_mean_bits: if p_cnt > 0 { p_bits / (p_cnt as f64) } else { 0.0 },
        pow2_cycle_mean_bits: if pow_cnt > 0 { pow_bits / (pow_cnt as f64) } else { 0.0 },
        count_perfect_translatable: count_perfect,
        count_max_incompatible: count_max_incomp,
        classes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_s8_counts_and_bounds() {
        let rep = run();
        assert_eq!(rep.total_permutations, 40_320);
        assert_eq!(rep.num_cycle_classes, 22);
        let sum_cls: usize = rep.classes.iter().map(|c| c.count).sum();
        assert_eq!(sum_cls, 40_320);
        for c in &rep.classes {
            assert!(c.min_join_size >= 4 && c.max_join_size <= 8);
        }
    }
}
