//! Search 1: Exhaustive prime-oscillator near-resonance Pareto frontier (`d = 2..6`).

const PRIMES: [usize; 6] = [2, 3, 5, 7, 11, 13];

/// One near-resonant integer relation vector `k`.
#[derive(Debug, Clone)]
pub struct ResonancePoint {
    pub dim: usize,
    pub vec_k: Vec<i32>,
    pub l1_load: i32,
    pub detuning: f64,
    pub quality: f64,
    pub label: String,
}

/// Pareto frontier summary for one dimension `d`.
#[derive(Debug, Clone)]
pub struct DimensionFrontier {
    pub dim: usize,
    pub max_l1: i32,
    pub vectors_checked: usize,
    pub decay_slope: f64,
    pub best_at_l8: f64,
    pub frontier: Vec<ResonancePoint>,
}

/// Complete output of Search 1.
#[derive(Debug, Clone)]
pub struct PrimeResonanceReport {
    pub frontiers: Vec<DimensionFrontier>,
    pub top_magic_locks: Vec<ResonancePoint>,
}

fn format_ratio_label(vec_k: &[i32]) -> String {
    let mut num = Vec::new();
    let mut den = Vec::new();
    for (&k, &p) in vec_k.iter().zip(PRIMES.iter()) {
        if k > 0 {
            num.push(if k == 1 { format!("{p}") } else { format!("{p}^{k}") });
        } else if k < 0 {
            let ak = -k;
            den.push(if ak == 1 { format!("{p}") } else { format!("{p}^{ak}") });
        }
    }
    let ns = if num.is_empty() { "1".to_string() } else { num.join("*") };
    let ds = if den.is_empty() { "1".to_string() } else { den.join("*") };
    format!("{ns}/{ds}")
}

fn enumerate_dim(dim: usize, max_l1: i32) -> DimensionFrontier {
    let log_p: Vec<f64> = PRIMES[..dim].iter().map(|&p| (p as f64).ln()).collect();
    let mut best_by_l = vec![f64::INFINITY; (max_l1 + 1) as usize];
    let mut best_vec: Vec<Vec<i32>> = vec![Vec::new(); (max_l1 + 1) as usize];
    let mut cur = vec![0i32; dim];
    let mut checked = 0usize;

    fn dfs(
        idx: usize,
        dim: usize,
        rem: i32,
        used_l1: i32,
        sum_log: f64,
        first_nonzero_seen: bool,
        cur: &mut [i32],
        log_p: &[f64],
        best_by_l: &mut [f64],
        best_vec: &mut [Vec<i32>],
        checked: &mut usize,
    ) {
        if idx == dim {
            if first_nonzero_seen {
                *checked += 1;
                let det = sum_log.abs();
                let l = used_l1 as usize;
                if det < best_by_l[l] {
                    best_by_l[l] = det;
                    best_vec[l] = cur.to_vec();
                }
            }
            return;
        }
        let lo = if first_nonzero_seen { -rem } else { 0 };
        for v in lo..=rem {
            cur[idx] = v;
            let now_seen = first_nonzero_seen || v > 0;
            dfs(
                idx + 1,
                dim,
                rem - v.abs(),
                used_l1 + v.abs(),
                sum_log + (v as f64) * log_p[idx],
                now_seen,
                cur,
                log_p,
                best_by_l,
                best_vec,
                checked,
            );
        }
    }

    dfs(
        0,
        dim,
        max_l1,
        0,
        0.0,
        false,
        &mut cur,
        &log_p,
        &mut best_by_l,
        &mut best_vec,
        &mut checked,
    );

    let mut frontier = Vec::new();
    let mut running_min = f64::INFINITY;
    let mut best_at_l8 = f64::INFINITY;
    for l in 1..=(max_l1 as usize) {
        if best_by_l[l] < best_at_l8 && l <= 8 {
            best_at_l8 = best_by_l[l];
        }
        if best_by_l[l] < running_min * 0.999_999_999 {
            running_min = best_by_l[l];
            let l_i = l as i32;
            let q = 1.0 / (running_min * (l_i as f64) * (l_i as f64));
            frontier.push(ResonancePoint {
                dim,
                vec_k: best_vec[l].clone(),
                l1_load: l_i,
                detuning: running_min,
                quality: q,
                label: format_ratio_label(&best_vec[l]),
            });
        }
    }

    // Fit empirical exponential decay slope: -d(ln Delta) / d(L).
    let decay_slope = if frontier.len() >= 2 {
        let n = frontier.len() as f64;
        let mx = frontier.iter().map(|p| p.l1_load as f64).sum::<f64>() / n;
        let my = frontier.iter().map(|p| p.detuning.max(1e-18).ln()).sum::<f64>() / n;
        let (mut sxx, mut sxy) = (0.0, 0.0);
        for p in &frontier {
            let dx = (p.l1_load as f64) - mx;
            let dy = p.detuning.max(1e-18).ln() - my;
            sxx += dx * dx;
            sxy += dx * dy;
        }
        if sxx > 0.0 { -sxy / sxx } else { 0.0 }
    } else {
        0.0
    };

    DimensionFrontier {
        dim,
        max_l1,
        vectors_checked: checked,
        decay_slope,
        best_at_l8,
        frontier,
    }
}

/// Run Search 1 across `d = 2..6`.
pub fn run() -> PrimeResonanceReport {
    let specs = [(2usize, 40i32), (3, 24), (4, 14), (5, 10), (6, 8)];
    let frontiers: Vec<DimensionFrontier> = specs
        .iter()
        .map(|&(d, ml)| enumerate_dim(d, ml))
        .collect();

    let mut all_locks: Vec<ResonancePoint> = frontiers
        .iter()
        .flat_map(|f| f.frontier.iter().cloned())
        .filter(|p| p.l1_load >= 4)
        .collect();
    all_locks.sort_by(|a, b| b.quality.partial_cmp(&a.quality).unwrap_or(std::cmp::Ordering::Equal));
    all_locks.truncate(12);

    PrimeResonanceReport {
        frontiers,
        top_magic_locks: all_locks,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_pythagorean_locks_and_higher_dim_wins_at_l8() {
        let rep = run();
        let d2 = &rep.frontiers[0];
        let has_9_8 = d2.frontier.iter().any(|p| p.vec_k == vec![3, -2]);
        let has_256_243 = d2.frontier.iter().any(|p| p.vec_k == vec![8, -5]);
        let has_comma = d2.frontier.iter().any(|p| p.vec_k == vec![19, -12]);
        assert!(has_9_8, "missing 9/8 (3, -2)");
        assert!(has_256_243, "missing 256/243 (8, -5)");
        assert!(has_comma, "missing Pythagorean comma (19, -12)");
        assert!(
            rep.frontiers[4].best_at_l8 < rep.frontiers[0].best_at_l8,
            "expected d=6 tighter than d=2 at L<=8"
        );
    }
}
