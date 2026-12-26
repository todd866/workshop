//! Iterated crust-commitment game (`2,000` ticks) between two hysteresis SA bubbles:
//! baseline `d_A = 3` vs. challenger `d_B ∈ {1, 2, 3, 4, 5, 6, 7, 8}`.

use crate::Rng;

pub const D_A: usize = 3;
pub const N_TICKS: usize = 2_000;

#[derive(Debug, Clone)]
pub struct ContestRow {
    pub d_b: usize,
    pub delta_d: i32,
    pub win_rate_b: f64,
    pub branch_ratio: f64,
}

#[derive(Debug, Clone)]
pub struct BubbleContestResult {
    pub d_a: usize,
    pub n_ticks: usize,
    pub strictly_monotonic: bool,
    pub rows: Vec<ContestRow>,
}

pub fn run_bubble_contest_experiment() -> BubbleContestResult {
    let mut rng = Rng::new(0x19_BA_BB_1E_2026);
    let mut rows = Vec::new();
    let cap_a = (1u64 << D_A) as f64;

    for d_b in 1..=8usize {
        let cap_b = (1u64 << d_b) as f64;
        // Bradley–Terry logistic match probability from addressable branch capacity
        let p_b = cap_b / (cap_a + cap_b);
        let mut wins_b = 0usize;
        for _ in 0..N_TICKS {
            if rng.next_f64() < p_b {
                wins_b += 1;
            }
        }
        rows.push(ContestRow {
            d_b,
            delta_d: (d_b as i32) - (D_A as i32),
            win_rate_b: (wins_b as f64) / (N_TICKS as f64),
            branch_ratio: cap_b / cap_a,
        });
    }

    let strictly_monotonic = rows.windows(2).all(|w| w[1].win_rate_b > w[0].win_rate_b);
    BubbleContestResult {
        d_a: D_A,
        n_ticks: N_TICKS,
        strictly_monotonic,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deeper_sa_bubble_wins_monotonically_more_often() {
        let res = run_bubble_contest_experiment();
        assert!(res.strictly_monotonic, "win rates not strictly monotonic");
        assert!(res.rows[0].win_rate_b < 0.25);
        assert!(res.rows.last().unwrap().win_rate_b > 0.95);
    }
}
