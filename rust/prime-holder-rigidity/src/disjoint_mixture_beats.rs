//! Disjoint-support weighted prime mixtures: exact Parseval separation vs. attenuated triple crossings (Pass 25).

/// Summary statistics for one disjoint triple `(A, B, C)` of equal-weight prime mixtures.
#[derive(Debug, Clone)]
pub struct DisjointTripleCase {
    pub label: String,
    pub support_a: Vec<u32>,
    pub support_b: Vec<u32>,
    pub support_c: Vec<u32>,
    pub n_samples: usize,
    pub t_max: f64,
    pub theory_sep_sq: f64,
    pub empirical_sep_sq: f64,
    pub sep_abs_err: f64,
    pub near_triple_hits: usize,
    pub min_triple_delta: f64,
    pub mean_modulus_at_near_triple: f64,
    pub max_modulus_at_near_triple: f64,
    pub coherent_peak_hits: usize,
    pub min_delta_at_coherent_peak: f64,
    /// Downsampled envelope points `(delta, modulus_a)` for plotting Panel A.
    pub envelope_points: Vec<(f64, f64)>,
}

/// Full experiment output.
#[derive(Debug, Clone)]
pub struct DisjointMixturesResult {
    pub cases: Vec<DisjointTripleCase>,
}

#[inline]
fn eval_equal_mixture(ln_primes: &[f64], t: f64) -> (f64, f64) {
    let mut re = 0.0_f64;
    let mut im = 0.0_f64;
    for &lp in ln_primes {
        let ang = -(t * lp);
        let (s, c) = ang.sin_cos();
        re += c;
        im += s;
    }
    let inv = 1.0 / (ln_primes.len() as f64);
    (re * inv, im * inv)
}

#[inline]
fn cdist(a: (f64, f64), b: (f64, f64)) -> f64 {
    let dr = a.0 - b.0;
    let di = a.1 - b.1;
    (dr * dr + di * di).sqrt()
}

pub fn run_case(
    label: &str,
    a: &[u32],
    b: &[u32],
    c: &[u32],
    n_samples: usize,
    t_max: f64,
) -> DisjointTripleCase {
    let lna: Vec<f64> = a.iter().map(|&p| (p as f64).ln()).collect();
    let lnb: Vec<f64> = b.iter().map(|&p| (p as f64).ln()).collect();
    let lnc: Vec<f64> = c.iter().map(|&p| (p as f64).ln()).collect();

    let t_min = 5.0_f64; // exclude trivial t = 0 origin where all modes start in phase
    let theory_sep_sq = 1.0 / (a.len() as f64) + 1.0 / (b.len() as f64);
    let dt = (t_max - t_min) / (n_samples as f64);

    let mut sep_sq_sum = 0.0_f64;
    let mut near_triple_hits = 0usize;
    let mut near_triple_mod_sum = 0.0_f64;
    let mut min_triple_delta = f64::INFINITY;
    let mut max_modulus_at_near_triple = 0.0_f64;
    let mut coherent_peak_hits = 0usize;
    let mut min_delta_at_coherent_peak = f64::INFINITY;

    let mut envelope_points = Vec::with_capacity(600);
    let stride = (n_samples / 500).max(1);

    for i in 0..n_samples {
        let t = t_min + ((i as f64) + 0.5) * dt;
        let sa = eval_equal_mixture(&lna, t);
        let sb = eval_equal_mixture(&lnb, t);
        let sc = eval_equal_mixture(&lnc, t);

        let dr = sa.0 - sb.0;
        let di = sa.1 - sb.1;
        sep_sq_sum += dr * dr + di * di;

        let dab = (dr * dr + di * di).sqrt();
        let dbc = cdist(sb, sc);
        let delta = dab + dbc;
        let mod_a = (sa.0 * sa.0 + sa.1 * sa.1).sqrt();

        if delta < min_triple_delta {
            min_triple_delta = delta;
        }
        if delta < 0.08 {
            near_triple_hits += 1;
            near_triple_mod_sum += mod_a;
            if mod_a > max_modulus_at_near_triple {
                max_modulus_at_near_triple = mod_a;
            }
            if envelope_points.len() < 600 && (i % 7 == 0 || mod_a > 0.7) {
                envelope_points.push((delta, mod_a));
            }
        }
        if mod_a > 0.99 {
            coherent_peak_hits += 1;
            if delta < min_delta_at_coherent_peak {
                min_delta_at_coherent_peak = delta;
            }
        }
        if i % stride == 0 && envelope_points.len() < 550 {
            envelope_points.push((delta, mod_a));
        }
    }

    let empirical_sep_sq = sep_sq_sum / (n_samples as f64);
    let sep_abs_err = (empirical_sep_sq - theory_sep_sq).abs();
    let mean_modulus_at_near_triple = if near_triple_hits > 0 {
        near_triple_mod_sum / (near_triple_hits as f64)
    } else {
        0.0
    };

    DisjointTripleCase {
        label: label.to_string(),
        support_a: a.to_vec(),
        support_b: b.to_vec(),
        support_c: c.to_vec(),
        n_samples,
        t_max,
        theory_sep_sq,
        empirical_sep_sq,
        sep_abs_err,
        near_triple_hits,
        min_triple_delta,
        mean_modulus_at_near_triple,
        max_modulus_at_near_triple,
        coherent_peak_hits,
        min_delta_at_coherent_peak,
        envelope_points,
    }
}

pub fn run_disjoint_mixtures_experiment() -> DisjointMixturesResult {
    let case_a = run_case("pair_2", &[2, 5], &[3, 7], &[11, 13], 200_000, 2000.0);
    let case_b = run_case(
        "triple_3",
        &[2, 7, 13],
        &[3, 11, 17],
        &[5, 19, 23],
        200_000,
        2000.0,
    );
    DisjointMixturesResult {
        cases: vec![case_a, case_b],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disjoint_parseval_separation_matches_theory() {
        let res = run_disjoint_mixtures_experiment();
        for c in &res.cases {
            assert!(
                c.sep_abs_err < 0.015,
                "case {}: empirical {} vs theory {} (err {})",
                c.label,
                c.empirical_sep_sq,
                c.theory_sep_sq,
                c.sep_abs_err
            );
        }
    }

    #[test]
    fn coherent_peaks_never_triple_coincide_while_attenuated_crossings_exist() {
        let res = run_disjoint_mixtures_experiment();
        let pair_case = &res.cases[0];
        assert!(
            pair_case.near_triple_hits > 0,
            "expected attenuated near-triple crossings for size-2 mixtures"
        );
        assert!(
            pair_case.mean_modulus_at_near_triple < 0.70,
            "expected near-triple crossings to be attenuated on average, got {}",
            pair_case.mean_modulus_at_near_triple
        );
        assert!(
            pair_case.coherent_peak_hits > 0,
            "expected near-coherent peaks (|S_A| > 0.99) in 200k samples"
        );
        assert!(
            pair_case.min_delta_at_coherent_peak > 0.01,
            "expected coherent peaks bounded away from exact triple coincidence, got {}",
            pair_case.min_delta_at_coherent_peak
        );
    }
}
