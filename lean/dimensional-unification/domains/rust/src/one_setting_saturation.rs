//! One-setting gravity (`η`) and prime-mode saturation evaluator mirroring
//! `Hangs.OneSetting` and `Hangs.SaturationHorizon`.

/// Maximum energy `log p / (p - 1)` of a single prime mode `p` at the `β = 1` fold.
pub fn max_mode_energy(p: u64) -> f64 {
    assert!(p >= 2, "prime must be >= 2");
    let pf = p as f64;
    pf.ln() / (pf - 1.0)
}

/// Mean energy `log p / (p^β - 1)` of prime mode `p` at inverse temperature `β > 1`.
pub fn mode_energy(p: u64, beta: f64) -> f64 {
    assert!(p >= 2 && beta > 1.0, "require p >= 2 and beta > 1");
    let pf = p as f64;
    pf.ln() / (pf.powf(beta) - 1.0)
}

/// Total saturation ceiling `∑ p ∈ primes, log p / (p - 1)` matching `modeRoom`.
pub fn mode_room(primes: &[u64]) -> f64 {
    primes.iter().map(|&p| max_mode_energy(p)).sum()
}

/// Total mode energy `∑ p ∈ primes, log p / (p^β - 1)` at `β > 1`.
pub fn group_energy(primes: &[u64], beta: f64) -> f64 {
    primes.iter().map(|&p| mode_energy(p, beta)).sum()
}

/// Returns `(G, alpha, gamma_sq, c_sq, chandrasekhar_max)` from the single setting `eta`.
pub fn gravity_setting_scales(
    eta: f64,
    hbar: f64,
    m: f64,
    r: f64,
    kt: f64,
    tau: f64,
) -> (f64, f64, f64, f64, f64) {
    assert!(eta > 0.0 && hbar > 0.0 && m > 0.0 && r > 0.0 && kt > 0.0 && tau > 0.0);
    let g = 1.0 / (4.0 * hbar * eta);
    let alpha = g * m * m / hbar;
    let gamma_sq = g * tau / (2.0 * hbar * r);
    let c_sq = g * m * m / (r * kt);
    let chandrasekhar_max = alpha.powf(-1.5);
    (g, alpha, gamma_sq, c_sq, chandrasekhar_max)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mode_energy_strictly_saturates_and_room_is_strictly_monotone() {
        for &p in &[2u64, 3, 5, 7, 11] {
            assert!(mode_energy(p, 1.05) < max_mode_energy(p));
        }
        let r1 = mode_room(&[2]);
        let r2 = mode_room(&[2, 3]);
        let r3 = mode_room(&[2, 3, 5]);
        assert!(r1 < r2 && r2 < r3);
    }

    #[test]
    fn rescale_eta_co_scales_all_four_couplings() {
        let lam = 4.0_f64;
        let (g1, a1, gm1, c1, ch1) = gravity_setting_scales(1.5, 1.0, 0.2, 2.0, 0.5, 3.0);
        let (g2, a2, gm2, c2, ch2) = gravity_setting_scales(lam * 1.5, 1.0, 0.2, 2.0, 0.5, 3.0);
        assert!((g2 - g1 / lam).abs() < 1e-12);
        assert!((a2 - a1 / lam).abs() < 1e-12);
        assert!((gm2 - gm1 / lam).abs() < 1e-12);
        assert!((c2 - c1 / lam).abs() < 1e-12);
        assert!((ch2 - ch1 * lam.powf(1.5)).abs() < 1e-9);
    }

    #[test]
    fn bulk_overflow_share_grows_near_fold() {
        let pinned = [2u64, 3, 5];
        let bulk = [
            7u64, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
            97,
        ];
        let ratio_far = group_energy(&bulk, 3.0) / group_energy(&pinned, 3.0);
        let ratio_near = group_energy(&bulk, 1.01) / group_energy(&pinned, 1.01);
        assert!(ratio_near > ratio_far * 10.0);
    }
}
