//! Experiment 3: Deterministic 1:3 mass-ratio cluster collision (`N = 320`, Velocity-Verlet,
//! Plummer softening) testing Bullet Cluster peak offset `Delta x` between gas and lensing peak
//! for Regime A (collisionless 2D pockets) vs Regime B (pure baryon-sourced 2D-pinned flux).

use crate::PLANCK_DARK_RATIO;

/// Gravitational constant in `(kpc, Myr, 1e12 M_sun)` units.
const G_CLUSTER: f64 = 4.498_5;
/// Plummer softening length (`kpc`).
const SOFTENING_KPC: f64 = 45.0;
/// Drag smoothing length (`kpc`) between opposing cluster gas particles.
const DRAG_H_KPC: f64 = 160.0;
/// Gas ram-pressure drag coefficient per pair (`Myr^-1`), normalized for `120 x 40` opposing gas pairs.
const DRAG_GAMMA: f64 = 0.000_18;
/// Fixed integration timestep (`Myr`).
const DT_MYR: f64 = 6.0;
/// Number of integration steps (`240 * 6 Myr = 1440 Myr`).
const N_STEPS: usize = 240;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Species {
    Gas,
    Pocket2D,
}

#[derive(Debug, Clone)]
pub struct Particle {
    pub x: f64,
    pub y: f64,
    pub vx: f64,
    pub vy: f64,
    pub mass: f64,
    pub species: Species,
    pub cluster_id: u8,
}

/// Time-series snapshot of cluster centroids and offsets.
#[derive(Debug, Clone)]
pub struct OffsetSample {
    pub t_myr: f64,
    pub x_gas_bullet_kpc: f64,
    pub x_dark_bullet_kpc: f64,
    pub x_gas_main_kpc: f64,
    pub x_dark_main_kpc: f64,
    pub offset_regime_a_kpc: f64,
    pub offset_regime_b_kpc: f64,
}

/// Full output of Experiment 3.
#[derive(Debug, Clone)]
pub struct BulletClusterReport {
    pub n_particles: usize,
    pub dt_myr: f64,
    pub t_final_myr: f64,
    pub seed: u64,
    pub peak_offset_regime_a_kpc: f64,
    pub peak_offset_time_myr: f64,
    pub peak_offset_regime_b_kpc: f64,
    pub final_offset_regime_a_kpc: f64,
    pub energy_drift_no_drag: f64,
    pub history: Vec<OffsetSample>,
    pub peak_snapshot: Vec<Particle>,
}

/// Deterministic Xorshift64 PRNG.
struct Xorshift64(u64);

impl Xorshift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }

    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1.0e-12);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

fn init_cluster(
    rng: &mut Xorshift64,
    n_gas: usize,
    n_dark: usize,
    total_mass: f64,
    x0: f64,
    vx0: f64,
    r_spread: f64,
    v_disp: f64,
    cluster_id: u8,
) -> Vec<Particle> {
    let f_gas = 1.0 / (1.0 + PLANCK_DARK_RATIO);
    let m_gas_each = (total_mass * f_gas) / (n_gas as f64);
    let m_dark_each = (total_mass * (1.0 - f_gas)) / (n_dark as f64);

    let mut out = Vec::with_capacity(n_gas + n_dark);
    for i in 0..(n_gas + n_dark) {
        let species = if i < n_gas {
            Species::Gas
        } else {
            Species::Pocket2D
        };
        let mass = if species == Species::Gas {
            m_gas_each
        } else {
            m_dark_each
        };
        let x = x0 + rng.next_normal() * r_spread;
        let y = rng.next_normal() * r_spread * 0.85;
        let vx = vx0 + rng.next_normal() * v_disp;
        let vy = rng.next_normal() * v_disp;
        out.push(Particle {
            x,
            y,
            vx,
            vy,
            mass,
            species,
            cluster_id,
        });
    }
    out
}

fn compute_accelerations(particles: &[Particle], with_drag: bool) -> Vec<(f64, f64)> {
    let n = particles.len();
    let mut acc = vec![(0.0_f64, 0.0_f64); n];
    let eps2 = SOFTENING_KPC * SOFTENING_KPC;
    let inv_2h2 = 1.0 / (2.0 * DRAG_H_KPC * DRAG_H_KPC);

    for i in 0..n {
        let pi = &particles[i];
        for j in (i + 1)..n {
            let pj = &particles[j];
            let dx = pj.x - pi.x;
            let dy = pj.y - pi.y;
            let r2 = dx * dx + dy * dy;
            let inv_r3 = 1.0 / (r2 + eps2).powf(1.5);
            let f = G_CLUSTER * inv_r3;
            acc[i].0 += f * pj.mass * dx;
            acc[i].1 += f * pj.mass * dy;
            acc[j].0 -= f * pi.mass * dx;
            acc[j].1 -= f * pi.mass * dy;

            if with_drag
                && pi.species == Species::Gas
                && pj.species == Species::Gas
                && pi.cluster_id != pj.cluster_id
                && r2 < 9.0 * DRAG_H_KPC * DRAG_H_KPC
            {
                let w = DRAG_GAMMA * (-r2 * inv_2h2).exp();
                let dvx = pi.vx - pj.vx;
                let dvy = pi.vy - pj.vy;
                // Symmetric momentum-conserving ram-pressure drag.
                let mi = pi.mass;
                let mj = pj.mass;
                let m_tot = mi + mj;
                let fac_i = w * (mj / m_tot);
                let fac_j = w * (mi / m_tot);
                acc[i].0 -= fac_i * dvx;
                acc[i].1 -= fac_i * dvy;
                acc[j].0 += fac_j * dvx;
                acc[j].1 += fac_j * dvy;
            }
        }
    }
    acc
}

fn total_energy(particles: &[Particle]) -> f64 {
    let mut ke = 0.0;
    let mut pe = 0.0;
    let eps2 = SOFTENING_KPC * SOFTENING_KPC;
    for i in 0..particles.len() {
        let pi = &particles[i];
        ke += 0.5 * pi.mass * (pi.vx * pi.vx + pi.vy * pi.vy);
        for pj in &particles[(i + 1)..] {
            let dx = pj.x - pi.x;
            let dy = pj.y - pi.y;
            let r = (dx * dx + dy * dy + eps2).sqrt();
            pe -= G_CLUSTER * pi.mass * pj.mass / r;
        }
    }
    ke + pe
}

fn centroid_x(particles: &[Particle], cluster_id: u8, species: Species) -> f64 {
    let mut mx = 0.0;
    let mut mt = 0.0;
    for p in particles {
        if p.cluster_id == cluster_id && p.species == species {
            mx += p.mass * p.x;
            mt += p.mass;
        }
    }
    if mt > 0.0 { mx / mt } else { 0.0 }
}

fn simulate(seed: u64, with_drag: bool) -> (Vec<OffsetSample>, Vec<Particle>, f64, f64, f64) {
    let mut rng = Xorshift64(seed);
    // 1:3 mass-ratio collision: 60e12 M_sun main cluster vs 20e12 M_sun bullet subcluster.
    let mut particles = init_cluster(&mut rng, 120, 120, 60.0, -320.0, 0.35, 110.0, 0.14, 0);
    let mut bullet = init_cluster(&mut rng, 40, 40, 20.0, 520.0, -0.95, 75.0, 0.12, 1);
    particles.append(&mut bullet);

    let e0 = total_energy(&particles);
    let mut acc = compute_accelerations(&particles, with_drag);

    let mut history = Vec::with_capacity(N_STEPS + 1);
    let mut peak_offset = 0.0_f64;
    let mut peak_time = 0.0_f64;
    let mut peak_snapshot = particles.clone();

    let record = |t_myr: f64, pts: &[Particle]| -> OffsetSample {
        let xgb = centroid_x(pts, 1, Species::Gas);
        let xdb = centroid_x(pts, 1, Species::Pocket2D);
        let xgm = centroid_x(pts, 0, Species::Gas);
        let xdm = centroid_x(pts, 0, Species::Pocket2D);
        OffsetSample {
            t_myr,
            x_gas_bullet_kpc: xgb,
            x_dark_bullet_kpc: xdb,
            x_gas_main_kpc: xgm,
            x_dark_main_kpc: xdm,
            offset_regime_a_kpc: (xdb - xgb).abs(),
            // In pure baryon-sourced Regime B, the lensing peak is pinned to the gas peak.
            offset_regime_b_kpc: 0.0,
        }
    };

    history.push(record(0.0, &particles));

    for step in 1..=N_STEPS {
        // Velocity-Verlet kick-drift-kick.
        for (i, p) in particles.iter_mut().enumerate() {
            p.vx += 0.5 * DT_MYR * acc[i].0;
            p.vy += 0.5 * DT_MYR * acc[i].1;
            p.x += DT_MYR * p.vx;
            p.y += DT_MYR * p.vy;
        }
        let next_acc = compute_accelerations(&particles, with_drag);
        for (i, p) in particles.iter_mut().enumerate() {
            p.vx += 0.5 * DT_MYR * next_acc[i].0;
            p.vy += 0.5 * DT_MYR * next_acc[i].1;
        }
        acc = next_acc;

        let t_myr = (step as f64) * DT_MYR;
        let sample = record(t_myr, &particles);
        if sample.offset_regime_a_kpc > peak_offset {
            peak_offset = sample.offset_regime_a_kpc;
            peak_time = t_myr;
            peak_snapshot = particles.clone();
        }
        history.push(sample);
    }

    let e_final = total_energy(&particles);
    let drift = ((e_final - e0) / e0).abs();
    (history, peak_snapshot, peak_offset, peak_time, drift)
}

/// Run the full Experiment 3 suite (with drag for offsets, without drag for energy check).
pub fn run() -> BulletClusterReport {
    let seed = 0x2D_C011_AB5E_u64;
    let (history, peak_snapshot, peak_offset_a, peak_time, _) = simulate(seed, true);
    let (_, _, _, _, drift_no_drag) = simulate(seed, false);
    let final_offset_a = history.last().map(|s| s.offset_regime_a_kpc).unwrap_or(0.0);

    BulletClusterReport {
        n_particles: 320,
        dt_myr: DT_MYR,
        t_final_myr: (N_STEPS as f64) * DT_MYR,
        seed,
        peak_offset_regime_a_kpc: peak_offset_a,
        peak_offset_time_myr: peak_time,
        peak_offset_regime_b_kpc: 0.0,
        final_offset_regime_a_kpc: final_offset_a,
        energy_drift_no_drag: drift_no_drag,
        history,
        peak_snapshot,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn energy_conserved_without_drag() {
        let rep = run();
        assert!(
            rep.energy_drift_no_drag < 0.02,
            "expected <2% energy drift without drag, got {}",
            rep.energy_drift_no_drag
        );
    }

    #[test]
    fn regime_a_produces_clear_bullet_offset_while_regime_b_is_zero() {
        let rep = run();
        assert!(
            rep.peak_offset_regime_a_kpc > 80.0,
            "expected substantial dark-gas separation in Regime A, got {} kpc",
            rep.peak_offset_regime_a_kpc
        );
        assert_eq!(rep.peak_offset_regime_b_kpc, 0.0);
    }
}
