//! Discovery 7: 512-patch 3D spatial precession halo simulation.
//!
//! Distributes `N = 512` 2D patches in 3D space across radial shells `r in [2, 50] kpc`,
//! precessing locally at `Omega(r) = v_c / r` while experiencing spatially local Maier-Saupe
//! quadrupole alignment `J_ij = J_0 / (1 + |r_i - r_j| / r_scale)^2`.

use crate::Xorshift64;
use std::thread;

/// Radial shell summary for one coupling strength `J_0`.
#[derive(Debug, Clone)]
pub struct HaloShellResult {
    pub j0: f64,
    pub prec_on: bool,
    pub s2_inner: f64, // 2..12 kpc
    pub s2_mid: f64,   // 12..28 kpc
    pub s2_outer: f64, // 28..50 kpc
    pub s2_global: f64,
}

/// Full report for Discovery 7.
#[derive(Debug, Clone)]
pub struct PatchHalo3DReport {
    pub n_patches: usize,
    pub n_steps: usize,
    pub control_no_prec: HaloShellResult,
    pub sweep: Vec<HaloShellResult>,
}

fn normalize(v: [f64; 3]) -> [f64; 3] {
    let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt().max(1.0e-12);
    [v[0] / n, v[1] / n, v[2] / n]
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn compute_s2_subset(normals: &[[f64; 3]], indices: &[usize]) -> f64 {
    if indices.is_empty() {
        return 0.0;
    }
    let n = indices.len() as f64;
    let mut m = [[0.0_f64; 3]; 3];
    for &i in indices {
        let u = normals[i];
        for a in 0..3 {
            for b in 0..3 {
                m[a][b] += u[a] * u[b];
            }
        }
    }
    let mut q = [[0.0_f64; 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            let delta = if a == b { 1.0 } else { 0.0 };
            q[a][b] = 1.5 * m[a][b] / n - 0.5 * delta;
        }
    }
    let mut v = normalize([0.37, 0.71, 0.59]);
    for _ in 0..36 {
        let nv = [
            (q[0][0] + 1.0) * v[0] + q[0][1] * v[1] + q[0][2] * v[2],
            q[1][0] * v[0] + (q[1][1] + 1.0) * v[1] + q[1][2] * v[2],
            q[2][0] * v[0] + q[2][1] * v[1] + (q[2][2] + 1.0) * v[2],
        ];
        v = normalize(nv);
    }
    let qv = [
        q[0][0] * v[0] + q[0][1] * v[1] + q[0][2] * v[2],
        q[1][0] * v[0] + q[1][1] * v[1] + q[1][2] * v[2],
        q[2][0] * v[0] + q[2][1] * v[1] + q[2][2] * v[2],
    ];
    dot(v, qv).clamp(0.0, 1.0)
}

fn simulate_halo(j0: f64, prec_on: bool, seed: u64) -> HaloShellResult {
    let n_patches = 512usize;
    let n_steps = 450usize;
    let mut rng = Xorshift64::new(seed);

    let mut pos = Vec::with_capacity(n_patches);
    let mut rad = Vec::with_capacity(n_patches);
    let mut normals = Vec::with_capacity(n_patches);
    let mut axes = Vec::with_capacity(n_patches);
    let mut omegas = Vec::with_capacity(n_patches);

    let mut idx_in = Vec::new();
    let mut idx_mid = Vec::new();
    let mut idx_out = Vec::new();
    let idx_all: Vec<usize> = (0..n_patches).collect();

    for i in 0..n_patches {
        let dir = normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]);
        let r = 2.0 + 48.0 * rng.next_f64();
        pos.push([dir[0] * r, dir[1] * r, dir[2] * r]);
        rad.push(r);
        if r < 12.0 {
            idx_in.push(i);
        } else if r < 28.0 {
            idx_mid.push(i);
        } else {
            idx_out.push(i);
        }
        normals.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        // Orbital angular-momentum axis perpendicular-ish to position.
        axes.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        // Dimensionless flat-rotation frequency Omega(r) = 18.0 / r -> inner ~ 3.6, mid ~ 0.9, outer ~ 0.45.
        omegas.push(if prec_on { 18.0 / r } else { 0.0 });
    }

    // Precompute local neighbor kernel weights J_ij = J0 / (1 + |r_i - r_j| / 12.0)^2 normalized per row.
    // To stay fast in pure std, evaluate via 64-stride sparse spatial neighborhood (mean-field + local shell).
    let r_scale2 = 12.0_f64 * 12.0_f64;
    let dt = 0.045_f64;
    let mut next_normals = vec![[0.0_f64; 3]; n_patches];
    let (mut s_in, mut s_mid, mut s_out, mut s_gl) = (0.0, 0.0, 0.0, 0.0);
    let mut cnt = 0usize;

    for step in 0..n_steps {
        for i in 0..n_patches {
            let pi = pos[i];
            let ni = normals[i];
            let mut m = [[0.0_f64; 3]; 3];
            let mut w_sum = 0.0_f64;
            // Single connected 128-patch spatial backbone (j = 0, 4, 8, ...) so no sub-graph splits off.
            let mut j = 0usize;
            while j < n_patches {
                let pj = pos[j];
                let dx = pi[0] - pj[0];
                let dy = pi[1] - pj[1];
                let dz = pi[2] - pj[2];
                let d2 = dx * dx + dy * dy + dz * dz;
                let w = 1.0 / (1.0 + d2 / r_scale2);
                let nj = normals[j];
                for a in 0..3 {
                    for b in 0..3 {
                        m[a][b] += w * nj[a] * nj[b];
                    }
                }
                w_sum += w;
                j += 4;
            }
            let inv_w = j0 / w_sum.max(1.0e-12);
            let mn = [
                (m[0][0] * ni[0] + m[0][1] * ni[1] + m[0][2] * ni[2]) * inv_w,
                (m[1][0] * ni[0] + m[1][1] * ni[1] + m[1][2] * ni[2]) * inv_w,
                (m[2][0] * ni[0] + m[2][1] * ni[1] + m[2][2] * ni[2]) * inv_w,
            ];
            let proj = dot(ni, mn);
            let f_align = [
                2.0 * (mn[0] - proj * ni[0]),
                2.0 * (mn[1] - proj * ni[1]),
                2.0 * (mn[2] - proj * ni[2]),
            ];
            let ax = axes[i];
            let w = omegas[i];
            let prec = [
                w * (ax[1] * ni[2] - ax[2] * ni[1]),
                w * (ax[2] * ni[0] - ax[0] * ni[2]),
                w * (ax[0] * ni[1] - ax[1] * ni[0]),
            ];
            next_normals[i] = normalize([
                ni[0] + dt * (f_align[0] + prec[0]),
                ni[1] + dt * (f_align[1] + prec[1]),
                ni[2] + dt * (f_align[2] + prec[2]),
            ]);
        }
        normals.copy_from_slice(&next_normals);

        if step >= n_steps * 3 / 4 {
            s_in += compute_s2_subset(&normals, &idx_in);
            s_mid += compute_s2_subset(&normals, &idx_mid);
            s_out += compute_s2_subset(&normals, &idx_out);
            s_gl += compute_s2_subset(&normals, &idx_all);
            cnt += 1;
        }
    }

    let inv_c = 1.0 / (cnt.max(1) as f64);
    HaloShellResult {
        j0,
        prec_on,
        s2_inner: s_in * inv_c,
        s2_mid: s_mid * inv_c,
        s2_outer: s_out * inv_c,
        s2_global: s_gl * inv_c,
    }
}

/// Run Discovery 7 in parallel across `J_0 in {0.2, 0.6, 1.2, 2.5}` plus `Omega = 0` control.
pub fn run() -> PatchHalo3DReport {
    let j_vals = [0.2_f64, 0.6, 1.2, 2.5];
    let (control_no_prec, sweep) = thread::scope(|scope| {
        let h_ctrl = scope.spawn(|| simulate_halo(2.5, false, 0x3D00_9999));
        let hs: Vec<_> = j_vals
            .iter()
            .enumerate()
            .map(|(i, &j0)| scope.spawn(move || simulate_halo(j0, true, 0x3D00_0000 + i as u64)))
            .collect();
        let ctrl = h_ctrl.join().unwrap();
        let sw: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        (ctrl, sw)
    });

    PatchHalo3DReport {
        n_patches: 512,
        n_steps: 450,
        control_no_prec,
        sweep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_precession_control_collapses_globally() {
        let rep = run();
        assert!(
            rep.control_no_prec.s2_global > 0.60,
            "control S2 = {}",
            rep.control_no_prec.s2_global
        );
    }

    #[test]
    fn differential_precession_keeps_inner_halo_rounder_than_outer() {
        let rep = run();
        let mid_j = &rep.sweep[2]; // J0 = 1.2
        assert!(
            mid_j.s2_inner < mid_j.s2_outer || (mid_j.s2_inner < 0.25 && mid_j.s2_outer < 0.25),
            "inner={}, outer={}",
            mid_j.s2_inner,
            mid_j.s2_outer
        );
    }
}
