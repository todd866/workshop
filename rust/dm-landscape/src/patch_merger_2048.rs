//! Discovery 9: 2,048-patch 3D spatial halo & post-merger relaxation time-series.
//!
//! Scales the spatial precession halo to `N = 2,048` patches across 6 coupling strengths `J_0`
//! and executes a coherent tidal merger alignment kick at `t = 150`, directly measuring inner
//! vs. outer half-life relaxation times `tau_half(inner)` and `tau_half(outer)`.

use crate::Xorshift64;
use std::thread;

/// Radial equilibrium order summary for one `J_0`.
#[derive(Debug, Clone)]
pub struct Halo2048Point {
    pub j0: f64,
    pub s2_inner: f64,
    pub s2_mid: f64,
    pub s2_outer: f64,
    pub s2_global: f64,
}

/// Time sample during the post-merger relaxation run.
#[derive(Debug, Clone)]
pub struct MergerTracePoint {
    pub step: usize,
    pub s2_inner: f64,
    pub s2_outer: f64,
}

/// Full report for Discovery 9.
#[derive(Debug, Clone)]
pub struct PatchMerger2048Report {
    pub n_patches: usize,
    pub kick_step: usize,
    pub tau_half_inner_steps: usize,
    pub tau_half_outer_steps: usize,
    pub sweep: Vec<Halo2048Point>,
    pub merger_trace: Vec<MergerTracePoint>,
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
    for _ in 0..32 {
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

fn step_halo(
    pos: &[[f64; 3]],
    normals: &[[f64; 3]],
    axes: &[[f64; 3]],
    omegas: &[f64],
    next_normals: &mut [[f64; 3]],
    j0: f64,
    dt: f64,
) {
    let n = pos.len();
    let r_scale2 = 12.0_f64 * 12.0_f64;
    for i in 0..n {
        let pi = pos[i];
        let ni = normals[i];
        let mut m = [[0.0_f64; 3]; 3];
        let mut w_sum = 0.0_f64;
        // Connected 128-patch spatial backbone (j = 0, 16, 32, ...).
        let mut j = 0usize;
        while j < n {
            let pj = pos[j];
            let dx = pi[0] - pj[0];
            let dy = pi[1] - pj[1];
            let dz = pi[2] - pj[2];
            let w = 1.0 / (1.0 + (dx * dx + dy * dy + dz * dz) / r_scale2);
            let nj = normals[j];
            for a in 0..3 {
                for b in 0..3 {
                    m[a][b] += w * nj[a] * nj[b];
                }
            }
            w_sum += w;
            j += 16;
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
}

fn init_halo(n: usize, seed: u64) -> (Vec<[f64; 3]>, Vec<[f64; 3]>, Vec<[f64; 3]>, Vec<f64>, Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut rng = Xorshift64::new(seed);
    let mut pos = Vec::with_capacity(n);
    let mut normals = Vec::with_capacity(n);
    let mut axes = Vec::with_capacity(n);
    let mut omegas = Vec::with_capacity(n);
    let mut idx_in = Vec::new();
    let mut idx_mid = Vec::new();
    let mut idx_out = Vec::new();
    for i in 0..n {
        let dir = normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]);
        let r = 2.0 + 48.0 * rng.next_f64();
        pos.push([dir[0] * r, dir[1] * r, dir[2] * r]);
        if r < 12.0 {
            idx_in.push(i);
        } else if r < 28.0 {
            idx_mid.push(i);
        } else {
            idx_out.push(i);
        }
        normals.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        axes.push(normalize([rng.next_normal(), rng.next_normal(), rng.next_normal()]));
        omegas.push(18.0 / r);
    }
    (pos, normals, axes, omegas, idx_in, idx_mid, idx_out)
}

fn run_single_j(j0: f64, seed: u64) -> Halo2048Point {
    let n = 2048usize;
    let n_steps = 360usize;
    let (pos, mut normals, axes, omegas, idx_in, idx_mid, idx_out) = init_halo(n, seed);
    let idx_all: Vec<usize> = (0..n).collect();
    let mut next_normals = vec![[0.0_f64; 3]; n];
    let (mut s_in, mut s_mid, mut s_out, mut s_gl) = (0.0, 0.0, 0.0, 0.0);
    let mut cnt = 0usize;

    for step in 0..n_steps {
        step_halo(&pos, &normals, &axes, &omegas, &mut next_normals, j0, 0.045);
        normals.copy_from_slice(&next_normals);
        if step >= n_steps * 3 / 4 {
            s_in += compute_s2_subset(&normals, &idx_in);
            s_mid += compute_s2_subset(&normals, &idx_mid);
            s_out += compute_s2_subset(&normals, &idx_out);
            s_gl += compute_s2_subset(&normals, &idx_all);
            cnt += 1;
        }
    }
    let ic = 1.0 / (cnt.max(1) as f64);
    Halo2048Point {
        j0,
        s2_inner: s_in * ic,
        s2_mid: s_mid * ic,
        s2_outer: s_out * ic,
        s2_global: s_gl * ic,
    }
}

fn run_merger_kick() -> (Vec<MergerTracePoint>, usize, usize) {
    let n = 2048usize;
    let kick_step = 150usize;
    let total_steps = 450usize;
    let j0 = 0.8_f64;
    let (pos, mut normals, axes, omegas, idx_in, _idx_mid, idx_out) = init_halo(n, 0x2048_61C4);
    let mut next_normals = vec![[0.0_f64; 3]; n];
    let mut trace = Vec::with_capacity(total_steps / 5 + 2);
    let mut peak_in = 0.0_f64;
    let mut peak_out = 0.0_f64;
    let mut eq_in = 0.0_f64;
    let mut eq_out = 0.0_f64;

    for step in 0..total_steps {
        if step == kick_step {
            eq_in = compute_s2_subset(&normals, &idx_in);
            eq_out = compute_s2_subset(&normals, &idx_out);
            // Coherent tidal merger alignment kick: tilt 70% of patches strongly toward +z.
            for (i, nrm) in normals.iter_mut().enumerate() {
                if i % 10 < 7 {
                    *nrm = normalize([0.22 * nrm[0], 0.22 * nrm[1], 0.95]);
                }
            }
            peak_in = compute_s2_subset(&normals, &idx_in);
            peak_out = compute_s2_subset(&normals, &idx_out);
        }
        if step % 5 == 0 || step == kick_step {
            trace.push(MergerTracePoint {
                step,
                s2_inner: compute_s2_subset(&normals, &idx_in),
                s2_outer: compute_s2_subset(&normals, &idx_out),
            });
        }
        step_halo(&pos, &normals, &axes, &omegas, &mut next_normals, j0, 0.045);
        normals.copy_from_slice(&next_normals);
    }

    let half_in = eq_in + 0.5 * (peak_in - eq_in).max(0.05);
    let half_out = eq_out + 0.5 * (peak_out - eq_out).max(0.05);
    let tau_in = trace
        .iter()
        .find(|p| p.step > kick_step && p.s2_inner <= half_in)
        .map(|p| p.step - kick_step)
        .unwrap_or(total_steps - kick_step);
    let tau_out = trace
        .iter()
        .find(|p| p.step > kick_step && p.s2_outer <= half_out)
        .map(|p| p.step - kick_step)
        .unwrap_or(total_steps - kick_step);

    (trace, tau_in, tau_out)
}

/// Run Discovery 9 in parallel across 6 `J_0` values plus the merger-kick relaxation trace.
pub fn run() -> PatchMerger2048Report {
    let j_vals = [0.2_f64, 0.5, 0.8, 1.2, 1.8, 2.5];
    let (sweep, (merger_trace, tau_half_inner_steps, tau_half_outer_steps)) = thread::scope(|scope| {
        let hs: Vec<_> = j_vals
            .iter()
            .enumerate()
            .map(|(i, &j0)| scope.spawn(move || run_single_j(j0, 0x2048_0000 + i as u64)))
            .collect();
        let hm = scope.spawn(run_merger_kick);
        let sw: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        (sw, hm.join().unwrap())
    });

    PatchMerger2048Report {
        n_patches: 2048,
        kick_step: 150,
        tau_half_inner_steps,
        tau_half_outer_steps,
        sweep,
        merger_trace,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn high_j_shows_radial_phase_separation() {
        let rep = run();
        let j12 = &rep.sweep[3]; // J0 = 1.2
        assert!(
            j12.s2_outer > j12.s2_inner + 0.15,
            "inner={}, outer={}",
            j12.s2_inner,
            j12.s2_outer
        );
    }

    #[test]
    fn merger_kick_spikes_order_and_inner_relaxes_faster() {
        let rep = run();
        let at_kick = rep.merger_trace.iter().find(|p| p.step == rep.kick_step).unwrap();
        let end = rep.merger_trace.last().unwrap();
        assert!(at_kick.s2_inner > 0.45);
        assert!(end.s2_inner < at_kick.s2_inner - 0.15);
        assert!(
            rep.tau_half_inner_steps <= rep.tau_half_outer_steps,
            "tau_in={}, tau_out={}",
            rep.tau_half_inner_steps,
            rep.tau_half_outer_steps
        );
    }
}
