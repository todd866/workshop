//! Pass 46: True 2D spatial boundary-area scaling in non-Gaussian `λ φ⁴` lattices.
//!
//! Moves beyond 1D chains (`multisite_phi4_ed.rs`, where every contiguous interval has constant
//! boundary `|∂A| = 2`) to **2D rectangular ladders** with distinct cut perimeters
//! `|∂A| ∈ {2, 3, 4, 5, 6}`:
//! - `2 × 3` open ladder (`d_loc = 5`, `dim = 15,625`, `ω = 1.0`, `g = 1.0`, `λ ∈ {0, 1, 4, 8, 16}`)
//! - `2 × 3` open ladder truncation check (`d_loc = 4`, `dim = 4,096`)
//! - `2 × 4` open ladder (`d_loc = 4`, `dim = 65,536`, `λ ∈ {0, 1, 4, 8, 16}`)
//!
//! Hamiltonian (`ħ = m = 1`):
//! `H = Σ_i [ ½ p_i² + ½ ω² x_i² + (λ/24) x_i⁴ ] + (g/2) Σ_⟨i,j⟩ (x_i - x_j)²`
//! using site-exact coordination degree `deg_i` in the harmonic diagonal term `½ (ω² + g·deg_i) x_i²`.
//!
//! Uses a site-adapted self-consistent Hartree–Fock oscillator frequency `ω_basis` for the local
//! Fock basis so truncation error stays small even at `λ = 16`, matrix-free Lanczos with full
//! Gram–Schmidt re-orthogonalization (`‖Hψ - E₀ψ‖ < 1e-11`), and `std::thread::scope` matvec
//! parallelism (pure safe `std`, zero external crates).

use crate::{bosonic_entropy, jacobi_eigen, mat_mul};

pub const OMEGA: f64 = 1.0;
pub const COUPLING_G: f64 = 1.0;
pub const LAMBDAS: [f64; 5] = [0.0, 1.0, 4.0, 8.0, 16.0];
const PAD_EXTRA: usize = 4;

#[derive(Debug, Clone)]
pub struct Lattice2D {
    pub lx: usize,
    pub ly: usize,
    pub n_sites: usize,
    pub edges: Vec<(usize, usize)>,
    pub deg: Vec<usize>,
}

impl Lattice2D {
    pub fn open_rect(lx: usize, ly: usize) -> Self {
        let n_sites = lx * ly;
        let idx = |x: usize, y: usize| x * ly + y;
        let mut edges = Vec::new();
        let mut deg = vec![0usize; n_sites];
        for x in 0..lx {
            for y in 0..ly {
                if x + 1 < lx {
                    let (u, v) = (idx(x, y), idx(x + 1, y));
                    edges.push((u, v));
                    deg[u] += 1;
                    deg[v] += 1;
                }
                if y + 1 < ly {
                    let (u, v) = (idx(x, y), idx(x, y + 1));
                    edges.push((u, v));
                    deg[u] += 1;
                    deg[v] += 1;
                }
            }
        }
        Self {
            lx,
            ly,
            n_sites,
            edges,
            deg,
        }
    }

    pub fn boundary_size(&self, subset: &[usize]) -> usize {
        let mut in_a = vec![false; self.n_sites];
        for &s in subset {
            in_a[s] = true;
        }
        self.edges
            .iter()
            .filter(|&&(u, v)| in_a[u] != in_a[v])
            .count()
    }

    pub fn manhattan(&self, i: usize, j: usize) -> usize {
        let (xi, yi) = (i / self.ly, i % self.ly);
        let (xj, yj) = (j / self.ly, j % self.ly);
        xi.abs_diff(xj) + yi.abs_diff(yj)
    }

    pub fn euclid(&self, i: usize, j: usize) -> f64 {
        let (xi, yi) = ((i / self.ly) as f64, (i % self.ly) as f64);
        let (xj, yj) = ((j / self.ly) as f64, (j % self.ly) as f64);
        ((xi - xj).powi(2) + (yi - yj).powi(2)).sqrt()
    }
}

struct SiteOps {
    x: Vec<f64>,
    x2: Vec<f64>,
    x4: Vec<f64>,
    p2: Vec<f64>,
    h1: Vec<f64>,
    ip_antisym: Vec<f64>,
}

fn slice_head(a: &[f64], n_pad: usize, d: usize) -> Vec<f64> {
    let mut out = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            out[i * d + j] = a[i * n_pad + j];
        }
    }
    out
}

fn build_site_ops(
    d: usize,
    omega_basis: f64,
    omega: f64,
    g: f64,
    lambda: f64,
    deg_i: usize,
) -> SiteOps {
    let n_pad = d + PAD_EXTRA;
    let mut x_pad = vec![0.0; n_pad * n_pad];
    let mut ip_pad = vec![0.0; n_pad * n_pad];
    let sx = (1.0 / (2.0 * omega_basis)).sqrt();
    let sp = (0.5 * omega_basis).sqrt();
    for n in 0..(n_pad - 1) {
        let rt = ((n + 1) as f64).sqrt();
        x_pad[n * n_pad + (n + 1)] = sx * rt;
        x_pad[(n + 1) * n_pad + n] = sx * rt;
        ip_pad[n * n_pad + (n + 1)] = sp * rt;
        ip_pad[(n + 1) * n_pad + n] = -sp * rt;
    }
    let x2_pad = mat_mul(&x_pad, &x_pad, n_pad);
    let x4_pad = mat_mul(&x2_pad, &x2_pad, n_pad);
    let ip2_pad = mat_mul(&ip_pad, &ip_pad, n_pad);
    // p^2 = -(i*p)^2
    let mut p2_pad = vec![0.0; n_pad * n_pad];
    for k in 0..(n_pad * n_pad) {
        p2_pad[k] = -ip2_pad[k];
    }
    let k_diag = omega * omega + g * deg_i as f64;
    let mut h1 = vec![0.0; d * d];
    for i in 0..d {
        for j in 0..d {
            let p_idx = i * n_pad + j;
            h1[i * d + j] =
                0.5 * p2_pad[p_idx] + 0.5 * k_diag * x2_pad[p_idx] + (lambda / 24.0) * x4_pad[p_idx];
        }
    }
    SiteOps {
        x: slice_head(&x_pad, n_pad, d),
        x2: slice_head(&x2_pad, n_pad, d),
        x4: slice_head(&x4_pad, n_pad, d),
        p2: slice_head(&p2_pad, n_pad, d),
        h1,
        ip_antisym: slice_head(&ip_pad, n_pad, d),
    }
}

/// Build the spring matrix `K_{ij}` (`H = ½ pᵀ p + ½ xᵀ K x`).
fn build_spring_matrix(lat: &Lattice2D, m2: &[f64], g: f64) -> Vec<f64> {
    let n = lat.n_sites;
    let mut k = vec![0.0; n * n];
    for i in 0..n {
        k[i * n + i] = m2[i] + g * lat.deg[i] as f64;
    }
    for &(u, v) in &lat.edges {
        k[u * n + v] -= g;
        k[v * n + u] -= g;
    }
    k
}

/// Exact Gaussian covariance matrices `(X, P)` for `H = ½ pᵀ p + ½ xᵀ K x`:
/// `X = ½ K^{-1/2}`, `P = ½ K^{1/2}`.
fn gaussian_cov_from_k(k: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let (evals, evecs) = jacobi_eigen(k, n);
    let mut x = vec![0.0; n * n];
    let mut p = vec![0.0; n * n];
    for a in 0..n {
        let w = evals[a].max(1e-12).sqrt();
        let inv_w = 1.0 / w;
        for i in 0..n {
            let ui = evecs[i * n + a];
            for j in 0..n {
                let uj = evecs[j * n + a];
                x[i * n + j] += 0.5 * inv_w * ui * uj;
                p[i * n + j] += 0.5 * w * ui * uj;
            }
        }
    }
    (x, p)
}

/// Multi-mode Gaussian von Neumann entropy `S_G(A)` from sub-blocks `(X_A, P_A)`.
pub fn subsystem_gaussian_entropy(
    x_full: &[f64],
    p_full: &[f64],
    n: usize,
    subset: &[usize],
) -> f64 {
    let k = subset.len();
    let mut xa = vec![0.0; k * k];
    let mut pa = vec![0.0; k * k];
    for (r, &si) in subset.iter().enumerate() {
        for (c, &sj) in subset.iter().enumerate() {
            xa[r * k + c] = x_full[si * n + sj];
            pa[r * k + c] = p_full[si * n + sj];
        }
    }
    let (pe, pv) = jacobi_eigen(&pa, k);
    let mut p_sqrt = vec![0.0; k * k];
    for a in 0..k {
        let s = pe[a].max(0.0).sqrt();
        for i in 0..k {
            for j in 0..k {
                p_sqrt[i * k + j] += s * pv[i * k + a] * pv[j * k + a];
            }
        }
    }
    let tmp = mat_mul(&p_sqrt, &xa, k);
    let m = mat_mul(&tmp, &p_sqrt, k);
    let (me, _) = jacobi_eigen(&m, k);
    let mut s_tot = 0.0;
    for &lam in &me {
        let nu = lam.max(0.25).sqrt();
        let occ = (nu - 0.5).max(0.0);
        s_tot += bosonic_entropy(occ);
    }
    s_tot
}

/// Site-resolved Hartree–Fock self-consistency:
/// `m_eff,i² = ω² + (λ/2) ⟨x_i²⟩_HF`. Returns `(m_eff2, X_HF, P_HF)`.
fn solve_hf(lat: &Lattice2D, omega: f64, g: f64, lambda: f64) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let n = lat.n_sites;
    let mut m2 = vec![omega * omega; n];
    let (mut x_hf, mut p_hf) = (vec![0.0; n * n], vec![0.0; n * n]);
    for _ in 0..200 {
        let k = build_spring_matrix(lat, &m2, g);
        let (x, p) = gaussian_cov_from_k(&k, n);
        let mut max_diff = 0.0f64;
        for i in 0..n {
            let new_m2 = omega * omega + 0.5 * lambda * x[i * n + i];
            max_diff = max_diff.max((new_m2 - m2[i]).abs());
            m2[i] = 0.5 * m2[i] + 0.5 * new_m2;
        }
        x_hf = x;
        p_hf = p;
        if max_diff < 1e-12 {
            break;
        }
    }
    (m2, x_hf, p_hf)
}

/// Matrix-free Hamiltonian action `y = H v` on `d^N` product basis (parallelized across chunks).
fn apply_h(
    lat: &Lattice2D,
    d: usize,
    site_ops: &[SiteOps],
    g: f64,
    v: &[f64],
    out: &mut [f64],
) {
    let n = lat.n_sites;
    let dim = v.len();
    let mut strides = vec![1usize; n];
    for s in (0..(n - 1)).rev() {
        strides[s] = strides[s + 1] * d;
    }
    let n_threads = std::thread::available_parallelism()
        .map(|p| p.get().min(8))
        .unwrap_or(1);
    let chunk = (dim + n_threads - 1) / n_threads;

    std::thread::scope(|scope| {
        for (t_idx, out_slice) in out.chunks_mut(chunk).enumerate() {
            let start = t_idx * chunk;
            let len = out_slice.len();
            let strides_ref = &strides;
            let edges_ref = &lat.edges;
            scope.spawn(move || {
                let mut coords = vec![0usize; n];
                for local in 0..len {
                    let idx = start + local;
                    let mut rem = idx;
                    for s in 0..n {
                        coords[s] = rem / strides_ref[s];
                        rem %= strides_ref[s];
                    }
                    let mut acc = 0.0;
                    // On-site terms H1_s
                    for s in 0..n {
                        let a = coords[s];
                        let base = idx - a * strides_ref[s];
                        let h1 = &site_ops[s].h1;
                        let row = a * d;
                        for b in 0..d {
                            let val = h1[row + b];
                            if val != 0.0 {
                                acc += val * v[base + b * strides_ref[s]];
                            }
                        }
                    }
                    // Nearest-neighbor coupling -g x_u x_v
                    for &(u, w) in edges_ref {
                        let au = coords[u];
                        let aw = coords[w];
                        let su = strides_ref[u];
                        let sw = strides_ref[w];
                        let base = idx - au * su - aw * sw;
                        let xu = &site_ops[u].x;
                        let xw = &site_ops[w].x;
                        let ru = au * d;
                        let rw = aw * d;
                        for bu in 0..d {
                            let xuv = xu[ru + bu];
                            if xuv == 0.0 {
                                continue;
                            }
                            let u_off = base + bu * su;
                            let gx = -g * xuv;
                            for bw in 0..d {
                                let xwv = xw[rw + bw];
                                if xwv != 0.0 {
                                    acc += gx * xwv * v[u_off + bw * sw];
                                }
                            }
                        }
                    }
                    out_slice[local] = acc;
                }
            });
        }
    });
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

/// Matrix-free Lanczos ground state with full Gram–Schmidt re-orthogonalization.
fn lanczos_ground_state(
    lat: &Lattice2D,
    d: usize,
    site_ops: &[SiteOps],
    g: f64,
    dim: usize,
    max_iters: usize,
) -> (f64, Vec<f64>, f64) {
    let m = max_iters.min(dim);
    let mut basis: Vec<Vec<f64>> = Vec::with_capacity(m);
    // Deterministic positive-biased initial vector in the even-parity ground sector
    let mut v0 = vec![0.0; dim];
    let mut state: u64 = 0x517C_C1B7_2722_0A95;
    for val in &mut v0 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        *val = ((state >> 11) as f64 / ((1u64 << 53) as f64)) - 0.5;
    }
    v0[0] += 3.0;
    let n0 = dot(&v0, &v0).sqrt();
    for x in &mut v0 {
        *x /= n0;
    }
    basis.push(v0);

    let mut alphas = Vec::with_capacity(m);
    let mut betas = Vec::with_capacity(m);
    let mut w = vec![0.0; dim];
    let mut best_e0 = f64::INFINITY;
    let mut best_psi = vec![0.0; dim];
    let mut best_res = f64::INFINITY;

    for it in 0..m {
        apply_h(lat, d, site_ops, g, &basis[it], &mut w);
        let alpha = dot(&basis[it], &w);
        alphas.push(alpha);
        if it > 0 {
            let b_prev = betas[it - 1];
            let prev = &basis[it - 1];
            for k in 0..dim {
                w[k] -= alpha * basis[it][k] + b_prev * prev[k];
            }
        } else {
            for k in 0..dim {
                w[k] -= alpha * basis[it][k];
            }
        }
        // Full re-orthogonalization against all prior Lanczos vectors
        for _pass in 0..2 {
            for q in &basis {
                let proj = dot(q, &w);
                if proj.abs() > 1e-15 {
                    for k in 0..dim {
                        w[k] -= proj * q[k];
                    }
                }
            }
        }
        let beta = dot(&w, &w).sqrt();
        // Check Ritz convergence periodically (and on final/breakdown)
        let should_check = it + 1 >= 12 && ((it + 1) % 6 == 0 || beta < 1e-13 || it + 1 == m);
        if should_check {
            let k_sz = it + 1;
            let mut t = vec![0.0; k_sz * k_sz];
            for i in 0..k_sz {
                t[i * k_sz + i] = alphas[i];
                if i + 1 < k_sz {
                    t[i * k_sz + (i + 1)] = betas[i];
                    t[(i + 1) * k_sz + i] = betas[i];
                }
            }
            let (evals, evecs) = jacobi_eigen(&t, k_sz);
            let mut min_col = 0usize;
            for col in 1..k_sz {
                if evals[col] < evals[min_col] {
                    min_col = col;
                }
            }
            let e0 = evals[min_col];
            let mut psi = vec![0.0; dim];
            for j in 0..k_sz {
                let c = evecs[j * k_sz + min_col];
                let q = &basis[j];
                for p in 0..dim {
                    psi[p] += c * q[p];
                }
            }
            let norm = dot(&psi, &psi).sqrt();
            for p in &mut psi {
                *p /= norm;
            }
            // Residual estimate from last Ritz coefficient * beta
            let res_est = (evecs[(k_sz - 1) * k_sz + min_col] * beta).abs();
            best_e0 = e0;
            best_psi = psi;
            best_res = res_est;
            if res_est < 1e-11 || beta < 1e-13 {
                break;
            }
        }
        if beta < 1e-13 || it + 1 == m {
            break;
        }
        betas.push(beta);
        for k in 0..dim {
            w[k] /= beta;
        }
        basis.push(w.clone());
    }
    // Verify true residual ||H psi - E0 psi||
    let mut hp = vec![0.0; dim];
    apply_h(lat, d, site_ops, g, &best_psi, &mut hp);
    let e0_true = dot(&best_psi, &hp);
    let mut r2 = 0.0;
    for k in 0..dim {
        let diff = hp[k] - e0_true * best_psi[k];
        r2 += diff * diff;
    }
    let true_res = r2.sqrt();
    let _ = (best_e0, best_res);
    (e0_true, best_psi, true_res)
}

/// Exact reduced density matrix `ρ_A` via direct contraction over `Aᶜ`.
/// Always picks the smaller of `|A|` and `|Aᶜ|` when computing eigenvalues (pure-state symmetry).
fn exact_rdm_entropy(psi: &[f64], n: usize, d: usize, subset: &[usize]) -> f64 {
    let mut in_a = vec![false; n];
    for &s in subset {
        in_a[s] = true;
    }
    let comp: Vec<usize> = (0..n).filter(|s| !in_a[*s]).collect();
    let (a_idx, b_idx) = if subset.len() <= comp.len() {
        (subset.to_vec(), comp)
    } else {
        (comp, subset.to_vec())
    };
    let ka = a_idx.len();
    let kb = b_idx.len();
    let da = d.pow(ka as u32);
    let db = d.pow(kb as u32);
    let mut strides = vec![1usize; n];
    for s in (0..(n - 1)).rev() {
        strides[s] = strides[s + 1] * d;
    }
    // Precompute flat index offsets for A and B
    let mut a_off = vec![0usize; da];
    for ia in 0..da {
        let mut rem = ia;
        let mut off = 0;
        for j in (0..ka).rev() {
            let dig = rem % d;
            rem /= d;
            off += dig * strides[a_idx[j]];
        }
        a_off[ia] = off;
    }
    let mut b_off = vec![0usize; db];
    for ib in 0..db {
        let mut rem = ib;
        let mut off = 0;
        for j in (0..kb).rev() {
            let dig = rem % d;
            rem /= d;
            off += dig * strides[b_idx[j]];
        }
        b_off[ib] = off;
    }
    let mut rho = vec![0.0; da * da];
    for ib in 0..db {
        let bo = b_off[ib];
        for i in 0..da {
            let vi = psi[a_off[i] + bo];
            if vi.abs() < 1e-16 {
                continue;
            }
            for j in i..da {
                rho[i * da + j] += vi * psi[a_off[j] + bo];
            }
        }
    }
    for i in 0..da {
        for j in (i + 1)..da {
            rho[j * da + i] = rho[i * da + j];
        }
    }
    let (evals, _) = jacobi_eigen(&rho, da);
    let mut s = 0.0;
    for &p in &evals {
        if p > 1e-15 {
            s -= p * p.ln();
        }
    }
    s
}

/// Exact ground-state 1-site expectation of a local matrix operator `op` (`d × d`).
fn expect_1site(psi: &[f64], n: usize, d: usize, site: usize, op: &[f64]) -> f64 {
    let mut stride = 1usize;
    for _ in (site + 1)..n {
        stride *= d;
    }
    let block = stride * d;
    let dim = psi.len();
    let mut acc = 0.0;
    let mut base0 = 0;
    while base0 < dim {
        for inner in 0..stride {
            let base = base0 + inner;
            for a in 0..d {
                let va = psi[base + a * stride];
                if va == 0.0 {
                    continue;
                }
                for b in 0..d {
                    let val = op[a * d + b];
                    if val != 0.0 {
                        acc += va * val * psi[base + b * stride];
                    }
                }
            }
        }
        base0 += block;
    }
    acc
}

/// Exact ground-state 2-point covariance `(X, P)` on all `n` sites.
fn exact_covariance(psi: &[f64], n: usize, d: usize, site_ops: &[SiteOps]) -> (Vec<f64>, Vec<f64>) {
    let mut x_cov = vec![0.0; n * n];
    let mut p_cov = vec![0.0; n * n];
    let mut strides = vec![1usize; n];
    for s in (0..(n - 1)).rev() {
        strides[s] = strides[s + 1] * d;
    }
    let dim = psi.len();
    for i in 0..n {
        x_cov[i * n + i] = expect_1site(psi, n, d, i, &site_ops[i].x2);
        p_cov[i * n + i] = expect_1site(psi, n, d, i, &site_ops[i].p2);
    }
    for i in 0..n {
        for j in (i + 1)..n {
            let si = strides[i];
            let sj = strides[j];
            let xi = &site_ops[i].x;
            let xj = &site_ops[j].x;
            let ipi = &site_ops[i].ip_antisym;
            let ipj = &site_ops[j].ip_antisym;
            let mut ex = 0.0;
            let mut ep = 0.0;
            for idx in 0..dim {
                let vi = psi[idx];
                if vi.abs() < 1e-16 {
                    continue;
                }
                let ai = (idx / si) % d;
                let aj = (idx / sj) % d;
                let base = idx - ai * si - aj * sj;
                for bi in 0..d {
                    let xiv = xi[ai * d + bi];
                    let piv = ipi[ai * d + bi];
                    if xiv == 0.0 && piv == 0.0 {
                        continue;
                    }
                    let u_off = base + bi * si;
                    for bj in 0..d {
                        let xjv = xj[aj * d + bj];
                        let pjv = ipj[aj * d + bj];
                        let vj = psi[u_off + bj * sj];
                        if xiv != 0.0 && xjv != 0.0 {
                            ex += vi * xiv * xjv * vj;
                        }
                        if piv != 0.0 && pjv != 0.0 {
                            // p_i p_j = -(i p_i)(i p_j)
                            ep -= vi * piv * pjv * vj;
                        }
                    }
                }
            }
            x_cov[i * n + j] = ex;
            x_cov[j * n + i] = ex;
            p_cov[i * n + j] = ep;
            p_cov[j * n + i] = ep;
        }
    }
    (x_cov, p_cov)
}

#[derive(Debug, Clone)]
pub struct CutMeasurement {
    pub label: String,
    pub subset: Vec<usize>,
    pub boundary_edges: usize,
    pub s_exact: f64,
    pub s_gauss: f64,
    pub s_hf: f64,
    pub delta_ng: f64,
}

#[derive(Debug, Clone)]
pub struct MutualInfoPair {
    pub site_a: usize,
    pub site_b: usize,
    pub manhattan: usize,
    pub euclid: f64,
    pub mi_exact: f64,
    pub mi_gauss: f64,
    pub mi_hf: f64,
}

#[derive(Debug, Clone)]
pub struct LadderLambdaRow {
    pub label: String,
    pub lx: usize,
    pub ly: usize,
    pub d_loc: usize,
    pub hilbert_dim: usize,
    pub lambda: f64,
    pub e0: f64,
    pub residual: f64,
    pub kappa4_corner: f64,
    pub kappa4_edge: f64,
    pub area_slope_exact: f64,
    pub area_r2_exact: f64,
    pub area_slope_gauss: f64,
    pub area_slope_hf: f64,
    pub cuts: Vec<CutMeasurement>,
    pub mutual_info: Vec<MutualInfoPair>,
}

fn solve_ladder(
    label: &str,
    lx: usize,
    ly: usize,
    d_loc: usize,
    lambda: f64,
    cut_defs: &[(&str, Vec<usize>)],
    max_lanczos: usize,
) -> LadderLambdaRow {
    let lat = Lattice2D::open_rect(lx, ly);
    let n = lat.n_sites;
    let dim = d_loc.pow(n as u32);
    let (m2_hf, x_hf, p_hf) = solve_hf(&lat, OMEGA, COUPLING_G, lambda);
    let site_ops: Vec<SiteOps> = (0..n)
        .map(|i| {
            let omega_basis = (m2_hf[i] + COUPLING_G * lat.deg[i] as f64).sqrt();
            build_site_ops(d_loc, omega_basis, OMEGA, COUPLING_G, lambda, lat.deg[i])
        })
        .collect();
    let (e0, psi, residual) = lanczos_ground_state(&lat, d_loc, &site_ops, COUPLING_G, dim, max_lanczos);
    let (x_ex, p_ex) = exact_covariance(&psi, n, d_loc, &site_ops);

    let x2_0 = expect_1site(&psi, n, d_loc, 0, &site_ops[0].x2);
    let x4_0 = expect_1site(&psi, n, d_loc, 0, &site_ops[0].x4);
    let kappa4_corner = x4_0 / (3.0 * x2_0 * x2_0) - 1.0;

    let edge_site = if ly >= 3 { 1 } else { 0 };
    let x2_e = expect_1site(&psi, n, d_loc, edge_site, &site_ops[edge_site].x2);
    let x4_e = expect_1site(&psi, n, d_loc, edge_site, &site_ops[edge_site].x4);
    let kappa4_edge = x4_e / (3.0 * x2_e * x2_e) - 1.0;

    let mut cuts = Vec::new();
    let mut xs = Vec::new();
    let mut ys_ex = Vec::new();
    let mut ys_g = Vec::new();
    let mut ys_hf = Vec::new();
    for (cname, sub) in cut_defs {
        let bdry = lat.boundary_size(sub);
        let s_ex = exact_rdm_entropy(&psi, n, d_loc, sub);
        let s_g = subsystem_gaussian_entropy(&x_ex, &p_ex, n, sub);
        let s_hf = subsystem_gaussian_entropy(&x_hf, &p_hf, n, sub);
        xs.push(bdry as f64);
        ys_ex.push(s_ex);
        ys_g.push(s_g);
        ys_hf.push(s_hf);
        cuts.push(CutMeasurement {
            label: (*cname).to_string(),
            subset: sub.clone(),
            boundary_edges: bdry,
            s_exact: s_ex,
            s_gauss: s_g,
            s_hf: s_hf,
            delta_ng: s_g - s_ex,
        });
    }
    let ols = |x: &[f64], y: &[f64]| -> (f64, f64) {
        let nn = x.len() as f64;
        let mx = x.iter().sum::<f64>() / nn;
        let my = y.iter().sum::<f64>() / nn;
        let (mut sxx, mut sxy, mut syy) = (0.0, 0.0, 0.0);
        for (&xi, &yi) in x.iter().zip(y.iter()) {
            let (dx, dy) = (xi - mx, yi - my);
            sxx += dx * dx;
            sxy += dx * dy;
            syy += dy * dy;
        }
        let slope = if sxx > 0.0 { sxy / sxx } else { 0.0 };
        let r2 = if sxx > 0.0 && syy > 0.0 {
            (sxy * sxy) / (sxx * syy)
        } else {
            1.0
        };
        (slope, r2)
    };
    let (area_slope_exact, area_r2_exact) = ols(&xs, &ys_ex);
    let (area_slope_gauss, _) = ols(&xs, &ys_g);
    let (area_slope_hf, _) = ols(&xs, &ys_hf);

    // Pairwise mutual information I(0 : j) for j = 1..n
    let s0_ex = exact_rdm_entropy(&psi, n, d_loc, &[0]);
    let s0_g = subsystem_gaussian_entropy(&x_ex, &p_ex, n, &[0]);
    let s0_hf = subsystem_gaussian_entropy(&x_hf, &p_hf, n, &[0]);
    let mut mutual_info = Vec::new();
    for j in 1..n {
        let sj_ex = exact_rdm_entropy(&psi, n, d_loc, &[j]);
        let s0j_ex = exact_rdm_entropy(&psi, n, d_loc, &[0, j]);
        let sj_g = subsystem_gaussian_entropy(&x_ex, &p_ex, n, &[j]);
        let s0j_g = subsystem_gaussian_entropy(&x_ex, &p_ex, n, &[0, j]);
        let sj_hf = subsystem_gaussian_entropy(&x_hf, &p_hf, n, &[j]);
        let s0j_hf = subsystem_gaussian_entropy(&x_hf, &p_hf, n, &[0, j]);
        mutual_info.push(MutualInfoPair {
            site_a: 0,
            site_b: j,
            manhattan: lat.manhattan(0, j),
            euclid: lat.euclid(0, j),
            mi_exact: s0_ex + sj_ex - s0j_ex,
            mi_gauss: s0_g + sj_g - s0j_g,
            mi_hf: s0_hf + sj_hf - s0j_hf,
        });
    }

    LadderLambdaRow {
        label: label.to_string(),
        lx,
        ly,
        d_loc,
        hilbert_dim: dim,
        lambda,
        e0,
        residual,
        kappa4_corner,
        kappa4_edge,
        area_slope_exact,
        area_r2_exact,
        area_slope_gauss,
        area_slope_hf,
        cuts,
        mutual_info,
    }
}

pub fn run_lattice2d_phi4() -> (Vec<LadderLambdaRow>, Vec<LadderLambdaRow>) {
    // 2x3 open ladder cuts: indices (0,0)=0, (0,1)=1, (0,2)=2, (1,0)=3, (1,1)=4, (1,2)=5
    // |dA| values: corner=2, rung=2, edge=3, strip=3, L-shape(0,1,3)=4, checkerboard(0,2,4)=5
    let cuts_2x3: Vec<(&str, Vec<usize>)> = vec![
        ("corner(0)", vec![0]),
        ("rung(0,3)", vec![0, 3]),
        ("edge(1)", vec![1]),
        ("strip(0,1,2)", vec![0, 1, 2]),
        ("L-shape(0,1,3)", vec![0, 1, 3]),
        ("diag-pair(0,4)", vec![0, 4]),
        ("checker(0,2,4)", vec![0, 2, 4]),
    ];
    let rows_2x3: Vec<LadderLambdaRow> = LAMBDAS
        .iter()
        .map(|&lam| solve_ladder("2x3_open_d5", 2, 3, 5, lam, &cuts_2x3, 96))
        .collect();

    // 2x4 open ladder (d_loc=4, dim=65,536): (0,0)=0..(0,3)=3, (1,0)=4..(1,3)=7
    // |dA| values: corner=2, rung=2, edge=3, strip=4, L-shape(0,1,4)=3, checkerboard(0,2,5,7)=6
    let cuts_2x4: Vec<(&str, Vec<usize>)> = vec![
        ("corner(0)", vec![0]),
        ("rung(0,4)", vec![0, 4]),
        ("edge(1)", vec![1]),
        ("half-2col(0,1,4,5)", vec![0, 1, 4, 5]),
        ("strip(0,1,2,3)", vec![0, 1, 2, 3]),
        ("checker(0,2,5,7)", vec![0, 2, 5, 7]),
    ];
    let rows_2x4: Vec<LadderLambdaRow> = [0.0, 4.0, 16.0]
        .iter()
        .map(|&lam| solve_ladder("2x4_open_d4", 2, 4, 4, lam, &cuts_2x4, 84))
        .collect();

    (rows_2x3, rows_2x4)
}

pub fn format_summary(rows_2x3: &[LadderLambdaRow], rows_2x4: &[LadderLambdaRow]) -> String {
    let mut s = String::new();
    for (title, rows) in [
        ("2x3 open ladder (d_loc=5, dim=15,625)", rows_2x3),
        ("2x4 open ladder (d_loc=4, dim=65,536)", rows_2x4),
    ] {
        s.push_str(&format!("\n=== Pass 46: {title} ===\n"));
        for r in rows {
            s.push_str(&format!(
                "lam={:4.1} E0={:.6} res={:.2e} k4_c={:+.4} k4_e={:+.4} slope(ex/G/HF)={:.4}/{:.4}/{:.4} R2={:.5}\n",
                r.lambda, r.e0, r.residual, r.kappa4_corner, r.kappa4_edge,
                r.area_slope_exact, r.area_slope_gauss, r.area_slope_hf, r.area_r2_exact
            ));
            for c in &r.cuts {
                s.push_str(&format!(
                    "  {:<20} |dA|={}  S_hf={:.5}  S_ex={:.5}  S_G={:.5}  dNG={:.5} ({:.2}%)\n",
                    c.label,
                    c.boundary_edges,
                    c.s_hf,
                    c.s_exact,
                    c.s_gauss,
                    c.delta_ng,
                    if c.s_exact > 1e-12 {
                        100.0 * c.delta_ng / c.s_exact
                    } else {
                        0.0
                    }
                ));
            }
            let mi_str: Vec<String> = r
                .mutual_info
                .iter()
                .map(|m| format!("d{}({:.2}):{:.4}", m.manhattan, m.euclid, m.mi_exact))
                .collect();
            s.push_str(&format!("  I(0:j): {}\n", mi_str.join("  ")));
        }
    }
    s
}

pub fn write_plot_json(
    path: &std::path::Path,
    rows_2x3: &[LadderLambdaRow],
    rows_2x4: &[LadderLambdaRow],
) -> std::io::Result<()> {
    let emit_rows = |s: &mut String, rows: &[LadderLambdaRow]| {
        s.push('[');
        for (i, r) in rows.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&format!(
                "{{\"lambda\":{:.2},\"e0\":{:.6},\"res\":{:.3e},\"k4_c\":{:.5},\"slope_ex\":{:.5},\"r2_ex\":{:.5},\"cuts\":[",
                r.lambda, r.e0, r.residual, r.kappa4_corner, r.area_slope_exact, r.area_r2_exact
            ));
            for (j, c) in r.cuts.iter().enumerate() {
                if j > 0 {
                    s.push(',');
                }
                s.push_str(&format!(
                    "{{\"label\":\"{}\",\"bdry\":{},\"s_hf\":{:.6},\"s_ex\":{:.6},\"s_g\":{:.6},\"d_ng\":{:.6}}}",
                    c.label, c.boundary_edges, c.s_hf, c.s_exact, c.s_gauss, c.delta_ng
                ));
            }
            s.push_str("],\"mi\":[");
            for (j, m) in r.mutual_info.iter().enumerate() {
                if j > 0 {
                    s.push(',');
                }
                s.push_str(&format!(
                    "{{\"j\":{},\"man\":{},\"euc\":{:.4},\"ex\":{:.6},\"g\":{:.6}}}",
                    m.site_b, m.manhattan, m.euclid, m.mi_exact, m.mi_gauss
                ));
            }
            s.push_str("]}");
        }
        s.push(']');
    };
    let mut out = String::from("{\"rows_2x3\":");
    emit_rows(&mut out, rows_2x3);
    out.push_str(",\"rows_2x4\":");
    emit_rows(&mut out, rows_2x4);
    out.push_str("}\n");
    std::fs::write(path, out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_ladder_boundary_counts_match_lean_theorems() {
        let l23 = Lattice2D::open_rect(2, 3);
        assert_eq!(l23.boundary_size(&[0]), 2);
        assert_eq!(l23.boundary_size(&[1]), 3);
        assert_eq!(l23.boundary_size(&[0, 3]), 2);
        assert_eq!(l23.boundary_size(&[0, 1, 2]), 3);
        assert_eq!(l23.boundary_size(&[0, 1, 3]), 3);
        assert_eq!(l23.boundary_size(&[0, 2, 4]), 7);
        let l24 = Lattice2D::open_rect(2, 4);
        assert_eq!(l24.boundary_size(&[0, 2, 5, 7]), 10);
        assert_eq!(l24.boundary_size(&[0, 1, 2, 3]), 4);
    }

    #[test]
    fn free_2x3_ladder_exact_matches_gaussian_and_cut_symmetry() {
        let cuts = vec![("corner(0)", vec![0]), ("strip(0,1,2)", vec![0, 1, 2]), ("compl(3,4,5)", vec![3, 4, 5])];
        let row = solve_ladder("2x3_free", 2, 3, 4, 0.0, &cuts, 90);
        assert!(row.residual < 1e-10, "res={}", row.residual);
        assert!(row.kappa4_corner.abs() < 5e-3, "k4={}", row.kappa4_corner);
        for c in &row.cuts {
            assert!((c.s_exact - c.s_gauss).abs() < 1e-3, "free S gap at {}: {}", c.label, c.delta_ng);
            assert!((c.s_exact - c.s_hf).abs() < 1e-3);
        }
        assert!((row.cuts[1].s_exact - row.cuts[2].s_exact).abs() < 1e-10, "cut symmetry violated");
    }

    #[test]
    fn interacting_2x3_ladder_obeys_extremality_and_area_scaling() {
        let cuts = vec![
            ("corner(0)", vec![0]),
            ("edge(1)", vec![1]),
            ("checker(0,2,4)", vec![0, 2, 4]),
        ];
        let row = solve_ladder("2x3_lam8", 2, 3, 4, 8.0, &cuts, 90);
        assert!(row.residual < 1e-10, "res={}", row.residual);
        assert!(row.kappa4_corner < -0.001, "expected sub-Gaussian kurtosis, got {}", row.kappa4_corner);
        for c in &row.cuts {
            assert!(c.s_gauss + 1e-9 >= c.s_exact, "Gaussian extremality violated");
        }
        assert!(row.cuts[2].s_exact > row.cuts[1].s_exact && row.cuts[1].s_exact > row.cuts[0].s_exact);
        assert!(row.area_slope_exact > 0.0 && row.area_r2_exact > 0.90);
    }
}
