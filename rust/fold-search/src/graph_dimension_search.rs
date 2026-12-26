//! Search 4: Emergent spectral dimension & holographic bridge efficiency across graph topologies.

use std::f64::consts::PI;

/// Metrics for one oscillator-coupling graph topology.
#[derive(Debug, Clone)]
pub struct GraphMetrics {
    pub name: String,
    pub n_nodes: usize,
    pub avg_degree: f64,
    pub lambda_min: f64,
    pub lambda_2: f64,
    pub efficiency: f64,
    pub spectral_dim_eff: f64,
    pub cheeger_est: f64,
    pub family: &'static str,
}

/// Complete output of Search 4.
#[derive(Debug, Clone)]
pub struct GraphDimensionReport {
    pub expander_trials: usize,
    pub graphs: Vec<GraphMetrics>,
    pub best_expander_name: String,
    pub best_expander_efficiency: f64,
}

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
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn laplacian(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<f64>> {
    let mut l = vec![vec![0.0_f64; n]; n];
    for &(u, v) in edges {
        if u != v {
            l[u][u] += 1.0;
            l[v][v] += 1.0;
            l[u][v] -= 1.0;
            l[v][u] -= 1.0;
        }
    }
    l
}

/// Real symmetric Jacobi eigensolver returning sorted eigenvalues and optional Fiedler vector.
fn jacobi_eig(mut a: Vec<Vec<f64>>, need_vecs: bool) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = a.len();
    let mut v = vec![vec![0.0_f64; n]; n];
    if need_vecs {
        for i in 0..n {
            v[i][i] = 1.0;
        }
    }
    let max_sweeps = 60 * n;
    for _ in 0..max_sweeps {
        let mut max_off = 0.0_f64;
        let (mut p, mut q) = (0usize, 1usize);
        for i in 0..n {
            for j in (i + 1)..n {
                let val = a[i][j].abs();
                if val > max_off {
                    max_off = val;
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1.0e-11 {
            break;
        }
        let diff = a[q][q] - a[p][p];
        let theta = if diff.abs() < 1.0e-16 {
            0.25 * PI
        } else {
            0.5 * (2.0 * a[p][q] / diff).atan()
        };
        let (s, c) = theta.sin_cos();
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        if need_vecs {
            for k in 0..n {
                let vkp = v[k][p];
                let vkq = v[k][q];
                v[k][p] = c * vkp - s * vkq;
                v[k][q] = s * vkp + c * vkq;
            }
        }
    }
    let mut pairs: Vec<(f64, usize)> = (0..n).map(|i| (a[i][i], i)).collect();
    pairs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap_or(std::cmp::Ordering::Equal));
    let vals: Vec<f64> = pairs.iter().map(|&(e, _)| e).collect();
    let vecs: Vec<Vec<f64>> = if need_vecs {
        pairs
            .iter()
            .map(|&(_, idx)| (0..n).map(|r| v[r][idx]).collect())
            .collect()
    } else {
        Vec::new()
    };
    (vals, vecs)
}

fn evaluate_graph(name: &str, family: &'static str, n: usize, edges: &[(usize, usize)], full: bool) -> GraphMetrics {
    let avg_deg = (2.0 * (edges.len() as f64)) / (n as f64);
    let (eigs, vecs) = jacobi_eig(laplacian(n, edges), full);
    let lmin = eigs[0];
    let l2 = eigs[1].max(0.0);
    let eff = if avg_deg > 0.0 { l2 / avg_deg } else { 0.0 };

    // Heat-kernel effective spectral dimension at diffusion scale where P(t) = 0.40.
    let p_of_t = |t: f64| -> f64 { eigs.iter().map(|&lam| (-lam * t).exp()).sum::<f64>() / (n as f64) };
    let mut lo = 1.0e-4_f64;
    let mut hi = 100.0_f64;
    for _ in 0..50 {
        let mid = (lo * hi).sqrt();
        if p_of_t(mid) > 0.40 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let t_star = (lo * hi).sqrt();
    let num: f64 = eigs.iter().map(|&lam| lam * (-lam * t_star).exp()).sum();
    let den: f64 = eigs.iter().map(|&lam| (-lam * t_star).exp()).sum();
    let d_s = if den > 0.0 { 2.0 * t_star * (num / den) } else { 0.0 };

    // Cheeger ratio estimate from Fiedler sweep cut (normalized by subset size).
    let mut cheeger = 0.0_f64;
    if full && vecs.len() > 1 {
        let fiedler = &vecs[1];
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&i, &j| {
            fiedler[i]
                .partial_cmp(&fiedler[j])
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let mut in_s = vec![false; n];
        let mut best_h = f64::INFINITY;
        for s_size in 1..=(n / 2) {
            in_s[order[s_size - 1]] = true;
            let mut cut = 0usize;
            for &(u, v) in edges {
                if in_s[u] != in_s[v] {
                    cut += 1;
                }
            }
            let h = (cut as f64) / (s_size as f64);
            if h < best_h {
                best_h = h;
            }
        }
        cheeger = best_h;
    }

    GraphMetrics {
        name: name.to_string(),
        n_nodes: n,
        avg_degree: avg_deg,
        lambda_min: lmin,
        lambda_2: l2,
        efficiency: eff,
        spectral_dim_eff: d_s,
        cheeger_est: cheeger,
        family,
    }
}

fn ring_edges(n: usize) -> Vec<(usize, usize)> {
    (0..n).map(|i| (i, (i + 1) % n)).collect()
}

fn torus2d_edges(w: usize, h: usize) -> Vec<(usize, usize)> {
    let mut e = Vec::new();
    for x in 0..w {
        for y in 0..h {
            let u = x * h + y;
            e.push((u, ((x + 1) % w) * h + y));
            e.push((u, x * h + ((y + 1) % h)));
        }
    }
    e
}

fn torus3d_edges(side: usize) -> Vec<(usize, usize)> {
    let mut e = Vec::new();
    let idx = |x: usize, y: usize, z: usize| (x * side + y) * side + z;
    for x in 0..side {
        for y in 0..side {
            for z in 0..side {
                let u = idx(x, y, z);
                e.push((u, idx((x + 1) % side, y, z)));
                e.push((u, idx(x, (y + 1) % side, z)));
                e.push((u, idx(x, y, (z + 1) % side)));
            }
        }
    }
    e
}

fn hypercube_edges(dim: usize) -> Vec<(usize, usize)> {
    let n = 1usize << dim;
    let mut e = Vec::new();
    for u in 0..n {
        for b in 0..dim {
            let v = u ^ (1usize << b);
            if u < v {
                e.push((u, v));
            }
        }
    }
    e
}

fn complete_edges(n: usize) -> Vec<(usize, usize)> {
    let mut e = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            e.push((i, j));
        }
    }
    e
}

fn binary_tree_edges(n: usize) -> Vec<(usize, usize)> {
    let mut e = Vec::new();
    for i in 0..n {
        let l = 2 * i + 1;
        let r = 2 * i + 2;
        if l < n {
            e.push((i, l));
        }
        if r < n {
            e.push((i, r));
        }
    }
    e
}

fn prime_resonance_edges(n: usize) -> Vec<(usize, usize)> {
    let mut primes = Vec::new();
    let mut cand = 2usize;
    while primes.len() < n {
        let mut ok = true;
        let mut d = 2usize;
        while d * d <= cand {
            if cand % d == 0 {
                ok = false;
                break;
            }
            d += 1;
        }
        if ok {
            primes.push(cand);
        }
        cand += 1;
    }
    let mut e = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            let pi = primes[i];
            let pj = primes[j];
            let gap = pj - pi;
            let sum = pi + pj;
            let is_pow2 = sum.is_power_of_two();
            let cunningham = (2 * pi + 1 == pj) || (2 * pi - 1 == pj);
            if gap <= 6 || is_pow2 || cunningham {
                e.push((i, j));
            }
        }
    }
    e
}

fn random_4regular_edges(n: usize, rng: &mut Xorshift64) -> Vec<(usize, usize)> {
    let mut edges = Vec::with_capacity(2 * n);
    let mut adj = vec![vec![false; n]; n];
    let add = |u: usize, v: usize, adj: &mut Vec<Vec<bool>>, edges: &mut Vec<(usize, usize)>| {
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        adj[a][b] = true;
        adj[b][a] = true;
        edges.push((a, b));
    };
    for i in 0..n {
        add(i, (i + 1) % n, &mut adj, &mut edges);
        add(i, (i + 2) % n, &mut adj, &mut edges);
    }
    let m = edges.len();
    for _ in 0..220 {
        let i = rng.next_usize(m);
        let j = rng.next_usize(m);
        if i == j {
            continue;
        }
        let (u, v) = edges[i];
        let (x, y) = edges[j];
        if u == x || u == y || v == x || v == y {
            continue;
        }
        if !adj[u][x] && !adj[v][y] {
            adj[u][v] = false;
            adj[v][u] = false;
            adj[x][y] = false;
            adj[y][x] = false;
            let e1 = if u < x { (u, x) } else { (x, u) };
            let e2 = if v < y { (v, y) } else { (y, v) };
            adj[e1.0][e1.1] = true;
            adj[e1.1][e1.0] = true;
            adj[e2.0][e2.1] = true;
            adj[e2.1][e2.0] = true;
            edges[i] = e1;
            edges[j] = e2;
        }
    }
    edges
}

/// Run Search 4 across spatial grids, hypercubes, trees, prime-resonance graphs, and 200 expanders.
pub fn run() -> GraphDimensionReport {
    let mut graphs = vec![
        evaluate_graph("1D Ring C_27", "Spatial", 27, &ring_edges(27), true),
        evaluate_graph("2D Torus 4x4 (16)", "Spatial", 16, &torus2d_edges(4, 4), true),
        evaluate_graph("3D Torus 3x3x3 (27)", "Spatial", 27, &torus3d_edges(3), true),
        evaluate_graph("4D Hypercube Q_4 (16)", "High-D", 16, &hypercube_edges(4), true),
        evaluate_graph("5D Hypercube Q_5 (32)", "High-D", 32, &hypercube_edges(5), true),
        evaluate_graph("Binary Tree (15)", "Hyperbolic", 15, &binary_tree_edges(15), true),
        evaluate_graph("Prime Resonance (16)", "Prime", 16, &prime_resonance_edges(16), true),
        evaluate_graph("Prime Resonance (24)", "Prime", 24, &prime_resonance_edges(24), true),
        evaluate_graph("Complete K_16", "Complete", 16, &complete_edges(16), true),
    ];

    let trials = 200usize;
    let mut rng = Xorshift64(0xE89A_4DE1_2026);
    let mut best_l2 = -1.0_f64;
    let mut best_edges = Vec::new();
    let mut best_trial = 0usize;
    for t in 0..trials {
        let edges = random_4regular_edges(16, &mut rng);
        let m = evaluate_graph("tmp", "Expander", 16, &edges, false);
        if m.lambda_2 > best_l2 {
            best_l2 = m.lambda_2;
            best_edges = edges;
            best_trial = t;
        }
    }
    let best_name = format!("4-Reg Expander #{} (16)", best_trial);
    let best_m = evaluate_graph(&best_name, "Expander", 16, &best_edges, true);
    let best_eff = best_m.efficiency;
    graphs.push(best_m);

    GraphDimensionReport {
        expander_trials: trials,
        graphs,
        best_expander_name: best_name,
        best_expander_efficiency: best_eff,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_laplacian_spectra_and_expander_beats_grids() {
        let rep = run();
        let k16 = rep.graphs.iter().find(|g| g.name == "Complete K_16").unwrap();
        let q4 = rep.graphs.iter().find(|g| g.name == "4D Hypercube Q_4 (16)").unwrap();
        let t2 = rep.graphs.iter().find(|g| g.name == "2D Torus 4x4 (16)").unwrap();
        let r1 = rep.graphs.iter().find(|g| g.name == "1D Ring C_27").unwrap();
        let exp = rep.graphs.iter().find(|g| g.family == "Expander").unwrap();
        assert!(k16.lambda_min.abs() < 1.0e-9);
        assert!((k16.lambda_2 - 16.0).abs() < 1.0e-6);
        assert!((q4.lambda_2 - 2.0).abs() < 1.0e-6);
        // On n=16, 2D Torus 4x4 is isomorphic to Q_4 (both lambda_2 = 2.0).
        assert!((t2.lambda_2 - q4.lambda_2).abs() < 1.0e-6);
        assert!(exp.cheeger_est >= t2.cheeger_est);
        assert!(rep.best_expander_efficiency > r1.efficiency);
    }
}
