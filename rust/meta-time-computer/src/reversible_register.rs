//! 12-bit (`4,096`-state) reversible Fredkin/Toffoli circuit verification.
//!
//! Confirms exact bijection (round-trip fidelity `1.000000`, Shannon entropy drift `0.00e0`)
//! across reversible gate depths `N_rev ∈ {1, 8, 64, 512, 4096}`, versus irreversible
//! Landauer commit cost `b_commit * ln 2` (strictly independent of `N_rev`).

use crate::Rng;

pub const N_BITS: usize = 12;
pub const N_STATES: usize = 1 << N_BITS; // 4096

#[derive(Debug, Clone, Copy)]
enum Gate {
    Toffoli { c1: usize, c2: usize, tgt: usize },
    Fredkin { ctrl: usize, a: usize, b: usize },
}

impl Gate {
    #[inline]
    fn apply(self, x: u16) -> u16 {
        match self {
            Gate::Toffoli { c1, c2, tgt } => {
                if ((x >> c1) & 1) == 1 && ((x >> c2) & 1) == 1 {
                    x ^ (1 << tgt)
                } else {
                    x
                }
            }
            Gate::Fredkin { ctrl, a, b } => {
                if ((x >> ctrl) & 1) == 1 {
                    let ba = (x >> a) & 1;
                    let bb = (x >> b) & 1;
                    if ba != bb {
                        x ^ (1 << a) ^ (1 << b)
                    } else {
                        x
                    }
                } else {
                    x
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct CircuitDepthRow {
    pub n_rev: usize,
    pub roundtrip_fidelity: f64,
    pub entropy_drift_nats: f64,
    pub landauer_commit_1bit: f64,
    pub landauer_commit_4bit: f64,
    pub gates_per_ln2_1bit: f64,
}

#[derive(Debug, Clone)]
pub struct ReversibleRegisterResult {
    pub n_bits: usize,
    pub n_states: usize,
    pub max_entropy_drift: f64,
    pub rows: Vec<CircuitDepthRow>,
}

fn shannon_entropy(states: &[u16]) -> f64 {
    let mut counts = vec![0usize; N_STATES];
    for &s in states {
        counts[s as usize] += 1;
    }
    let nf = states.len() as f64;
    let mut h = 0.0_f64;
    for &c in &counts {
        if c > 0 {
            let p = (c as f64) / nf;
            h -= p * p.ln();
        }
    }
    h
}

fn make_circuit(depth: usize, seed: u64) -> Vec<Gate> {
    let mut rng = Rng::new(seed);
    let mut gates = Vec::with_capacity(depth);
    for i in 0..depth {
        let a = rng.next_usize(N_BITS);
        let mut b = rng.next_usize(N_BITS);
        while b == a {
            b = rng.next_usize(N_BITS);
        }
        let mut c = rng.next_usize(N_BITS);
        while c == a || c == b {
            c = rng.next_usize(N_BITS);
        }
        if i % 2 == 0 {
            gates.push(Gate::Toffoli { c1: a, c2: b, tgt: c });
        } else {
            gates.push(Gate::Fredkin { ctrl: a, a: b, b: c });
        }
    }
    gates
}

pub fn run_reversible_register_experiment() -> ReversibleRegisterResult {
    let initial: Vec<u16> = (0..(N_STATES as u16)).collect();
    let h0 = shannon_entropy(&initial);
    let ln2 = std::f64::consts::LN_2;

    let mut rows = Vec::new();
    let mut max_entropy_drift = 0.0_f64;

    for depth in [1usize, 8, 64, 512, 4096] {
        let gates = make_circuit(depth, 0x18_94_00_00 ^ (depth as u64));
        let mut state = initial.clone();
        for &g in &gates {
            for x in &mut state {
                *x = g.apply(*x);
            }
        }
        let h_after = shannon_entropy(&state);
        let drift = (h_after - h0).abs();
        if drift > max_entropy_drift {
            max_entropy_drift = drift;
        }
        // Inverse pass: every Toffoli and Fredkin gate is self-inverse!
        for &g in gates.iter().rev() {
            for x in &mut state {
                *x = g.apply(*x);
            }
        }
        let matches = state.iter().zip(initial.iter()).filter(|(a, b)| a == b).count();
        let roundtrip_fidelity = (matches as f64) / (N_STATES as f64);

        rows.push(CircuitDepthRow {
            n_rev: depth,
            roundtrip_fidelity,
            entropy_drift_nats: drift,
            landauer_commit_1bit: ln2,
            landauer_commit_4bit: 4.0 * ln2,
            gates_per_ln2_1bit: (depth as f64) / ln2,
        });
    }

    ReversibleRegisterResult {
        n_bits: N_BITS,
        n_states: N_STATES,
        max_entropy_drift,
        rows,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fredkin_toffoli_circuit_is_exact_bijection() {
        let res = run_reversible_register_experiment();
        assert_eq!(res.n_states, 4096);
        assert!(res.max_entropy_drift < 1e-12);
        for r in &res.rows {
            assert!((r.roundtrip_fidelity - 1.0).abs() < 1e-12);
        }
    }
}
