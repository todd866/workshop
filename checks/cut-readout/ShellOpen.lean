import Mathlib

namespace ShellOpen

/-- A single successful stride suffices for unbounded retained growth.
    k is the size, H the reset count, s the successful stride count.
    The four mutation proposals each have probability 1/100. -/
noncomputable def retained (k H s : ℝ) : ℝ :=
  (96/100) * (k*(k+1)-2*H) * (s/(k-1)) / (1+1/20+1/k)

theorem lower (k H s : ℝ) (hk : 4 ≤ k) (hH : H ≤ k+2) (hs : 1 ≤ s) :
    k/4 ≤ retained k H s := by
  have hp : 0 < k := by linarith
  have h1 : 0 < k-1 := by linarith
  have hi : 1/k ≤ 1/4 := by rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<4)]; linarith
  have hg : k*(k-1)/2 ≤ k*(k+1)-2*H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hp.le]
  have hf : k/2 ≤ (k*(k+1)-2*H)*(s/(k-1)) := by
    rw [← mul_div_assoc,le_div_iff₀ h1]
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ k*(k+1)-2*H by nlinarith)]
  unfold retained
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hi hp.le]

/-- Even team sizes 2*(n+2) already suffice. -/
theorem composite (n : ℕ) : ¬ Nat.Prime (2*(n+2)) := by
  intro h
  have e := (Nat.dvd_prime h).mp (show 2 ∣ 2*(n+2) by simp)
  omega

/-- X k t is the unnormalised mass at full persistence. -/
structure OpenPool (X : ℕ → ℕ → ℝ) (T : ℕ → ℝ) : Prop where
  founder : 0 < X 4 10
  next : ∀ k ≥ 4, ∀ t, 0 < X k t → 0 < X (k+1) (t+1)
  keep : ∀ (k : ℕ), 4 ≤ k → ∀ t, (k:ℝ)/4 * X k t ≤ X k (t+1)
  subset : ∀ k ≥ 4, ∀ t, X k t ≤ T t
  total : ∀ t, 0 < T t

variable {X : ℕ → ℕ → ℝ} {T : ℕ → ℝ}

theorem reach (c : OpenPool X T) (k : ℕ) (hk : 4 ≤ k) :
    0 < X k (k+6) := by
  induction k,hk using Nat.le_induction with
  | base => exact c.founder
  | succ k hk ih =>
    rw [show k+1+6 = k+6+1 by omega]
    exact c.next k hk _ ih

theorem survive (c : OpenPool X T) (k t : ℕ) (hk : 4 ≤ k) (ht : k+6 ≤ t) :
    0 < X k t := by
  induction t,ht using Nat.le_induction with
  | base => exact reach c k hk
  | succ t _ ih =>
    have : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact lt_of_lt_of_le (by positivity) (c.keep k hk t)

/-- An eventual upper bound on the common normalization would make
    a reachable composite lineage double its share indefinitely. -/
theorem spikes (c : OpenPool X T) (A : ℝ) (ha : 0 < A) (N : ℕ) :
    ∃ t ≥ N, A*T t < T (t+1) := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (4*A)
  let k := 2*(n+2)
  have hk : 4 ≤ k := by unfold k; omega
  have large : 2*A ≤ (k:ℝ)/4 := by unfold k; push_cast; linarith
  let b := N+k+6
  have pos : 0 < X k b := survive c k b hk (by unfold b; omega)
  have grow : ∀ i : ℕ, 2^i * X k b * T (b+i) ≤ X k (b+i) * T b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have p := survive c k (b+i) hk (by unfold b; omega)
      rw [pow_succ, ← Nat.add_assoc]
      calc
        _ ≤ 2^i * 2 * X k b * (A*T (b+i)) :=
          mul_le_mul_of_nonneg_left (h (b+i) (by unfold b; omega)) (by positivity)
        _ = 2*A*(2^i * X k b * T (b+i)) := by ring
        _ ≤ 2*A*(X k (b+i)*T b) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2*A*X k (b+i)*T b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right large p.le).trans (c.keep k hk _)) (c.total b).le
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (T b / X k b) (by norm_num : (1:ℝ)<2)
  have e := (grow i).trans (mul_le_mul_of_nonneg_right (c.subset k hk _) (c.total b).le)
  rw [mul_comm (T (b+i)) (T b)] at e
  exact (not_lt_of_ge (le_of_mul_le_mul_right e (c.total _))) ((div_lt_iff₀ pos).mp hi)

/-- B is all mass up to a fixed cutoff. Local mutations bound inflow. -/
theorem escape (c : OpenPool X T) (B : ℕ → ℝ) (C ε : ℝ)
    (hc : 0 < C) (he : 0 < ε) (locality : ∀ t, B (t+1) ≤ C*T t) (N : ℕ) :
    ∃ t ≥ N, B t / T t < ε := by
  obtain ⟨t,ht,h⟩ := spikes c (C/ε) (by positivity) N
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at h
  refine ⟨t+1, by omega, (div_lt_iff₀ (c.total _)).mpr ?_⟩
  linarith [locality t]

/-- Direct count of covering strides, with no primality input. -/
def covers (k : ℕ) : ℕ :=
  ((List.range k).filter fun d => Nat.gcd d k == 1).length

theorem counts : covers 12 = 4 ∧ covers 13 = 12 ∧ covers 14 = 6 ∧
    covers 15 = 8 ∧ covers 16 = 8 ∧ covers 17 = 16 := by decide

/-- Full persistence, minimal entropy cost at each size. -/
theorem valley :
    let top := retained 13 5 (covers 13)
    retained 12 5 (covers 12) < top ∧ retained 14 5 (covers 14) < top ∧
    retained 15 5 (covers 15) < top ∧ retained 16 6 (covers 16) < top ∧
    top < retained 17 6 (covers 17) := by
  obtain ⟨a,b,c,d,e,f⟩ := counts
  norm_num [a,b,c,d,e,f,retained]

end ShellOpen
