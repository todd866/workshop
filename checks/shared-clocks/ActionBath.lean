import ActionExchange

namespace ActionBath
open ActionExchange

-- Two nonnegative integer counters hold the unused portion of R.
noncomputable def ways (R : ℕ) (z : ℝ) : ℕ := R + 1 - ⌈z⌉₊

theorem count (R : ℕ) (z : ℝ) :
    (Finset.range (R+1) |>.filter (fun j => j + ⌈z⌉₊ ≤ R)).card = ways R z := by
  have h : (Finset.range (R+1) |>.filter (fun j => j + ⌈z⌉₊ ≤ R)) =
      Finset.range (ways R z) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, ways]
    omega
  rw [h, Finset.card_range]

theorem decreasing (R : ℕ) {a b : ℝ} (h : a ≤ b) : ways R b ≤ ways R a :=
  Nat.sub_le_sub_left (Nat.ceil_mono h) _

theorem resolved (R : ℕ) (a b : ℝ) (ha : 0 ≤ a) (h : a + 1 ≤ b)
    (hr : ⌈b⌉₊ ≤ R) : ways R b < ways R a := by
  have hh : (⌈a⌉₊:ℝ) < ⌈b⌉₊ :=
    lt_of_lt_of_le (Nat.ceil_lt_add_one ha) (h.trans (Nat.le_ceil b))
  have ht : ⌈a⌉₊ < ⌈b⌉₊ := by exact_mod_cast hh
  unfold ways
  omega

def Quiet (x y : ℝ) : Prop :=
  ∀ k m R : ℕ, 0 < k → ⌈(k:ℝ)*x+m⌉₊ ≤ R →
    released (fun z => (ways R z : ℝ)) x y k m ≤ 0

theorem amplify (x y : ℝ) (hx : 0 < x) (hq : Quiet x y) (k : ℕ) (hk : 0 < k) :
    OrderedAt x y k := by
  intro m
  have aux : ∀ d : ℕ, 0 < d →
      let A := (d:ℝ)*(k*x)
      let C := (d:ℝ)*m
      let R := ⌈A+C⌉₊
      ((ways R A:ℝ) - ways R C) * ((d:ℝ)*(k*y) - C) ≤ 0 := by
    intro d hd
    have hh := hq (d*k) (d*m) ⌈((d*k:ℕ):ℝ)*x+((d*m:ℕ):ℝ)⌉₊ (by positivity) le_rfl
    unfold released at hh
    push_cast at hh
    simp only [mul_assoc] at hh
    exact hh
  constructor
  · intro h
    obtain ⟨d,hd⟩ := exists_nat_gt (1/((m:ℝ)-k*x))
    have hp := sub_pos.mpr h
    have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
    have hh := aux d (by exact_mod_cast hd')
    dsimp only at hh
    have hlt := resolved ⌈(d:ℝ)*(k*x)+d*m⌉₊ ((d:ℝ)*(k*x)) (d*m)
      (by positivity) (by nlinarith [(div_lt_iff₀ hp).mp hd])
      (Nat.ceil_mono (le_add_of_nonneg_left (by positivity)))
    by_contra! bad
    exact (not_lt.mpr hh) (mul_pos (sub_pos.mpr (by exact_mod_cast hlt))
      (sub_pos.mpr (mul_lt_mul_of_pos_left bad hd')))
  · intro h
    obtain ⟨d,hd⟩ := exists_nat_gt (1/((k:ℝ)*x-m))
    have hp := sub_pos.mpr h
    have hd' : (0:ℝ) < d := lt_trans (by positivity) hd
    have hh := aux d (by exact_mod_cast hd')
    dsimp only at hh
    have hlt := resolved ⌈(d:ℝ)*(k*x)+d*m⌉₊ ((d:ℝ)*m) (d*(k*x))
      (by positivity) (by nlinarith [(div_lt_iff₀ hp).mp hd])
      (Nat.ceil_mono (le_add_of_nonneg_right (by positivity)))
    by_contra! bad
    exact (not_lt.mpr hh) (mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast hlt))
      (sub_neg.mpr (mul_lt_mul_of_pos_left bad hd')))

theorem clocks (N M u v E F : ℝ) (hn : 0 < N) (hm : 0 < M)
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < F) :
    Quiet (N*u/(M*v)) (N*E/(M*F)) ↔ E/u = F/v := by
  rw [← staticClocks N M u v E F hn hm hu hv hf]
  constructor
  · exact amplify _ _ (by positivity)
  · intro h k m R hk _
    have ha := h k hk m
    unfold released
    rcases lt_trichotomy ((k:ℝ)*(N*u/(M*v))) m with l|e|g
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by dsimp; exact_mod_cast decreasing R l.le)) (sub_nonpos.mpr (ha.1 l))
    · rw [e, sub_self, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by dsimp; exact_mod_cast decreasing R g.le)) (sub_nonneg.mpr (ha.2 g))

-- Conditional on the other bits, one site and the first counter.
-- lo and hi are their respective capacities at site values false and true.
def flip (hi : ℕ) (p : Bool × ℕ) : Bool × ℕ :=
  if p.2 ≤ hi then (!p.1,p.2) else p

theorem flipTwice (hi : ℕ) (p : Bool × ℕ) : flip hi (flip hi p) = p := by
  rcases p with ⟨a,j⟩
  by_cases h : j ≤ hi <;> simp [flip,h]

theorem valid (lo hi j : ℕ) (h : hi ≤ lo) (a : Bool)
    (hj : j ≤ if a then hi else lo) :
    j ≤ if (flip hi (a,j)).1 then hi else lo := by
  cases a <;> simp [flip] at * <;> split_ifs <;> simp_all
  omega

-- In a closed finite reversible model the uniform law is stationary,
-- and a nonuniform full law cannot relax to uniform via permutations.
theorem variation {ι : Type} [Fintype ι] (σ : Equiv.Perm ι) (p : ι → ℝ) (c : ℝ) :
    ∑ i, (p (σ i)-c)^2 = ∑ i, (p i-c)^2 :=
  Equiv.sum_comp σ (fun i => (p i-c)^2)

-- One counter has exactly one completion for either admissible string.
theorem oneCounter (x y : ℝ) (k m : ℕ) :
    released (fun _ => 1) x y k m = 0 := by simp [released]
end ActionBath
