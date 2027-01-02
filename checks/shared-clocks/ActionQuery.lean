import ActionBath

namespace ActionQuery

-- Each call can add at most one unit of sensitivity to an unknown real input.
inductive Reach {X : Type} [PseudoMetricSpace X] : ℕ → (ℝ → X) → Prop
  | start (a : X) : Reach 0 (fun _ => a)
  | step {n : ℕ} {f : ℝ → X} (prior : Reach n f) (G : ℝ → X → X)
      (bound : ∀ t s a b, dist (G t a) (G s b) ≤ dist a b + |t-s|) :
      Reach (n+1) (fun t => G t (f t))

theorem sensitivity {X : Type} [PseudoMetricSpace X] {n : ℕ} {f : ℝ → X}
    (h : Reach n f) (t s : ℝ) : dist (f t) (f s) ≤ n * |t-s| := by
  induction h with
  | start a => simp
  | step prior G bound ih =>
    exact (bound t s _ _).trans (by push_cast; linarith)

def Can (z : ℝ) (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : PseudoMetricSpace X) (f : ℝ → X) (out : X → ℝ),
    Reach n f ∧ (∀ a b, |out a-out b| ≤ dist a b) ∧
      ∀ t, out (f t) = Real.sin (z*t)

theorem lower {z : ℝ} {n : ℕ} (h : Can z n) : |z| ≤ n := by
  obtain ⟨X,inst,f,out,hr,ho,he⟩ := h
  have hd : HasDerivAt (fun t : ℝ => Real.sin (z*t)) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul z).sin
  have hl := norm_deriv_le_of_lip' (f := fun t : ℝ => Real.sin (z*t)) (x₀ := 0)
    (Nat.cast_nonneg (α := ℝ) n) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← he, ← he]
      exact (ho _ _).trans (sensitivity hr t 0))
  rwa [hd.deriv, Real.norm_eq_abs] at hl

theorem turns (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
    Reach n (fun t : ℝ => (n:ℝ)*(a*t)) := by
  induction n with
  | zero => simpa using (Reach.start (0:ℝ))
  | succ n ih =>
    have step := Reach.step ih (fun t x => x+a*t) (by
      intro t s x y
      rw [Real.dist_eq, Real.dist_eq, show x+a*t-(y+a*s) = x-y+a*(t-s) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (t-s)]))
    simpa [add_mul] using step

theorem exactCost (z : ℝ) (n : ℕ) : Can z n ↔ ⌈|z|⌉₊ ≤ n := by
  rw [Nat.ceil_le]
  refine ⟨lower, fun h => ?_⟩
  by_cases hn : n = 0
  · subst n
    have hz : z = 0 := abs_nonpos_iff.mp (by simpa using h)
    subst z
    exact ⟨ℝ, inferInstance, fun _ => 0, Real.sin, Reach.start 0,
      fun a b => by rw [Real.dist_eq]; exact Real.abs_sin_sub_sin_le a b, by simp⟩
  have hp : (0:ℝ) < n := by positivity
  refine ⟨ℝ, inferInstance, _, Real.sin,
    turns (z/n) (by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact h) n,
    fun a b => by rw [Real.dist_eq]; exact Real.abs_sin_sub_sin_le a b, ?_⟩
  intro t
  congr 1
  field_simp

noncomputable def charge (z : ℝ) : ℕ := by
  classical
  exact Nat.find (show ∃ n, Can z n from ⟨_, (exactCost z _).mpr le_rfl⟩)

theorem price (z : ℝ) (hz : 0 ≤ z) : charge z = ⌈z⌉₊ := by
  classical
  unfold charge
  apply le_antisymm
  · apply Nat.find_min'
    rw [exactCost, abs_of_nonneg hz]
  · have t := Nat.find_spec (show ∃ n, Can z n from ⟨_, (exactCost z _).mpr le_rfl⟩)
    rw [exactCost] at t
    exact (show ⌈z⌉₊ = ⌈|z|⌉₊ by rw [abs_of_nonneg hz]).trans_le t

def Passive (x y : ℝ) : Prop :=
  ∀ k m R : ℕ, 0 < k → charge (k*x+m) ≤ R →
    ActionExchange.released (fun z => ((R+1-charge z : ℕ) : ℝ)) x y k m ≤ 0

theorem bridge (x y : ℝ) (hx : 0 < x) : Passive x y ↔ ActionBath.Quiet x y := by
  unfold Passive ActionBath.Quiet ActionExchange.released ActionBath.ways
  apply forall_congr'
  intro k
  apply forall_congr'
  intro m
  apply forall_congr'
  intro R
  simp only [price _ (show 0 ≤ (k:ℝ)*x + m by positivity),
    price _ (show 0 ≤ (k:ℝ)*x by positivity), price _ (Nat.cast_nonneg (α := ℝ) m)]

theorem static (N M u v E F : ℝ) (hn : 0 < N) (hm : 0 < M)
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < F) :
    Passive (N*u/(M*v)) (N*E/(M*F)) ↔ E/u = F/v := by
  rw [bridge _ _ (by positivity)]
  exact ActionBath.clocks N M u v E F hn hm hu hv hf

-- A single output signal can be cancelled by opposite rotations.
theorem opposite (z : ℝ) : Can (z + -z) 0 := by simp [exactCost]

-- Many copies of the same marginal need no more parallel depth.
theorem onePort (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (∀ _ : Fin (n+1), Can x (charge x)) ∧
    (Can ((n+1:ℕ)*x) (charge x) ↔ ((n+1:ℕ):ℝ)*x ≤ (charge x:ℝ)) := by
  constructor
  · intro _
    rw [exactCost, price x hx.le, abs_of_pos hx]
  · rw [exactCost, abs_of_pos (by positivity), Nat.ceil_le]

-- If only maximum single-site depth is charged, a slower bundle of
-- many sites gets more completions than one faster site at every y.
theorem parallel (x y : ℝ) (hx : 1 < x) :
    ∃ m R : ℕ, 0 < m ∧ charge x ≤ R ∧
      0 < (((R+1-charge x : ℕ):ℝ) - ((R+1-charge 1 : ℕ):ℝ)) * (y-m) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 y)
  have hp : (0:ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hy := lt_of_le_of_lt (le_max_right _ _) hm
  have hc : charge 1 < charge x := by
    rw [price _ (by norm_num), price _ (by linarith)]
    norm_num
    rw [Nat.lt_ceil]
    simpa using hx
  refine ⟨m, charge x, by exact_mod_cast hp, le_rfl, ?_⟩
  apply mul_pos_of_neg_of_neg _ (sub_neg.mpr hy)
  apply sub_neg.mpr
  exact_mod_cast (show charge x+1-charge x < charge x+1-charge 1 by omega)

-- A finite-error test at just two opposing probe angles.
theorem approximate {X : Type} [PseudoMetricSpace X] {n : ℕ} {f : ℝ → X}
    (h : Reach n f) (out : X → ℝ) (ho : ∀ a b, |out a-out b| ≤ dist a b)
    (z δ ε : ℝ) (hd : 0 < δ)
    (plus : |out (f δ) - Real.sin (z*δ)| ≤ ε)
    (minus : |out (f (-δ)) - Real.sin (z*(-δ))| ≤ ε) :
    (Real.sin (z*δ) - ε)/δ ≤ n := by
  have hh := (ho _ _).trans (sensitivity h δ (-δ))
  rw [abs_of_pos (by linarith : 0 < δ - -δ)] at hh
  rw [mul_neg, Real.sin_neg] at minus
  rw [div_le_iff₀ hd]
  linarith [(abs_le.mp plus).1, (abs_le.mp minus).2, (abs_le.mp hh).2]

-- Independent phase multipliers on the all-excited branch.
theorem branch (x θ : ℝ) (k m : ℕ) :
    Complex.exp (Complex.I * x * θ)^k * Complex.exp (Complex.I * θ)^m =
    Complex.exp (Complex.I * ((k:ℂ)*x+m) * θ) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring
end ActionQuery
