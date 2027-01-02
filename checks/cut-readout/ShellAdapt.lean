import ShellEntrain

noncomputable section
namespace ShellAdapt
open ShellEntrain OperatorUpkeep

/-- n = k-1. g is a signed coherent amplitude, w is the probability of
    continuing after silence. Positive excess power is normalized. -/
def power (g : ℝ) := (1+g)^2
def scale (n : ℕ) (g : ℝ) := 1 + max 0 (power g-1)/(n+1)
def retry (n : ℕ) (g w : ℝ) := w * max 0 (1-power g)/(n+1)
def bill (n : ℕ) (g z : ℝ) := 1 + g^2/20 + (n:ℝ)*z/((n+1)*(1-z))
def score (n : ℕ) (H g w : ℝ) :=
  yieldCap n 1 H / ((scale n g * (1-retry n g w))^n * bill n g (retry n g w))

theorem limits (n : ℕ) (g w : ℝ) (l : 0 ≤ w) (u : w ≤ 1) :
    1 ≤ scale n g ∧ 0 ≤ retry n g w ∧ retry n g w ≤ 1/((n:ℝ)+1) := by
  unfold scale retry
  refine ⟨le_add_of_nonneg_right (by positivity),by positivity,?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ max 0 (1-power g))).trans
    (by rw [one_mul]; exact max_le (by norm_num) (by unfold power; nlinarith))

theorem noHelp (n : ℕ) (H g w : ℝ) (h : 0 ≤ g ∨ w = 0) :
    score n H g w ≤ yieldCap n 1 H := by
  have e : retry n g w = 0 := by
    rcases h with h|h
    · simp [retry,max_eq_left (show 1-power g ≤ 0 by unfold power; nlinarith)]
    · simp [retry,h]
  unfold score
  rw [e]
  simp only [sub_zero,mul_one,bill,mul_zero,zero_div,add_zero]
  apply div_le_self (by unfold yieldCap best; positivity)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (limits n g 0 le_rfl (by norm_num)).1) (by nlinarith)

theorem start : score 4 4 0 0 = 16/25 ∧ score 4 4 0 1 = 16/25 ∧
    score 4 4 (-1) 0 < 16/25 ∧ score 4 4 (-1) 1 = 5/4 := by
  norm_num [score,scale,retry,bill,power,yieldCap,best,Nat.factorial]

theorem growing (g w : ℝ) (l : 0 ≤ w) (h : 1 < score 4 4 g w) :
    g < 0 ∧ 0 < w := by
  by_contra e
  have d : 0 ≤ g ∨ w = 0 := by
    by_cases q : 0 ≤ g
    · exact Or.inl q
    · exact Or.inr (le_antisymm (not_lt.mp (fun k => e ⟨not_le.mp q,k⟩)) l)
  have a := noHelp 4 4 g w d
  norm_num [yieldCap,best,Nat.factorial] at a
  linarith

theorem bound (n : ℕ) (hn : 1 ≤ n) (H g w : ℝ) (l : 0 ≤ w) (u : w ≤ 1) :
    score n H g w ≤ yieldCap n 0 H := by
  obtain ⟨hs,hz,ht⟩ := limits n g w l u
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have r := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp ht
  have f : 0 < 1 - retry n g w := by nlinarith
  have b : 1 ≤ bill n g (retry n g w) := by
    unfold bill
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have a : (n:ℝ) ≤ (n+1)*(scale n g * (1-retry n g w)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left f.le hs) (by positivity : 0 ≤ (n:ℝ)+1))
    nlinarith
  unfold score yieldCap best
  rw [add_zero,← mul_div_assoc,div_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [← mul_assoc,← mul_pow]
  exact (pow_le_pow_left₀ p.le a n).trans
    (le_mul_of_one_le_right (by positivity) b)

theorem big (n : ℕ) (hn : 6 ≤ n) (H : ℝ) (hz : 0 ≤ H) :
    yieldCap n 0 H < 1 := by
  have a : (6:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  have r : best n 0 = retain n := by
    unfold best retain
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,add_zero]
  have e : yieldCap n 0 H ≤ (4/3)*ceiling n 0 := by
    unfold yieldCap ceiling
    rw [r,sub_zero,max_eq_right (by positivity : 0 ≤ (n:ℝ)*(n+1)),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold retain; positivity)
    apply max_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show (0:ℝ) ≤ n+1 by positivity)]
  apply lt_of_le_of_lt (e.trans (mul_le_mul_of_nonneg_left
    (tailBound 6 n 0 (by decide) (by norm_num) hn) (by norm_num)))
  norm_num [ceiling,retain,Nat.factorial]

theorem four (H g w : ℝ) (hH : 4 ≤ H) (l : 0 ≤ w) (u : w ≤ 1) :
    score 3 H g w ≤ 32/27 := by
  obtain ⟨hs,hz,ht⟩ := limits 3 g w l u
  set z := retry 3 g w
  norm_num at ht
  have f : 0 < 1-z := by linarith
  have p : 0 < scale 3 g := by linarith
  have t : (1-z)*bill 3 g z = 1-z/4 + g^2/20*(1-z) := by
    unfold bill
    push_cast
    field_simp
    ring
  have r : 15/16 ≤ (1-z)*bill 3 g z := by
    rw [t]
    nlinarith [mul_nonneg (sq_nonneg g) f.le]
  have d : (1:ℝ)^3*((3/4)^2*(15/16)) ≤ (scale 3 g*(1-z))^3*bill 3 g z := by
    rw [mul_pow,show (1-z)^3 = (1-z)^2*(1-z) by ring,mul_assoc,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hs 3)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 2) r (by norm_num) (by positivity))
      (by norm_num) (by positivity)
  unfold score
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) d)).mpr
  have e : yieldCap 3 1 H ≤ yieldCap 3 1 4 := by
    unfold yieldCap
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith)) (by unfold best; positivity)
  apply le_trans e
  norm_num [yieldCap,best,Nat.factorial]
  linarith

theorem five (H g w : ℝ) (hH : 5 ≤ H) (l : 0 ≤ w) (u : w ≤ 1) :
    score 4 H g w ≤ 32/27 := by
  obtain ⟨hs,hz,ht⟩ := limits 4 g w l u
  set z := retry 4 g w
  norm_num at ht
  have f : 0 < 1-z := by linarith
  have p : 0 < scale 4 g := by linarith
  have t : (1-z)*bill 4 g z = 1-z/5 + g^2/20*(1-z) := by
    unfold bill
    push_cast
    field_simp
    ring
  have r : 24/25 ≤ (1-z)*bill 4 g z := by
    rw [t]
    nlinarith [mul_nonneg (sq_nonneg g) f.le]
  have d : (1:ℝ)^4*((4/5)^3*(24/25)) ≤ (scale 4 g*(1-z))^4*bill 4 g z := by
    rw [mul_pow,show (1-z)^4 = (1-z)^3*(1-z) by ring,mul_assoc,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hs 4)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 3) r (by norm_num) (by positivity))
      (by norm_num) (by positivity)
  unfold score
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) d)).mpr
  have e : yieldCap 4 1 H ≤ yieldCap 4 1 5 := by
    unfold yieldCap
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith)) (by unfold best; positivity)
  apply le_trans e
  norm_num [yieldCap,best,Nat.factorial]
  linarith

theorem rivals (n : ℕ) (H g w : ℝ) (l : 0 ≤ w) (u : w ≤ 1)
    (s : n = 0 → 3 ≤ H) (a : 1 ≤ n → 4 ≤ H) (other : n = 4 → 5 ≤ H) :
    score n H g w ≤ 32/27 := by
  by_cases h : 6 ≤ n
  · exact (bound n (by omega) H g w l u).trans
      ((big n h H (by linarith [a (by omega)])).le.trans (by norm_num))
  by_cases t : n = 0
  · subst n
    have e := s rfl
    have z : yieldCap 0 1 H = 0 := by
      norm_num [yieldCap,best,Nat.factorial]
      linarith
    simp [score,z]
    norm_num
  by_cases f : n = 3
  · subst n
    exact four H g w (a (by decide)) l u
  by_cases g4 : n = 4
  · subst n; exact five H g w (other rfl) l u
  apply le_trans (bound n (by omega) H g w l u)
  have m : 4 ≤ H := a (by omega)
  have j : n ≤ 5 := by omega
  have k : yieldCap n 0 H ≤ yieldCap n 0 (if n = 4 then 5 else 4) := by
    unfold yieldCap
    apply mul_le_mul_of_nonneg_right _ (by unfold best; positivity)
    apply max_le_max le_rfl
    split
    · linarith [other (by assumption)]
    · linarith
  apply le_trans k
  interval_cases n <;> first | contradiction | norm_num [yieldCap,best,Nat.factorial]

/-- Every birth has a 1% chance of attempting one of four directions,
    each direction equally likely. Boundary attempts stay put. -/
theorem noStrictStart (g w : ℝ) (oneChange : g = 0 ∨ w = 0) :
    score 4 4 g w ≤ score 4 4 0 0 := by
  have d : 0 ≤ g ∨ w = 0 := oneChange.imp (fun h => h.ge) id
  apply le_trans (noHelp 4 4 g w d)
  rw [start.1]
  norm_num [yieldCap,best,Nat.factorial]

theorem seed (neutral delayed target : ℕ → ℝ) (h : neutral 0 = 1)
    (waitStep : neutral 0 * score 4 4 0 0 / 400 ≤ delayed 1)
    (gainStep : delayed 1 * score 4 4 0 1 / 400 ≤ target 2)
    (keep : ∀ t, target t * score 4 4 (-1) 1 * (99/100) ≤ target (t+1)) (n : ℕ) :
    (1/390625:ℝ)*(99/80)^n ≤ target (n+2) := by
  rw [h,start.1] at waitStep
  rw [start.2.1] at gainStep
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    have e := keep (n+2)
    rw [start.2.2.2] at e
    rw [pow_succ,← mul_assoc]
    change _ ≤ target (n+2+1)
    linarith

theorem recover : (1000:ℝ) < 1/390625 * (99/80)^100 := by norm_num

theorem beatsRivals (n : ℕ) (h : 500 ≤ n) :
    (100:ℝ)*(32/27)^(n+2) < 1/390625*(99/80)^n := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [show 500+2 = 100*5+2 by decide,pow_add,pow_mul,show 500 = 100*5 by decide,pow_mul]
    norm_num
  | succ n _ ih =>
    rw [show n+1+2 = n+2+1 by omega,pow_succ (32/27:ℝ) (n+2),pow_succ (99/80:ℝ) n]
    have a : (0:ℝ) < (99/80)^n := by positivity
    linarith

/-- B counts non-subtractive or rigid descendants in the efficient geometry.
    Every such birth comes from a low-rate parent or a mutation. -/
theorem leakage (B T : ℕ → ℝ) (init : B 0 = 1)
    (pos : ∀ i, 0 ≤ B i)
    (step : ∀ i, B (i+1) ≤ 16/25 * B i + T (i+1)/100)
    (n : ℕ) :
    9/25 * (∑ i ∈ Finset.range n, B (i+1)) ≤
      16/25 + (∑ i ∈ Finset.range n, T (i+1))/100 := by
  have e := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at e
  have v := Finset.sum_range_succ' B n
  rw [Finset.sum_range_succ,init] at v
  linarith [pos n]

theorem share (bad allBorn : ℝ)
    (h : 9/25 * bad ≤ 16/25 + allBorn/100) (large : 1000 ≤ allBorn) :
    bad < 3/100 * allBorn := by linarith

/-- Combine mutation flux, growth and leakage. B and T count absolute
    masses within the seeded five-shell morphology. -/
theorem takeover (neutral delayed target B T : ℕ → ℝ)
    (h : neutral 0 = 1) (init : B 0 = 1)
    (waitStep : neutral 0 * score 4 4 0 0 / 400 ≤ delayed 1)
    (gainStep : delayed 1 * score 4 4 0 1 / 400 ≤ target 2)
    (keep : ∀ t, target t * score 4 4 (-1) 1 * (99/100) ≤ target (t+1))
    (subset : ∀ t, target t ≤ T t)
    (pos : ∀ i, 0 ≤ B i) (total : ∀ i, 0 ≤ T i)
    (step : ∀ i, B (i+1) ≤ 16/25 * B i + T (i+1)/100)
    (n : ℕ) (hn : 102 ≤ n) :
    (∑ i ∈ Finset.range n, B (i+1)) < 3/100 * (∑ i ∈ Finset.range n, T (i+1)) := by
  apply share _ _ (leakage B T init pos step n)
  have e := (recover.le.trans (seed neutral delayed target h waitStep gainStep keep 100)).trans
    (subset (100+2))
  exact e.trans (Finset.single_le_sum (f := fun i => T (i+1)) (fun i _ => total _)
    (show 101 ∈ Finset.range n from Finset.mem_range.mpr hn))

theorem intermediate :
    score 4 4 (-1/2) (1/2) > score 4 4 0 0 ∧
    score 4 4 (-1/2) 1 > score 4 4 (-1/2) (1/2) ∧
    score 4 4 (-1) 1 > score 4 4 (-1/2) 1 := by
  norm_num [score,scale,retry,bill,power,yieldCap,best,Nat.factorial]

end ShellAdapt
