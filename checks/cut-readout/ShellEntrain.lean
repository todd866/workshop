import ShellContest

noncomputable section
namespace ShellEntrain
open OperatorNoise OperatorUpkeep ShellContest
open scoped ComplexConjugate

/-- A resonator relaxing toward one selected parent Fourier coefficient.
    Rotating frame, fresh zero receiver at each handoff. -/
def sync (z x : ℂ) := x + (z-x)/2

theorem relaxation (z x : ℂ) (n : ℕ) :
    z - (sync z)^[n] x = (z-x)/2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,← div_div,← ih]
    unfold sync
    ring

theorem energy (z : ℂ) :
    Complex.normSq (z-sync z 0) = Complex.normSq z / 4 ∧
    Complex.normSq (z+sync z 0) = 9 * Complex.normSq z / 4 := by
  rw [show z-sync z 0 = z/2 by unfold sync; ring,
      show z+sync z 0 = 3*z/2 by unfold sync; ring]
  simp [Complex.normSq_mul]
  norm_num

variable {k : ℕ}

/-- q is residual power fraction in the preceding mode. -/
def weight (q : ℝ) (i j : Fin k) := 1 - if j = i then 1-q else 0
def total (k : ℕ) (q : ℝ) := (k:ℝ) - 1 + q
def denom (q : ℝ) (p : Fin k → ℝ) (i : Fin k) := 1 - (1-q)*p i

theorem row (q : ℝ) (i : Fin k) :
    ∑ j, weight q i j = total k q := by
  simp [weight,Finset.sum_sub_distrib,total]
  ring

theorem power (q : ℝ) (p : Fin k → ℝ) (hs : ∑ j, p j = 1) (i : Fin k) :
    ∑ j, weight q i j * p j = denom q p i := by
  simp [weight,sub_mul,Finset.sum_sub_distrib,hs,ite_mul,denom]

theorem powersum (q : ℝ) (p : Fin k → ℝ) (hs : ∑ j, p j = 1) :
    ∑ i, denom q p i = total k q := by
  simp [denom,Finset.sum_sub_distrib,← Finset.mul_sum,hs,total]
  ring

/-- A doubly stochastic mixing of positive powers cannot decrease their product. -/
theorem smoothing (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (w : Fin k → Fin k → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (r : ∀ i, ∑ j, w i j = 1) (s : ∀ j, ∑ i, w i j = 1) :
    (∏ j, p j) ≤ ∏ i, ∑ j, w i j * p j := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => Finset.prod_nonneg (s := Finset.univ)
      (fun j _ => Real.rpow_nonneg (hp j).le (w i j)))
    (fun i _ => Real.geom_mean_le_arith_mean_weighted Finset.univ (w i) p
      (fun j _ => hw i j) (r i) (fun j _ => (hp j).le))
  rw [Finset.prod_comm] at h
  apply le_trans _ h
  exact le_of_eq (Finset.prod_congr rfl (fun j _ => by
    rw [← Real.rpow_sum_of_pos (hp j),s,Real.rpow_one]))

theorem balance (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq : 0 < q)
    (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    (∏ i, p i) * (total k q)^k ≤ ∏ i, denom q p i := by
  have t : 0 < total k q := by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold total
    linarith
  let w := fun i j : Fin k => weight q i j / total k q
  have pos (i j : Fin k) : 0 ≤ w i j := by
    apply div_nonneg _ t.le
    unfold weight
    split <;> linarith
  have r (i : Fin k) : ∑ j, w i j = 1 := by
    unfold w
    rw [← Finset.sum_div,row,div_self t.ne']
  have s (j : Fin k) : ∑ i, w i j = 1 := by
    simpa only [w,weight,eq_comm] using r j
  have e (i : Fin k) : ∑ j, w i j * p j = denom q p i / total k q := by
    simp only [w,div_mul_eq_mul_div,← Finset.sum_div,power q p hs]
  have h := smoothing p hp w pos r s
  simp_rw [e] at h
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact (le_div_iff₀ (by positivity)).mp h

/-- Sum over intact words grouped by final mode. There are n! words per last
    mode for k = n+1. A missing power gives no intact word. -/
def intact (n : ℕ) (q : ℝ) (p : Fin (n+1) → ℝ) :=
  (n.factorial : ℝ) * (∑ i, denom q p i) * (∏ j, p j) / (∏ i, denom q p i)

def best (n : ℕ) (q : ℝ) := (n.factorial : ℝ) / ((n:ℝ)+q)^n

theorem retentionBound (n : ℕ) (q : ℝ) (hq : 0 < q)
    (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) :
    intact n q p ≤ best n q := by
  have h := balance (n+1) (by omega) q hq p hp hs
  have eq : total (n+1) q = n+q := by unfold total; push_cast; ring
  rw [eq,pow_succ] at h
  have hp' : 0 < ∏ i, denom q p i := lt_of_lt_of_le
    (mul_pos (Finset.prod_pos (fun i _ => hp i)) (by positivity)) h
  unfold intact best
  rw [powersum q p hs,eq,div_le_div_iff₀ hp' (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ n.factorial))
  exact le_of_eq (by ring)

theorem flat (n : ℕ) (q : ℝ) (hq : 0 < q) :
    intact n q (fun _ => 1/((n:ℝ)+1)) = best n q := by
  have e (i : Fin (n+1)) :
      denom q (fun _ : Fin (n+1) => 1/((n:ℝ)+1)) i = (n+q)/((n:ℝ)+1) := by
    unfold denom
    field_simp
    ring
  unfold intact best
  simp only [e,Finset.prod_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,div_pow,one_pow,pow_succ]
  field_simp

def yieldCap (n : ℕ) (q H : ℝ) :=
  max 0 (((n:ℝ)+1)*(n+2)-(10/3)*H) * best n q

theorem tail (n : ℕ) (hn : 6 ≤ n) (H : ℝ) (hz : 0 ≤ H) :
    yieldCap n (1/4) H < 1 := by
  have a : (6:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  have r : best n (1/4) ≤ retain n := by
    unfold best retain
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ b.le (by linarith) n)
  have e : yieldCap n (1/4) H ≤ (4/3)*ceiling n 0 := by
    unfold yieldCap ceiling
    rw [sub_zero,max_eq_right (by positivity : 0 ≤ (n:ℝ)*(n+1)),← mul_assoc]
    apply mul_le_mul _ r (by unfold best; positivity) (by positivity)
    apply max_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show (0:ℝ) ≤ n+1 by positivity)]
  apply lt_of_le_of_lt (e.trans (mul_le_mul_of_nonneg_left
    (tailBound 6 n 0 (by decide) (by norm_num) hn) (by norm_num)))
  norm_num [ceiling,retain,Nat.factorial]

theorem controls :
    yieldCap 4 1 4 = 16/25 ∧ yieldCap 4 (9/4) 4 < 16/25 ∧
    1 < yieldCap 4 (1/4) 4 ∧ yieldCap 3 (1/4) 4 < yieldCap 4 (1/4) 4 := by
  norm_num [yieldCap,best,Nat.factorial]

theorem winner (n : ℕ) (H : ℝ) (single : n = 0 → 3 ≤ H)
    (multi : 1 ≤ n → 4 ≤ H) (ne : n ≠ 4) :
    yieldCap n (1/4) H < yieldCap 4 (1/4) 4 := by
  by_cases h : 6 ≤ n
  · exact (tail n h H (by linarith [multi (by omega)])).trans controls.2.2.1
  by_cases e : n = 0
  · subst n
    apply lt_trans _ controls.2.2.1
    have := single rfl
    norm_num [yieldCap,best,Nat.factorial]
    linarith
  have w : yieldCap n (1/4) H ≤ yieldCap n (1/4) 4 := by
    unfold yieldCap
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith [multi (by omega)]))
      (by unfold best; positivity)
  apply lt_of_le_of_lt w
  have : n ≤ 5 := by omega
  interval_cases n <;> first | contradiction | norm_num [yieldCap,best,Nat.factorial]

/-- For each possible last member, group the n! intact permutations.
    Each member supplies a power factor and all but the last a denominator. -/
theorem byLast (n : ℕ) (q : ℝ) (p : Fin (n+1) → ℝ)
    (hd : ∀ i, 0 < denom q p i) :
    (∑ i, (n.factorial:ℝ) * (∏ j, p j) /
      (∏ j ∈ Finset.univ.erase i, denom q p j)) = intact n q p := by
  unfold intact
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ (denom q p) (Finset.mem_univ i)]
  have e := (hd i).ne'
  rw [mul_right_comm (n.factorial:ℝ),mul_comm _ (denom q p i),
      mul_div_mul_left _ _ e]

/-- With equal powers, uniform slot marginals persist after a handoff. -/
theorem marginal (k : ℕ) (q : ℝ) (ht : 0 < total k q) (j : Fin k) :
    ∑ i, (1/(k:ℝ)) * (weight q i j / total k q) = 1/(k:ℝ) := by
  have h : ∑ i, weight q i j = total k q := by
    simpa only [weight,eq_comm] using row q j
  rw [← Finset.mul_sum,← Finset.sum_div,h,div_self ht.ne',mul_one]

/-- One unit per attempt plus w per handoff, successful or otherwise. -/
def paid (n : ℕ) (q H w : ℝ) := yieldCap n q H / (1+n*w)

theorem survives (w : ℝ) (l : 0 ≤ w) :
    1 < paid 4 (1/4) 4 w ↔ w < 18879/334084 := by
  unfold paid
  rw [lt_div_iff₀ (by positivity)]
  norm_num [yieldCap,best,Nat.factorial]
  constructor <;> intro <;> linarith

theorem paidWin (n : ℕ) (H w : ℝ) (single : n = 0 → 3 ≤ H)
    (multi : 1 ≤ n → 4 ≤ H) (ne : n ≠ 4)
    (l : 0 ≤ w) (u : w < 18879/334084) :
    paid n (1/4) H w < paid 4 (1/4) 4 w := by
  have a := (survives w l).mpr u
  by_cases h : 6 ≤ n
  · apply lt_trans _ a
    unfold paid
    rw [div_lt_iff₀ (by positivity)]
    linarith [tail n h H (by linarith [multi (by omega)]),
      show 0 ≤ (n:ℝ)*w by positivity]
  by_cases e : n = 0
  · subst n
    apply lt_trans _ a
    have := single rfl
    norm_num [paid,yieldCap,best,Nat.factorial]
    linarith
  have b : paid n (1/4) H w ≤ paid n (1/4) 4 w := by
    unfold paid yieldCap
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith [multi (by omega)]))
      (by unfold best; positivity)
  apply lt_of_le_of_lt b
  unfold paid
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : n ≤ 5 := by omega
  interval_cases n <;> first | contradiction | (norm_num [yieldCap,best,Nat.factorial]; linarith)

theorem geometry {V : Type} [DecidableEq V] (L : Finset (Finset V)) (h : ∀ t ∈ L, t.card = 4)
    (n : L.card = 5) (b : ℕ) (hb : 4*b ≤ (LoopContest.sites L).card)
    (w : ℝ) (hw : 0 ≤ w)
    (win : paid 4 (1/4) 4 w ≤ paid 4 (1/4) ((LoopContest.sites L).card-b : ℕ) w) :
    L = (LoopContest.sites L).powersetCard 4 := by
  have r := support L h (by omega) b hb
  have eq : (LoopContest.sites L).card-b = 4 := by
    by_contra e
    have v := r.1
    have z : (5:ℝ) ≤ (((LoopContest.sites L).card-b : ℕ) : ℝ) := by
      exact_mod_cast (show 5 ≤ (LoopContest.sites L).card-b by omega)
    unfold paid at win
    have d := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 1+(↑(4:ℕ):ℝ)*w)).mp win
    norm_num [yieldCap,best,Nat.factorial] at d
    rw [max_def] at d
    split at d <;> linarith
  have s := (r.2 eq).1
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨fun x hx =>
      Finset.mem_biUnion.mpr ⟨t,ht,hx⟩,h t ht⟩
  · rw [Finset.card_powersetCard,s,n]
    decide

/-- One rotating-frame update written in the laboratory coordinates. -/
def lab (u z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => u * (lab u z n + (u^n*z - lab u z n)/2)

theorem tracks (u z : ℂ) (n : ℕ) :
    lab u z n = u^n * (sync z)^[n] 0 := by
  induction n with
  | zero => simp [lab]
  | succ n ih =>
    rw [lab,ih,Function.iterate_succ_apply',pow_succ]
    unfold sync
    ring

/-- If a dark outcome spends a slot, only paths with n successful handoffs
    count. Their probability cancels the conditional advantage. -/
theorem fixedClock (n : ℕ) (q : ℝ) (h : 0 < q) :
    best n q * (((n:ℝ)+q)/(n+1))^n = retain (n+1) := by
  unfold best retain
  rw [Nat.factorial_succ]
  push_cast
  rw [div_pow,pow_succ]
  field_simp
  rw [← mul_pow,mul_one_div,div_self (by positivity),one_pow]

theorem waiting :
    (1 : ℝ) + 4 * (5/(4+1/4)) = 97/17 ∧
    (5/(1 + 4 * (5/(4+1/4)))) * paid 4 (1/4) 4 (1/20) < 1 ∧
    paid 4 (1/4) 4 (1/20) = 256000/250563 := by
  norm_num [paid,yieldCap,best,Nat.factorial]

/-- Extra opportunities after a silent response. At equal powers the
    silence probability is 3/(4k). Empty slots break intact inheritance. -/
def tries (r : ℕ) (d : ℝ) := ∑ j ∈ Finset.range (r+1), d^j

def limited (n r : ℕ) (H w : ℝ) :=
  paid n 1 H w * (tries r (3/(4*((n:ℝ)+1))))^n

theorem more (r : ℕ) (d : ℝ) :
    tries (r+1) d = tries r d + d^(r+1) := by
  unfold tries
  rw [Finset.sum_range_succ]

theorem retry :
    limited 4 1 4 (1/50) = 279841/270000 ∧
    limited 4 1 4 (3/100) = 279841/280000 ∧
    limited 4 2 4 (3/100) = 6911834503/6400000000 := by
  norm_num [limited,paid,yieldCap,best,Nat.factorial,tries,Finset.sum_range_succ]

/-- A finite waiting budget beats even the infinite-wait upper bound
    for rival sizes, charging the same work per handoff. -/
theorem finiteWin (n : ℕ) (H : ℝ) (single : n = 0 → 3 ≤ H)
    (multi : 1 ≤ n → 4 ≤ H) (ne : n ≠ 4) :
    paid n (1/4) H (3/100) < limited 4 2 4 (3/100) := by
  rw [retry.2.2]
  by_cases h : 6 ≤ n
  · apply lt_trans _ (show (1:ℝ) < 6911834503/6400000000 by norm_num)
    unfold paid
    rw [div_lt_iff₀ (by positivity)]
    linarith [tail n h H (by linarith [multi (by omega)]),Nat.cast_nonneg (α := ℝ) n]
  by_cases e : n = 0
  · subst n
    have := single rfl
    norm_num [paid,yieldCap,best,Nat.factorial]
    linarith
  have b : paid n (1/4) H (3/100) ≤ paid n (1/4) 4 (3/100) := by
    unfold paid yieldCap
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl (by linarith [multi (by omega)]))
      (by unfold best; positivity)
  apply lt_of_le_of_lt b
  have : n ≤ 5 := by omega
  interval_cases n <;> first | contradiction | norm_num [paid,yieldCap,best,Nat.factorial]

theorem missing (H : ℝ) (hz : 5 ≤ H) :
    paid 4 (1/4) H (3/100) < 1 := by
  unfold paid
  rw [div_lt_iff₀ (by positivity)]
  norm_num [yieldCap,best,Nat.factorial]
  rw [max_def]
  split <;> linarith

end ShellEntrain
