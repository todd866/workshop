import Mathlib

/-! Word gates in reversible carrier circuits. See KIT_VOCAB.md for the
communicating class, population model and scope of the finite certificates. -/
namespace KitVocab
open Finset

section Words
variable {W : Type} [Fintype W]

/-- Sum the willing count over all assignments of words to the h sites. -/
theorem marks (f : W → ℕ) (n : ℕ) :
    ∑ x : Fin (n+1) → W, ∑ j, f (x j) =
      (n+1) * (Fintype.card W)^n * ∑ w, f w := by
  induction n with
  | zero =>
    let e := Fin.consEquiv (fun _ : Fin 1 => W)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [e]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1+1) => W)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have row (w : W) :
        (∑ x : Fin (n+1) → W, ∑ j, f ((e (w,x)) j)) =
        Fintype.card W^(n+1) * f w + (n+1)*Fintype.card W^n * ∑ v, f v := by
      change (∑ x : Fin (n+1) → W, ∑ j, f (Fin.cons (α := fun _ => W) w x j)) = _
      simp_rw [Fin.sum_univ_succ (n := n+1), Fin.cons_zero, Fin.cons_succ]
      rw [sum_add_distrib, ih]
      simp
    simp_rw [row]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, pow_succ]
    ring

theorem detached (f : W → ℕ) (n : ℕ) :
    (∑ x : Fin (n+1) → W, ∑ j, f (x j)) * n.factorial =
      (n+1).factorial * ((∑ w, f w) * Fintype.card W^n) := by
  rw [marks, Nat.factorial_succ]
  ring

/-- A gate vetoing every full word must differ from the permissive
table in at least the cardinality of the entire full-word fibre. -/
theorem edits {X : Type} [Fintype X] [DecidableEq X] (embed : W ↪ X)
    (gate : X → Bool) (off : ∀ w, gate (embed w) = false) :
    Fintype.card W ≤ (univ.filter (fun x => gate x = false)).card := by
  have h : univ.map embed ⊆ univ.filter (fun x => gate x = false) := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hx
    simp [off]
  simpa using card_le_card h

theorem full_words (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2^k := by simp
end Words

section Selection
variable {I : Type} [Fintype I]

/-- For any distribution of companion types, the lower margin is preserved. -/
theorem uniform_margin (w a b : I → ℝ) (d : ℝ) (hw : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (edge : ∀ i, d ≤ a i - b i) :
    d ≤ (∑ i, w i*a i) - ∑ i, w i*b i := by
  rw [← sum_sub_distrib]
  calc
    d = ∑ i, w i*d := by rw [← sum_mul, norm, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (edge i) (hw i)

/-- A uniform margin relative to a bounded rival amplifies odds on every
interior step, even if companion frequencies change. -/
theorem odds {a b d x : ℝ} (ha : d ≤ a-b) (hb : 0 < b) (hu : b ≤ 2)
    (hd : 0 ≤ d) (hx : 0 ≤ x) :
    (1+d/2)*x ≤ x*a/b := by
  rw [le_div_iff₀ hb]
  have h : (1+d/2)*b ≤ a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h hx]

theorem growth {x : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ j, q*x j ≤ x (j+1)) (t : ℕ) :
    q^t*x 0 ≤ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (step t)

/-- If the two conditional returns have the stated limits, this is the
asymptotic invasion test for a full-word veto. -/
theorem threshold (r c : ℝ) :
    0 < r*(1-2/3)+(1-r)*(2/3-2/3)-c ↔ 3*c < r := by
  constructor <;> intro h <;> linarith

/-- A partial full-word veto leaves a positive limiting fraction of
permitted words. An identical live return then loses any positive fee. -/
theorem partial_loss {r u v c : ℝ} (hc : 0 < c) :
    r*(u-u)+(1-r)*(v-v)-c < 0 := by linarith
/-- Under independent, equally likely mutations, the mass of successful
tables is bounded by the probability of flipping all full-word entries.
Every additional unrestricted bit splits mass without growing it. -/
theorem sum_all_mutations (p : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), p^i * (1-p)^(n-i) * (n.choose i : ℝ)) = 1 := by
  rw [← add_pow, show p+(1-p)=1 by ring, one_pow]

theorem mutation_ceiling {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (n full : ℕ) (ways : ℕ → ℕ) (cap : ∀ i, ways i ≤ n.choose i) :
    (∑ i ∈ range (n+1), p^(full+i) * (1-p)^(n-i) * (ways i : ℝ)) ≤ p^full := by
  calc
    _ ≤ ∑ i ∈ range (n+1), p^full * (p^i*(1-p)^(n-i)*(n.choose i : ℝ)) := by
      apply sum_le_sum
      intro i _
      rw [pow_add, mul_assoc, mul_assoc, mul_assoc]
      have hp := sub_nonneg.mpr hi
      gcongr
      exact cap i
    _ = _ := by rw [← mul_sum, sum_all_mutations, mul_one]

end Selection

section Recoding
variable {X : Type} [DecidableEq X]

/-- Apply the same baseline-plus-exceptions convention separately to each height. -/
def recode (ref : X) (g : X → Bool) (i : X) :=
  if i = ref then g ref else xor (g ref) (g i)

theorem recode_twice (ref : X) (g : X → Bool) :
    recode ref (recode ref g) = g := by
  funext i
  by_cases h : i = ref
  · subst i; simp [recode]
  · cases a : g ref <;> cases b : g i <;> simp [recode, h, a, b]

theorem flip_pivot (ref : X) (g : X → Bool) (i : X) :
    recode ref (Function.update g ref (!(g ref))) i = !(recode ref g i) := by
  by_cases h : i = ref
  · subst i; simp [recode]
  · cases a : g ref <;> cases b : g i <;> simp [recode, h, a, b]

theorem uniform_cost (m : ℕ) (p : ℝ) (h : p = 1/2) (d : ℕ) (hd : d ≤ m) :
    p^d*(1-p)^(m-d) = (1/2:ℝ)^m := by
  rw [h, show (1:ℝ)-1/2=1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hd]

theorem rare_gap :
    (80000000000000:ℝ)*(1/100)^8 < (1/100:ℝ)*(1-1/100)^14 := by norm_num

end Recoding
end KitVocab
