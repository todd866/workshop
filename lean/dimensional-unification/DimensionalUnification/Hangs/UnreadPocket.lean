import DimensionalUnification.Hangs.FixedPrice

/-!
# The price of staying unread

`FixedPrice` has a rival that takes modes. `ProbeGame` has one that reads them. Here a pocket faces both. It keeps a pattern across its modes, mixed with
`t` modes' worth that carries no pattern and serves to hide it. A rival may take any `m` of the modes and look at any `t`.

## Theorems

* `card_le`, `price_exact`: a pocket of `s` modes keeps exactly `s - (m + t)` modes' worth of pattern, safe from the taking and unread by the looking.
  **So staying unread has a fixed price too, and the two prices add.** Neither depends on the size of the pocket.
* `hide_unread`: what `t` modes show is the same for every pattern. It comes about in equally many ways, so looking at them says nothing at all.
* `joining_saves_both`: joining two pockets saves both prices at once. So `FixedPrice` and `Settling` hold with `m + t` in place of `m`: a large pocket
  does better at keeping secrets as well as at keeping itself.

## Assumed

* The rival looks at whole modes, any `t` of them. A rival that can ask for a relation across many modes at once is stronger, and `ProbeGame` has that one.
* A mode has at least as many values as the pocket has modes, for `price_exact`. `card_le` needs no such thing.
* The part that hides the pattern is free: nothing outside the pocket is joined to it.

## Readings

* A pocket below `m + t` keeps nothing that is both safe and unread. So a small system can't have an inside of its own. That an inside of this kind is what
  an intelligence has is the programme's reading (premise 40).

## Not shown

The same in the prime whole, with phases and locks.

## Sources

`hide` is Shamir's way of sharing a secret (1979), with more than one value shared at once (Blakley and Meadows 1984; McEliece and Sarwate 1981). That both
prices add is standard for such schemes. The use in a contest for modes is ours.
-/

namespace DimensionalUnification.UnreadPocket

open DimensionalUnification.FixedPrice Polynomial
open scoped BigOperators

noncomputable section

variable {ι V Y G : Type*} [Fintype ι]

/-- The pattern `x` is settled by the modes that are left, whichever `m` are taken, and whatever the free part `y` was. -/
def Safe (m : ℕ) (write : V → Y → ι → G) : Prop :=
  ∀ A : Finset ι, Fintype.card ι ≤ A.card + m → ∀ x x' y y', (∀ i ∈ A, write x y i = write x' y' i) → x = x'

/-- A rival that looks at any `t` modes learns nothing: for any two patterns, what it sees comes about in equally many ways. -/
def Unread (t : ℕ) (write : V → Y → ι → G) : Prop :=
  ∀ T : Finset ι, T.card ≤ t → ∀ x x', ∃ e : Y ≃ Y, ∀ y, ∀ i ∈ T, write x y i = write x' (e y) i

/-- **What can be kept from both.** At most `s - (m + t)` modes' worth. -/
theorem card_le [DecidableEq ι] [Fintype V] [Fintype G] [Nonempty Y] {m t : ℕ} {write : V → Y → ι → G} (hm : Safe m write) (ht : Unread t write) :
    Fintype.card V ≤ Fintype.card G ^ (Fintype.card ι - (m + t)) := by
  rcases isEmpty_or_nonempty V with hX | ⟨⟨x₀⟩⟩
  · simp
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := Fintype.card ι - m) (by simp)
  obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq (s := A) (n := min t A.card) (min_le_right _ _)
  choose e he using fun x => ht T (by omega) x₀ x
  have hinj : Function.Injective fun (x : V) (i : ↥(A \ T)) => write x (e x y₀) i := by
    intro x x' h
    refine hm A (by omega) x x' (e x y₀) (e x' y₀) fun i hi => ?_
    by_cases hiT : i ∈ T
    · rw [← he x y₀ i hiT, ← he x' y₀ i hiT]
    · exact congrFun h ⟨i, Finset.mem_sdiff.2 ⟨hi, hiT⟩⟩
  have h1 := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hTA, hA, hT] at h1
  convert h1 using 2
  omega

variable {F : Type*} [Field F]

/-- The free part carries the low powers and the pattern the high ones. Every mode of the pocket has a value of the whole. -/
def hide (e : ι ↪ F) {r t : ℕ} (x : Fin r → F) (y : Fin t → F) (i : ι) : F := (poly y + X ^ t * poly x).eval (e i)

omit [Fintype ι] in
/-- It is `FixedPrice.spread`, with the free part first. -/
theorem hide_eq (e : ι ↪ F) {r t : ℕ} (x : Fin r → F) (y : Fin t → F) : hide e x y = spread e (Fin.append y x) := by
  funext i
  simp only [hide, spread, poly]
  congr 1
  rw [Fin.sum_univ_add]
  simp [Finset.mul_sum, pow_add, mul_left_comm]

/-- The pattern is settled by any modes that are left, if no more than `m` are taken. -/
theorem hide_safe (e : ι ↪ F) {m t : ℕ} (h : m + t ≤ Fintype.card ι) : Safe m (hide e (r := Fintype.card ι - (m + t)) (t := t)) := by
  intro A hA x x' y y' hxy
  have h1 : poly (Fin.append y x) = poly (Fin.append y' x') := by
    refine eq_of_degrees_lt_of_eval_index_eq A e.injective.injOn ((poly_degree _).trans_le ?_) ((poly_degree _).trans_le ?_) fun i hi => ?_
    · exact_mod_cast (by omega)
    · exact_mod_cast (by omega)
    · have := hxy i hi
      rwa [hide_eq, hide_eq] at this
  funext j
  have := congrArg (fun p => p.coeff (Fin.natAdd t j)) h1
  simpa only [poly_coeff, Fin.append_right] using this

omit [Fintype ι] in
/-- **Looking at `t` modes says nothing.** What they show comes about in equally many ways for every pattern. -/
theorem hide_unread [DecidableEq ι] (e : ι ↪ F) (r t : ℕ) : Unread t (hide e (r := r) (t := t)) := by
  intro T hT x x'
  let P : F[X] := Lagrange.interpolate T e fun i => (X ^ t * (poly x - poly x')).eval (e i)
  have hP : P.degree < t := (Lagrange.degree_interpolate_lt _ e.injective.injOn).trans_le (by exact_mod_cast hT)
  let a : Fin t → F := fun j => P.coeff j
  have ha : poly a = P := by
    ext n
    by_cases hn : n < t
    · exact poly_coeff a ⟨n, hn⟩
    · rw [coeff_eq_zero_of_degree_lt ((poly_degree a).trans_le (by exact_mod_cast not_lt.1 hn)),
        coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast not_lt.1 hn))]
  refine ⟨Equiv.addRight a, fun y i hi => ?_⟩
  have h1 : poly (y + a) = poly y + poly a := by simp [poly, add_mul, Finset.sum_add_distrib]
  have h2 : P.eval (e i) = (X ^ t * (poly x - poly x')).eval (e i) := Lagrange.eval_interpolate_at_node _ e.injective.injOn hi
  simp only [hide, Equiv.coe_addRight, h1, ha, eval_add, h2, eval_mul, eval_sub]
  ring

/-- **The price of both is exact.** In a pocket of `s` modes with `q ≥ s` values each, `q ^ (s - (m + t))` patterns can be safe from a rival that takes any
`m` modes and unread by one that looks at any `t`. No more can. -/
theorem price_exact [Fintype F] {m t : ℕ} (h : m + t ≤ Fintype.card ι) (hs : Fintype.card ι ≤ Fintype.card F) :
    IsGreatest {N : ℕ | ∃ (k : ℕ) (write : Fin N → (Fin k → F) → ι → F), Safe m write ∧ Unread t write}
      (Fintype.card F ^ (Fintype.card ι - (m + t))) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    have hc : Fintype.card (Fin (Fintype.card ι - (m + t)) → F) = Fintype.card F ^ (Fintype.card ι - (m + t)) := by simp
    refine ⟨t, fun k => hide e ((Fintype.equivFinOfCardEq hc).symm k), fun A hA x x' y y' hxy => ?_, fun T hT x x' => hide_unread e _ t T hT _ _⟩
    exact (Fintype.equivFinOfCardEq hc).symm.injective (hide_safe e h A hA _ _ y y' hxy)
  · rintro N ⟨k, write, h1, h2⟩
    simpa using card_le h1 h2

/-- So joining two pockets saves both prices at once, and the contest in `Settling` goes as before with `m + t` in place of `m`. -/
theorem joining_saves_both {m t s s' : ℕ} (hs : m + t ≤ s) (hs' : m + t ≤ s') :
    keeps (m + t) (s + s') = keeps (m + t) s + keeps (m + t) s' + (m + t) := joining_saves hs hs'

end

end DimensionalUnification.UnreadPocket

#print axioms DimensionalUnification.UnreadPocket.card_le
#print axioms DimensionalUnification.UnreadPocket.hide_safe
#print axioms DimensionalUnification.UnreadPocket.hide_unread
#print axioms DimensionalUnification.UnreadPocket.price_exact
#print axioms DimensionalUnification.UnreadPocket.joining_saves_both
