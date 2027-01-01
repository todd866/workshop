import Mathlib

/- Interval certificates for an asynchronous two-port race. The local times
   and the geometry of the axes are justified in CLOCK_RAY_RACE.md. -/
namespace RayRace
noncomputable section

/-- The first coordinate counts moves into the quadrant. On the near axis,
    segment q+1 has already travelled q boundary edges. The origin is unused. -/
structure Front (wins : ℕ → ℕ → Prop) (t : ℕ → ℕ → ℝ)
    (a b A B gap : ℝ) : Prop where
  near : ∀ q : ℕ, wins 0 (q+1) ∧ q*b ≤ t 0 (q+1) ∧ t 0 (q+1) ≤ gap + q*B
  far : ∀ p : ℕ, ¬ wins (p+1) 0
  offer : ∀ p q : ℕ, wins p (q+1) → t (p+1) (q+1) ≤ t p (q+1) + A
  fromParent : ∀ p q : ℕ, wins (p+1) (q+1) →
    (wins p (q+1) ∧ t p (q+1) + a ≤ t (p+1) (q+1)) ∨
    (wins (p+1) q ∧ t (p+1) q + b ≤ t (p+1) (q+1))

variable {w : ℕ → ℕ → Prop} {t : ℕ → ℕ → ℝ} {a b A B g : ℝ}

theorem earliest (f : Front w t a b A B g) (p q : ℕ) (h : w p (q+1)) :
    p*a + q*b ≤ t p (q+1) := by
  induction p generalizing q with
  | zero => simpa using (f.near q).2.1
  | succ p ih =>
    induction q with
    | zero =>
      rcases f.fromParent p 0 h with r | r
      · have k := ih 0 r.1
        push_cast at k ⊢
        linarith [r.2]
      · exact (f.far p r.1).elim
    | succ q jh =>
      rcases f.fromParent p (q+1) h with r | r
      · have k := ih (q+1) r.1
        push_cast at k ⊢
        linarith [r.2]
      · have k := jh r.1
        push_cast at k ⊢
        linarith [r.2]

/-- Along this route our worst time minus the opponent's best increases.
    A strict win at the target therefore protects the whole route. -/
theorem protectedPath (f : Front w t a b A B g) (q n : ℕ) (u v : ℝ)
    (late : ∀ p : ℕ, ¬ w (p+1) (q+1) → p*u + (q+1:ℕ)*v ≤ t (p+1) (q+1))
    (order : u ≤ A)
    (beats : g + q*B + (n+1:ℕ)*A < n*u + (q+1:ℕ)*v) :
    w (n+1) (q+1) ∧ t (n+1) (q+1) ≤ g + q*B + (n+1:ℕ)*A := by
  induction n with
  | zero =>
    have offer := f.offer 0 q (f.near q).1
    have k := (f.near q).2.2
    have ub : t 1 (q+1) ≤ g + q*B + (0+1:ℕ)*A := by
      push_cast
      linarith
    exact ⟨by by_contra lose; exact (not_lt_of_ge (late 0 lose)) (ub.trans_lt beats), ub⟩
  | succ n ih =>
    have prev : g + q*B + (n+1:ℕ)*A < n*u + (q+1:ℕ)*v := by
      push_cast at beats ⊢
      linarith
    obtain ⟨won,lim⟩ := ih prev
    have offer := f.offer (n+1) q won
    have ub : t (n+1+1) (q+1) ≤ g + q*B + (n+1+1:ℕ)*A := by
      push_cast at lim ⊢
      linarith
    exact ⟨by by_contra lose; exact (not_lt_of_ge (late (n+1) lose)) (ub.trans_lt beats), ub⟩

theorem sector {c d C D : ℝ} (f : Front w t a b A B g)
    (other : Front (fun i j => ¬ w j i) (fun i j => t j i) d c D C g)
    (order : c ≤ A) (p q : ℕ)
    (beats : g + q*B + (p+1:ℕ)*A < p*c + (q+1:ℕ)*d) :
    w (p+1) (q+1) := by
  apply (protectedPath f q p c d ?_ order beats).1
  intro i lose
  simpa [add_comm] using earliest other (q+1) i lose

theorem reverseSector {c d C D : ℝ} (f : Front w t a b A B g)
    (other : Front (fun i j => ¬ w j i) (fun i j => t j i) d c D C g)
    (order : b ≤ D) (p q : ℕ)
    (beats : g + p*C + (q+1:ℕ)*D < q*b + (p+1:ℕ)*a) :
    ¬ w (p+1) (q+1) := by
  apply (protectedPath other p q b a ?_ order beats).1
  intro i lose
  simpa [add_comm] using earliest f (p+1) i (not_not.mp lose)

theorem layer1000H (f : Front w t 26754 43737 26790 43813 100)
    (other : Front (fun i j => ¬ w j i) (fun i j => t j i) 54028 23407 54037 23414 100)
    (p q : ℕ) (sum : p+q = 999) (hq : 247 ≤ q) :
    w (p+1) (q+1) := by
  apply sector f other (by norm_num)
  have h : (p:ℝ) + q = 999 := by exact_mod_cast sum
  have k : (247:ℝ) ≤ q := by exact_mod_cast hq
  push_cast
  linarith

theorem layer1000I (f : Front w t 26754 43737 26790 43813 100)
    (other : Front (fun i j => ¬ w j i) (fun i j => t j i) 54028 23407 54037 23414 100)
    (p q : ℕ) (sum : p+q = 999) (hq : q < 243) :
    ¬ w (p+1) (q+1) := by
  apply reverseSector f other (by norm_num)
  have h : (p:ℝ) + q = 999 := by exact_mod_cast sum
  have k : (q:ℝ) ≤ 242 := by exact_mod_cast (show q ≤ 242 by omega)
  push_cast
  linarith

/-- A direct independent path beats every possible paired arrival. -/
theorem straight (n : ℕ) (hn : 1 ≤ n) :
    100 + (n:ℝ)*23414 < n*26754 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem survivesNine (n : ℕ) (hn : n ≤ 9) :
    100 + (n:ℝ)*26790 < (n-1:ℝ)*23407 + 54028 := by
  have h : (n:ℝ) ≤ 9 := by exact_mod_cast hn
  linarith

theorem cutAtTen (n : ℕ) (hn : 10 ≤ n) :
    100 + (n-1:ℝ)*23414 + 54037 < n*26754 := by
  have h : (10:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem wrapBound (n k : ℕ) (hn : 908 ≤ n) (hk : k ≤ 99) :
    100 + ((n:ℝ)-k)*23414 + k*54037 < n*26754 := by
  have h : (908:ℝ) ≤ n := by exact_mod_cast hn
  have b : (k:ℝ) ≤ 99 := by exact_mod_cast hk
  linarith

theorem earlierPrefix (n k j : ℝ) (hj : j ≤ k)
    (last : 100 + (n-k)*23414 + k*54037 < n*26754) :
    100 + (n-k)*23414 + j*54037 < (n-k+j)*26754 := by
  linarith

/-- After a straight run from one independent founder, follow k consecutive
    second ports. Other independent winners may only improve the arrival. -/
theorem wrapRoute (owns : ℕ → Prop) (time : ℕ → ℝ) (n k : ℕ)
    (hn : 908 ≤ n) (hk : k ≤ 99)
    (start : owns 0 ∧ time 0 ≤ 100 + ((n:ℝ)-k)*23414)
    (offer : ∀ j, j < k → owns j → time (j+1) ≤ time j + 54037)
    (loss : ∀ j, j ≤ k → ¬ owns j → ((n:ℝ)-k+j)*26754 ≤ time j) :
    owns k := by
  have reach : ∀ j : ℕ, j ≤ k →
      owns j ∧ time j ≤ 100 + ((n:ℝ)-k)*23414 + j*54037 := by
    intro j
    induction j with
    | zero => intro _; simpa using start
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have bound : time (j+1) ≤ 100 + ((n:ℝ)-k)*23414 + (j+1:ℕ)*54037 := by
        have ho := offer j hj prev.1
        push_cast
        linarith [prev.2]
      have hcast : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast hj
      have beats := earlierPrefix n k (j+1:ℕ) hcast (wrapBound n k hn hk)
      refine ⟨?_, bound⟩
      by_contra lost
      exact not_lt_of_ge (loss _ hj lost) (bound.trans_lt beats)
  exact (reach k le_rfl).1

/-- Omit the founding site. Each bin represents 0.14 units of slow age. -/
theorem activeBin (count : Fin 3130 → ℕ)
    (total : 378725 ≤ ∑ i, count i) : ∃ i, 121 ≤ count i := by
  by_contra! small
  have upper : (∑ i, count i) ≤ ∑ _i : Fin 3130, (120:ℕ) :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (small i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at upper
  omega

theorem binLimit (n : ℕ) (h : n ≤ 1000) :
    100 + 43813*n < 3130*14000 := by omega

theorem quietWindow (start born : ℝ) (lo : start ≤ born)
    (hi : born < start+14000) :
    12500 < start+14000+12500-born ∧ start+14000+12500-born < 26754 := by
  constructor <;> linarith

theorem energySeparation (initial final x y : ℝ)
    (hi : (x-y)^2 ≤ initial) (hf : initial ≤ 2*final)
    (h : final = 0) : x = y := by
  nlinarith [sq_nonneg (x-y)]

theorem coordinatesRetained {ι α β : Type*} (f : ι → α → β)
    (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (fun x : ι → α => fun i => f i (x i)) := by
  intro x y hxy
  funext i
  exact h i (congrFun hxy i)

end
end RayRace
