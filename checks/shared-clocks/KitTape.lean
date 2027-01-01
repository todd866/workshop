import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Sharp reversible clearing for a variable number of scratch cells.
The output labels may use the full fixed-energy alphabet. Enumeration
of the support in the specified oscillator model is in kit_tape.py. -/

namespace KitTape

variable {S T A : Type}

-- S lists allowed relative histories. T is the entire tape alphabet
-- in a fixed length sector. A is the same physical memory for all s.
structure Layout (S T A : Type) where
  src : S ↪ T
  zero : A
  used : S → Type
  rest : S → Type
  split : ∀ s, A ≃ used s × rest s

variable (L : Layout S T A)

def clear (s : S) (a : A) : A :=
  (L.split s).symm (((L.split s) L.zero).1, ((L.split s) a).2)

def Clears : Prop :=
  ∃ p : Equiv.Perm (T × A), ∀ s a, (p (L.src s, a)).2 = clear L s a

-- Inputs with all unrequested cells already zero witness the lower bound.
def testInput (x : Sigma L.used) : T × A :=
  (L.src x.1, (L.split x.1).symm (x.2, ((L.split x.1) L.zero).2))

theorem test_injective : Function.Injective (testInput L) := by
  rintro ⟨s, d⟩ ⟨t, e⟩ h
  have ht : s = t := L.src.injective (congrArg Prod.fst h)
  subst t
  have he := (L.split s).symm.injective (congrArg Prod.snd h)
  exact congrArg (Sigma.mk s) (congrArg Prod.fst he)

theorem test_zero (s : S) (d : L.used s) :
    clear L s (testInput L ⟨s,d⟩).2 = L.zero := by
  simp [testInput, clear]

theorem necessary [Fintype T] [Fintype (Sigma L.used)] (h : Clears L) :
    Fintype.card (Sigma L.used) ≤ Fintype.card T := by
  obtain ⟨p, hp⟩ := h
  have blank (x : Sigma L.used) : (p (testInput L x)).2 = L.zero := by
    rcases x with ⟨s,d⟩
    exact (hp s (testInput L ⟨s,d⟩).2).trans (test_zero L s d)
  refine Fintype.card_le_of_injective (fun x => (p (testInput L x)).1) ?_
  exact fun x y e => test_injective L (p.injective
    (Prod.ext e ((blank x).trans (blank y).symm)))

-- On permitted inputs, send the old history and dirty digits into
-- the new tape. The unused physical memory stays unchanged.
def pack (code : Sigma L.used ↪ T) (x : S × A) : T × A :=
  (code ⟨x.1, ((L.split x.1) x.2).1⟩, clear L x.1 x.2)

theorem pack_injective (code : Sigma L.used ↪ T) :
    Function.Injective (pack L code) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have key : (Sigma.mk s ((L.split s) a).1 : Sigma L.used) =
      Sigma.mk t ((L.split t) b).1 := code.injective (congrArg Prod.fst h)
  have ht : s = t := congrArg Sigma.fst key
  subst t
  have he : clear L s a = clear L s b := congrArg Prod.snd h
  have hu := (L.split s).symm.injective he
  have hd : ((L.split s) a).1 = ((L.split s) b).1 := by simpa using key
  have hr := congrArg Prod.snd hu
  exact Prod.ext rfl ((L.split s).injective (Prod.ext hd hr))

theorem sufficient [Finite S] [Finite A] (code : Sigma L.used ↪ T) :
    Clears L := by
  have inj : Function.Injective (fun x : S × A => (L.src x.1, x.2)) := by
    intro x y h
    have hr := congrArg Prod.snd h
    exact Prod.ext (L.src.injective (congrArg Prod.fst h)) hr
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ inj (pack_injective L code)
  exact ⟨p, fun s a => congrArg Prod.snd (hp (s,a))⟩

theorem capacity [Fintype S] [Fintype T] [Finite A] [∀ s, Fintype (L.used s)] :
    Clears L ↔ (∑ s, Fintype.card (L.used s)) ≤ Fintype.card T := by
  rw [← Fintype.card_sigma]
  exact ⟨necessary L, fun h => (Function.Embedding.nonempty_of_card_le h).elim
    (sufficient L)⟩

-- Inside a code block, exchange its offset and the requested digits.
-- An involution still works when the used digits depend on the block.
def exchange (s : S) (x : L.used s × A) : L.used s × A :=
  (((L.split s) x.2).1, (L.split s).symm (x.1, ((L.split s) x.2).2))

theorem exchange_twice (s : S) : Function.Involutive (exchange L s) := by
  rintro ⟨d,a⟩
  simp [exchange]

theorem exchange_zero (s : S) (a : A) :
    exchange L s (((L.split s) L.zero).1, a) = (((L.split s) a).1, clear L s a) := rfl

-- A full alphabet cannot clear even one arbitrary bit by permutation.
theorem full_support (n : ℕ) (hn : 0 < n) : ¬ n * 2 ≤ n := by omega

-- Numeric bounds in the limiting sector. For each admissible
-- history the requested alphabet has size d^2 times 2^(k1+k2).
def sharp (d total capacity : ℕ) : Prop :=
  d^2 * total ≤ capacity ∧ capacity < (d+1)^2 * total

instance (d total capacity : ℕ) : Decidable (sharp d total capacity) :=
  by unfold sharp; infer_instance

theorem fixed_bound :
    sharp 25 (23*2^12) (6^10) ∧ sharp 15 (64*2^12) (6^10) := by decide

theorem variable_bound :
    sharp 62 (16*2^7+4*2^8+3*2^12) (6^10) ∧
    sharp 40 ((4*2^3+2*2^4+2*2^6)^2) (6^10) := by decide

theorem extra_bit :
    (25*2)^2*15360 ≤ (6:ℕ)^10 ∧ (6:ℕ)^10 < (25*2)^2*36864 := by decide

theorem solo_bound :
    6*(2*2^4) ≤ (6:ℕ)^3 ∧ (6:ℕ)^3 < 7*(2*2^4) := by decide

-- Fix the lengths, accessible side information and local route. A
-- reversible site can reconstruct its input from its final state
-- and the transcript it sent. The partner may depend on the input.
theorem outbound {X Y Msg : Type} [Fintype X] [Fintype Y] [Fintype Msg]
    (finish : X → Y) (sent : X → Msg) (back : Y → Msg → X)
    (rewind : ∀ x, back (finish x) (sent x) = x) :
    Fintype.card X ≤ Fintype.card Y * Fintype.card Msg := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun x => (finish x, sent x))
  have inv : Function.LeftInverse (fun y : Y × Msg => back y.1 y.2)
      (fun x => (finish x, sent x)) := fun x => rewind x
  exact inv.injective

theorem short_link (hist out : ℕ)
    (cap : hist * 25 * 2^4 ≤ 6^3 * out) :
    (hist = 2 → 4 ≤ out) ∧ (hist = 1 → 2 ≤ out) := by omega

-- Two shapes, or one per final occupancy class. The short link
-- keeps respectively two or three of the four digits to clear.
theorem short_fits :
    25*2*2^2 ≤ (6:ℕ)^3 ∧ 25*1*2^3 ≤ (6:ℕ)^3 ∧
    25*64 ≤ 2*(6:ℕ)^4 ∧ 25*288 ≤ (6:ℕ)^5 := by decide

theorem donors_fit :
    4*25*320 ≤ (6:ℕ)^6 ∧ 4*25*1536 ≤ (6:ℕ)^7 ∧
    4*25*1088 ≤ (6:ℕ)^8 ∧ 4*25*160 ≤ (6:ℕ)^9 ∧
    4*25*512 ≤ (6:ℕ)^10 ∧ 4*25*2688 ≤ (6:ℕ)^11 ∧
    4*25*1024 ≤ (6:ℕ)^12 ∧ 4*25*16 ≤ (6:ℕ)^15 ∧
    4*25*16 ≤ (6:ℕ)^16 := by decide

end KitTape
