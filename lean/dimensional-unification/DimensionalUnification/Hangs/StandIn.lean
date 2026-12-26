import Mathlib

/-!
# What a machine needs to stand in for a wave with couplings of high order

The author (23 December 2026): "what it means computationally to have a 3D memory entangled to a reversible hysteresis programmability layer, and then
also a really high dimensional synchronization with nth dimensional correlations upstream of spacetime. Like, how do you even measure something like
that?"

Information is what a measurement makes, so no number of bits is put on the whole here. The question is asked of a machine: how much does it have to
write down to answer as the whole would? That is a shadow of the whole, and not its complexity.

**Any whole, any questions.** A question can be a program: do these moves, and then look.
* `same_answers`: two states that a machine loads alike have to answer every question alike. `card_le`: so it needs a memory state for each state that
  some question tells apart, whether or not they look the same now.
* `history_enough`: **and a list of the moves that were made is always enough**, if the start is known. So what a machine has to hold is never more
  than the history. Nothing here applies to a whole that no known program made.

**A memory that does not show.** Let there be `n` modes, each up or down, and a wave over all their `2 ^ n` settings. A **coupling** of a set of modes
turns the sign of the wave wherever all of them are up together. The **order** of a coupling is how many modes that takes. Order two is the controlled
phase of `Mutual.both`, for modes with two levels.
* `toggle_toggle`, `toggle_comm`: each coupling is undone by doing it again, and the order in which they are made does not matter.
* `shows_nothing`: **look at which modes are up, and every one of these waves shows the same.** What was done to it is not in that view.
* `inStep_eq`: it is there for another question. Take two settings, and ask whether the wave is in step between them. When the outcome is one of the
  two, the answer is certain.

**What it takes to stand in.**
* `need`: **a machine needs one bit for each coupling that the wave may have**, even if it only has to be right to within less than a half.
  `enough`: and that is enough.
* `card_upTo`: the couplings of order up to `k` among `n` modes are `C(n, 1) + ... + C(n, k)`.
* `card_single`, `card_pairs`, `card_all`: **so independent modes take `n` bits, modes coupled in pairs take `n + n (n - 1) / 2`, and modes coupled in
  every order take `2 ^ n - 1`.** What makes it vast is not how many modes there are, nor that each is joined to many others. It is couplings that act
  only when many modes are up together.
* `turns_single`: **a relation that joins many modes by adding is not of that kind.** Couple every mode by itself, and the sign is the parity of all
  the modes at once. That is a relation of `n` modes, and it takes `n` bits. The relations of `Hysteresis` add phases, so by this measure they are
  cheap, however many modes they join. What is dear is a product, as when a lock acts only if many other modes stand right (`Hysteresis.controlled`).
* `threshold`: **a rule that acts when enough modes line up is of the dear kind.** Turn the sign when at least `θ` modes are up. Then no coupling of
  order below `θ` is there, and every one of order `θ` is. In premise 20 a record is written by a rule of this shape. There it writes, and here it
  only turns a sign and can be undone, so the premise does not supply it. One such rule for all the modes is still cheap to write down. It is
  dear when each group of modes can have a rule of its own, or none.
* `read_mode`: read one mode, and what is left is a wave of the same kind on the others. **So with couplings of every order, each mode that is read
  halves what a machine needs**, from `2 ^ n - 1` to `2 ^ (n - 1) - 1`. That is what a collapse of dimension comes to for the machine.

**Where it is.**
* `split_iff`: cut the modes in two. The wave is one part times the other exactly when no coupling crosses the cut. So what crosses belongs to
  neither part.
* `card_crossing`: of all couplings, `2 ^ n - 2 ^ a - 2 ^ b + 1` cross a cut into `a` and `b` modes. With as many modes on each side, all but a
  vanishing fraction do.
* `bus`: two machines hold a part each, and have to find for certain whether the two agree. The talk between them needs as many forms as a part has
  states. `bus_infinite`: for a part with endlessly many states no finite talk will do.

**How this is meant.** The settings of the modes are what a record in three dimensions shows. The couplings are the program, made of steps that can be
undone, and what they leave is hysteresis: the same to look at, and different in what it does next. Two parts of one whole have nothing
to send each other, since the relation between them is one thing in it. Conventional hardware is the first case of the
three, with `n` cells that hold `n` bits. This is a reading, and nothing here depends on it.

**What is known already.** These waves are the hypergraph states of quantum information (Rossi, Huber, Bruß and Macchiavello 2013). With couplings in
pairs they are graph states, which a computer does follow with about `n ^ 2` bits. Counting the memory that a classical machine needs to stand in for
a quantum system is due to Kleinmann, Gühne, Portillo, Larsson and Cabello (2011). `bus` is the fooling-set bound of communication complexity.

**What is not shown.**
* That anyone could read so much out. One reading of `n` modes gives `n` bits at the most (Holevo 1973), and it ends the wave. The need is that of a
  machine which must be ready for whichever question comes, and which loads by a fixed rule.
* That the need survives when the machine may choose its question. In `need` it has to be ready for every pair of settings, and a given pair comes up
  with probability `2 / 2 ^ n`. Where the wave always gives some answer and the machine may answer for any of many pairs, the need is still
  exponential, about `2 ^ (n / 2)` bits, with chance allowed (Bar-Yossef, Jayram and Kerenidis 2008). That is the fair figure. It is not proved
  here.
* That such waves are easy to make. They are not. `moves_ge`: a wave with `m` couplings takes at least `m` moves from the bare one. So what is stored
  is what was put in, one coupling at a time, and with every order it is a table of `2 ^ n` signs held in `n` modes.
* `bus` where a small error is allowed. With shared random bits, two machines can then check that they agree with very little talk. Nor is `bus`
  joined to the couplings that cross a cut.
* That living tissue holds such waves, or for how long. That the prime whole makes couplings of high order by itself, or a rule of its own for
  each group of modes.
-/

namespace DimensionalUnification.StandIn

section General

variable {A X Q O M : Type*} {ask : Q → X → O} {load : X → M} {answer : M → Q → O}

/-- A machine that loads a state into its memory and then answers every question as the state would. -/
def StandsIn (ask : Q → X → O) (load : X → M) (answer : M → Q → O) : Prop := ∀ x q, answer (load x) q = ask q x

/-- **THEOREM** (loaded alike, answers alike). -/
theorem same_answers (s : StandsIn ask load answer) {x y : X} (h : load x = load y) (q : Q) : ask q x = ask q y := by rw [← s x q, ← s y q, h]

/-- **THEOREM** (a memory state for each state that can be told apart). -/
theorem card_le [Fintype X] [Fintype M] (s : StandsIn ask load answer) (apart : ∀ x y, (∀ q, ask q x = ask q y) → x = y) :
    Fintype.card X ≤ Fintype.card M := Fintype.card_le_of_injective load fun _ _ h => apart _ _ (same_answers s h)

/-- Make a list of moves, one after another. -/
def run (step : A → X → X) (w : List A) (x : X) : X := w.foldl (fun x a => step a x) x

/-- **THEOREM** (the history is enough). For all that `n` moves can make of a known start, a machine that holds the list of moves stands in. -/
theorem history_enough (step : A → X → X) (x₀ : X) (n : ℕ) (ask : Q → X → O) :
    ∃ (load : {x // ∃ w : Fin n → A, run step (List.ofFn w) x₀ = x} → (Fin n → A)) (answer : (Fin n → A) → Q → O),
      StandsIn (fun q x => ask q x.1) load answer :=
  ⟨fun x => x.2.choose, fun w q => ask q (run step (List.ofFn w) x₀), fun x q => congrArg (ask q) x.2.choose_spec⟩

/-- **THEOREM** (the talk between two parts). There is no chance in it. Two machines hold `x` and `y`, and `talk x y` is all that passes between
them. Talk has this property: what fits both `(x, y)` and `(x', y')` fits `(x, y')`, since each side goes by what it holds and by what was said. If
the talk settles whether the two parts agree, it has at least as many forms as a part has states. -/
theorem talk_injective {T : Type*} (talk : X → X → T) (sides : ∀ x y x' y', talk x y = talk x' y' → talk x y' = talk x y) (verdict : T → Prop)
    (right : ∀ x y, verdict (talk x y) ↔ x = y) : Function.Injective fun x => talk x x := fun x y h =>
  (right x y).mp (by rw [sides x x y y h]; exact (right x x).mpr rfl)

/-- **THEOREM** (the bus). -/
theorem bus {T : Type*} [Fintype X] [Fintype T] (talk : X → X → T) (sides : ∀ x y x' y', talk x y = talk x' y' → talk x y' = talk x y)
    (verdict : T → Prop) (right : ∀ x y, verdict (talk x y) ↔ x = y) : Fintype.card X ≤ Fintype.card T :=
  Fintype.card_le_of_injective _ (talk_injective talk sides verdict right)

/-- **THEOREM** (no finite bus). -/
theorem bus_infinite {T : Type*} [Infinite X] (talk : X → X → T) (sides : ∀ x y x' y', talk x y = talk x' y' → talk x y' = talk x y)
    (verdict : T → Prop) (right : ∀ x y, verdict (talk x y) ↔ x = y) : Infinite T :=
  Infinite.of_injective _ (talk_injective talk sides verdict right)

end General

section Waves

variable {ι : Type*} [DecidableEq ι]

/-- Which couplings are on: a set of modes `T` is coupled when `c T = 1`. -/
abbrev Couplings (ι : Type*) := Finset ι → ZMod 2

/-- How many times, mod two, the sign has been turned at the setting in which just the modes of `S` are up. -/
def turns (c : Couplings ι) (S : Finset ι) : ZMod 2 := ∑ T ∈ S.powerset, c T

/-- The wave, up to its norm. -/
def wave (c : Couplings ι) (S : Finset ι) : ℂ := if turns c S = 0 then 1 else -1

/-- Couple the modes of `T`, or uncouple them. -/
def toggle (T : Finset ι) (c : Couplings ι) : Couplings ι := c + Pi.single T 1

/-- **THEOREM** (done twice is undone). -/
theorem toggle_toggle (T : Finset ι) (c : Couplings ι) : toggle T (toggle T c) = c := by
  rw [toggle, toggle, add_assoc, ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero, add_zero]

/-- **THEOREM** (in any order). -/
theorem toggle_comm (T U : Finset ι) (c : Couplings ι) : toggle T (toggle U c) = toggle U (toggle T c) := add_right_comm ..

omit [DecidableEq ι] in
/-- **THEOREM** (when enough line up). Let the sign be turned just when at least `θ` modes are up. Then the couplings start at order `θ`, and all of
that order are there. -/
theorem threshold {c : Couplings ι} {θ : ℕ} (h : ∀ S, turns c S = if θ ≤ S.card then 1 else 0) (T : Finset ι) :
    (T.card < θ → c T = 0) ∧ (T.card = θ → c T = 1) := by
  have low : ∀ T : Finset ι, T.card < θ → c T = 0 := fun T => by
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      have e := h T
      rw [turns, Finset.sum_eq_single_of_mem T (Finset.mem_powerset_self T) fun U hU hne => by
        have s := (Finset.mem_powerset.mp hU).ssubset_of_ne hne
        exact ih U s ((Finset.card_lt_card s).trans hT)] at e
      rw [e, ite_eq_right (by omega)]
  refine ⟨low T, fun hT => ?_⟩
  have e := h T
  rw [turns, Finset.sum_eq_single_of_mem T (Finset.mem_powerset_self T) fun U hU hne =>
    low U (hT ▸ Finset.card_lt_card ((Finset.mem_powerset.mp hU).ssubset_of_ne hne))] at e
  rw [e, ite_eq_left hT.ge]

omit [DecidableEq ι] in
/-- **THEOREM** (many modes joined by adding). With each mode coupled by itself, the sign is the parity of the number of modes that are up. -/
theorem turns_single (S : Finset ι) : turns (fun T => if T.card = 1 then 1 else 0) S = S.card := by
  rw [turns, ← Finset.sum_filter, Finset.sum_const, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Nat.choose_one_right, nsmul_one]

/-- What a coupling does to the wave: it turns the sign where all of its modes are up. -/
theorem wave_toggle (T : Finset ι) (c : Couplings ι) (S : Finset ι) : wave (toggle T c) S = if T ⊆ S then -wave c S else wave c S := by
  have h : turns (toggle T c) S = turns c S + if T ⊆ S then 1 else 0 := by
    simp [turns, toggle, Finset.sum_add_distrib, Pi.single_apply]
  have two : ∀ z : ZMod 2, (z + 1 = 0) ↔ z ≠ 0 := by decide
  by_cases hT : T ⊆ S
  · by_cases h0 : turns c S = 0 <;> simp [wave, h, hT, two, h0]
  · simp [wave, h, hT]

omit [DecidableEq ι] in
/-- **THEOREM** (nothing shows). Every setting of the modes has the same weight, whatever the couplings. -/
theorem shows_nothing (c : Couplings ι) (S : Finset ι) : ‖wave c S‖ = 1 := by unfold wave; split <;> simp

/-- The probability of finding a wave in step between two settings, given that the outcome is one of the two. -/
noncomputable def inStep (ψ : Finset ι → ℂ) (S S' : Finset ι) : ℝ := ‖ψ S + ψ S'‖ ^ 2 / (‖ψ S + ψ S'‖ ^ 2 + ‖ψ S - ψ S'‖ ^ 2)

omit [DecidableEq ι] in
/-- **THEOREM** (another question does show it). -/
theorem inStep_eq (c : Couplings ι) (S S' : Finset ι) : inStep (wave c) S S' = if turns c S = turns c S' then 1 else 0 := by
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases two (turns c S) with h | h <;> rcases two (turns c S') with h' | h' <;> norm_num [inStep, wave, h, h']

/-- The couplings can be told from the signs. -/
theorem turns_injective : Function.Injective (turns : Couplings ι → Finset ι → ZMod 2) := by
  intro c d h
  funext S
  induction S using Finset.strongInduction with
  | H S ih =>
    have e := congrFun h S
    rw [turns, turns, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S), ← Finset.sum_erase_add _ d (Finset.mem_powerset_self S)] at e
    rw [Finset.sum_congr rfl fun T hT => ih T ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)).ssubset_of_ne (Finset.ne_of_mem_erase hT))] at e
    exact add_left_cancel e

/-- Couplings taken only from the list `F`. -/
def only (F : Finset (Finset ι)) (c : F → ZMod 2) : Couplings ι := fun T => if h : T ∈ F then c ⟨T, h⟩ else 0

theorem only_injective (F : Finset (Finset ι)) : Function.Injective (only F) := fun c d h => funext fun T => by
  simpa [only] using congrFun h T.1

/-- **THEOREM** (one bit for each coupling). Let the wave have any of the couplings in `F`. A machine that says how likely it is to be in step between
any two settings, and is off by less than a half, needs `2 ^ |F|` memory states. -/
theorem need {F : Finset (Finset ι)} (hF : ∅ ∉ F) {M : Type*} [Fintype M] (load : (F → ZMod 2) → M) (answer : M → Finset ι → Finset ι → ℝ)
    (near : ∀ c S S', |answer (load c) S S' - inStep (wave (only F c)) S S'| < 1 / 2) : 2 ^ F.card ≤ Fintype.card M := by
  have base : ∀ c, turns (only F c) ∅ = 0 := fun c => by simp [turns, only, hF]
  have inj : Function.Injective load := fun c d h => by
    refine only_injective F (turns_injective (funext fun S => ?_))
    have hc := near c S ∅
    have hd := near d S ∅
    rw [h] at hc
    rw [inStep_eq, base] at hc hd
    have two : ∀ y z : ZMod 2, (y = 0 ↔ z = 0) → y = z := by decide
    refine two _ _ ?_
    by_cases h1 : turns (only F c) S = 0 <;> by_cases h2 : turns (only F d) S = 0 <;> simp only [h1, h2, ite_true, ite_false] at hc hd ⊢ <;>
      (rw [abs_lt] at hc hd; linarith [hc.1, hc.2, hd.1, hd.2])
  simpa [ZMod.card] using Fintype.card_le_of_injective load inj

/-- **THEOREM** (and that is enough). -/
theorem enough (F : Finset (Finset ι)) : ∃ answer : (F → ZMod 2) → Finset ι → Finset ι → ℝ,
    (∀ c S S', answer c S S' = inStep (wave (only F c)) S S') ∧ Fintype.card (F → ZMod 2) = 2 ^ F.card :=
  ⟨fun c => inStep (wave (only F c)), fun _ _ _ => rfl, by simp [ZMod.card]⟩

/-- Two parts of a wave, each with its own signs. -/
def Splits (c : Couplings ι) (A : Finset ι) : Prop := ∃ a b : Finset ι → ZMod 2, ∀ S, turns c S = a (S ∩ A) + b (S \ A)

/-- A wave with no coupling across the cut has the signs of its two parts. -/
theorem turns_split {c : Couplings ι} (h0 : c ∅ = 0) {A : Finset ι} (h : ∀ T, (T ∩ A).Nonempty → (T \ A).Nonempty → c T = 0) (S : Finset ι) :
    turns c S = turns c (S ∩ A) + turns c (S \ A) := by
  have e : ∀ T, c T = (if T ⊆ A then c T else 0) + if Disjoint T A then c T else 0 := fun T => by
    by_cases h1 : T ⊆ A <;> by_cases h2 : Disjoint T A
    · have : T = ∅ := by simpa using h2 le_rfl h1
      simp [this, h0]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, h T (Finset.not_disjoint_iff_nonempty_inter.mp h2) (Finset.sdiff_nonempty.mpr h1)]
  have p : ∀ T, T ∈ S.powerset.filter (· ⊆ A) ↔ T ∈ (S ∩ A).powerset := fun T => by simp
  have q : ∀ T, T ∈ S.powerset.filter (Disjoint · A) ↔ T ∈ (S \ A).powerset := fun T => by simp [Finset.subset_sdiff]
  rw [turns, Finset.sum_congr rfl fun T _ => e T, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.ext p, Finset.ext q]
  rfl

/-- **THEOREM** (what crosses a cut). With no coupling of the empty set, the wave is one part times the other exactly when no coupling has modes on
both sides. -/
theorem split_iff {c : Couplings ι} (h0 : c ∅ = 0) (A : Finset ι) : Splits c A ↔ ∀ T, (T ∩ A).Nonempty → (T \ A).Nonempty → c T = 0 := by
  constructor
  · rintro ⟨a, b, h⟩ T h1 h2
    let d : Couplings ι := fun T => if (T ∩ A).Nonempty ∧ (T \ A).Nonempty then 0 else c T
    have hd : ∀ S, turns d S = turns d (S ∩ A) + turns d (S \ A) :=
      turns_split (by simp [d, h0]) fun T h1 h2 => ite_eq_left ⟨h1, h2⟩
    have l : ∀ S, turns d (S ∩ A) = turns c (S ∩ A) := fun S => Finset.sum_congr rfl fun T hT => ite_eq_right fun k => by
      have := (Finset.mem_powerset.mp hT).trans Finset.inter_subset_right
      exact k.2.ne_empty (Finset.sdiff_eq_empty_iff_subset.mpr this)
    have m : ∀ S, turns d (S \ A) = turns c (S \ A) := fun S => Finset.sum_congr rfl fun T hT => ite_eq_right fun k => by
      have := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) Finset.sdiff_disjoint
      exact k.1.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp this)
    have key : turns d = turns c := funext fun S => by
      have z : (0 : ZMod 2) = a ∅ + b ∅ := by simpa [turns, h0] using h ∅
      have x : turns c (S ∩ A) = a (S ∩ A) + b ∅ := by
        have := h (S ∩ A)
        rwa [Finset.inter_assoc, Finset.inter_self, Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right] at this
      have y : turns c (S \ A) = a ∅ + b (S \ A) := by
        have := h (S \ A)
        rwa [Finset.disjoint_iff_inter_eq_empty.mp Finset.sdiff_disjoint, Finset.sdiff_idem] at this
      rw [hd, l, m, x, y, h S]
      linear_combination -z
    rw [← turns_injective key]
    exact ite_eq_left ⟨h1, h2⟩
  · exact fun h => ⟨turns c, turns c, turns_split h0 h⟩

/-- **THEOREM** (one mode is read). When the mode `x` is found up, what is left is a wave of the same kind on the other modes, with each coupling that
had `x` now joined to the one without it. When it is found down, the couplings that had it drop out. -/
theorem read_mode (c : Couplings ι) {x : ι} {S : Finset ι} (hx : x ∉ S) : turns c (insert x S) = turns (fun T => c T + c (insert x T)) S := by
  rw [turns, Finset.sum_powerset_insert hx, turns, Finset.sum_add_distrib]

variable [Fintype ι]

/-- **THEOREM** (what is stored was put in). A wave made by a list of moves has no more couplings than there are moves. -/
theorem moves_ge (w : List (Finset ι)) : (Finset.univ.filter fun T => run toggle w 0 T ≠ 0).card ≤ w.length := by
  suffices h : ∀ (w : List (Finset ι)) (c : Couplings ι),
      (Finset.univ.filter fun T => run toggle w c T ≠ 0).card ≤ (Finset.univ.filter fun T => c T ≠ 0).card + w.length by simpa using h w 0
  intro w
  induction w with
  | nil => exact fun c => le_rfl
  | cons T w ih =>
    intro c
    have s : (Finset.univ.filter fun U => toggle T c U ≠ 0) ⊆ insert T (Finset.univ.filter fun U => c U ≠ 0) := fun U hU => by
      by_cases h : U = T
      · simp [h]
      · have k : toggle T c U = c U := by rw [toggle, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k ▸ (Finset.mem_filter.mp hU).2⟩)
    have := (Finset.card_le_card s).trans (Finset.card_insert_le _ _)
    exact (ih (toggle T c)).trans (by rw [List.length_cons]; omega)

/-- The couplings of order up to `k`. -/
def upTo (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (Finset ι) := Finset.univ.filter fun T => 1 ≤ T.card ∧ T.card ≤ k

theorem empty_notMem (k : ℕ) : ∅ ∉ upTo ι k := by simp [upTo]

/-- **THEOREM** (couplings by order). -/
theorem card_upTo (k : ℕ) : (upTo ι k).card = ∑ i ∈ Finset.Icc 1 k, (Fintype.card ι).choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 1 k) fun T hT => by simpa [upTo] using hT]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  congr 1
  ext T
  simp only [upTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact Finset.mem_Icc.mp hi, h⟩⟩

/-- **THEOREM** (independent modes). -/
theorem card_single : (upTo ι 1).card = Fintype.card ι := by simp [card_upTo]

/-- **THEOREM** (modes coupled in pairs). -/
theorem card_pairs : (upTo ι 2).card = Fintype.card ι + (Fintype.card ι).choose 2 := by
  rw [card_upTo, show Finset.Icc 1 2 = {1, 2} from rfl]; simp

/-- **THEOREM** (modes coupled in every order). -/
theorem card_all : (upTo ι (Fintype.card ι)).card = 2 ^ Fintype.card ι - 1 := by
  have : upTo ι (Fintype.card ι) = Finset.univ.erase ∅ := by
    ext T
    simp [upTo, Finset.card_le_univ, Finset.one_le_card, Finset.nonempty_iff_ne_empty]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]

/-- **THEOREM** (every order takes this much). `need`, for modes that are coupled in every order. -/
theorem need_all {M : Type*} [Fintype M] (load : (upTo ι (Fintype.card ι) → ZMod 2) → M) (answer : M → Finset ι → Finset ι → ℝ)
    (near : ∀ c S S', |answer (load c) S S' - inStep (wave (only _ c)) S S'| < 1 / 2) : 2 ^ (2 ^ Fintype.card ι - 1) ≤ Fintype.card M :=
  card_all (ι := ι) ▸ need (empty_notMem _) load answer near

/-- **THEOREM** (how many cross a cut). -/
theorem card_crossing (A : Finset ι) :
    (Finset.univ.filter fun T : Finset ι => (T ∩ A).Nonempty ∧ (T \ A).Nonempty).card + (2 ^ A.card + 2 ^ Aᶜ.card) =
    2 ^ Fintype.card ι + 1 := by
  have h : (Finset.univ.filter fun T : Finset ι => ¬((T ∩ A).Nonempty ∧ (T \ A).Nonempty)) = A.powerset ∪ Aᶜ.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.mem_union, Finset.mem_powerset,
      Finset.sdiff_eq_empty_iff_subset, Finset.subset_compl_iff_disjoint_right, Finset.disjoint_iff_inter_eq_empty]
    exact or_comm
  have i : A.powerset ∩ Aᶜ.powerset = {∅} := by
    ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun k => by simpa using Finset.subset_inter k.1 k.2, fun k => by simp [k]⟩
  have s := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset ι))) fun T => (T ∩ A).Nonempty ∧ (T \ A).Nonempty
  have u := Finset.card_union_add_card_inter A.powerset Aᶜ.powerset
  rw [h, Finset.card_univ, Fintype.card_finset] at s
  rw [i, Finset.card_singleton, Finset.card_powerset, Finset.card_powerset] at u
  omega

end Waves

end DimensionalUnification.StandIn

#print axioms DimensionalUnification.StandIn.same_answers
#print axioms DimensionalUnification.StandIn.card_le
#print axioms DimensionalUnification.StandIn.history_enough
#print axioms DimensionalUnification.StandIn.bus
#print axioms DimensionalUnification.StandIn.bus_infinite
#print axioms DimensionalUnification.StandIn.toggle_toggle
#print axioms DimensionalUnification.StandIn.toggle_comm
#print axioms DimensionalUnification.StandIn.wave_toggle
#print axioms DimensionalUnification.StandIn.turns_single
#print axioms DimensionalUnification.StandIn.threshold
#print axioms DimensionalUnification.StandIn.moves_ge
#print axioms DimensionalUnification.StandIn.shows_nothing
#print axioms DimensionalUnification.StandIn.inStep_eq
#print axioms DimensionalUnification.StandIn.turns_injective
#print axioms DimensionalUnification.StandIn.need
#print axioms DimensionalUnification.StandIn.enough
#print axioms DimensionalUnification.StandIn.split_iff
#print axioms DimensionalUnification.StandIn.read_mode
#print axioms DimensionalUnification.StandIn.card_upTo
#print axioms DimensionalUnification.StandIn.card_single
#print axioms DimensionalUnification.StandIn.card_pairs
#print axioms DimensionalUnification.StandIn.card_all
#print axioms DimensionalUnification.StandIn.need_all
#print axioms DimensionalUnification.StandIn.card_crossing
