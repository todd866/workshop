import DimensionalUnification.Hangs.SuperposedBodies

/-!
# Two systems entangled through a shared mode

`SuperposedBodies` takes it that gravity between two bodies is a change of the one wave, and `Mutual` puts the exchange between two prime modes in
by hand. Here two systems never act on each other. Each only couples to a mode that they share, and every step can be undone.

**The shared mode** can be displaced in phase space (`Shared`). Displacements add, up to a phase: this is Weyl's relation. A system couples to it
with strength `e`: where a system of strength one displaces the mode by `z`, this one displaces it by `e z`.
* `loop_phase`: **take the mode round a closed loop in phase space, and it returns to its state, whatever that was. A geometric phase is left, `e²`
  times that of the loop**, which is twice the area inside.
* `one_at_a_time`: when two systems couple at once, each step is a step of the one and then a step of the other. No step acts on the two together.
* `entangles`: **they are left entangled all the same.** The joint phase goes by the product of the coupling strengths, since `(e + e')² - e² - e'²
  = 2 e e'`. `around_unwritten`: no record of the systems is left in the shared mode.
* `exchange_from_coupling`: let two systems couple with the strengths `a` and `b`, whole numbers below `N`, round a loop of phase `π / N`. Then they
  get the joint phase that two prime modes get in the exchange that `Mutual` puts in (`SuperposedBodies.exchange_is_controlledPhase`), and each also
  gets a phase of its own.
* `isProduct_of_retraced`: **if the path goes back the way it came, there is no phase**, and the two are not entangled. So the interaction comes
  from the area between the way there and the way back.
* `constant_coupling`: the loop does not have to be steered. Displace the mode the same way four times, and let it rotate by a quarter turn before
  each. Its own rotation closes the loop.
* `joint_phase_pos`: then the joint phase of two couplings of one sign has one sign, whichever way the displacement is. The sign is that of the
  rotation.
* `exists_shared`, `exists_entangled`: there is a mode that can be shared in this way, and two systems that it entangles.

**How this is meant.** This is hysteresis with nothing lost: a loop whose way back differs from its way there, made of steps that can each be
undone. The coupling strength stands for mass, and the interaction then goes by the product of the two masses. All the prime modes rotate the same
way, since every `log p` is above zero. If the shared mode rotates that way too, all such interactions have one sign. This is a reading, and nothing
here depends on it.

**What is known already.** All of the physics. This is how ions in a trap are entangled through a motion that they share (Milburn 1999, Mølmer and
Sørensen 1999, Leibfried and others 2003), and it is how the exchange of a field gives an interaction between two sources. That a scalar field of
positive energy attracts like sources is textbook.
**What is taken.** That there is a shared mode with Weyl's relation. That systems couple to it, and how strongly. The loop. In `constant_coupling`,
the quarter rotations and which way they go. `PrimeOscillator` shows that a prime mode is such a mode, and that the whole's own evolution rotates
it. `CouplingIsEnergy` shows how strong the coupling has to be, up to one constant.

**What is not shown.** Why anything couples. The evolution of the whole does not make it, since it never changes how far two states overlap
(`CommonMode.evolution_preserves_overlap`). Any distance, so there is no force here and no Newton's constant. That this is gravity.
-/

namespace DimensionalUnification.Bind

open DimensionalUnification.SuperposedBodies
open scoped ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## The shared mode -/

/-- The symplectic form of phase space: twice the signed area between two displacements. -/
def symp (z w : ℂ) : ℝ := (z * conj w).im

/-- **A mode that can be shared**: it can be displaced in phase space. Each displacement can be undone, and they add up to a phase (Weyl). -/
structure Shared (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  displace : ℂ → E →ₗᵢ[ℂ] E
  weyl : ∀ z w x, displace z (displace w x) = Complex.exp (symp z w * Complex.I) • displace (z + w) x

theorem symp_add (z v w : ℂ) : symp z (v + w) = symp z v + symp z w := by simp [symp, mul_add]

theorem add_symp (z v w : ℂ) : symp (z + v) w = symp z w + symp v w := by simp [symp, add_mul]

theorem symp_self (z : ℂ) : symp z z = 0 := by simp [symp, Complex.mul_conj]

theorem symp_symm (z w : ℂ) : symp w z = -symp z w := by simp only [symp, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem symp_zero (z : ℂ) : symp z 0 = 0 := by simp [symp]

theorem symp_scale (e e' : ℝ) (z w : ℂ) : symp (e * z) (e' * w) = e * e' * symp z w := by simp [symp]; ring

/-- The geometric phase of a path of displacements: twice the area that it encloses. -/
def area : List ℂ → ℝ
  | [] => 0
  | z :: l => symp z l.sum + area l

theorem area_append (l m : List ℂ) : area (l ++ m) = area l + area m + symp l.sum m.sum := by
  induction l with
  | nil => simp [area, symp]
  | cons z l ih => simp only [List.cons_append, area, List.sum_append, List.sum_cons, ih, symp_add, add_symp]; ring

/-- The path of displacements for a system of coupling strength `e`. -/
def coupled (e : ℝ) (l : List ℂ) : List ℂ := l.map fun z => e * z

theorem coupled_sum (e : ℝ) (l : List ℂ) : (coupled e l).sum = e * l.sum := by
  induction l with
  | nil => simp [coupled]
  | cons z l ih => simp only [coupled, List.map_cons, List.sum_cons] at *; rw [ih]; ring

/-- The phase goes by the square of the coupling strength. -/
theorem area_coupled (e : ℝ) (l : List ℂ) : area (coupled e l) = e ^ 2 * area l := by
  induction l with
  | nil => simp [coupled, area]
  | cons z l ih =>
    have h := coupled_sum e l
    simp only [coupled, List.map_cons, area] at *
    rw [ih, h, symp_scale]; ring

theorem area_reverse (l : List ℂ) : area l.reverse = -area l := by
  induction l with
  | nil => simp [area]
  | cons z l ih =>
    rw [List.reverse_cons, area_append, ih]
    simp only [area, List.sum_reverse, List.sum_cons, List.sum_nil, add_zero, symp_zero, symp_symm z]
    ring
/-- **THEOREM** (back the way it came). A path that goes back the way it came has no geometric phase. -/
theorem area_retraced (l : List ℂ) : area (l ++ (coupled (-1) l).reverse) = 0 := by
  rw [area_append, area_reverse, area_coupled, List.sum_reverse, coupled_sum]
  have : symp l.sum (((-1 : ℝ) : ℂ) * l.sum) = 0 := by
    have := symp_scale 1 (-1) l.sum l.sum
    rw [symp_self] at this
    simpa using this
  rw [this]; ring

namespace Shared

variable (C : Shared E)

/-- Go along a path of displacements, the last of the list first. -/
def go : List ℂ → E → E
  | [], x => x
  | z :: l, x => C.displace z (go l x)

theorem displace_zero (x : E) : C.displace 0 x = x := by
  have := C.weyl 0 0 x
  simp only [symp_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, add_zero] at this
  exact (C.displace 0).injective this

theorem go_eq (l : List ℂ) (x : E) : C.go l x = Complex.exp (area l * Complex.I) • C.displace l.sum x := by
  induction l with
  | nil => simp [go, area, displace_zero]
  | cons z l ih =>
    rw [go, ih, map_smul, C.weyl, smul_smul, ← Complex.exp_add, area, List.sum_cons]
    congr 2
    push_cast
    ring

theorem norm_go (l : List ℂ) (x : E) : ‖C.go l x‖ = ‖x‖ := by
  rw [go_eq, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, LinearIsometry.norm_map]

/-- **THEOREM** (geometric phase). Take the mode round a closed path, with coupling strength `e`. It returns to its state, whatever that was. The
phase is `e²` times that of the path. -/
theorem loop_phase {l : List ℂ} (closed : l.sum = 0) (e : ℝ) (x : E) : C.go (coupled e l) x = Complex.exp ((e ^ 2 * area l : ℝ) * Complex.I) • x := by
  rw [go_eq, coupled_sum, closed, mul_zero, displace_zero, area_coupled]

/-- **THEOREM** (no step acts on both). When two systems couple at once, each step is a step of the one and then a step of the other. -/
theorem one_at_a_time (e e' : ℝ) (z : ℂ) (x : E) : C.displace ((e + e' : ℝ) * z) x = C.displace (e * z) (C.displace (e' * z) x) := by
  rw [C.weyl, symp_scale, symp_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  congr 2
  push_cast
  ring

/-! ## Constant coupling -/

/-- Four equal displacements, as they stand when the mode has rotated by a quarter turn between each and the next. -/
def square (d : ℂ) : List ℂ := [d, -Complex.I * d, -d, Complex.I * d]

theorem square_closed (d : ℂ) : (square d).sum = 0 := by simp [square]

/-- The sign is that of the rotation. It does not depend on the direction of the displacement. -/
theorem square_area (d : ℂ) : area (square d) = 2 * ‖d‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [square, area, symp]
  ring

/-- **THEOREM** (constant coupling, and the rotation closes the loop). Let the mode rotate by a quarter turn and displace it, four times over. It
ends where it would have been with no coupling, and a geometric phase is left. -/
theorem constant_coupling {rotate : E →ₗᵢ[ℂ] E} (quarter : ∀ z x, rotate (C.displace z x) = C.displace (-Complex.I * z) (rotate x)) (d : ℂ)
    (e : ℝ) (x : E) :
    (fun y => C.displace (e * d) (rotate y))^[4] x = Complex.exp ((e ^ 2 * (2 * ‖d‖ ^ 2) : ℝ) * Complex.I) • rotate^[4] x := by
  rw [← square_area, ← C.loop_phase (square_closed d) e]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, quarter, go, coupled, square, List.map_cons, List.map_nil]
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  congr 2
  · ring_nf
  congr 2
  · linear_combination (e * d) * i2
  congr 1
  linear_combination (-Complex.I * e * d) * i2

/-- **THEOREM** (always the same sign). For two couplings of one sign, the phase of the two together less the phases of each alone goes by the
product of the coupling strengths, and is above zero. -/
theorem joint_phase_pos {d : ℂ} (hd : d ≠ 0) {e e' : ℝ} (he : 0 < e) (he' : 0 < e') :
    area (coupled (e + e') (square d)) - area (coupled e (square d)) - area (coupled e' (square d)) = 4 * ‖d‖ ^ 2 * (e * e') ∧ 0 < 4 * ‖d‖ ^ 2 *
      (e * e') := by
  have := norm_pos_iff.2 hd
  refine ⟨?_, by positivity⟩
  simp only [area_coupled, square_area]
  ring

end Shared

/-! ## There is such a mode -/

/-- A state for every place in the plane. -/
abbrev Plane := lp (fun _ : ℂ => ℂ) 2

/-- The place `w`. -/
def place (w : ℂ) : Plane := lp.single 2 w 1

theorem place_orthonormal : Orthonormal ℂ place := by
  classical
  rw [orthonormal_iff_ite]
  intro v w
  rw [place, place, lp.inner_single_left]
  by_cases h : v = w
  · subst h; simp
  · simp [h]

/-- Take each place to another, with a phase. -/
def move (c : ℂ → ℝ) (m : ℂ → ℂ) (hm : Function.Injective m) : Plane →ₗᵢ[ℂ] Plane :=
  (Orthonormal.orthogonalFamily (v := fun w => Complex.exp (c w * Complex.I) • place (m w)) (by
    refine ⟨fun w => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, place_orthonormal.1, one_mul], fun v w h => ?_⟩
    have k : inner ℂ (Complex.exp (c v * Complex.I) • place (m v)) (Complex.exp (c w * Complex.I) • place (m w)) = 0 := by
      rw [inner_smul_left, inner_smul_right, place_orthonormal.2 (hm.ne h), mul_zero, mul_zero]
    exact k)).linearIsometry
theorem move_place (c : ℂ → ℝ) (m : ℂ → ℂ) (hm : Function.Injective m) (w : ℂ) : move c m hm (place w) = Complex.exp (c w * Complex.I) • place
    (m w) := by
  rw [move, place, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- Two changes that agree on every place are the same. -/
theorem same {S T : Plane →L[ℂ] Plane} (h : ∀ w, S (place w) = T (place w)) (x : Plane) : S x = T x := by
  have hx := lp.hasSum_single (p := 2) (by simp) x
  have e : ∀ w, S (lp.single 2 w (x w)) = T (lp.single 2 w (x w)) := fun w => by
    have : (lp.single 2 w (x w) : Plane) = x w • place w := by rw [place, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]
  exact (hx.mapL S).unique (by simpa only [e] using hx.mapL T)

/-- **THEOREM** (there is such a mode), and it rotates by a quarter turn as `constant_coupling` asks. -/
theorem exists_shared : ∃ (C : Shared Plane) (rotate : Plane →ₗᵢ[ℂ] Plane), ∀ z x, rotate (C.displace z x) = C.displace (-Complex.I * z)
    (rotate x) := by
  have inj : ∀ z : ℂ, Function.Injective (z + ·) := add_right_injective
  have tinj : Function.Injective (-Complex.I * ·) := mul_right_injective₀ (by simp)
  let P : ℂ → Plane →ₗᵢ[ℂ] Plane := fun z => move (symp z) (z + ·) (inj z)
  let R : Plane →ₗᵢ[ℂ] Plane := move 0 (-Complex.I * ·) tinj
  refine ⟨⟨P, fun z w x => ?_⟩, R, fun z x => ?_⟩
  · refine same (S := (P z).toContinuousLinearMap.comp (P w).toContinuousLinearMap)
      (T := Complex.exp (symp z w * Complex.I) • (P (z + w)).toContinuousLinearMap) (fun v => ?_) x
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, LinearIsometry.coe_toContinuousLinearMap, P, move_place, map_smul, smul_smul,
      ← Complex.exp_add, symp_add, add_symp, add_assoc]
    congr 2
    push_cast
    ring
  · refine same (S := R.toContinuousLinearMap.comp (P z).toContinuousLinearMap)
      (T := (P (-Complex.I * z)).toContinuousLinearMap.comp R.toContinuousLinearMap)
      (fun v => ?_) x
    have a : symp (-Complex.I * z) (-Complex.I * v) = symp z v := by
      simp only [symp, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
      ring
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, P, R, move_place, map_smul, a, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, mul_add]

/-! ## It entangles what couples to it -/

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Two systems, one at `a` and one at `b`, couple to the shared mode with strengths `e a` and `e' b`, and take it round the path `l`. `x` is the
state of the mode. -/
def around (C : Shared E) (l : List ℂ) {x : E} (hx : ‖x‖ = 1) (e : A → ℝ) (e' : B → ℝ) : Interaction A B E where
  change := { toFun := fun ψ s => ψ s • C.go (coupled (e s.1 + e' s.2) l) x
              map_add' := fun _ _ => funext fun _ => add_smul _ _ _
              map_smul' := fun _ _ => funext fun _ => by simp [mul_smul] }
  held := fun s t h => by simp [Pi.single_eq_of_ne h]
  one := fun s => by simp [C.norm_go, hx]

variable {C : Shared E} {l : List ℂ} {x : E} (hx : ‖x‖ = 1) {e : A → ℝ} {e' : B → ℝ}

theorem around_beside (closed : l.sum = 0) (s : A × B) :
    (around C l hx e e').beside s = Complex.exp (((e s.1 + e' s.2) ^ 2 * area l : ℝ) * Complex.I) • x := by
  simp [Interaction.beside, around, C.loop_phase closed]

/-- **THEOREM** (no record is left). Once the loop has closed, this is a change of the kind that `SuperposedBodies` takes gravity to be, with no
record of where the systems are. -/
theorem around_noWhichPath (closed : l.sum = 0) : (around C l hx e e').NoWhichPath := fun s t => by
  rw [around_beside hx closed, around_beside hx closed, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I]
  simp

theorem around_fringe (closed : l.sum = 0) (a : A) (b b' : B) : (around C l hx e e').fringe a b b' =
    Complex.exp (((e a + e' b') ^ 2 * area l - (e a + e' b) ^ 2 * area l : ℝ) * Complex.I) := by
  rw [Interaction.fringe, around_beside hx closed, around_beside hx closed, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
    ← Complex.exp_conj]
  simp only [RCLike.ofReal_one, one_pow, mul_one]
  rw [← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **THEOREM** (an interaction through the shared mode). Two systems that never act on each other, but couple to one mode round a loop with an
area, are left entangled. The joint phase is the product of the coupling strengths times twice the phase of the loop. It is taken to be less than a
full turn. -/
theorem entangles (closed : l.sum = 0) {a a' : A} {b b' : B} (h0 : 2 * area l * (e a - e a') * (e' b' - e' b) ≠ 0)
    (h1 : |2 * area l * (e a - e a') * (e' b' - e' b)| < 2 * Real.pi) {f : A → ℂ} {g : B → ℂ} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    ¬ IsProduct ((around C l hx e e').change (both f g)) := by
  refine (Interaction.entangled_iff (around_noWhichPath hx closed) hf hg).2 ⟨a, a', b, b', fun k => h0 ?_⟩
  rw [around_fringe hx closed, around_fringe hx closed] at k
  have k' : Complex.exp ((2 * area l * (e a - e a') * (e' b' - e' b) : ℝ) * Complex.I) = 1 := by
    rw [show 2 * area l * (e a - e a') * (e' b' - e' b) = ((e a + e' b') ^ 2 * area l - (e a + e' b) ^ 2 * area l) -
      ((e a' + e' b') ^ 2 * area l - (e a' + e' b) ^ 2 * area l) by ring, Complex.ofReal_sub, sub_mul, Complex.exp_sub, k, div_self
        (Complex.exp_ne_zero _)]
  have c := congrArg Complex.re k'
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at c
  exact (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h1).1 (abs_lt.1 h1).2).1 c

/-- **THEOREM** (the exchange in `Mutual`, from coupling). Let two systems couple with the strengths `a` and `b`, below `N`, round a loop of phase
`π / N`. Their joint phase is `steps N a b`, as for two prime modes in `SuperposedBodies.exchange_is_controlledPhase`. The rest is a phase of each
alone. -/
theorem exchange_from_coupling {N : ℕ} [NeZero N] (closed : l.sum = 0) (phase : area l = Real.pi / N) (a b : ZMod N) :
    (around C l hx (fun a : ZMod N => (a.val : ℝ)) (fun b : ZMod N => (b.val : ℝ))).beside (a, b) =
      Complex.exp (steps N a b * Complex.I) • (Complex.exp ((a.val ^ 2 * (Real.pi / N) : ℝ) * Complex.I) * Complex.exp
        ((b.val ^ 2 * (Real.pi / N) : ℝ) * Complex.I)) • x := by
  rw [around_beside hx closed, phase, smul_smul, ← Complex.exp_add, ← Complex.exp_add, steps]
  congr 2
  push_cast
  ring

/-- **THEOREM** (there are such systems). Two systems with two states each, one that couples and one that does not. -/
theorem exists_entangled : ∃ (C : Shared Plane) (l : List ℂ) (x : Plane) (hx : ‖x‖ = 1), l.sum = 0 ∧
    ¬ IsProduct ((around C l hx (fun a : Fin 2 => (a.val : ℝ)) (fun b : Fin 2 => (b.val : ℝ))).change (both (fun _ => 1) fun _ => 1)) := by
  obtain ⟨C, -⟩ := exists_shared
  have r : area (Shared.square (1 / 2)) = 1 / 2 := by rw [Shared.square_area]; norm_num
  refine ⟨C, Shared.square (1 / 2), place 0, place_orthonormal.1 0, Shared.square_closed _, ?_⟩
  refine entangles _ (Shared.square_closed _) (a := 0) (a' := 1) (b := 0) (b' := 1) ?_ ?_ (fun _ => one_ne_zero) (fun _ => one_ne_zero)
  · rw [r]; norm_num
  · rw [r]; norm_num; linarith [Real.pi_gt_three]

/-- **THEOREM** (no loop, no interaction). If the path goes back the way it came, they are left as they were, not entangled. -/
theorem isProduct_of_retraced (m : List ℂ) {f : A → ℂ} {g : B → ℂ} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    IsProduct ((around C (m ++ (coupled (-1) m).reverse) hx e e').change (both f g)) := by
  have closed : (m ++ (coupled (-1) m).reverse).sum = 0 := by rw [List.sum_append, List.sum_reverse, coupled_sum]; push_cast; ring
  refine (Interaction.isProduct_iff (around_noWhichPath hx closed) hf hg).2 fun a a' b b' => ?_
  rw [around_fringe hx closed, around_fringe hx closed, area_retraced]
  simp

end

end DimensionalUnification.Bind

#print axioms DimensionalUnification.Bind.Shared.loop_phase
#print axioms DimensionalUnification.Bind.Shared.one_at_a_time
#print axioms DimensionalUnification.Bind.Shared.constant_coupling
#print axioms DimensionalUnification.Bind.Shared.joint_phase_pos
#print axioms DimensionalUnification.Bind.exists_shared
#print axioms DimensionalUnification.Bind.entangles
#print axioms DimensionalUnification.Bind.exists_entangled
#print axioms DimensionalUnification.Bind.exchange_from_coupling
#print axioms DimensionalUnification.Bind.isProduct_of_retraced
