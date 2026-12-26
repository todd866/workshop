import DimensionalUnification.Hangs.CommonMode

/-!
# When a view of a unitary evolution has autonomous dynamics

The whole is a Hilbert space of waves. It evolves by isometries, one for each value of a parameter `t`, so every step can be undone. A **view** is a
closed subspace of the waves (`H`). What is **seen** of a wave at `t` is its orthogonal projection onto the view. The view has **autonomous
dynamics** when what is seen at `t` settles what is seen at `s + t` (`Autonomous`): the compression of the evolution to the view is a semigroup.
Then whoever has only the view finds an equation of motion there, and needs no whole.

* `autonomous_iff`: **the view has autonomous dynamics exactly when what has left it never comes back.** What has left is the **outgoing** subspace
  (`outgoing`): all that the view reaches and does not hold.
* `backwards`: then the backwards dynamics is autonomous too. The direction is not in the whole.
* `autonomous_of_backwards_invariant`: a view that is invariant under the backwards evolution has autonomous dynamics forwards.
* `norm_loss_eq_outflow`: the norm that the view loses between two values of `t` is the norm of what leaves it in between, exactly.
  `outflow_orthogonal`: and what leaves is orthogonal to anything that left before, wherever that has got to. So the whole needs a new dimension
  each time.
* `recurrent_not_dissipative`: **let a wave of the view be recurrent: as near to itself as we like, at arbitrarily large `t`. Then it never leaves
  the view.** If all of them are, nothing leaves the view at all, and its dynamics loses nothing.
* `finite_dim_not_dissipative`: so it is in finite dimension. **A view with irreversible dynamics needs an infinite-dimensional whole.**
* `evolution_recurrent`, `evolution_not_dissipative`: **and infinite dimension is not enough.** The whole's own evolution rotates each prime mode by
  itself, and every wave is recurrent under it. So it gives no view irreversible dynamics. For that, the whole has to change in some other way,
  under which some wave is not recurrent. In `LineProgram` the modes shift along a line, and then a view does have irreversible dynamics
  (`LineShift`).

This is a bridge to Sarason's lemma (1965) on semi-invariant subspaces and the unitary dilations of Sz.-Nagy, where a contraction semigroup is the
compression of a unitary group. It is a bridge to the scattering theory of Lax and Phillips, with its incoming, interacting and outgoing subspaces,
and to Poincaré recurrence.

**How this is meant.** A horizon is where what goes out of view does not come back. By `autonomous_iff` that is what lets the outside have dynamics
of its own, and no record has to be made there for it. An echo from a horizon would be a failure of that.

**What is taken.** That a view is a closed subspace, and that what is seen is the projection onto it. A reduced state of some modes with the others
traced out, as in `Cut`, is another thing, and is not treated. `evolution_not_dissipative` is about normalisable waves. At the whole's own
temperature there is no such wave (`Temperature`), and nothing here says what happens there. A record that goes on for ever, as in
`HorizonDecoherence`, is in that other case: its low frequencies have infinite weight, which no normalisable wave has. So there are two ways to
irreversible dynamics: the modes shift along a line, or the wave is not normalisable.

**Not shown.** Why some mode has an infinite orbit, which is what the shift comes to (`EigenstateMaps`). That space and time are such a view, or
that its dynamics is Einstein's equation.
-/

namespace DimensionalUnification.AutonomousView

open Filter Topology MeasureTheory
open DimensionalUnification.Whole DimensionalUnification.WholeMaking DimensionalUnification.CommonMode
open scoped InnerProductSpace NNReal

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {T : Type*} (U : T → K →ₗᵢ[ℂ] K) (H : Submodule ℂ K)

/-- All that the view reaches: what it holds, and what has left it. -/
def reach : Submodule ℂ K := (Submodule.span ℂ {y | ∃ t, ∃ x ∈ H, U t x = y}).topologicalClosure

/-- What has left the view: all that it reaches and does not hold. -/
def outgoing : Submodule ℂ K := reach U H ⊓ Hᗮ

theorem mem_reach (t : T) {x : K} (hx : x ∈ H) : U t x ∈ reach U H :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, x, hx, rfl⟩)

variable [AddCommMonoid T]

theorem le_reach (h0 : ∀ x, U 0 x = x) : H ≤ reach U H := fun x hx => by
  have := mem_reach U H 0 hx
  rwa [h0] at this

variable [H.HasOrthogonalProjection]

/-- What is seen of the wave `x` at the parameter `t`: its projection onto the view. -/
def seen (t : T) (x : K) : K := H.starProjection (U t x)

/-- **The view has autonomous dynamics**: what is seen at `t` settles what is seen at `s + t`. -/
def Autonomous : Prop := ∀ s t, ∀ x ∈ H, seen U H (s + t) x = seen U H s (seen U H t x)

/-- With autonomous dynamics, the projection onto the view may be made at any value of `t` on the way. -/
theorem cut_twice (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (h : Autonomous U H) (s : T) {m : K} (hm : m ∈ reach U H) :
    H.starProjection (U s m) = H.starProjection (U s (H.starProjection m)) := by
  let f : K →L[ℂ] K := H.starProjection ∘L (U s).toContinuousLinearMap
  let g : K →L[ℂ] K := f ∘L H.starProjection
  have hc : IsClosed ((LinearMap.eqLocus (f : K →ₗ[ℂ] K) (g : K →ₗ[ℂ] K) : Submodule ℂ K) : Set K) := by
    show IsClosed {x : K | f x = g x}
    exact isClosed_eq f.continuous g.continuous
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc hm
  rintro _ ⟨t, x, hx, rfl⟩
  show H.starProjection (U s (U t x)) = H.starProjection (U s (H.starProjection (U t x)))
  rw [← hadd]
  exact h s t x hx

/-- With autonomous dynamics, what has left the view never comes back into it. -/
theorem outgoing_stays (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (h : Autonomous U H) {y : K} (hy : y ∈ outgoing U H) (s : T) :
    U s y ∈ Hᗮ := by
  rw [← Submodule.starProjection_apply_eq_zero_iff, cut_twice U H hadd h s (Submodule.mem_inf.1 hy).1,
    (Submodule.starProjection_apply_eq_zero_iff (K := H)).2 (Submodule.mem_inf.1 hy).2, map_zero, map_zero]

/-- **The view has autonomous dynamics exactly when what has left it never comes back.** -/
theorem autonomous_iff (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x)) :
    Autonomous U H ↔ ∀ y ∈ outgoing U H, ∀ s, U s y ∈ Hᗮ := by
  refine ⟨fun h y hy s => outgoing_stays U H hadd h hy s, fun h s t x hx => ?_⟩
  have hg : U t x - H.starProjection (U t x) ∈ outgoing U H :=
    Submodule.mem_inf.2 ⟨(reach U H).sub_mem (mem_reach U H t hx) (le_reach U H h0 (H.starProjection_apply_mem _)),
      Submodule.sub_starProjection_mem_orthogonal (K := H) _⟩
  have e : U (s + t) x = U s (H.starProjection (U t x)) + U s (U t x - H.starProjection (U t x)) := by
    rw [← map_add, add_sub_cancel, hadd]
  show H.starProjection (U (s + t) x) = H.starProjection (U s (H.starProjection (U t x)))
  rw [e, map_add, (Submodule.starProjection_apply_eq_zero_iff (K := H)).2 (h _ hg s), add_zero]

/-- **A view that is invariant under the backwards evolution has autonomous dynamics forwards.** `V` undoes `U`. Forwards, what is out of the view
stays out. -/
theorem autonomous_of_backwards_invariant (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x)) {V : T → K →ₗᵢ[ℂ] K}
    (hinv : ∀ t x, V t (U t x) = x) (hV : ∀ t, ∀ x ∈ H, V t x ∈ H) : Autonomous U H :=
  (autonomous_iff U H h0 hadd).2 fun y hy s => (Submodule.mem_orthogonal (K := H) _).2 fun x hx => by
    rw [← (V s).inner_map_map, hinv]
    exact Submodule.inner_right_of_mem_orthogonal (hV s x hx) (Submodule.mem_inf.1 hy).2

theorem inner_seen {x : K} (hx : x ∈ H) (v : K) : ⟪x, H.starProjection v⟫_ℂ = ⟪x, v⟫_ℂ := by
  rw [← Submodule.inner_starProjection_left_eq_right, (Submodule.starProjection_eq_self_iff (K := H)).2 hx]

/-- **Backwards the view has autonomous dynamics too.** `V` undoes `U`. -/
theorem backwards {V : T → K →ₗᵢ[ℂ] K} (hinv : ∀ t x, V t (U t x) = x) (h : Autonomous U H) : Autonomous V H := by
  have adj : ∀ t a b, ⟪V t a, b⟫_ℂ = ⟪a, U t b⟫_ℂ := fun t a b => by
    conv_lhs => rw [← hinv t b]
    exact (V t).inner_map_map _ _
  intro s t x hx
  refine ext_inner_right ℂ fun y => ?_
  have hz : H.starProjection y ∈ H := H.starProjection_apply_mem y
  have key : H.starProjection (U (t + s) (H.starProjection y)) =
      H.starProjection (U t (H.starProjection (U s (H.starProjection y)))) := h t s _ hz
  calc ⟪seen V H (s + t) x, y⟫_ℂ
      = ⟪V (s + t) x, H.starProjection y⟫_ℂ := Submodule.inner_starProjection_left_eq_right (K := H) _ _
    _ = ⟪x, U (s + t) (H.starProjection y)⟫_ℂ := adj _ _ _
    _ = ⟪x, H.starProjection (U (t + s) (H.starProjection y))⟫_ℂ := by rw [inner_seen H hx, add_comm]
    _ = ⟪x, U t (H.starProjection (U s (H.starProjection y)))⟫_ℂ := by rw [key, inner_seen H hx]
    _ = ⟪V t x, H.starProjection (U s (H.starProjection y))⟫_ℂ := (adj _ _ _).symm
    _ = ⟪H.starProjection (V t x), U s (H.starProjection y)⟫_ℂ := (Submodule.inner_starProjection_left_eq_right (K := H) _ _).symm
    _ = ⟪V s (H.starProjection (V t x)), H.starProjection y⟫_ℂ := (adj _ _ _).symm
    _ = ⟪seen V H s (seen V H t x), y⟫_ℂ := (Submodule.inner_starProjection_left_eq_right (K := H) _ _).symm

/-- **The norm that the view loses is the norm of what leaves it**, exactly. -/
theorem norm_loss_eq_outflow (h : Autonomous U H) (s t : T) {x : K} (hx : x ∈ H) :
    ‖seen U H t x‖ ^ 2 = ‖seen U H (s + t) x‖ ^ 2 + ‖U s (seen U H t x) - seen U H s (seen U H t x)‖ ^ 2 := by
  have e := h s t x hx
  simp only [seen] at e ⊢
  rw [e, ← (U s).norm_map (H.starProjection (U t x)),
    Submodule.norm_sq_eq_add_norm_sq_starProjection (U s (H.starProjection (U t x))) H, Submodule.starProjection_orthogonal_val]

/-- **What leaves now is orthogonal to anything that left before**, wherever that has got to. -/
theorem outflow_orthogonal (hadd : ∀ s t x, U (s + t) x = U s (U t x)) (h : Autonomous U H) {g : K} (hg : g ∈ outgoing U H) {y : K} (hy : y ∈ H)
    (s : T) : ⟪U s g, U s y - H.starProjection (U s y)⟫_ℂ = 0 := by
  have h1 := (Submodule.mem_orthogonal' (K := H) _).1 (outgoing_stays U H hadd h hg s) _ (H.starProjection_apply_mem (U s y))
  have h2 := (Submodule.mem_orthogonal' (K := H) _).1 (Submodule.mem_inf.1 hg).2 y hy
  rw [inner_sub_right, (U s).inner_map_map, h1, h2, sub_zero]

/-- **A recurrent wave never leaves.** Let the view have autonomous dynamics, and let a wave of it come back as near as we like at arbitrarily large
`t`. Then it stays in the view. -/
theorem recurrent_not_dissipative (h : Autonomous U H) {x : K} (hx : x ∈ H) (hr : ∀ ε > 0, ∀ a, ∃ s, ‖U (s + a) x - x‖ < ε) (a : T) :
    U a x ∈ H := by
  have contr : ∀ s z, ‖seen U H s z‖ ≤ ‖z‖ := fun s z =>
    (Submodule.norm_starProjection_apply_le (K := H) (U s z)).trans ((U s).norm_map z).le
  rw [Submodule.mem_iff_norm_starProjection, (U a).norm_map]
  refine le_antisymm (contr a x) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨s, hs⟩ := hr ε hε a
  have hx' : H.starProjection x = x := (Submodule.starProjection_eq_self_iff (K := H)).2 hx
  have hle : ‖H.starProjection (U (s + a) x)‖ ≤ ‖H.starProjection (U a x)‖ := by
    have e := h s a x hx
    simp only [seen] at e
    rw [e]
    exact contr s _
  calc ‖x‖ = ‖H.starProjection (U (s + a) x) - H.starProjection (U (s + a) x - x)‖ := by rw [map_sub, hx', sub_sub_cancel]
    _ ≤ ‖H.starProjection (U (s + a) x)‖ + ‖H.starProjection (U (s + a) x - x)‖ := norm_sub_le _ _
    _ < ‖H.starProjection (U a x)‖ + ε :=
      add_lt_add_of_le_of_lt hle ((Submodule.norm_starProjection_apply_le (K := H) _).trans_lt hs)

/-! ## Finite dimension -/

/-- In finite dimension every wave is recurrent. -/
theorem finite_returns [FiniteDimensional ℂ K] (W : ℕ → K →ₗᵢ[ℂ] K) (hadd : ∀ s t x, W (s + t) x = W s (W t x)) (x : K) {ε : ℝ}
    (hε : 0 < ε) (a : ℕ) : ∃ s, ‖W (s + a) x - x‖ < ε := by
  have := FiniteDimensional.proper ℂ K
  have hb : ∀ n : ℕ, W (n * (a + 1)) x ∈ Metric.closedBall (0 : K) ‖x‖ := fun n => by
    rw [mem_closedBall_zero_iff]
    exact ((W _).norm_map x).le
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : K) ‖x‖).tendsto_subseq hb
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz.cauchySeq ε hε
  have hd : dist (W (φ (N + 1) * (a + 1)) x) (W (φ N * (a + 1)) x) < ε := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  obtain ⟨d, hd'⟩ : ∃ d, φ (N + 1) = φ N + (d + 1) := ⟨φ (N + 1) - φ N - 1, by omega⟩
  have e : φ N * (a + 1) + (d * (a + 1) + 1 + a) = φ (N + 1) * (a + 1) := by rw [hd']; ring
  refine ⟨d * (a + 1) + 1, ?_⟩
  rw [← (W (φ N * (a + 1))).norm_map, map_sub, ← hadd, e, ← dist_eq_norm]
  exact hd

/-- **A view with irreversible dynamics needs an infinite-dimensional whole.** In finite dimension nothing leaves a view that has
autonomous dynamics. -/
theorem finite_dim_not_dissipative [FiniteDimensional ℂ K] (W : ℕ → K →ₗᵢ[ℂ] K) (hadd : ∀ s t x, W (s + t) x = W s (W t x)) (h : Autonomous W H)
    {x : K} (hx : x ∈ H) (a : ℕ) : W a x ∈ H :=
  recurrent_not_dissipative W H h hx (fun _ hε a => finite_returns W hadd x hε a) a

end

/-! ## The whole's own evolution -/

/-- A wave of the whole, phase-shifted a little, is changed a little. -/
theorem phaseShift_near (ψ : Amp) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : State), ∀ u ∈ W, ‖Lp.compMeasurePreserving (u + ·) (measurePreserving_add_left haar u) ψ - ψ‖ < ε := by
  let g : C(State, C(State, State)) := ContinuousMap.curry ⟨fun p : State × State => p.1 + p.2, continuous_add⟩
  have : haar.Regular := by unfold haar; infer_instance
  have h0 : Lp.compMeasurePreserving (g 0) (measurePreserving_add_left haar 0) ψ = ψ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_left haar (0 : State))] with θ hθ
    exact hθ.trans (by simp)
  have ht : Tendsto (fun u : State => Lp.compMeasurePreserving (g u) (measurePreserving_add_left haar u) ψ) (𝓝 0) (𝓝 ψ) := by
    have := Filter.Tendsto.compMeasurePreservingLp (μ := haar) (ν := haar) (tendsto_const_nhds (x := ψ)) (g.continuous.tendsto 0)
      (fun u => measurePreserving_add_left haar u) (measurePreserving_add_left haar 0) ENNReal.ofNat_ne_top
    rwa [h0] at this
  exact ⟨_, Metric.tendsto_nhds.1 ht ε hε, fun u hu => by rw [← dist_eq_norm]; exact hu⟩

/-- **Under the whole's own evolution every wave is recurrent**: as near to itself as we like, at arbitrarily large `t`. -/
theorem evolution_recurrent (ψ : Amp) {ε : ℝ} (hε : 0 < ε) (a : NNReal) : ∃ s : NNReal, ‖along ((s + a : NNReal) : ℝ) ψ - ψ‖ < ε := by
  obtain ⟨W, hW, h⟩ := phaseShift_near ψ hε
  obtain ⟨_, ⟨t, ht, rfl⟩, htW⟩ := (dense_flow_tail (a : ℝ)).exists_mem_open isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hW⟩
  refine ⟨Real.toNNReal (t - a), ?_⟩
  have e : ((Real.toNNReal (t - a) + a : NNReal) : ℝ) = t := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 ht), sub_add_cancel]
  rw [e]
  exact h _ (interior_subset htW)

/-- **The whole's own evolution gives no view irreversible dynamics.** If a view has autonomous dynamics along it, nothing ever leaves that view. -/
theorem evolution_not_dissipative (H : Submodule ℂ Amp) [H.HasOrthogonalProjection] (h : Autonomous (fun t : NNReal => along (t : ℝ)) H) {ψ : Amp}
    (hψ : ψ ∈ H) (t : NNReal) : along (t : ℝ) ψ ∈ H :=
  recurrent_not_dissipative _ H h hψ (fun _ hε a => evolution_recurrent ψ hε a) t

end DimensionalUnification.AutonomousView

#print axioms DimensionalUnification.AutonomousView.autonomous_iff
#print axioms DimensionalUnification.AutonomousView.autonomous_of_backwards_invariant
#print axioms DimensionalUnification.AutonomousView.backwards
#print axioms DimensionalUnification.AutonomousView.norm_loss_eq_outflow
#print axioms DimensionalUnification.AutonomousView.outflow_orthogonal
#print axioms DimensionalUnification.AutonomousView.recurrent_not_dissipative
#print axioms DimensionalUnification.AutonomousView.finite_dim_not_dissipative
#print axioms DimensionalUnification.AutonomousView.evolution_recurrent
#print axioms DimensionalUnification.AutonomousView.evolution_not_dissipative
