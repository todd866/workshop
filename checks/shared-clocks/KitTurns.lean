import Mathlib

/-! Local priority rotors and order-independent event cuts.
Each update uses a fixed private mark indexed by the site's own counter.
A mark may include all lottery draws and their bounded retries. -/
namespace KitTurns

variable {V A : Type}

structure Machine (V A : Type) where
  link : V → V → Prop
  symm : ∀ {i j}, link i j → link j i
  points : V → V → ℕ → Prop
  exclusive : ∀ {i j n}, link i j → points i j n → ¬ points j i n
  draw : V → ℕ → (V → A) → A
  localDraw : ∀ i n x y, x i = y i → (∀ j, link i j → x j = y j) → draw i n x = draw i n y

structure State (V A : Type) where
  used : V → ℕ
  rule : V → A

variable [DecidableEq V] (m : Machine V A)

def ready (s : State V A) (i : V) :=
  ∀ j, m.link i j → m.points i j (s.used i + s.used j)

def fire (s : State V A) (i : V) : State V A :=
  ⟨Function.update s.used i (s.used i + 1),
   Function.update s.rule i (m.draw i (s.used i) s.rule)⟩

omit [DecidableEq V] in
theorem apart {s : State V A} {i j : V} (a : ready m s i) (b : ready m s j) :
    ¬ m.link i j := by
  intro e
  exact m.exclusive e (a j e) (by rw [Nat.add_comm]; exact b i (m.symm e))

theorem stays {s : State V A} {i j : V} (a : ready m s i) (b : ready m s j)
    (d : i ≠ j) : ready m (fire m s j) i := by
  intro k e
  have dk : k ≠ j := by rintro rfl; exact apart m a b e
  simpa [fire, d, dk] using a k e

theorem unaffected {s : State V A} {i j : V} (a : ready m s i) (b : ready m s j)
    (d : i ≠ j) :
    m.draw i ((fire m s j).used i) (fire m s j).rule = m.draw i (s.used i) s.rule := by
  rw [show (fire m s j).used i = s.used i by simp [fire, d]]
  apply m.localDraw
  · simp [fire, d]
  intro k e
  have dk : k ≠ j := by rintro rfl; exact apart m a b e
  simp [fire, dk]

theorem diamond {s : State V A} {i j : V} (a : ready m s i) (b : ready m s j)
    (d : i ≠ j) :
    fire m (fire m s i) j = fire m (fire m s j) i := by
  have u := unaffected m a b d
  have v := unaffected m b a d.symm
  unfold fire at *
  rw [u, v]
  congr 1 <;> funext k
  all_goals
    by_cases h : k = i
    · subst k; simp [d]
    by_cases g : k = j
    · subst k; simp [Ne.symm d]
    simp [h, g]

-- A path has a length for induction, with no prescribed priority order.
inductive Path : ℕ → State V A → State V A → Prop
  | idle (s) : Path 0 s s
  | step {n i s t} : ready m s i → Path n (fire m s i) t → Path (n+1) s t

theorem used_mono {n : ℕ} {s t : State V A} (p : Path m n s t) (i : V) :
    s.used i ≤ t.used i := by
  induction p with
  | idle => exact le_rfl
  | @step n j s t _ _ ih =>
    apply le_trans _ ih
    by_cases d : i = j
    · subst i; simp [fire]
    simp [fire, d]

-- An enabled event present in a later cut can be moved to the front.
theorem exchange {n : ℕ} {s t : State V A} {i : V} (p : Path m n s t)
    (a : ready m s i) (grow : s.used i < t.used i) :
    Path m (n-1) (fire m s i) t := by
  induction p with
  | idle => omega
  | @step n j s t b rest ih =>
    by_cases d : i = j
    · subst j; exact rest
    have incr : (fire m s j).used i < t.used i := by simpa [fire,d] using grow
    cases n with
    | zero => cases rest; omega
    | succ n =>
      apply Path.step (stays m b a (Ne.symm d))
      rw [diamond m a b d]
      exact ih (stays m a b d) incr

theorem cut_unique {n r : ℕ} {s t u : State V A} (p : Path m n s t)
    (q : Path m r s u) (same : t.used = u.used) : t = u := by
  induction p generalizing r u with
  | idle =>
    cases q with
    | idle => rfl
    | @step _ j s u _ rest =>
      have h := used_mono m rest j
      have eq := congrFun same j
      simp only [fire, Function.update_self] at h
      omega
  | @step _ i s t h rest ih =>
    have grow : s.used i < u.used i := by
      have z := used_mono m rest i
      have eq := congrFun same i
      simp only [fire, Function.update_self] at z
      omega
    exact ih (exchange m q h grow) same

-- A path with fewer uses of each stack can be completed to the other
-- path's exact state. Neither path needs to be the other's prefix.
theorem extend_cut {n r : ℕ} {s t u : State V A} (p : Path m n s t)
    (q : Path m r s u) (incl : ∀ i, t.used i ≤ u.used i) :
    ∃ k, Path m k t u := by
  induction p generalizing r with
  | idle => exact ⟨_, q⟩
  | @step _ i s t h rest ih =>
    have grow : s.used i < u.used i := by
      have z := used_mono m rest i
      simp only [fire, Function.update_self] at z
      exact lt_of_lt_of_le (Nat.lt_of_succ_le z) (incl i)
    exact ih (exchange m q h grow) incl

theorem no_dead_end {n : ℕ} {s t : State V A} (p : Path m n s t)
    (live : ∀ f : V → ℕ, ∃ r u, Path m r s u ∧ ∀ i, f i < u.used i)
    (i : V) : ∃ j, ready m t j := by
  obtain ⟨_, u, q, past⟩ := live t.used
  obtain ⟨_, h⟩ := extend_cut m p q (fun j => (past j).le)
  cases h with
  | idle => exact (lt_irrefl _ (past i)).elim
  | step start _ => exact ⟨_, start⟩

-- The edge segment for a parent ends at its last required turn. We
-- orient the parent as true and the child as false on each rooted edge.
def segment (w : List Bool) (parent child : ℕ) : Prop :=
  w.count true = parent ∧ w.count false = child ∧
    (w = [] ∨ ∃ v, w = v ++ [true])

theorem join_segment {u v : List Bool} {a b c d : ℕ}
    (hu : segment u a b) (hv : segment v c d) :
    segment (u ++ v) (a+c) (b+d) := by
  refine ⟨by rw [List.count_append, hu.1, hv.1],
          by rw [List.count_append, hu.2.1, hv.2.1], ?_⟩
  rcases hv.2.2 with rfl | ⟨w,rfl⟩
  · simpa using hu.2.2
  · exact Or.inr ⟨u ++ w, by simp⟩

-- Stop the first time an endpoint disagrees. At prefix zero we inspect
-- the resident. Each subsequent test sees one new value, never a future draw.
def stop (ok : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if ok (stop ok n) then n+1 else stop ok n

theorem stop_exact (ok : ℕ → Bool) (n : ℕ) :
    stop ok n ≤ n ∧ (ok (stop ok n) = true ↔ ∀ i ≤ n, ok i = true) := by
  induction n with
  | zero => simp [stop]
  | succ n ih =>
    rw [stop]
    split
    · next h =>
        refine ⟨le_rfl, ?_, fun all => all _ le_rfl⟩
        intro last i hi
        by_cases hi' : i ≤ n
        · exact ih.2.mp h i hi'
        · have : i = n+1 := by omega
          exact this.symm ▸ last
    · next h =>
        exact ⟨Nat.le.step ih.1, fun bad => False.elim (h bad),
          fun all => all _ (Nat.le.step ih.1)⟩

-- Once the inner neighbours fix the only possible convention, inner
-- success can be decided AFTER both stops. No access to it is needed.
theorem worst_order (inner : Prop) (l r : ℕ → Bool) (a b : ℕ) :
    (inner ∧ l (stop l a) = true ∧ r (stop r b) = true) ↔
      ∀ i ≤ a, ∀ j ≤ b, inner ∧ l i = true ∧ r j = true := by
  constructor
  · rintro ⟨h,hl,hr⟩ i hi j hj
    exact ⟨h,(stop_exact l a).2.mp hl i hi,(stop_exact r b).2.mp hr j hj⟩
  · intro h
    exact h _ (stop_exact l a).1 _ (stop_exact r b).1

-- On a triangle the possible *last* site is unique as well. To undo a
-- move, look one letter back on both incident links. This concerns link
-- cursors alone. Reconstructing an overwritten rule would need storage.
theorem unique_last {S : Type} (prev : S → V → V → Prop)
    (opp : ∀ s i j, i ≠ j → prev s i j → ¬ prev s j i)
    (undo : S → V → S) {x y z : S} {i j : V}
    (left : ∀ k, i ≠ k → prev z i k) (right : ∀ k, j ≠ k → prev z j k)
    (hx : undo z i = x) (hy : undo z j = y) : i = j ∧ x = y := by
  have eq : i = j := by
    by_contra d
    exact opp z i j d (left j d) (right i (Ne.symm d))
  subst j
  exact ⟨rfl, hx.symm.trans hy⟩

-- A complete return on the three links uses each endpoint in the
-- word's own ratio. Eliminating the common counts closes the loop.
theorem ratio_loop (a b c p q r s t u : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a*q = b*p) (bc : b*s = c*r) (ca : c*u = a*t) :
    p*r*t = q*s*u := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a*b*c by positivity)
  calc
    a*b*c*(p*r*t) = (b*p)*(c*r)*(a*t) := by ring
    _ = (a*q)*(b*s)*(c*u) := by rw [ab,bc,ca]
    _ = a*b*c*(q*s*u) := by ring

-- Signed counter discrepancies cannot stay bounded around a cycle with
-- 2:1 priorities on each successive edge unless the counts stay bounded.
theorem cycle_bound (a b c e : ℕ) (ab : 2*b ≤ a+e) (bc : 2*c ≤ b+e)
    (ca : 2*a ≤ c+e) : a ≤ e ∧ b ≤ e ∧ c ≤ e := by
  omega

end KitTurns
