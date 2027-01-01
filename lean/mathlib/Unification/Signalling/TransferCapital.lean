import Unification.Signalling.TransferFlow

/-! Liquidity for a reader with finite pooled stock. -/
namespace Unification.Signalling.TransferCapital

-- net change and greatest debit reached within a pair, before clipping
structure Pair where
  net : Int
  dip : Int

def net : List Pair → Int
  | [] => 0
  | x :: xs => x.net + net xs

def losses : List Pair → Int
  | [] => 0
  | x :: xs => max 0 (-x.net) + losses xs

def margin (D : Int) (xs : List Pair) :=
  ∀ x ∈ xs, x.dip ≤ D + max 0 (-x.net)

-- A failed debit cannot be rescued at settlement.
def run (C b : Int) : List Pair → Option Int
  | [] => some b
  | x :: xs => if x.dip ≤ b then run C (min C (b+x.net)) xs else none

theorem budget (xs : List Pair) : 0 ≤ losses xs ∧ 0 ≤ net xs + losses xs := by
  induction xs with
  | nil => simp [net, losses]
  | cons x xs ih => simp only [net, losses]; omega

theorem reserve (xs : List Pair) (C b D : Int) (m : margin D xs)
    (h : D + losses xs ≤ b) (cap : b ≤ C) :
    ∃ y, run C b xs = some y ∧ min (b+net xs) (C-losses xs) ≤ y ∧ y ≤ C := by
  induction xs generalizing b with
  | nil =>
    exact ⟨b, rfl, by simp [net, losses]; omega, cap⟩
  | cons x xs ih =>
    have pos := (budget xs).1
    have md := m x (by simp)
    simp only [losses] at h
    have ok : x.dip ≤ b := by omega
    have rest : margin D xs := fun z hz => m z (by simp [hz])
    obtain ⟨y,hy,lb,ub⟩ := ih (min C (b+x.net)) rest (by omega) (by omega)
    refine ⟨y, ?_, ?_, ub⟩
    · simp [run, ok, hy]
    · simp only [net, losses]
      have cover := (budget xs).2
      omega

-- The build cost is paid once, out of the same initial balance.
theorem funded (xs : List Pair) (C start cost D L : Int)
    (m : margin D xs) (loss : losses xs ≤ L) (surplus : 0 ≤ net xs)
    (seed : D+L+cost ≤ start) (space : start-cost ≤ C) (room : D+L+L ≤ C) :
    ∃ y, run C (start-cost) xs = some y ∧ D+L ≤ y ∧ y ≤ C := by
  obtain ⟨y,hy,lb,ub⟩ := reserve xs C (start-cost) D m (by omega) space
  exact ⟨y,hy,by omega,ub⟩

def gain : Pair := ⟨11,1⟩
def back : Pair := ⟨-1,13⟩
def drain : Pair := ⟨-25,25⟩
def down := [drain,drain,back,back,back,back]
def up := List.replicate 6 gain

theorem permute {xs ys : List Pair} (p : xs.Perm ys) :
    net xs = net ys ∧ losses xs = losses ys := by
  induction p with
  | nil => simp
  | cons x p ih => simp [net, losses, ih]
  | swap x y zs => simp only [net, losses]; omega
  | trans p q a b => omega

theorem block (xs : List Pair) (p : xs.Perm (down ++ up)) (C b : Int)
    (ready : 66 ≤ b) (cap : b ≤ C) (room : 120 ≤ C) :
    ∃ y, run C b xs = some y ∧ 66 ≤ y ∧ y ≤ C := by
  have h := permute p
  have hn : net (down ++ up) = 12 := by decide
  have hl : losses (down ++ up) = 54 := by decide
  have m : margin 12 xs := by
    intro x hx
    have mem := p.mem_iff.mp hx
    simp [down, up] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  obtain ⟨y,hy,lb,ub⟩ := reserve xs C b 12 m (by omega) cap
  exact ⟨y,hy,by omega,ub⟩

theorem chain (bs : List (List Pair)) (valid : ∀ xs ∈ bs, xs.Perm (down ++ up))
    (C b : Int) (ready : 66 ≤ b) (cap : b ≤ C) (room : 120 ≤ C) :
    ∃ y, run C b bs.flatten = some y ∧ 66 ≤ y ∧ y ≤ C := by
  have join : ∀ (xs ys : List Pair) (s t : Int), run C s xs = some t →
      run C s (xs ++ ys) = run C t ys := by
    intro xs ys
    induction xs with
    | nil => simp [run]
    | cons x xs ih =>
      intro s t h
      by_cases ok : x.dip ≤ s
      · simp [run, ok] at h ⊢
        exact ih _ _ h
      · simp [run, ok] at h
  induction bs generalizing b with
  | nil => exact ⟨b,rfl,ready,cap⟩
  | cons xs bs ih =>
    obtain ⟨t,ht,lo,hi⟩ := block xs (valid xs (by simp)) C b ready cap room
    rw [List.flatten_cons, join xs bs.flatten b t ht]
    exact ih (fun z hz => valid z (by simp [hz])) t lo hi

-- Before building, take only the fair first transfer. Boundary states
-- 0 and 6 stand for 6 and 78 credits. Hit probabilities scaled by six.
theorem bootstrap (p : Nat → Rat) (lo : p 0 = 0) (hi : p 6 = 6)
    (fair : ∀ i : Nat, i < 5 → 2*p (i+1) = p i + p (i+2)) :
    p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 3 ∧ p 4 = 4 ∧ p 5 = 5 := by
  have h0 := fair 0 (by decide)
  have h1 := fair 1 (by decide)
  have h2 := fair 2 (by decide)
  have h3 := fair 3 (by decide)
  have h4 := fair 4 (by decide)
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4
  grind

theorem build (bs : List (List Pair)) (valid : ∀ xs ∈ bs, xs.Perm (down ++ up)) :
    ∃ y, run 120 (78-12) bs.flatten = some y ∧ 66 ≤ y ∧ y ≤ 120 :=
  chain bs valid 120 (78-12) (by decide) (by decide) (by decide)

theorem tight :
    net (down ++ up) = 12 ∧ losses (down ++ up) = 54 ∧
    run 120 65 (down ++ up) = none ∧
    run 119 119 (up ++ down ++ down ++ up) = none ∧
    run 120 66 (up ++ down ++ down ++ up) = some 78 := by decide

end Unification.Signalling.TransferCapital
