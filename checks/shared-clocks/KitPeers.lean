import KitFront

/-! Local rules use the actual first barriers of the paid contact.
    No externally assigned parent is needed for the marker rule. -/
namespace KitPeers

abbrev Mark := Fin 3

def revise (u v : Mark) (p : Mark × Mark) : Mark × Mark :=
  let n := KitFront.first 1 2 p.1 p.2
  if n = 11 then p else
    (p.1 + (if n%3 = p.1.val then v else u),
     p.2 + (if n%3 = p.2.val then v else u))

def meet (a b : Mark) := -(a+b)

theorem two_repairs : ∀ a b : Mark,
    revise 1 2 (revise 1 2 (a,b)) = (meet a b, meet a b) := by decide

theorem only_slow_pair : ∀ a b : Mark,
    (revise 1 2 (a,b)).1 ≠ (revise 1 2 (a,b)).2 ↔ a = 1 ∧ b = 2 := by decide

theorem quickest : ∀ u v : Mark, ∃ a b : Mark,
    (revise u v (a,b)).1 ≠ (revise u v (a,b)).2 := by decide

set_option maxHeartbeats 3500000 in
theorem short_rules : ∀ u v : Mark,
    (∀ a b : Mark, (revise u v (revise u v (a,b))).1 =
                      (revise u v (revise u v (a,b))).2) ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by decide

theorem third : ∀ a b : Mark, a ≠ b → meet a b ≠ a ∧ meet a b ≠ b := by decide
theorem same : ∀ a : Mark, meet a a = a := by decide
theorem swap : ∀ a b : Mark, meet a b = meet b a := by decide
theorem origin : ∀ a b c : Mark, meet (a+c) (b+c) = meet a b+c := by decide
theorem grouping : ∀ a b c : Mark, meet (meet a b) c = meet a (meet b c) ↔ a = c := by decide

-- Which relative orientation must be retained to reconstruct the two inputs?
def join (a b : Mark) := (meet a b, a-b)
def split (c d : Mark) := (c-d,c+d)

theorem split_join : ∀ a b : Mark, split (join a b).1 (join a b).2 = (a,b) := by decide
theorem join_split : ∀ a b : Mark, join (split a b).1 (split a b).2 = (a,b) := by decide

inductive Tree
  | leaf
  | fork (l r : Tree)

def Starts : Tree → Type
  | .leaf => Mark
  | .fork l r => Starts l × Starts r

def History : Tree → Type
  | .leaf => Unit
  | .fork l r => Mark × History l × History r

def gather : (t : Tree) → Starts t → Mark × History t
  | .leaf, a => (a, ())
  | .fork l r, x =>
    let a := gather l x.1
    let b := gather r x.2
    (meet a.1 b.1, a.1 - b.1, a.2, b.2)

def recover : (t : Tree) → Mark × History t → Starts t
  | .leaf, p => p.1
  | .fork l r, p =>
    (recover l (p.1-p.2.1,p.2.2.1), recover r (p.1+p.2.1,p.2.2.2))

theorem recover_gather (t : Tree) (x : Starts t) : recover t (gather t x) = x := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    rcases (show Starts l × Starts r from x) with ⟨a,b⟩
    have h := split_join (gather l a).1 (gather r b).1
    simp only [join,split,Prod.mk.injEq] at h
    simp only [gather,recover,h.1,h.2,Prod.mk.eta,hl,hr]
    rfl

theorem gather_recover (t : Tree) (x : Mark × History t) : gather t (recover t x) = x := by
  induction t with
  | leaf =>
    rcases x with ⟨a,u⟩
    cases (show Unit from u)
    rfl
  | fork l r hl hr =>
    rcases (show Mark × Mark × History l × History r from x) with ⟨c,d,a,b⟩
    have h := join_split c d
    simp only [join,split,Prod.mk.injEq] at h
    simp only [gather,recover,hl,hr,h.1,h.2]
    rfl

end KitPeers
