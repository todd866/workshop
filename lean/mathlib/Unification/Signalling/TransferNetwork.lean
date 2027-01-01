import Unification.Signalling.TransferCapital

/-! Four common supply directions, one pool of spendable credits. -/
namespace Unification.Signalling.TransferNetwork

-- Each field counts readers taking the row first and the column second.
structure Net where
  ab : Nat
  ac : Nat
  ad : Nat
  ba : Nat
  bc : Nat
  bd : Nat
  ca : Nat
  cb : Nat
  cd : Nat
  da : Nat
  db : Nat
  dc : Nat

namespace Net
variable (g : Net)
def a := g.ab + g.ac + g.ad
def b := g.ba + g.bc + g.bd
def c := g.ca + g.cb + g.cd
def d := g.da + g.db + g.dc
def size := g.a + g.b + g.c + g.d

-- One unit of gross input for each gain, two lost per double loss.
-- The six rows name the two positive sources.
def covers : Prop :=
  12*(g.a+g.b) ≥ g.size + 24*(g.cd+g.dc) ∧
  12*(g.a+g.c) ≥ g.size + 24*(g.bd+g.db) ∧
  12*(g.a+g.d) ≥ g.size + 24*(g.bc+g.cb) ∧
  12*(g.b+g.c) ≥ g.size + 24*(g.ad+g.da) ∧
  12*(g.b+g.d) ≥ g.size + 24*(g.ac+g.ca) ∧
  12*(g.c+g.d) ≥ g.size + 24*(g.ab+g.ba)

def simple : Prop :=
  g.ab ≤ 1 ∧ g.ac ≤ 1 ∧ g.ad ≤ 1 ∧ g.ba ≤ 1 ∧ g.bc ≤ 1 ∧ g.bd ≤ 1 ∧
  g.ca ≤ 1 ∧ g.cb ≤ 1 ∧ g.cd ≤ 1 ∧ g.da ≤ 1 ∧ g.db ≤ 1 ∧ g.dc ≤ 1

private theorem star (m i j k l x y z : Nat)
    (h : m = i+j+k+l) (p : 0 < m)
    (u : 12*(k+l) ≥ m+24*x) (v : 12*(j+l) ≥ m+24*y)
    (w : 12*(j+k) ≥ m+24*z) : i+x+y+z+2 ≤ m := by
  have a : 2*x+1 ≤ k+l := by omega
  have b : 2*y+1 ≤ j+l := by omega
  have c : 2*z+1 ≤ j+k := by omega
  clear u v w
  omega

theorem minimum (pos : 0 < g.size) (h : g.covers) :
    8 ≤ g.size ∧ (g.simple → 9 ≤ g.size) := by
  have t : 2*g.a + g.ba+g.ca+g.da + 2 ≤ g.size ∧
           2*g.b + g.ab+g.cb+g.db + 2 ≤ g.size ∧
           2*g.c + g.ac+g.bc+g.dc + 2 ≤ g.size ∧
           2*g.d + g.ad+g.bd+g.cd + 2 ≤ g.size := by
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    have s := star g.size
    have ha := s g.a g.b g.c g.d _ _ _ rfl pos cd bd bc
    have hb := s g.b g.a g.c g.d _ _ _ (by unfold size; omega) pos cd ad ac
    have hc := s g.c g.a g.b g.d _ _ _ (by unfold size; omega) pos bd ad ab
    have hd := s g.d g.a g.b g.c _ _ _ (by unfold size; omega) pos bc ac ab
    clear ab ac ad bc bd cd
    simp only [a,b,c,d] at ha hb hc hd ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  constructor
  · simp only [size, a, b, c, d] at *
    omega
  intro single
  by_cases more : 9 ≤ g.size
  · exact more
  have deg : g.a = 2 ∧ g.b = 2 ∧ g.c = 2 ∧ g.d = 2 := by
    have incoming : g.ba+g.ca+g.da ≤ 3 ∧ g.ab+g.cb+g.db ≤ 3 ∧
        g.ac+g.bc+g.dc ≤ 3 ∧ g.ad+g.bd+g.cd ≤ 3 := by unfold simple at single; omega
    have eq : g.ba+g.ca+g.da + (g.ab+g.cb+g.db) + (g.ac+g.bc+g.dc) +
        (g.ad+g.bd+g.cd) = g.size := by unfold size a b c d; omega
    have sz : g.size = g.a+g.b+g.c+g.d := rfl
    obtain ⟨i,j,k,l⟩ := t
    have all : g.size = 8 := by omega
    have full : 2*g.a + (g.ba+g.ca+g.da) = 6 ∧
        2*g.b + (g.ab+g.cb+g.db) = 6 ∧ 2*g.c + (g.ac+g.bc+g.dc) = 6 ∧
        2*g.d + (g.ad+g.bd+g.cd) = 6 := by omega
    omega
  unfold covers at h
  simp only [size, deg.1, deg.2.1, deg.2.2.1, deg.2.2.2] at h
  simp only [a,b,c,d] at deg
  omega

theorem ten (single : g.simple) (sz : g.size = 10) : ¬g.covers := by
  intro h
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  have bound : ∀ i j k l x : Nat, i+j+k+l = 10 → i+j ≤ x+4 →
      12*(k+l) ≥ g.size + 24*x → i+j ≤ 5 := by intros; omega
  have sum : g.a+g.b+g.c+g.d = 10 := sz
  have hab := bound g.a g.b g.c g.d _ sum (by unfold simple at single; unfold a b; omega) cd
  have hac := bound g.a g.c g.b g.d _ (by omega) (by unfold simple at single; unfold a c; omega) bd
  have had := bound g.a g.d g.b g.c _ (by omega) (by unfold simple at single; unfold a d; omega) bc
  have hbc := bound g.b g.c g.a g.d _ (by omega) (by unfold simple at single; unfold b c; omega) ad
  have hbd := bound g.b g.d g.a g.c _ (by omega) (by unfold simple at single; unfold b d; omega) ac
  have hcd := bound g.c g.d g.a g.b _ (by omega) (by unfold simple at single; unfold c d; omega) ab
  clear ab ac ad bc bd cd
  omega

def nine : Net := ⟨1,1,1, 0,1,1, 0,1,1, 0,1,1⟩
def eight : Net := ⟨0,1,0, 1,1,1, 1,0,1, 2,0,0⟩

theorem witnesses : nine.size = 9 ∧ nine.simple ∧ nine.covers ∧
    eight.size = 8 ∧ eight.covers := by
  unfold covers simple
  decide

end Net

-- Settlement for parallel pairs with a common pool. Each reader can
-- require at most 25 credits before any returns are distributed.
theorem paid (m gains drains b C : Nat)
    (cover : m + 24*drains ≤ 12*gains) (ready : 25*m ≤ b) (cap : b ≤ C) :
    25*m ≤ min C (b + 12*gains - (m + 24*drains)) := by omega

theorem badRun (m gains drains b : Nat) (bad : 12*gains < m + 24*drains) :
    b + (b+1)*(12*gains) < (b+1)*(m+24*drains) := by
  have := Nat.mul_le_mul_left (b+1) (show 12*gains+1 ≤ m+24*drains by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

end Unification.Signalling.TransferNetwork
