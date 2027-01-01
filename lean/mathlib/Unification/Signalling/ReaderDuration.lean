import Unification.Signalling.SharedReader

/-! Discrete sign changes of a sequence of moments. -/
namespace Unification.Signalling.ReaderDuration
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def diff (c : R) (f : Nat → R) (i : Nat) := f (i+1)-c*f i

theorem down {c : R} (hc : 0 < c) {f : Nat → R} {i j : Nat}
    (lt : i < j) (a : 0 ≤ f i) (b : f j ≤ 0) (h : f j < f i) :
    ∃ k, i ≤ k ∧ k < j ∧ diff c f k < 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hit : diff c f j < 0
    · exact ⟨j, by omega, by omega, hit⟩
    unfold diff at hit
    have hj : f j ≤ 0 := by
      by_cases g : 0 < f j
      · have := OrderedRing.mul_pos hc g
        grind
      grind
    have hlt : f j < f i := by
      by_cases g : f j = 0
      · rw [g] at hit
        grind
      grind
    have ij : i < j := by
      have : i ≠ j := by grind
      omega
    obtain ⟨k,l,r,s⟩ := ih ij hj hlt
    exact ⟨k,l,by omega,s⟩

theorem up {c : R} (hc : 0 < c) {f : Nat → R} {i j : Nat}
    (lt : i < j) (a : f i ≤ 0) (b : 0 ≤ f j) (h : f i < f j) :
    ∃ k, i ≤ k ∧ k < j ∧ 0 < diff c f k := by
  obtain ⟨k,l,r,s⟩ := down hc (f:=fun x => -f x) lt (by grind) (by grind) (by grind)
  refine ⟨k,l,r,?_⟩
  unfold diff at *
  grind

/-- Each differencing step loses one alternating interval. A weak endpoint
is allowed if the adjacent comparison is strict. -/
theorem forbidden {a b c d : R} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (f : Nat → R)
    (last : ∀ i, 0 ≤ diff d (diff c (diff b (diff a f))) i)
    {i j k l m n : Nat} (ij : i < j) (jk : j < k) (kl : k < l)
    (lm : l < m) (mn : m < n)
    (si : 0 ≤ f i) (sj : f j ≤ 0) (sk : 0 ≤ f k)
    (sl : f l ≤ 0) (sm : 0 ≤ f m) (sn : f n ≤ 0)
    (h1 : f j < f i) (h2 : f j < f k) (h3 : f l < f k)
    (h4 : f l < f m) (h5 : f n < f m) : False := by
  obtain ⟨p,p1,p2,hp⟩ := down ha ij si sj h1
  obtain ⟨q,q1,q2,hq⟩ := up ha jk sj sk h2
  obtain ⟨r,r1,r2,hr⟩ := down ha kl sk sl h3
  obtain ⟨s,s1,s2,hs⟩ := up ha lm sl sm h4
  obtain ⟨t,t1,t2,ht⟩ := down ha mn sm sn h5
  obtain ⟨u,u1,u2,hu⟩ := up hb (f:=diff a f) (i:=p) (j:=q) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨v,v1,v2,hv⟩ := down hb (f:=diff a f) (i:=q) (j:=r) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨w,w1,w2,hw⟩ := up hb (f:=diff a f) (i:=r) (j:=s) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨x,x1,x2,hx⟩ := down hb (f:=diff a f) (i:=s) (j:=t) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨A,A1,A2,hA⟩ := down hc (f:=diff b (diff a f)) (i:=u) (j:=v) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨B,B1,B2,hB⟩ := up hc (f:=diff b (diff a f)) (i:=v) (j:=w) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨C,C1,C2,hC⟩ := down hc (f:=diff b (diff a f)) (i:=w) (j:=x) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨D,D1,D2,hD⟩ := up hd (f:=diff c (diff b (diff a f))) (i:=A) (j:=B) (by omega) (by grind) (by grind) (by grind)
  obtain ⟨E,E1,E2,hE⟩ := down hd (f:=diff c (diff b (diff a f))) (i:=B) (j:=C) (by omega) (by grind) (by grind) (by grind)
  have := last E
  grind


/-- The index is one less than the number of transfers. -/
theorem bands {a b c d : R} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (f : Nat → R)
    (last : ∀ i, 0 ≤ diff d (diff c (diff b (diff a f))) i)
    (z : f 0 = 0) (p : f 1 < 0) (q : f 30 < 0)
    (r : 0 < f 31) (s : 0 < f 6942) (t : f 6943 < 0)
    (u : f 1586332 < 0) (v : 0 < f 1586333) (x : Nat) :
    (1 ≤ x → x ≤ 30 → f x < 0) ∧
    (31 ≤ x → x ≤ 6942 → 0 < f x) ∧
    (6943 ≤ x → x ≤ 1586332 → f x < 0) ∧
    (1586333 ≤ x → 0 < f x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lo hi
    by_cases h1 : x = 1
    · grind
    by_cases h30 : x = 30
    · grind
    apply Classical.byContradiction
    intro bad
    apply forbidden ha hb hc hd f last
      (i := 0) (j := 1) (k := x) (l := 30) (m := 31) (n := 6943) <;> first | omega | grind
  · intro lo hi
    by_cases h31 : x = 31
    · grind
    by_cases h6942 : x = 6942
    · grind
    apply Classical.byContradiction
    intro bad
    apply forbidden ha hb hc hd f last
      (i := 0) (j := 1) (k := 31) (l := x) (m := 6942) (n := 6943) <;> first | omega | grind
  · intro lo hi
    by_cases h6943 : x = 6943
    · grind
    by_cases h1586332 : x = 1586332
    · grind
    apply Classical.byContradiction
    intro bad
    apply forbidden ha hb hc hd f last
      (i := 0) (j := 1) (k := 31) (l := 6943) (m := x) (n := 1586332) <;> first | omega | grind
  · intro lo
    by_cases h1586333 : x = 1586333
    · grind
    apply Classical.byContradiction
    intro bad
    apply forbidden ha hb hc hd f last
      (i := 0) (j := 1) (k := 31) (l := 6943) (m := 1586333) (n := x) <;> first | omega | grind

end Unification.Signalling.ReaderDuration

#print axioms Unification.Signalling.ReaderDuration.bands
