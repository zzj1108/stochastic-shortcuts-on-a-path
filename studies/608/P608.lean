import Contact608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Charge608 Contact608 Strict608
open Transfer606 (headCount)
def Shape (v : I → Int) := (headCount 3 v=1 ∧ headCount 2 v=4 ∧ headCount 1 v=0) ∨
    (headCount 3 v=2 ∧ headCount 2 v=2 ∧ headCount 1 v=1)
variable (p : Duo G z z')
include p
theorem extreme (q : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') :
    M G z+M G z'=1016 ∧ (∀ i, Shape (cell G z z' i)) ∧ (∀ j, Shape (cell G z' z j)) ∧
    (∀ i j, Packing603.overlap G z z' i j=0) := by
  have := dense p q
  exact ⟨by omega,distribution p q h,distribution (Q604.reverse p) (Profile606.oppSplit q) (by omega),
    overlapZero p q h⟩
theorem shared (h : 1017≤M G z+M G z') :
    ∃ i j, cell G z z' i j=11 := by
  have t : ¬∀ i, Split (cell G z z' i) := by intro q;have := dense p q;omega
  obtain ⟨i,s⟩ := Classical.not_forall.mp t
  exact ⟨i,intact p i s⟩
theorem partialMatch (h : 1017≤M G z+M G z') :
    ∃ i j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨i,j,e⟩ := shared p h
  have a := Q604.matchRim p i j e;exact ⟨i,j,a,Q604.matchBlock p i j a⟩
theorem smallCommon (i j : I) (x : V) (e : P z i x=1) (f : P z' j x=1)
    (h : 1016≤M G z+M G z') : ∃ k l, cell G z z' k l=11 := by
  have t : ¬∀ i, Split (cell G z z' i) := by
    intro q;have := disjoint p q h i j x;rw [e,f] at this;contradiction
  obtain ⟨k,s⟩ := Classical.not_forall.mp t
  exact ⟨k,intact p k s⟩
theorem compare (h : 1021≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  obtain ⟨i,j,e⟩ := shared p (by omega)
  exact Q607.commonClass p i j e h
theorem alt (e : ¬Nonempty (Relabel z z')) : M G z+M G z'≤1020 := by
  apply Classical.byContradiction;intro h;exact e (Q608.compare p (by omega)).2.2.2.1
theorem diagonal (a : 511≤M G z) (b : 511≤M G z') : Nonempty (Relabel z z') :=
  (Q608.compare p (by omega)).2.2.2.1
theorem asymmetric (a : 510≤M G z) (b : 511≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') := by
  have g := Q608.compare p (by omega);exact ⟨g.1,g.2.2.2.1⟩
theorem unequal (h : M G z≠M G z') : M G z+M G z'≤1020 :=
  alt p (fun t => h (Q605.sameM t))
omit p in
theorem comparison (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 1021≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back :=
  Q608.compare ⟨H,J,e⟩ h

#print axioms extreme
#print axioms shared
#print axioms partialMatch
#print axioms smallCommon
#print axioms compare
#print axioms alt
#print axioms diagonal
#print axioms asymmetric
#print axioms unequal
#print axioms comparison
end Q608
