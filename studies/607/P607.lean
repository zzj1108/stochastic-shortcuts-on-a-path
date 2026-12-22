import Sparse607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Sparse607 Hinge607 Closure607 Box607 Joint607
variable (p : Duo G z z')
include p
theorem switch (i : I) (q : Split (cell G z z' i)) (h : Row604.active G z z'=2) :
    ∃ k j l m, Box G z z' i k j l m ∧ 6≤m ∧ m≤10 ∧ loss m≤1100-M G z-M G z' := by
  obtain ⟨k,j,l,m,b,v,w⟩ := packed p q h
  exact ⟨k,j,l,m,b,v,w,full p b⟩
theorem smallSwitch (i : I) (q : Split (cell G z z' i)) (h : Row604.active G z z'=2)
    (s : 965≤M G z+M G z') : ∃ k j l, Box G z z' i k j l 10 := by
  obtain ⟨k,j,l,m,b,v,w,t⟩ := switch p i q h
  have := (scaleLoss m ⟨v,w⟩).2.1;rw [show m=10 by omega] at b;exact ⟨k,j,l,b⟩
omit p in
theorem anchored (i j : I) (e : cell G z z' i j=11) : ¬∀ k, Split (cell G z z' k) := by
  intro h;have := h i j;omega
theorem narrow (u : ¬∀ j, Split (cell G z z' j)) (h : 1021≤M G z+M G z') (i : I) :
    ∃ j, cell G z z' i j=11 := by
  apply intact p i;intro q;have := sparse p q u;omega
theorem matching (v : ¬∀ j, Split (cell G z z' j)) (h : 1021≤M G z+M G z') (i : I) :
    ∃ j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨j,t⟩ := narrow p v h i
  exact ⟨j,Q604.matchRim p i j t,Q604.matchBlock p i j (Q604.matchRim p i j t)⟩
theorem bijective (v : ¬∀ j, Split (cell G z z' j)) (h : 1021≤M G z+M G z') : Nonempty (Relabel z z') := by
  have t := matching p v h
  have u := matching (Q604.reverse p) (fun t => v (Profile606.oppSplit t)) (by omega)
  let l := fun i => Classical.choose (t i)
  let k := fun j => Classical.choose (u j)
  have e (i : I) : W z i=W z' (l i) ∧ P z i=P z' (l i) := Classical.choose_spec (t i)
  have g (j : I) : W z' j=W z (k j) := (Classical.choose_spec (u j)).1
  exact ⟨⟨l,k,fun i => Q604.separate p.H _ _ ((g (l i)).symm.trans (e i).1.symm),
    fun j => Q604.separate p.J _ _ ((e (k j)).1.symm.trans (g j).symm),
    fun i => (e i).1,fun i => (e i).2⟩⟩


theorem frontier (e : ¬Nonempty (Relabel z z')) (h : 1021≤M G z+M G z') :
    M G z+M G z'≤1026 ∧ (∀ i, Split (cell G z z' i)) ∧ (∀ j, Split (cell G z' z j)) := by
  have a : ∀ i, Split (cell G z z' i) := by
    apply Classical.byContradiction;intro q;exact e (Q607.bijective p q h)
  exact ⟨Q606.alternative p e,a,Profile606.oppSplit a⟩
theorem commonClass (i j : I) (a : cell G z z' i j=11) (h : 1021≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  have v := Q607.bijective p (anchored i j a) h
  exact ⟨Q605.sameM v,Q605.sameB v,Q605.sameQ p v,v,Q604.unique p⟩
omit p in
theorem comparison (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (i j : I) (a : cell G z z' i j=11) (h : 1021≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back :=
  commonClass ⟨H,J,e⟩ i j a h

#print axioms switch
#print axioms smallSwitch
#print axioms anchored
#print axioms narrow
#print axioms matching
#print axioms bijective
#print axioms frontier
#print axioms commonClass
#print axioms comparison
end Q607
