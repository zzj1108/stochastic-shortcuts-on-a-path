import Boundary606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

open Transfer606
variable (p : Duo G z z')
include p
theorem forced (h : 1027≤M G z+M G z') (i : I) : ∃ j, cell G z z' i j=11 := by
  apply intact p i;intro q;have := Boundary606.finalBound p i q;omega
theorem matching (h : 1027≤M G z+M G z') (i : I) :
    ∃ j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨j,t⟩ := forced p h i
  exact ⟨j,Q604.matchRim p i j t,Q604.matchBlock p i j (Q604.matchRim p i j t)⟩
theorem bijective (h : 1027≤M G z+M G z') : Nonempty (Relabel z z') := by
  have t := matching p h
  have u := matching (Q604.reverse p) (by omega)
  let l := fun i => Classical.choose (t i)
  let k := fun j => Classical.choose (u j)
  have e (i : I) : W z i=W z' (l i) ∧ P z i=P z' (l i) := Classical.choose_spec (t i)
  have g (j : I) : W z' j=W z (k j) := (Classical.choose_spec (u j)).1
  exact ⟨⟨l,k,fun i => Q604.separate p.H _ _ ((g (l i)).symm.trans (e i).1.symm),
    fun j => Q604.separate p.J _ _ ((e (k j)).1.symm.trans (g j).symm),
    fun i => (e i).1,fun i => (e i).2⟩⟩

theorem alternative (e : ¬Nonempty (Relabel z z')) : M G z+M G z'≤1026 := by
  apply Classical.byContradiction;intro h;exact e (Q606.bijective p (by omega))
theorem high (h : 1027≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  have a := Q606.bijective p h
  exact ⟨Q605.sameM a,Q605.sameB a,Q605.sameQ p a,a,Q604.unique p⟩
omit p in
theorem comparison (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 1027≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back :=
  high (G:=G) (z:=z) (z':=z') ⟨H,J,e⟩ h
theorem odd (a : 1027≤M G z+M G z') : (M G z+M G z')%2=0 := by
  have := (high p a).1;omega
theorem both514 (a : 514≤M G z) (b : 514≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') := by
  have t := high p (by omega);exact ⟨t.1,t.2.2.2.1⟩
theorem extreme (h : ¬Nonempty (Relabel z z')) :
    (M G z=550 ∧ (M G z'≤415 ∨ M G z'=450)) ∨
    (M G z'=550 ∧ (M G z≤415 ∨ M G z=450)) ∨
    (M G z≤535 ∧ M G z'≤535 ∧ M G z+M G z'≤1026) := by
  have := alternative p h
  have := S593.dichotomy p.H;have := S593.dichotomy p.J
  have := Q603.localFork p.H p.J p.c;have := Q603.localFork p.J p.H p.c.symm;omega
theorem equality (a : M G z+M G z'=1026) :
    491≤M G z ∧ M G z≤535 ∧ 491≤M G z' ∧ M G z'≤535 := by
  have b := S593.dichotomy p.H;have c := S593.dichotomy p.J
  have := Q603.localFork p.H p.J p.c;have := Q603.localFork p.J p.H p.c.symm;omega
theorem stability (h : ¬Nonempty (Relabel z z')) :
    M G z'-513≤-(M G z-513) := by have := alternative p h;omega
omit p in
theorem triple (z₁ z₂ z₃ : V → Zone) (p : Duo G z₁ z₂) (q : Duo G z₂ z₃)
    (u : ¬Nonempty (Relabel z₁ z₂)) (v : ¬Nonempty (Relabel z₂ z₃)) (w : ¬Nonempty (Relabel z₁ z₃)) :
    M G z₁+M G z₂+M G z₃≤1539 ∧
    (M G z₁+M G z₂+M G z₃=1539 → M G z₁=513 ∧ M G z₂=513 ∧ M G z₃=513) := by
  have a := alternative p u;have b := alternative q v
  have r : Duo G z₁ z₃ := ⟨p.H,q.J,p.c.trans q.c⟩
  have c := alternative r w;omega
omit p in
theorem commonReference (z₁ z₂ z₃ : V → Zone) (p : Duo G z₁ z₂) (q : Duo G z₂ z₃)
    (r : 1027≤M G z₁+M G z₂) (s : 1027≤M G z₂+M G z₃) :
    M G z₁=M G z₃ ∧ Nonempty (Relabel z₁ z₃) := by
  have h := (high p r).1;have g := (high q s).1
  have k : Duo G z₁ z₃ := ⟨p.H,q.J,p.c.trans q.c⟩
  exact ⟨by omega,Q606.bijective k (by omega)⟩

#print axioms forced
#print axioms matching
#print axioms bijective
#print axioms alternative
#print axioms high
#print axioms comparison
#print axioms odd
#print axioms both514
#print axioms extreme
#print axioms equality
#print axioms stability
#print axioms triple
#print axioms commonReference
end Q606
