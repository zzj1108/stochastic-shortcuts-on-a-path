import Bridge605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Column602
def High (G : Graph V) (z z' : V → Zone) := 3651≤3*M G z+4*M G z' ∨ 3651≤4*M G z+3*M G z'
variable (p : Duo G z z')
include p
theorem matching (h : High G z z') (i : I) :
    ∃ j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨j,t⟩ := Bridge605.forced p i h
  exact ⟨j,Q604.matchRim p i j t,Q604.matchBlock p i j (Q604.matchRim p i j t)⟩
theorem bijective (h : High G z z') : Nonempty (Relabel z z') := by
  have t := matching p h
  have u := matching (Q604.reverse p) (by unfold High at *;omega)
  let l := fun i => Classical.choose (t i)
  let k := fun j => Classical.choose (u j)
  have e (i : I) : W z i=W z' (l i) ∧ P z i=P z' (l i) := Classical.choose_spec (t i)
  have g (j : I) : W z' j=W z (k j) := (Classical.choose_spec (u j)).1
  exact ⟨⟨l,k,fun i => Q604.separate p.H _ _ ((g (l i)).symm.trans (e i).1.symm),
    fun j => Q604.separate p.J _ _ ((e (k j)).1.symm.trans (g j).symm),
    fun i => (e i).1,fun i => (e i).2⟩⟩
omit p [DecidableEq V] in
theorem sameB (h : Nonempty (Relabel z z')) : B z=B z' := by
  obtain ⟨t⟩ := h
  funext x
  have k : B z x=1 ↔ B z' x=1 := by
    rw [Q604.blockAt,Q604.blockAt]
    constructor
    · rintro ⟨i,b⟩
      have a : P z i x=1 := if_pos b
      rw [t.blocks i] at a
      refine ⟨t.forward i,?_⟩;unfold P ind at a;split at a <;> first | assumption | contradiction
    rintro ⟨j,b⟩
    have a : P z' j x=1 := if_pos b
    have u := t.blocks (t.back j);rw [t.right] at u
    rw [←u] at a
    refine ⟨t.back j,?_⟩;unfold P ind at a;split at a <;> first | assumption | contradiction
  have := bBit z x;have := bBit z' x;omega
omit p in
theorem sameM (h : Nonempty (Relabel z z')) : M G z=M G z' := by
  have a := congrArg (S G.vs) (sameB h);unfold B at a;unfold M;simp only [five,add] at a ⊢;exact a
theorem sameQ (h : Nonempty (Relabel z z')) : Q z=Q z' := by
  funext x;have a := congrFun (farEq p) x;unfold F at a;rw [sameB h] at a;omega

theorem separated (h : ¬Nonempty (Relabel z z')) :
    M G z+M G z'≤1042 ∧ 3*M G z+4*M G z'≤3650 ∧ 4*M G z+3*M G z'≤3650 := by
  have y : ¬High G z z' := fun x => h (bijective p x)
  unfold High at y;omega
theorem high (v : High G z z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  have b := bijective p v
  exact ⟨sameM b,sameB b,sameQ p b,b,Q604.unique p⟩
omit p in
theorem sumCriterion (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (v : 1043≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back :=
  high (G:=G) (z:=z) (z':=z') ⟨H,J,e⟩ (by unfold High;omega)
theorem parity (v : M G z+M G z'=1043) : False := by
  have := (sumCriterion p.H p.J p.c (by omega)).1;omega
theorem edge (v : M G z+M G z'=1042) :
    518≤M G z ∧ M G z≤524 ∧ 518≤M G z' ∧ M G z'≤524 := by
  by_cases h : Nonempty (Relabel z z')
  · have := sameM (G:=G) h;omega
  have := separated p h;omega
theorem both (a : 522≤M G z) (b : 522≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') := by
  have k := sumCriterion p.H p.J p.c (by omega);exact ⟨k.1,k.2.2.2.1⟩
theorem high535 (a : 535≤M G z) (b : 504≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') := by
  have k := high p (by unfold High;omega);exact ⟨k.1,k.2.2.2.1⟩
theorem combined (h : ¬Nonempty (Relabel z z')) :
    (M G z=550 ∧ (M G z'≤415 ∨ M G z'=450)) ∨
    (M G z≤535 ∧ M G z'≤(3650-4*M G z)/3 ∧ M G z'≤(3650-3*M G z)/4) := by
  rcases S593.dichotomy p.H with t|t
  · right;have := separated p h;omega
  left;have := separated p h;have := Q603.localFork p.H p.J p.c (by omega);omega

#print axioms matching
#print axioms bijective
#print axioms sameB
#print axioms sameM
#print axioms sameQ
#print axioms separated
#print axioms high
#print axioms sumCriterion
#print axioms parity
#print axioms edge
#print axioms both
#print axioms high535
#print axioms combined
end Q605
