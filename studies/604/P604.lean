import Row604
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q604
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open FromRim Strength Q601 Free604 Price604 Row604
open Anchor (cell)
open Tensor602 (part)
theorem colorPoint (H : LocalData G z) (i : I) : ∃ x, z x=.rim i := by
  apply Classical.byContradiction;intro h
  have t : W z i=fun _ => 0 := funext (fun x => if_neg (fun a => h ⟨x,a⟩))
  have := (build H).rim i;rw [t,fixed,Int.mul_zero] at this;omega
theorem separate (H : LocalData G z) (i j : I) (h : W z i=W z j) : i=j := by
  obtain ⟨x,a⟩ := colorPoint H i
  have b := congrFun h x
  by_cases k : i=j
  · exact k
  simp [W,ind,a,k] at b


theorem blockTest (H : LocalData G z) (i : I) (x : V) :
    z x=.block i ↔ F z x=1 ∧ A G (W z i) x=5 := by
  constructor
  · intro e;refine ⟨?_,H.mono x i e⟩
    unfold F;rw [evalB];simp [Q,ind,e]
  rintro ⟨a,b⟩
  have u := (build H).rule i x;have v := (build H).range i x
  unfold F at a;rw [evalB] at a
  cases e : z x <;> simp [Q,W,P,C,ind,e,FromRim.residual] at a b u v ⊢
  · split at u <;> first | assumption | omega
  omega
theorem reverse (p : Duo G z z') : Duo G z' z := ⟨p.J,p.H,p.c.symm⟩
variable (p : Duo G z z')
include p
theorem matchBlock (i j : I) (h : W z i=W z' j) : P z i=P z' j := by
  funext x;unfold P ind
  have b : z x=.block i ↔ z' x=.block j := by rw [blockTest p.H,blockTest p.J,farEq p,h]
  simp only [b]
theorem matchRim (i j : I) (h : cell G z z' i j=11) : W z i=W z' j := by
  have a := totalPart p i j;rw [h] at a
  have l := Q603.equalMass G (Q603.subOld z z' i j) (by rw [(build p.H).rim];omega)
  have r := Q603.equalMass G (Q603.subNew z z' i j) (by rw [(build p.J).rim];omega)
  exact l.symm.trans r
theorem matching (h : 1061≤M G z+M G z') (i : I) :
    ∃ j, W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨j,t⟩ := matched p h i
  exact ⟨j,matchRim p i j t,matchBlock p i j (matchRim p i j t)⟩
theorem bijective (h : 1061≤M G z+M G z') : Nonempty (Relabel z z') := by
  have t := matching p h
  have u := matching (reverse p) (by omega)
  let l := fun i => Classical.choose (t i)
  let k := fun j => Classical.choose (u j)
  have e (i : I) : W z i=W z' (l i) ∧ P z i=P z' (l i) := Classical.choose_spec (t i)
  have g (j : I) : W z' j=W z (k j) := (Classical.choose_spec (u j)).1
  exact ⟨⟨l,k,fun i => Q604.separate p.H _ _ ((g (l i)).symm.trans (e i).1.symm),
    fun j => Q604.separate p.J _ _ ((e (k j)).1.symm.trans (g j).symm),
    fun i => (e i).1,fun i => (e i).2⟩⟩
theorem unique (t u : Relabel z z') : t.forward=u.forward ∧ t.back=u.back := by
  constructor
  · funext i;exact Q604.separate p.J _ _ ((t.colors i).symm.trans (u.colors i))
  funext i
  have a := t.colors (t.back i);have b := u.colors (u.back i)
  rw [t.right] at a;rw [u.right] at b;exact Q604.separate p.H _ _ (a.trans b.symm)
omit p [DecidableEq V] in
theorem blockAt (z : V → Zone) (x : V) : B z x=1 ↔ ∃ i, z x=.block i := by
  rw [evalB];cases z x <;> simp
theorem sameB (h : 1061≤M G z+M G z') : B z=B z' := by
  obtain ⟨t⟩ := Q604.bijective p h
  funext x
  have k : B z x=1 ↔ B z' x=1 := by
    rw [blockAt,blockAt]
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
theorem sameM (h : 1061≤M G z+M G z') : M G z=M G z' := by
  have a := congrArg (S G.vs) (sameB p h);unfold B at a;unfold M;simp only [five,add] at a ⊢;exact a
theorem sameQ (h : 1061≤M G z+M G z') : Q z=Q z' := by
  funext x;have a := congrFun (farEq p) x;unfold F at a;rw [sameB p h] at a;omega
omit p in
theorem unanchored (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : 1061≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  have a : Duo G z z' := ⟨H,J,e⟩
  exact ⟨sameM a h,sameB a h,sameQ a h,Q604.bijective a h,unique a⟩
theorem alternative (h : ¬Nonempty (Relabel z z')) : M G z+M G z'≤1060 := by
  apply Classical.byContradiction;intro e;exact h (Q604.bijective p (by omega))
theorem parity (h : M G z+M G z'=1061) : False := by
  have := sameM p (by omega);omega
theorem both531 (h : 531≤M G z) (j : 531≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') :=
  ⟨sameM p (by omega),Q604.bijective p (by omega)⟩
theorem asymmetric (h : 535≤M G z) (j : 526≤M G z') :
    M G z=M G z' ∧ Nonempty (Relabel z z') :=
  ⟨sameM p (by omega),Q604.bijective p (by omega)⟩


#print axioms colorPoint
#print axioms separate
#print axioms blockTest
#print axioms reverse
#print axioms matchBlock
#print axioms matchRim
#print axioms matching
#print axioms bijective
#print axioms unique
#print axioms blockAt
#print axioms sameB
#print axioms sameM
#print axioms sameQ
#print axioms unanchored
#print axioms alternative
#print axioms parity
#print axioms both531
#print axioms asymmetric
end Q604
