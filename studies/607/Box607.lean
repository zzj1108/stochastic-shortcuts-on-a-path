import Hinge607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Box607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Hinge607 Unit605 Fan607
structure Box (G : Graph V) (z z' : V → Zone) (i k j l : I) (m : Int) : Prop where
  row : i≠k
  col : j≠l
  A : cell G z z' i j=m
  B : cell G z z' i l=11-m
  C : cell G z z' k j=11-m
  D : cell G z z' k l=m
variable {i k j l : I} {m : Int}
theorem Box.rev (u : Box G z z' i k j l m) : Box G z' z j l i k m := by
  refine ⟨u.col,u.row,?_,?_,?_,?_⟩ <;> rw [←swapCell] <;> first | exact u.A | exact u.B | exact u.C | exact u.D
theorem Box.rotate (u : Box G z z' i k j l m) : Box G z z' k i l j m :=
  ⟨Ne.symm u.row,Ne.symm u.col,u.D,u.C,u.B,u.A⟩
theorem Box.flip (u : Box G z z' i k j l m) : Box G z z' i k l j (11-m) :=
  ⟨u.row,Ne.symm u.col,u.B,by rw [u.A];omega,by rw [u.D];omega,u.C⟩
theorem two (v : I → Int) (g : ∀ r, 0≤v r) (d : j≠l) : v j+v l≤five v := by
  have a (r : I) : (if r=j then v j else 0)+(if r=l then v l else 0)≤v r := by
    by_cases t : r=j
    · rw [t,if_pos rfl,if_neg d];omega
    rw [if_neg t];split
    · next e => rw [e];omega
    have := g r;omega
  have := sum5 _ _ a;have := unit5 j (v j);have := unit5 l (v l);simp only [five] at *;omega
theorem twoOnly (v : I → Int) (g : ∀ r, 0≤v r) (d : j≠l) (w : v j+v l=five v)
    (s : I) (a : s≠j) (b : s≠l) : v s=0 := by
  let f := fun r => v r-(if r=j then v j else 0)-(if r=l then v l else 0)
  have h (r : I) : 0≤f r := by
    unfold f;by_cases t : r=j
    · rw [t,if_pos rfl,if_neg d];omega
    rw [if_neg t];split
    · next e => rw [e];omega
    have := g r;omega
  have t : five f=0 := by
    have := unit5 j (v j);have := unit5 l (v l);simp only [five,f] at *;omega
  have y := FromRim.bounds _ h s;unfold f at y;rw [if_neg a,if_neg b] at y
  have : five f=0 := t
  change v s-0-0≤five f at y;have := g s;omega
theorem onlyTwo (v : I → Int) (d : j≠l) (t : ∀ s, s≠j → s≠l → v s=0) : five v=v j+v l := by
  have e (r : I) : v r=(if r=j then v j else 0)+(if r=l then v l else 0) := by
    by_cases a : r=j
    · rw [a,if_pos rfl,if_neg d];omega
    by_cases b : r=l
    · rw [b,if_pos rfl,if_neg (Ne.symm d)];omega
    rw [if_neg a,if_neg b,t r a b];decide
  have u := unit5 j (v j);have w := unit5 l (v l)
  have := e 0;have := e 1;have := e 2;have := e 3;have := e 4
  simp only [five] at u w ⊢;omega
variable (p : Duo G z z')
include p
theorem nullCell (i j : I) (x : V) (a : cell G z z' i j=0) : u G z z' i x j=0 := by
  have t := Packing603.widthCap (Free604.stablePart p i j) _ (totalPart p i j) x
  rw [a] at t;have := (cellBounds p i j x).1;unfold u;omega
theorem close (b : Box G z z' i k j l m) (x : V) :
    r G z i x=u G z z' i x j+u G z z' i x l := by
  rw [←(summary p i x).1];apply onlyTwo _ b.col
  intro s a c;apply nullCell p
  apply twoOnly _ (fun y => (allCell p i y).2.1) b.col _ s a c
  rw [rowSum p,b.A,b.B];omega
theorem square (b : Box G z z' i k j l m) (x : V) :
    r G z i x+r G z k x=r G z' j x+r G z' l x := by
  rw [close p b,close p b.rotate,close (Q604.reverse p) b.rev,close (Q604.reverse p) b.rev.rotate]
  simp only [transfer p];omega
theorem cap (i k : I) (d : i≠k) (x : V) : r G z i x+r G z k x≤5 := by
  have t := two (fun j => r G z j x) (fun j => by
    dsimp only;have s := summary p j x;rw [←s.1];exact gap5 _ 0 s.2) d
  have h : five (fun j => r G z j x)=F z x*A G (R z) x := by
    unfold R five;simp only [r,freq,plusA,Int.mul_add]
  dsimp only at t
  rw [h,rimRule p.H] at t
  rcases fBit z x with a|a <;> rw [a] at t
  · omega
  have e := evalR z x;have q : C z x=0 := by
    unfold F at a;rw [evalB] at a;cases y : z x <;> simp [y,Q,C,ind] at a ⊢
  have g : R z x=0 := by
    unfold F at a;rw [evalB] at a;rw [evalR];cases y : z x <;> simp [y,Q,ind] at a ⊢
  rw [q,g] at t;omega
theorem rangeR (i : I) (x : V) :
    0≤r G z i x ∧ r G z i x≤5 ∧ rep G z i x=(if r G z i x=5 then 0 else fac (r G z i x)) := by
  rcases blk z i x with a|⟨a,_⟩
  · obtain ⟨s,t,d⟩ := colorRange p.H i x a
    rw [if_neg (by omega : r G z i x≠5)];omega
  obtain ⟨t,d⟩ := blockCount p i x a
  rw [t,d];decide
theorem saturate (b : Box G z z' i k j l m) (x : V) (t : r G z i x=5) :
    r G z k x=0 ∧ r G z' j x=u G z z' i x j ∧ r G z' l x=5-u G z z' i x j ∧
    u G z z' k x l=0 := by
  have m := cap p i k b.row x
  have a := rangeR p k x
  have c := square p b x
  have d := close p b.rotate x;have e := (summary p k x).2 j
  have f := (summary p k x).2 l
  have w : P z i x=1 := by
    rcases blk z i x with y|⟨y,_⟩
    · have := colorRange p.H i x y;omega
    exact y
  have := blockOther p i j x w;omega

#print axioms Box.rev
#print axioms Box.rotate
#print axioms Box.flip
#print axioms two
#print axioms twoOnly
#print axioms onlyTwo
#print axioms nullCell
#print axioms close
#print axioms square
#print axioms cap
#print axioms rangeR
#print axioms saturate
end Box607
