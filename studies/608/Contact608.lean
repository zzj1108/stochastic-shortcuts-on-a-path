import Strict608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Contact608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608 Mask608 Moment608 Select608 Cone608 Charge608 Strict608
open Transfer606 (headCount)
theorem triple (v : I → Int) (h : five v=11) (q : ∀ j,1≤v j ∧ v j≤3) : ∃ j, v j=3 := by
  apply Classical.byContradiction;intro a
  have u (j : I) : v j≤2 := by have := q j;have b : v j≠3 := fun d => a ⟨j,d⟩;omega
  have := sum5 _ _ u;simp only [five] at this h;omega
theorem profile (v : I → Int) (h : five v=11) (q : ∀ j,1≤v j ∧ v j≤3) :
    let m := nr (threes v)
    headCount 3 v=m ∧ headCount 2 v=6-2*m ∧ headCount 1 v=m-1 := by
  have a (j : I) : let t := pick (threes v) (fun _ => 1) j
                   (if v j=3 then (1:Int) else 0)=t ∧
                   (if v j=2 then (1:Int) else 0)=v j-1-2*t ∧
                   (if v j=1 then (1:Int) else 0)=2-v j+t := by
    have d : v j=1 ∨ v j=2 ∨ v j=3 := by have := q j;omega
    rcases d with y|y|y <;> simp [pick,threes,y]
  have := a 0;have := a 1;have := a 2;have := a 3;have := a 4
  simp only [nr,headCount,five] at *;omega
theorem heavy (v : I → Int) (q : Split v) (h : five v=11)
    (s : nr (threes v)=3) : 90≤value false (nr (threes v)) (threes v) v := by
  have d := Select608.tail v (threes v) q (by intro j;simp [threes];omega) (by intro j;simp [threes])
  have t := splitSum (threes v) v;obtain ⟨c,y⟩ := threeValues v
  unfold value;rw [c,y,show outside (threes v) v=2 by omega,s]
  simp [Cone608.test,fac];dsimp only at d;omega
theorem completeHit (v : I → Int) (j : I) (m : v j=3) (y : I → Int) (g : ∀ j,0≤y j)
    (u : y j=5) (b : five y=5) :
    Mask608.inside (threes v) y=5 ∧ outside (threes v) y=0 ∧ inter (threes v) y=20 ∧ outer (threes v) y=0 := by
  have f (i : I) : 0≤pick (threes v) y i := by unfold pick;split;exact g i;decide
  have t := FromRim.bounds _ f j
  rw [show pick (threes v) y j=5 by simp [pick,threes,m,u]] at t
  have q := splitSum (threes v) y;have r := selected (threes v) y g
  change 5≤Mask608.inside (threes v) y at t
  have a : Mask608.inside (threes v) y=5 := by omega
  have d : outside (threes v) y=0 := by omega
  have k (i : I) : 0≤pick (threes v) (fun l => fac (y l)) i := by
    unfold pick;split;exact posFac _;decide
  have w := FromRim.bounds _ k j
  rw [show pick (threes v) (fun l => fac (y l)) j=20 by simp [pick,threes,m,u,fac]] at w
  change 20≤inter (threes v) y at w
  have z := Mask608.bounds (threes v) y g
  rw [a,d] at z;unfold fac at z;exact ⟨a,d,by omega,by omega⟩
variable (p : Duo G z z')
include p
theorem distribution (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i : I) :
    let v := cell G z z' i
    (headCount 3 v=1 ∧ headCount 2 v=4 ∧ headCount 1 v=0) ∨
    (headCount 3 v=2 ∧ headCount 2 v=2 ∧ headCount 1 v=1) := by
  have t := rowSum p i;have q := regular p g h i
  have e := triple _ t q
  have s := Select608.small _ (g i) t e
  have a := s.range;have b := s.count
  have k : nr (threes (cell G z z' i))≠3 := by
    intro w;have := heavy _ (g i) t w;have := lower p s;have := ceiling p g h i;omega
  have d := profile _ t q;dsimp only at d ⊢;split at b <;> omega
theorem disjoint (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i j : I) (x : V) :
    P z i x*P z' j x=0 := by
  rcases blk z i x with a|⟨a,_⟩
  · rw [a,Int.zero_mul]
  rcases blk z' j x with b|⟨b,d⟩
  · rw [b,Int.mul_zero]
  have v := regular p g h i
  have y : cell G z z' i j=3 := by
    have := Free604.necessary p i j x (by unfold Packing603.capSet meet;rw [a,b];decide)
    have := v j;omega
  have s := Select608.small _ (g i) (rowSum p i) ⟨j,y⟩
  have c := localCap p g h i s x
  obtain ⟨t,l,m,r⟩ := completeHit _ j y _ (summary p i x).2 (Unit605.common p i j x a b)
    ((summary p i x).1.trans (Unit605.blockCount p i x a).1)
  have w := s.count
  have k : nr (threes (cell G z z' i))≠0 := by split at w <;> omega
  unfold trial amount rest at c
  rw [(same p i x a d).1,t,l,m,r,simultaneous p i x a d] at c
  simp [Cone608.test,k,fac] at c
theorem overlapZero (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i j : I) :
    Packing603.overlap G z z' i j=0 := by
  unfold Packing603.overlap dot;rw [funext (disjoint p g h i j),fixed,Int.mul_zero]

#print axioms triple
#print axioms profile
#print axioms heavy
#print axioms completeHit
#print axioms distribution
#print axioms disjoint
#print axioms overlapZero
end Contact608
