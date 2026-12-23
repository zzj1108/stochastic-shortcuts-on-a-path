import Mask608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Moment608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608 Mask608
def rest (h : Mask) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  outside h (u G z z' i x)
theorem quad (H : LocalData G z) (s : Stable G z a) (m : Int) (e : S G.vs a=5*m) :
    S G.vs (fun x => fac (freq G z a x))=20*fac m := by
  obtain ⟨n,y,d⟩ := valency H s
  rw [show n=m by omega] at d
  have g := factorial H s m e d
  unfold fac;rw [g,Int.mul_sub m m 1,Int.mul_one];omega
variable (p : Duo G z z')
include p
theorem first (i : I) (h : Mask) :
    S G.vs (fun x => fac (amount h G z z' i x))=20*fac (inside h (cell G z z' i)) := by
  rw [←action];exact Moment608.quad p.H (stable p i h) _ (Mask608.size p i h)
theorem agree (i : I) (h : Mask) (x : V) :
    amount h G z z' i x+rest h G z z' i x=r G z i x :=
  (splitSum _ _).trans (summary p i x).1
theorem second (i : I) (h : Mask) :
    S G.vs (fun x => fac (rest h G z z' i x))=20*fac (outside h (cell G z z' i)) := by
  let b := fun x => W z i x-setOfMask h z z' i x
  have t : Stable G z b := Q603.complement (stableColor p.H i) (stable p i h) (fun x => (subset p i h x).2)
  have y : S G.vs b=5*outside h (cell G z z' i) := by
    unfold b;rw [sub,(build p.H).rim,Mask608.size p]
    have g := splitSum h (cell G z z' i);rw [rowSum p] at g;omega
  have w : freq G z b=rest h G z z' i := by
    funext x;have d := agree p i h x;rw [←action] at d
    unfold b freq;rw [minusA,Int.mul_sub]
    unfold freq r at d;unfold freq at d;omega
  rw [←w];exact Moment608.quad p.H t _ y
theorem cross (i : I) (h : Mask) :
    S G.vs (fun x => amount h G z z' i x*rest h G z z' i x)=
    20*(inside h (cell G z z' i)*outside h (cell G z z' i)) := by
  have e (x : V) : fac (r G z i x)=fac (amount h G z z' i x)+fac (rest h G z z' i x)+
      2*(amount h G z z' i x*rest h G z z' i x) := by rw [←agree p i h,addFac]
  have w : S G.vs (fun x => fac (r G z i x))=20*fac 11 :=
    Moment608.quad p.H (stableColor p.H i) 11 (build p.H |>.rim i)
  have g := splitSum h (cell G z z' i);rw [rowSum p] at g
  rw [funext e,add,add,scale,first p,second p,←g,addFac] at w;omega
theorem internal (i : I) (h : Mask) :
    S G.vs (fun x => inter h (u G z z' i x))=20*inter h (cell G z z' i) := by
  have a (j : I) : S G.vs (fun x => pick h (fun l => fac (u G z z' i x l)) j)=
      20*pick h (fun l => fac (cell G z z' i l)) j := by
    unfold pick;cases q : h j
    · simp [fixed]
    simp only [↓reduceIte];exact Hinge607.inner p i j
  unfold inter Mask608.inside five;simp only [add,a,Int.mul_add]
theorem external (i : I) (h : Mask) :
    S G.vs (fun x => outer h (u G z z' i x))=20*outer h (cell G z z' i) := by
  have a (j : I) : S G.vs (fun x => drop h (fun l => fac (u G z z' i x l)) j)=
      20*drop h (fun l => fac (cell G z z' i l)) j := by
    unfold drop;cases q : h j
    · simp only [Bool.false_eq_true,↓reduceIte];exact Hinge607.inner p i j
    simp [fixed]
  unfold outer outside five;simp only [add,a,Int.mul_add]
theorem double (i : I) :
    S G.vs (mass 2 G z z' i)=40*Transfer606.headCount 2 (cell G z z' i) := by
  have a (j : I) : S G.vs (fun x => if cell G z z' i j=2 then raw G z z' i x j else 0)=
      40*(if cell G z z' i j=2 then 1 else 0) := by
    by_cases e : cell G z z' i j=2
    · simp only [if_pos e,raw];rw [Hinge607.inner p,e];decide
    simp only [if_neg e,fixed,Int.mul_zero]
  unfold mass;simp only [Transfer606.headCount,five,add,a];omega
theorem simultaneous (i : I) (x : V) (h : P z i x=1) (v : B z' x=1) :
    mass 2 G z z' i x=0 := by
  have w := link (G:=G) (z:=z) (z':=z') i x
  have := Transfer606.sepNN p i x;have := (penalty p i x).1
  rw [(Unit605.blockCount p i x h).1,h,v] at w
  have e : errorSum G z z' i x=0 := by unfold fac at w;omega
  have y (j : I) : (if cell G z z' i j=2 then raw G z z' i x j else 0)=0 := by
    split
    · next b =>
      have g := FromRim.bounds (fun k => Price604.w G z z' i k x) (fun k => wNN p i k x) j
      change Price604.w G z z' i j x≤errorSum G z z' i x at g
      have t : P z' j x=0 := by
        rcases blk z' j x with d|⟨d,_⟩
        · exact d
        have := Free604.necessary p i j x (by unfold Packing603.capSet meet;rw [h,d];decide)
        omega
      have m := wNN p i j x
      unfold Price604.w at g m;rw [t,Int.mul_zero,Int.mul_zero,Int.sub_zero] at g m
      unfold raw;omega
    rfl
  simp only [mass,five,y];decide

#print axioms quad
#print axioms first
#print axioms agree
#print axioms second
#print axioms cross
#print axioms internal
#print axioms external
#print axioms double
#print axioms simultaneous
end Moment608
