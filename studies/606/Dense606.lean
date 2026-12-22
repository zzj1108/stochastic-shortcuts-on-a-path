import Plain606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Dense606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

open Transfer606
def piece (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  5*pool G z z' i x-bulk (cell G z z' i)*sep G z z' i x
def gain (v : I → Int) := 5*big v-bulk v*Row604.count v
def base (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (core true G z z' i)
variable (p : Duo G z z')
include p
theorem pieceSum (i : I) : S G.vs (piece G z z' i)=20*gain (cell G z z' i) := Plain606.poolSum p i
theorem single (i : I) (k : bulk (cell G z z' i)=1) (x : V) :
    20*piece G z z' i x≤3*core true G z z' i x := by
  unfold piece
  have b := Transfer606.one p i x k
  have h := sepNN p i x
  have t := layerNN p 2 i x
  by_cases y : z x=.block i
  · have a := priced p i x y
    have := lowerCore p i x y
    rw [k] at a ⊢;omega
  rw [k,mixed p true i x y];omega
theorem two (i : I) (k : bulk (cell G z z' i)=2) (x : V) :
    20*piece G z z' i x≤4*core true G z z' i x := by
  unfold piece
  have b := poolBound p i x;have h := sepNN p i x
  have t := smallCap p i x;have r := layerNN p 2 i x
  by_cases y : z x=.block i
  · have a := priced p i x y
    have := lowerCore p i x y
    rw [k] at a ⊢;omega
  rw [k,mixed p true i x y];omega
theorem three (i : I) (k : bulk (cell G z z' i)=3) (x : V) :
    20*piece G z z' i x≤4*core true G z z' i x+20*layer 2 G z z' i x := by
  unfold piece
  have b := poolBound p i x;have h := sepNN p i x
  have r := layerNN p 2 i x
  by_cases y : z x=.block i
  · have a := priced p i x y
    have := lowerCore p i x y
    rw [k] at a ⊢;omega
  rw [k,mixed p true i x y];omega
theorem narrowOne (i : I) (k : bulk (cell G z z' i)=1) (m : ∀ j, cell G z z' i j≤3) (x : V) :
    140*piece G z z' i x≤15*core true G z z' i x := by
  unfold piece
  have b := Transfer606.one p i x k;have h := sepNN p i x
  have t := layerNN p 2 i x
  by_cases y : z x=.block i
  · have a := priced p i x y;have := small p i m x
    rw [k] at a ⊢
    rw [monoRow p true i x y];simp only [↓reduceIte];omega
  rw [k,mixed p true i x y];omega
theorem narrowTwo (i : I) (k : bulk (cell G z z' i)=2) (m : ∀ j, cell G z z' i j≤3) (x : V) :
    40*piece G z z' i x≤6*core true G z z' i x+20*layer 2 G z z' i x := by
  unfold piece
  have b := poolBound p i x;have h := sepNN p i x
  have t := layerNN p 2 i x;have := small p i m x;have := layerNN p 3 i x
  by_cases y : z x=.block i
  · have a := priced p i x y
    rw [k] at a ⊢;rw [monoRow p true i x y];simp only [↓reduceIte];omega
  rw [k,mixed p true i x y];omega
theorem narrowThree (i : I) (k : bulk (cell G z z' i)=3) (m : ∀ j, cell G z z' i j≤3) (x : V) :
    20*piece G z z' i x≤3*core true G z z' i x+30*layer 2 G z z' i x := by
  unfold piece
  have b := poolBound p i x;have h := sepNN p i x
  have t := layerNN p 2 i x;have := small p i m x;have := layerNN p 3 i x
  by_cases y : z x=.block i
  · have a := priced p i x y
    rw [k] at a ⊢;rw [monoRow p true i x y];simp only [↓reduceIte];omega
  rw [k,mixed p true i x y];omega
theorem bound (i : I) :
    let v := cell G z z' i;let l := base G z z' i;let g := gain v;let t := headCount 2 v
    (bulk v=1 → 400*g≤3*l) ∧ (bulk v=2 → 400*g≤4*l) ∧
    (bulk v=3 → 400*g≤4*l+800*t) := by
  dsimp only;unfold base
  refine ⟨?_,?_,?_⟩
  · intro k;have a := mono G.vs (Dense606.single p i k)
    rw [scale,scale,pieceSum p] at a;omega
  · intro k;have a := mono G.vs (Dense606.two p i k)
    rw [scale,scale,pieceSum p] at a;omega
  intro k;have a := mono G.vs (Dense606.three p i k)
  rw [scale,add,scale,scale,pieceSum p,twoMass p] at a;omega
theorem narrowBound (i : I) (m : ∀ j, cell G z z' i j≤3) :
    let v := cell G z z' i;let l := base G z z' i;let g := gain v;let t := headCount 2 v
    (bulk v=1 → 2800*g≤15*l) ∧ (bulk v=2 → 800*g≤6*l+800*t) ∧
    (bulk v=3 → 400*g≤3*l+1200*t) := by
  dsimp only;unfold base
  refine ⟨?_,?_,?_⟩
  · intro k;have a := mono G.vs (narrowOne p i k m)
    rw [scale,scale,pieceSum p] at a;omega
  · intro k;have a := mono G.vs (narrowTwo p i k m)
    rw [scale,add,scale,scale,pieceSum p,twoMass p] at a;omega
  intro k;have a := mono G.vs (narrowThree p i k m)
  rw [scale,add,scale,scale,pieceSum p,twoMass p] at a;omega
theorem full (i : I) (j : I) (e : cell G z z' i j=10) :
    cost true G z z' i=cost false G z z' i := by
  have k (l : I) : rate true (cell G z z' i l)=rate false (cell G z z' i l) := by
    by_cases h : l=j
    · rw [h,e];decide
    have y (b : I) : (if b=j then 10 else 0)+(if b=l then cell G z z' i l else 0)≤cell G z z' i b := by
      by_cases m : b=j
      · rw [m,if_pos rfl,if_neg (Ne.symm h),e];omega
      by_cases a : b=l
      · rw [a,if_neg h,if_pos rfl];omega
      rw [if_neg m,if_neg a,Int.add_zero];exact (allCell p i b).2.1
    have := sum5 _ _ y;have := unit5 j 10;have := unit5 l (cell G z z' i l);have := rowSum p i
    simp only [five] at *
    have t : cell G z z' i l≤1 := by omega
    simp [rate,show cell G z z' i l≠2 by omega,show cell G z z' i l≠3 by omega]
  unfold Transfer606.cost weight; simp only [flow,k]


#print axioms pieceSum
#print axioms single
#print axioms two
#print axioms three
#print axioms narrowOne
#print axioms narrowTwo
#print axioms narrowThree
#print axioms bound
#print axioms narrowBound
#print axioms full
end Dense606
