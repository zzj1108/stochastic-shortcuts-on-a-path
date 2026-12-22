import Fan607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Hinge607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Fan607 Unit605
def obj (a b m : Int) := 8*(m*(11-m))-(a*fac m+b*(2*fac (11-m)))
def dues (G : Graph V) (z z' : V → Zone) (i j : I) := delta G z i+delta G z' j
def score (a b : Int) (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  form a b (r G z i x) (r G z' j x) (u G z z' i x j)
theorem best (a b m : Int) (h : Dual a b) :
    obj a b m≤obj 0 6 m ∨ obj a b m≤obj 1 3 m ∨ obj a b m≤obj 4 2 m := by
  have := exactFan a b h _ _ (posFac m) (show 0≤2*fac (11-m) by have := posFac (11-m);omega)
  unfold obj;omega
variable (p : Duo G z z')
include p
theorem blockOther (i j : I) (x : V) (h : P z i x=1) : u G z z' i x j=r G z' j x := by
  have k : z x=.block i := by unfold P ind at h;split at h <;> first | assumption | contradiction
  have e : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,k]
  rw [farEq p] at e
  unfold u r;rw [onBlock p i j x k];unfold freq;rw [e,Int.one_mul]
theorem exchange (a b : Int) (i j : I) (x : V) :
    score a b G z z' i j x=score a b G z' z j i x := by
  unfold score;rw [transfer p];exact Fan607.symm _ _ _ _ _
theorem monoFace (a b : Int) (h : Dual a b) (i j : I) (x : V) (t : P z i x=1) :
    score a b G z z' i j x≤2*(rep G z i x+rep G z' j x) := by
  obtain ⟨e,f⟩ := blockCount p i x t
  unfold score;rw [blockOther p i j x t,e,f,Int.zero_add]
  rcases blk z' j x with m|⟨m,_⟩
  · obtain ⟨v,w,u⟩ := colorRange p.J j x m
    rw [←u];exact face _ _ _ h ⟨v,w⟩
  obtain ⟨c,d⟩ := blockCount (Q604.reverse p) j x m
  rw [c,d,Int.mul_zero];exact Fan607.empty _ _ _ h
theorem localBound (a b : Int) (h : Dual a b) (i j : I) (x : V) :
    score a b G z z' i j x≤2*(rep G z i x+rep G z' j x) := by
  rcases blk z i x with m|⟨m,_⟩
  · rcases blk z' j x with g|⟨g,_⟩
    · rw [←(colorRange p.H i x m).2.2,←(colorRange p.J j x g).2.2]
      exact both _ _ _ _ _ h
    rw [exchange p,Int.add_comm];exact monoFace (Q604.reverse p) a b h j i x g
  exact monoFace p a b h i j x m
theorem outer (i j : I) : S G.vs (fun x => fac (r G z i x-u G z z' i x j))=
      20*fac (11-cell G z z' i j) := by
  have c := compFactor p i j
  simp only [r,u,fac,Int.mul_sub,Int.mul_one] at c ⊢;omega
theorem inner (i j : I) : S G.vs (fun x => fac (u G z z' i x j))=20*fac (cell G z z' i j) := by
  have c := cellFactor p i j
  simp only [u,fac,Int.mul_sub,Int.mul_one] at c ⊢;omega
theorem priced (a b : Int) (i j : I) :
    S G.vs (score a b G z z' i j)=20*obj a b (cell G z z' i j) := by
  unfold score form
  rw [sub,add,add,scale,scale,scale,scale,add,inner p,outer p,pairTotal p]
  simp only [transfer p];rw [outer (Q604.reverse p),pairTotal (Q604.reverse p),←swapCell G z z' i j]
  simp only [obj,Int.mul_add,Int.mul_sub,Int.mul_left_comm a 20,Int.mul_left_comm b 20,
    Int.mul_left_comm b 2,Int.mul_assoc];omega
theorem globalBound (a b : Int) (h : Dual a b) (i j : I) :
    obj a b (cell G z z' i j)≤2*dues G z z' i j := by
  have k := mono G.vs (localBound p a b h i j)
  rw [priced p,scale,add,(show S G.vs (rep G z i)=20*delta G z i from repeats (build p.H) i),
    (show S G.vs (rep G z' j)=20*delta G z' j from repeats (build p.J) j)] at k
  unfold dues;omega
def gapAt (a b : Int) (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  2*(rep G z i x+rep G z' j x)-score a b G z z' i j x
theorem totalGap (a b : Int) (i j : I) :
    S G.vs (gapAt a b G z z' i j)=20*(2*dues G z z' i j-obj a b (cell G z z' i j)) := by
  unfold gapAt dues;rw [sub,scale,add,priced p,(show S G.vs (rep G z i)=20*delta G z i from repeats (build p.H) i),
    (show S G.vs (rep G z' j)=20*delta G z' j from repeats (build p.J) j)];omega
theorem sharpIff (a b : Int) (h : Dual a b) (i j : I) :
    obj a b (cell G z z' i j)=2*dues G z z' i j ↔ ∀ x, gapAt a b G z z' i j x=0 := by
  have g := totalGap p a b i j
  constructor
  · intro w;rw [w] at g
    exact fun x => vanish G.vs _ (fun y => show 0≤gapAt a b G z z' i j y by unfold gapAt;have := localBound p a b h i j y;omega)
      (by omega) x (G.all x)
  intro w;rw [funext w,fixed,Int.mul_zero] at g;omega
theorem large (i j : I) (s : 6≤cell G z z' i j ∧ cell G z z' i j≤10) :
    40≤dues G z z' i j ∧ (cell G z z' i j≠10 → 45≤dues G z z' i j) ∧
    (7≤cell G z z' i j → cell G z z' i j≤9 → 55≤dues G z z' i j) ∧
    (8≤cell G z z' i j → cell G z z' i j≤9 → 60≤dues G z z' i j) := by
  have a := globalBound p _ _ corner0 i j
  have b := globalBound p _ _ corner1 i j
  have e : cell G z z' i j=6 ∨ cell G z z' i j=7 ∨ cell G z z' i j=8 ∨ cell G z z' i j=9 ∨
      cell G z z' i j=10 := by omega
  rcases e with y|y|y|y|y <;> rw [y] at a b ⊢ <;> simp only [obj,fac] at a b <;> omega

#print axioms best
#print axioms blockOther
#print axioms exchange
#print axioms monoFace
#print axioms localBound
#print axioms outer
#print axioms inner
#print axioms priced
#print axioms globalBound
#print axioms totalGap
#print axioms sharpIff
#print axioms large
end Hinge607
