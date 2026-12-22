import Box607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Joint607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Hinge607 Unit605 Fan607 Box607
def f (r : Int) := if r=5 then 0 else fac r
def tax (a b r s t : Int) := form a b r s t+form 0 0 r s t-4*(f r+f s)
structure Permit (a b : Int) : Prop where
  nn : 0≤a
  nn' : 0≤b
  three : 8≤3*a+2*b
  two : 8≤a+6*b
theorem vertexA : Permit 0 4 := by constructor <;> decide
theorem vertexB : Permit 2 1 := by constructor <;> decide
theorem vertexC : Permit 8 0 := by constructor <;> decide
theorem sym (a b r s t : Int) : tax a b r s t=tax a b s r t := by
  unfold tax;rw [Fan607.symm a b,Fan607.symm 0 0,Int.add_comm (f r)]
theorem ordinary (a b r s t : Int) (h : Permit a b) (y : r≠5) (z : s≠5) : tax a b r s t≤0 := by
  have := Int.mul_nonneg h.nn (posFac t)
  have := Int.mul_nonneg h.nn' (Int.add_nonneg (posFac (r-t)) (posFac (s-t)))
  have := floorCost r t;have := floorCost s t
  simp only [tax,form,f,if_neg y,if_neg z,Int.zero_mul];omega
theorem extreme (a b t : Int) (h : Permit a b) (d : 0≤t ∧ t≤5) :
    tax a b 5 t t+tax a b 0 (5-t) 0≤0 := by
  obtain ⟨_,_,_,_⟩ := h
  have y : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases y with k|k|k|k|k|k <;> subst t <;> simp [tax,form,diffPair,f,fac] <;> omega
theorem complete (a b : Int) :
    Permit a b ↔ ∀ t, 0≤t ∧ t≤5 → tax a b 5 t t+tax a b 0 (5-t) 0≤0 := by
  constructor
  · exact fun h t => extreme a b t h
  intro h
  have := h 0 (by decide);have := h 2 (by decide);have := h 3 (by decide);have := h 5 (by decide)
  simp [tax,form,diffPair,f,fac] at *
  constructor <;> omega
def rateAt (a b : Int) (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  tax a b (r G z i x) (r G z' j x) (u G z z' i x j)
variable {i k j l : I} {m a₁ b₁ : Int}
variable (p : Duo G z z')
include p
theorem invert (a b : Int) (i j : I) (x : V) :
    rateAt a b G z z' i j x=rateAt a b G z' z j i x := by
  unfold rateAt;rw [transfer p,sym]
theorem monoCost (s : Box G z z' i k j l m) (h : Permit a₁ b₁) (x : V) (e : r G z i x=5) :
    rateAt a₁ b₁ G z z' i j x+rateAt a₁ b₁ G z z' k l x≤0 := by
  obtain ⟨g,f,c,d⟩ := saturate p s x e
  have t := rangeR (Q604.reverse p) j x
  unfold rateAt;rw [e,g,f,c,d];apply extreme _ _ _ h;omega
theorem point (s : Box G z z' i k j l m) (h : Permit a₁ b₁) (x : V) :
    rateAt a₁ b₁ G z z' i j x+rateAt a₁ b₁ G z z' k l x≤0 := by
  by_cases y : r G z i x=5
  · exact monoCost p s h x y
  by_cases v : r G z k x=5
  · rw [Int.add_comm];exact monoCost p s.rotate h x v
  by_cases w : r G z' j x=5
  · rw [invert p,invert p _ _ k l];exact monoCost (Q604.reverse p) s.rev h x w
  by_cases g : r G z' l x=5
  · rw [invert p,invert p _ _ k l,Int.add_comm];exact monoCost (Q604.reverse p) s.rev.rotate h x g
  have := ordinary _ _ _ _ (u G z z' i x j) h y w
  have := ordinary _ _ _ _ (u G z z' k x l) h v g
  unfold rateAt;omega
theorem sumRate (a b : Int) (i j : I) :
    S G.vs (rateAt a b G z z' i j)=
      20*(obj a b (cell G z z' i j)+obj 0 0 (cell G z z' i j)-4*dues G z z' i j) := by
  have e (x : V) : rateAt a b G z z' i j x=score a b G z z' i j x+score 0 0 G z z' i j x-
      4*(rep G z i x+rep G z' j x) := by
    rw [(rangeR p i x).2.2,(rangeR (Q604.reverse p) j x).2.2];rfl
  have w : S G.vs (rep G z i)=20*delta G z i := repeats (build p.H) i
  have y : S G.vs (rep G z' j)=20*delta G z' j := repeats (build p.J) j
  rw [funext e,sub,add,priced p,priced p,scale,add,w,y];unfold dues;omega
theorem joint (s : Box G z z' i k j l m) (h : Permit a₁ b₁) :
    obj a₁ b₁ m+obj 0 0 m≤2*(dues G z z' i j+dues G z z' k l) := by
  have v := mono G.vs (point p s h)
  rw [add,sumRate p,sumRate p,s.A,s.D,fixed,Int.mul_zero] at v;omega
theorem boxes (s : Box G z z' i k j l m) (h : Permit a₁ b₁) :
    obj a₁ b₁ m+obj 0 0 m≤2*(1100-M G z-M G z') := by
  have w := joint p s h;unfold dues at w
  have := massBound p.H i k s.row;have := massBound p.J j l s.col;omega
def loss (m : Int) := max (8*m*(11-m)-4*fac (11-m))
  (8*m*(11-m)-fac m-fac (11-m))
theorem boxed (s : Box G z z' i k j l m) :
    loss m≤dues G z z' i j+dues G z z' k l := by
  have a := joint p s vertexA;have b := joint p s vertexB
  simp only [obj,loss,Int.max_def,Int.mul_assoc] at a b ⊢;split <;> omega
theorem full (s : Box G z z' i k j l m) :
    loss m≤1100-M G z-M G z' := by
  have w := boxed p s;unfold dues at w
  have := massBound p.H i k s.row;have := massBound p.J j l s.col;omega

#print axioms vertexA
#print axioms vertexB
#print axioms vertexC
#print axioms sym
#print axioms ordinary
#print axioms extreme
#print axioms complete
#print axioms invert
#print axioms monoCost
#print axioms point
#print axioms sumRate
#print axioms joint
#print axioms boxes
#print axioms boxed
#print axioms full
end Joint607
