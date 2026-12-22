import Closure607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Edge607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Hinge607 Unit605 Box607 Joint607 Fan607
variable {i k j l : I} {m a₁ b₁ : Int}
def slack (a b : Int) (G : Graph V) (z z' : V → Zone) (i k j l : I) (x : V) :=
   0-(rateAt a b G z z' i j x+rateAt a b G z z' k l x)
def good (a b t : Int) := tax a b 5 t t+tax a b 0 (5-t) 0=0
theorem contact (t : Int) (r : 0≤t ∧ t≤5) :
    (good 0 4 t ↔ t=3 ∨ t=5) ∧ (good 2 1 t ↔ t=2 ∨ t=3) ∧
    (good 8 0 t ↔ t=0 ∨ t=2) := by
  have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases d with a|a|a|a|a|a <;> subst t <;> unfold good <;> decide
theorem ordinaryExact (a b r s t : Int) (h : r≠5) (q : s≠5) :
    tax a b r s t=0-((8+a)*fac t+(4+b)*(fac (r-t)+fac (s-t))) := by
  have := partCost r t;have := partCost s t
  simp only [tax,form,Joint607.f,if_neg h,if_neg q,Int.add_mul,Int.zero_mul];omega
theorem zeroFac (t : Int) : fac t=0 ↔ t=0 ∨ t=1 := by
  unfold fac;rw [Int.mul_eq_zero];omega
theorem mixedContact (a b r s t : Int) (g : Permit a b) (h : r≠5) (q : s≠5) :
    tax a b r s t=0 ↔ (t=0 ∨ t=1) ∧ (r-t=0 ∨ r-t=1) ∧ (s-t=0 ∨ s-t=1) := by
  rw [ordinaryExact _ _ _ _ _ h q,←zeroFac,←zeroFac,←zeroFac]
  have := Int.mul_nonneg g.nn (posFac t)
  have := Int.mul_nonneg g.nn' (Int.add_nonneg (posFac (r-t)) (posFac (s-t)))
  have := posFac t;have := posFac (r-t);have := posFac (s-t)
  constructor
  · rw [Int.add_mul,Int.add_mul 4];omega
  rintro ⟨a,b,c⟩;rw [a,b,c];simp
theorem marginA (t : Int) (h : 0≤t ∧ t≤5) (z : t≠3) (y : t≠5) :
    tax 0 4 5 t t+tax 0 4 0 (5-t) 0≤ -16 := by
  have d : t=0 ∨ t=1 ∨ t=2 ∨ t=4 := by omega
  rcases d with a|a|a|a <;> subst t <;> decide
theorem marginB (t : Int) (h : 0≤t ∧ t≤5) (z : t≠2) (y : t≠3) :
    tax 2 1 5 t t+tax 2 1 0 (5-t) 0= -40 := by
  have d : t=0 ∨ t=1 ∨ t=4 ∨ t=5 := by omega
  rcases d with a|a|a|a <;> subst t <;> decide
variable (p : Duo G z z')
include p
theorem nonnegative (s : Box G z z' i k j l m) (h : Permit a₁ b₁) (x : V) :
    0≤slack a₁ b₁ G z z' i k j l x := by
  unfold slack;have := point p s h x;omega
theorem sumSlack (s : Box G z z' i k j l m) (a b : Int) :
    S G.vs (slack a b G z z' i k j l)=
      40*(2*(dues G z z' i j+dues G z z' k l)-(obj a b m+obj 0 0 m)) := by
  unfold slack;rw [sub,fixed,Int.mul_zero,add,sumRate p,sumRate p,s.A,s.D];omega
theorem exactIff (s : Box G z z' i k j l m) (h : Permit a₁ b₁) :
    obj a₁ b₁ m+obj 0 0 m=2*(dues G z z' i j+dues G z z' k l) ↔
      ∀ x, slack a₁ b₁ G z z' i k j l x=0 := by
  have g := sumSlack p s a₁ b₁
  constructor
  · intro y;rw [y] at g
    exact fun x => vanish G.vs _ (nonnegative p s h) (by omega) x (G.all x)
  intro y;rw [funext y,fixed,Int.mul_zero] at g;omega
theorem blockEquality (s : Box G z z' i k j l m) (h : Permit a₁ b₁)
    (y : obj a₁ b₁ m+obj 0 0 m=2*(dues G z z' i j+dues G z z' k l))
    (x : V) (t : P z i x=1) : good a₁ b₁ (u G z z' i x j) := by
  have e := (blockCount p i x t).1
  obtain ⟨b,c,d,f⟩ := saturate p s x e
  have w := (exactIff p s h).mp y x
  unfold slack rateAt at w;rw [e,b,c,d,f] at w
  unfold good;omega
theorem mixedEquality (s : Box G z z' i k j l m) (h : Permit a₁ b₁)
    (y : obj a₁ b₁ m+obj 0 0 m=2*(dues G z z' i j+dues G z z' k l))
    (x : V) (t : r G z i x≠5) (v : r G z k x≠5) (d : r G z' j x≠5) (e : r G z' l x≠5) :
    u G z z' i x j≤1 ∧ u G z z' i x l≤1 ∧ u G z z' k x j≤1 := by
  have w := (exactIff p s h).mp y x
  unfold slack rateAt at w
  have := ordinary _ _ _ _ (u G z z' k x l) h v e
  have := ordinary _ _ _ _ (u G z z' i x j) h t d
  have z := (mixedContact _ _ _ _ (u G z z' i x j) h t d).mp (by omega)
  have := close p s x
  have g := close (Q604.reverse p) s.rev x
  simp only [←transfer p] at g;omega

#print axioms contact
#print axioms ordinaryExact
#print axioms zeroFac
#print axioms mixedContact
#print axioms marginA
#print axioms marginB
#print axioms nonnegative
#print axioms sumSlack
#print axioms exactIff
#print axioms blockEquality
#print axioms mixedEquality
end Edge607
