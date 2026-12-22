import P606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Fan607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


structure Dual (a b : Int) : Prop where
  nn : 0≤a
  remainder : 2≤b
  left : 6≤3*a+b
  right : 10≤a+3*b
def form (a b r s t : Int) :=
  4*diffPair r t+4*diffPair s t-(a*fac t+b*(fac (r-t)+fac (s-t)))
theorem corner0 : Dual 0 6 := by constructor <;> decide
theorem corner1 : Dual 1 3 := by constructor <;> decide
theorem corner4 : Dual 4 2 := by constructor <;> decide
theorem symm (a b r s t : Int) : form a b r s t=form a b s r t := by
  unfold form;rw [Int.add_comm (4*_ : Int),Int.add_comm (fac _)]
theorem empty (a b t : Int) (h : Dual a b) : form a b t t t≤0 := by
  have := Int.mul_nonneg h.nn (posFac t)
  simp only [form,fac,diffPair,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_sub]
  unfold fac at this;omega
theorem face (a b t : Int) (h : Dual a b) (k : 0≤t ∧ t≤4) :
    form a b 5 t t≤2*fac t := by
  obtain ⟨_,_,_,_⟩ := h
  have u : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases u with d|d|d|d|d <;> subst t <;> simp only [form,fac,diffPair] <;> omega
theorem necessity (a b : Int) (h : ∀ t, 0≤t ∧ t≤4 → form a b 5 t t≤2*fac t)
    (g : form a b 5 5 5≤0) : Dual a b := by
  have := h 1 (by decide);have := h 2 (by decide);have := h 3 (by decide)
  simp only [form,fac,diffPair] at *;constructor <;> omega
theorem both (a b r s t : Int) (h : Dual a b) :
    form a b r s t≤2*(fac r+fac s) := by
  have := Int.mul_nonneg h.nn (posFac t)
  have := Int.mul_nonneg (show 0≤b by have := h.remainder;omega)
    (Int.add_nonneg (posFac (r-t)) (posFac (s-t)))
  have := Unit605.floorCost r t;have := Unit605.floorCost s t
  unfold form;omega
theorem faceExact (a b : Int) :
    Dual a b ↔ (∀ t, 0≤t ∧ t≤4 → form a b 5 t t≤2*fac t) ∧ form a b 5 5 5≤0 :=
  ⟨fun h => ⟨fun t => face _ _ t h,empty _ _ _ h⟩,fun h => necessity _ _ h.1 h.2⟩
theorem improve (a b : Int) (h : Dual a b) (m n : Int) (x : 0≤m) (y : 0≤n) :
    min (6*n) (min (m+3*n) (4*m+2*n)) ≤ a*m+b*n := by
  obtain ⟨u,v,w,c⟩ := h
  by_cases t : 3*n≤m
  · have := Int.mul_nonneg u (show 0≤m-3*n by omega)
    have := Int.mul_nonneg (show 0≤3*a+b-6 by omega) y
    simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,←Int.mul_assoc,Int.mul_comm a 3] at *
    exact Int.le_trans (Int.min_le_left _ _) (by omega)
  by_cases s : 3*m≤n
  · have := Int.mul_nonneg (show 0≤b-2 by omega) (show 0≤n-3*m by omega)
    have := Int.mul_nonneg (show 0≤a+3*b-10 by omega) x
    simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,←Int.mul_assoc,Int.mul_comm b 3] at *
    exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (by omega))
  have := Int.mul_nonneg (show 0≤3*a+b-6 by omega) (show 0≤3*m-n by omega)
  have := Int.mul_nonneg (show 0≤a+3*b-10 by omega) (show 0≤3*n-m by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,←Int.mul_assoc,Int.mul_comm a 3,Int.mul_comm b 3] at *
  simp only [Int.mul_assoc,Int.mul_left_comm a 3,Int.mul_left_comm b 3] at *
  exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (by omega))
theorem exactFan (a b : Int) (h : Dual a b) (m n : Int) (x : 0≤m) (y : 0≤n) :
    6*n≤a*m+b*n ∨ m+3*n≤a*m+b*n ∨ 4*m+2*n≤a*m+b*n := by
  have := improve a b h m n x y
  simp only [Int.min_def] at this;split at this <;> first | omega | split at this <;> omega
theorem uniqueMid (a b : Int) (h : Dual a b) (m n : Int) (x : n<3*m) (y : m<3*n)
    (w : a*m+b*n≤m+3*n) : a=1 ∧ b=3 := by
  obtain ⟨_,_,_,_⟩ := h
  have := Int.mul_le_mul_of_nonneg_right (show 0≤3*a+b-6 by omega) (show 0≤3*m-n-1 by omega)
  have := Int.mul_le_mul_of_nonneg_right (show 0≤a+3*b-10 by omega) (show 0≤3*n-m-1 by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.mul_one,
    ←Int.mul_assoc,Int.mul_comm a 3,Int.mul_comm b 3] at *
  simp only [Int.mul_assoc,Int.mul_left_comm a 3,Int.mul_left_comm b 3] at *
  omega

#print axioms corner0
#print axioms corner1
#print axioms corner4
#print axioms symm
#print axioms empty
#print axioms face
#print axioms necessity
#print axioms both
#print axioms faceExact
#print axioms improve
#print axioms exactFan
#print axioms uniqueMid
end Fan607
