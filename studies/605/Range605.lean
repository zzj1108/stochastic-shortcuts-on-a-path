import Charges605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Range605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Charges605 Column602
def top (a : Int) : Int := if a=4 then 1 else 0
def fours (v : I → Int) := five (fun j => top (v j))
theorem tiny (x : Int) (a : 0≤x ∧ x≤4) :
    0≤top x ∧ top x≤hit x ∧ hit x≤nz x ∧
    nz x+2*hit x+top x≤x ∧ x≤2*nz x+hit x+top x ∧
    val x=8*x+2*nz x-2*hit x-4*top x ∧
    select x=2*x-2*nz x+20*hit x+2*top x := by
  rcases S588.split4 a with e|e|e|e|e <;> subst x <;> decide
theorem grouped (v : I → Int) (s : five v=11) (b : ∀ j, 0≤v j ∧ v j≤4) :
    let n := Split601.size v;let k := bulk v;let e := fours v
    0≤e ∧ e≤k ∧ k≤n ∧ n+2*k+e≤11 ∧ 11≤2*n+k+e ∧
    count v=88+2*n-2*k-4*e ∧ target v=22-2*n+20*k+2*e := by
  have h (i : I) := tiny (v i) (b i)
  have := h 0;have := h 1;have := h 2;have := h 3;have := h 4
  simp only [Split601.size,bulk,fours,Row604.count,target,five,val] at *;omega
theorem ranges (n k e : Int) (a : 2≤n ∧ n≤5)
    (u : 0≤e ∧ e≤k ∧ k≤n ∧ n+2*k+e≤11 ∧ 11≤2*n+k+e) :
    1≤k ∧ k≤3 ∧ 3≤n := by omega
theorem short (n k e l : Int) (a : 2≤n ∧ n≤5)
    (u : 0≤e ∧ e≤k ∧ k≤n ∧ n+2*k+e≤11 ∧ 11≤2*n+k+e)
    (w : 600*(22-2*n+20*k+2*e)≤120*k*(88+2*n-2*k-4*e)+(5+k)*l) : 6000≤n*l := by
  have := ranges n k e a u
  have y : k=1 ∨ k=2 ∨ k=3 := by omega
  have b : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases y with h|h|h <;> subst k <;> rcases b with g|g|g <;> subst n <;> omega
theorem shifted (x : Int) : val x≤6*x+6*nz x := by
  unfold nz val;split
  · next h => rw [h];decide
  have a := gap (x-2)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm x 2,Int.mul_comm x 11] at a ⊢;omega
theorem tangent (v : I → Int) (s : five v=11) (j : I) (p : v j≠0) :
    count v≤60+6*Split601.size v+val (v j)-6*v j := by
  let y := val (v j)-6*v j-6
  have h (i : I) : val (v i)≤6*v i+6*nz (v i)+(if i=j then y else 0) := by
    by_cases t : i=j
    · rw [t,if_pos rfl];unfold y nz;split
      · next e => contradiction
      omega
    rw [if_neg t,Int.add_zero];exact shifted _
  have a := sum5 _ _ h;have b := unit5 j y
  simp only [five,Row604.count,Split601.size,y,val] at s a b ⊢;omega
theorem long (n m s l : Int) (a : 2≤n ∧ n≤5) (b : 5≤m ∧ m≤9)
    (h : 11≤n*m) (u : s≤60+6*n+val m-6*m) (d : s≤110-m*(m-1)) (t : 400*val m≤120*s+l) :
    5760≤n*l := by
  have r : m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  have e : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  unfold val at *
  rcases r with y|y|y|y|y <;> subst m <;> rcases e with q|q|q|q <;> subst n <;> omega
variable (p : Duo G z z')
include p
theorem compact (i : I) (q : Split (cell G z z' i)) (b : ∀ j, cell G z z' i j≤4) :
    6000≤Split601.size (cell G z z' i)*net G z z' i := by
  have h := rowSum p i
  have a := grouped _ h (fun j => ⟨(q j).1,b j⟩)
  have t := many _ h q
  have u := (Split601.bounds (cell G z z' i)).2
  rcases a with ⟨w,d,e,r,g,s,j⟩
  have f := (ranges _ _ _ ⟨t,u⟩ ⟨w,d,e,r,g⟩).1
  have m := composite p i f
  change spread G z z' i=_ at s
  dsimp only at m;rw [s,j] at m
  exact short _ _ _ _ ⟨t,u⟩ ⟨w,d,e,r,g⟩ m
theorem regular (i : I) (q : Split (cell G z z' i)) (b : ∀ j, cell G z z' i j≤9) :
    5760≤Split601.size (cell G z z' i)*net G z z' i := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  by_cases k : cell G z z' i j≤4
  · have a := compact p i q (fun l => by have := t l;omega);omega
  have g := rowSum p i
  exact long _ _ _ _ ⟨many _ g q,(Split601.bounds _).2⟩ ⟨by omega,b j⟩
    (pigeon _ g j t) (tangent _ g j (by omega)) (dispersion _ g j).2 (dominant p i j)
theorem exceptional (i j : I) (q : Split (cell G z z' i)) (e : cell G z z' i j=10) :
    2000≤net G z z' i := by
  have h := rowSum p i
  obtain ⟨l,a⟩ := chord10 _ h q j e
  have b := singleWidth p i l a
  have y := (dispersion _ h j).2
  change spread G z z' i≤_ at y
  rw [e] at y
  have := nonnegative G z z' i;omega


#print axioms tiny
#print axioms grouped
#print axioms ranges
#print axioms short
#print axioms shifted
#print axioms tangent
#print axioms long
#print axioms compact
#print axioms regular
#print axioms exceptional
end Range605
