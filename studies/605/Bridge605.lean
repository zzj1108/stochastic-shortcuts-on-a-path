import Quarter605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Bridge605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Column602 Unit605 Sharp605
open Quarter605 (total ledger triple mainRow)
open Row604 (indicator)
theorem positive (G : Graph V) (z z' : V → Zone) (i : I) : 0≤total G z z' i := by
  have := triple G z z' i;have := Price604.feeNN G z z' i;omega
variable (p : Duo G z z')
include p
theorem ten (i j : I) (q : Split (cell G z z' i)) (e : cell G z z' i j=10) :
    1200≤total G z z' i := by
  obtain ⟨l,a⟩ := chord10 _ (rowSum p i) q j e
  have b := singleWidth p i l a
  have y := (dispersion _ (rowSum p i) j).2
  change spread G z z' i≤_ at y
  rw [e] at y
  have := triple G z z' i;omega
theorem exceptions (i j : I) (h : cell G z z' i j=10) (v : 1021≤M G z+M G z')
    (k : I) (y : k≠i) (a : Split (cell G z z' k)) (l : I) : cell G z z' k l≤9 := by
  by_cases w : cell G z z' k l=10
  · have := Unit605.double p k l i j w h y;omega
  have := a l;omega
theorem three (h : Row604.active G z z'=3) (v : 1021≤M G z+M G z') :
    4000≤five (total G z z') := by
  have m : ∃ r : I, ∀ k, k≠r → Split (cell G z z' k) → ∀ l, cell G z z' k l≤9 := by
    by_cases b : ∃ i j, cell G z z' i j=10
    · obtain ⟨i,j,t⟩ := b;exact ⟨i,exceptions p i j t v⟩
    refine ⟨0,?_⟩;intro k _ a l
    have y : cell G z z' k l≠10 := fun t => b ⟨k,l,t⟩
    have := a l;omega
  obtain ⟨r,b⟩ := m
  have w (i : I) : 1400*indicator G z z' i-(if i=r then 200 else 0)≤total G z z' i := by
    unfold indicator;split
    · next q =>
      have t := Row604.capacity p i q
      by_cases s : ∀ j, cell G z z' i j≤9
      · have := (mainRow p i q s).2 (by omega);split <;> omega
      have y : i=r := by apply Classical.byContradiction;intro k;exact s (b i k q)
      obtain ⟨j,k⟩ := Classical.not_forall.mp s
      rw [if_pos y];have := ten p i j q (by have := q j;omega);omega
    have := positive G z z' i;split <;> omega
  have a := sum5 _ _ w;have t := unit5 r 200
  simp only [five,Row604.active] at a t h ⊢;omega
theorem otherRows (v : 1021≤M G z+M G z') (h : Row604.active G z z'≠3) (i : I) :
    4000*indicator G z z' i≤Row604.active G z z'*total G z z' i := by
  unfold indicator;split
  · next q =>
    rw [Int.mul_one]
    by_cases s : ∀ j, cell G z z' i j≤9
    · have b := (mainRow p i q s).1;have u := Row604.capacity p i q
      have := Int.mul_nonneg (show 0≤Row604.active G z z'-Split601.size (cell G z z' i) by omega) (positive G z z' i)
      rw [Int.sub_mul] at this;omega
    obtain ⟨j,k⟩ := Classical.not_forall.mp s
    have e : cell G z z' i j=10 := by have := q j;omega
    have := ten p i j q e
    have m : 4≤Row604.active G z z' := by
      apply Classical.byContradiction;intro t;have := border p i j e (by omega);omega
    have := Int.mul_nonneg (show 0≤Row604.active G z z'-4 by omega) (positive G z z' i)
    rw [Int.sub_mul] at this;omega
  rw [Int.mul_zero];exact Int.mul_nonneg (actNN _ _ _) (positive G z z' i)
theorem aggregate (i : I) (q : Split (cell G z z' i)) (v : 1021≤M G z+M G z') :
    4000≤five (total G z z') := by
  by_cases h : Row604.active G z z'=3
  · exact three p h v
  have a : 4000*Row604.active G z z'≤Row604.active G z z'*five (total G z z') := by
    have t := sum5 _ _ (otherRows p v h)
    simp only [Row604.active,five,Int.mul_add] at t ⊢;exact t
  have b := Row604.capacity p i q;have c := many _ (rowSum p i) q
  apply Classical.byContradiction;intro e
  have := Int.mul_pos (show 0<Row604.active G z z' by omega) (show 0<4000-five (total G z z') by omega)
  rw [Int.mul_sub,Int.mul_comm (Row604.active G z z') 4000] at this;omega
theorem forward (i : I) (q : Split (cell G z z' i)) :
    200≤3*(550-M G z)+4*(550-M G z') := by
  have b : 0≤550-M G z' := by
    have := gap5 _ 0 (nonneg (build p.J));simp only [five,M,delta] at *;omega
  by_cases h : 1021≤M G z+M G z'
  · have := aggregate p i q h;have := ledger p.H p.J;omega
  omega
theorem symmetric (i : I) (q : Split (cell G z z' i)) :
    M G z+M G z'≤1042 ∧ 3*M G z+4*M G z'≤3650 ∧ 4*M G z+3*M G z'≤3650 := by
  obtain ⟨j,b⟩ := opposite p i q
  have := forward p i q;have := forward (Q604.reverse p) j b;omega
theorem forced (i : I) (v : 3651≤3*M G z+4*M G z' ∨ 3651≤4*M G z+3*M G z') :
    ∃ j, cell G z z' i j=11 := by apply intact p i;intro h;have := symmetric p i h;omega

#print axioms positive
#print axioms ten
#print axioms exceptions
#print axioms three
#print axioms otherRows
#print axioms aggregate
#print axioms forward
#print axioms symmetric
#print axioms forced
end Bridge605
