import Joint607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Closure607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Hinge607 Unit605 Box607 Joint607
variable {i k j l : I} {m : Int}
theorem otherIndex (v : I → Int) (g : five v=2) (j : I) (e : v j=1) :
    ∃ l, j≠l ∧ v l≠0 := by
  apply Classical.byContradiction;intro h
  have d := FromRim.single v j (fun l a => by
    apply Classical.byContradiction;intro q;exact h ⟨l,Ne.symm a,q⟩)
  omega
theorem partner (v : I → Int) (s : five v=11) (n : Split601.size v=2)
    (j : I) (e : v j≠0) : ∃ l, j≠l ∧ v l=11-v j := by
  let f := fun t => nz (v t)
  have h : f j=1 := if_neg e
  obtain ⟨l,t,d⟩ := otherIndex f n j h
  have y : f l=1 := by unfold f nz at d ⊢;split <;> omega
  have a : ∀ r, 0≤f r := by intro r;unfold f nz;split <;> decide
  have b : f j+f l=five f := by rw [h,y];exact n.symm
  have q (r : I) (u : r≠j) (w : r≠l) : v r=0 := by
    have z := twoOnly f a t b r u w
    unfold f nz at z;split at z <;> omega
  have := onlyTwo v t q;exact ⟨l,t,by omega⟩
theorem wide (v : I → Int) (g : Split v) (s : five v=11) (n : Split601.size v=2) :
    ∃ j l, j≠l ∧ 6≤v j ∧ v j≤10 ∧ v l=11-v j := by
  obtain ⟨j,t⟩ := maxCell v
  have w := pigeon v s j t;rw [n] at w
  obtain ⟨l,d,f⟩ := partner v s n j (by omega)
  exact ⟨j,l,d,by omega,(g j).2,f⟩
theorem indicatorNN (G : Graph V) (z z' : V → Zone) (i : I) :
    0≤indicator G z z' i := by unfold indicator;split <;> decide
theorem isOn (G : Graph V) (z z' : V → Zone) (i : I) :
    indicator G z z' i≠0 ↔ Split (cell G z z' i) := by
  unfold indicator;split <;> simp_all
theorem present (G : Graph V) (z z' : V → Zone) (i : I) (h : Split (cell G z z' i)) :
    indicator G z z' i=1 := if_pos h
variable (p : Duo G z z')
include p
theorem second (q : Split (cell G z z' i)) :
    ∃ k, i≠k ∧ Split (cell G z z' k) := by
  apply Classical.byContradiction;intro h
  have f : Row604.active G z z'=1 := by
    unfold Row604.active;rw [FromRim.single _ i,present _ _ _ _ q]
    intro k t;apply Classical.byContradiction;intro c
    exact h ⟨k,Ne.symm t,(isOn _ _ _ _).mp c⟩
  have := capacity p i q;have := many _ (rowSum p i) q;omega
theorem avoid (d : i≠k) (g : ¬Split (cell G z z' k))
    (v : cell G z z' i j≠0) : cell G z z' k j=0 := by
  apply Classical.byContradiction;intro e
  obtain ⟨r,t⟩ := intact p k g
  have a := eq11 _ (fun x => (allCell p k x).2.1) (rowSum p k) r t j e
  rw [←a] at t
  exact d (eq11 (fun x => cell G z z' x j) (fun x => (allCell p x j).2.1) (colSum p j) k t i v)
theorem force (d : i≠k) (q : Split (cell G z z' i)) (g : Split (cell G z z' k))
    (h : Row604.active G z z'=2) (v : cell G z z' i j≠0) :
    cell G z z' k j=11-cell G z z' i j := by
  have b : indicator G z z' i+indicator G z z' k=five (indicator G z z') := by
    rw [present _ _ _ _ q,present _ _ _ _ g];exact h.symm
  have a (t : I) (x : t≠i) (y : t≠k) : cell G z z' t j=0 := by
    have w := twoOnly _ (indicatorNN G z z') d b t x y
    exact avoid p (Ne.symm x) (fun r => by rw [present _ _ _ _ r] at w;contradiction) v
  have w := onlyTwo (fun t => cell G z z' t j) d a
  rw [colSum p] at w;dsimp only at w;omega
theorem packed (q : Split (cell G z z' i)) (h : Row604.active G z z'=2) :
    ∃ k j l m, Box G z z' i k j l m ∧ 6≤m ∧ m≤10 := by
  obtain ⟨k,d,g⟩ := second p q
  have n := capacity p i q;have t := many _ (rowSum p i) q
  obtain ⟨j,l,b,u,y,w⟩ := wide _ q (rowSum p i) (by omega)
  have c := force p d q g h (j:=j) (by omega)
  have e := force p d q g h (j:=l) (by omega)
  exact ⟨k,j,l,_,⟨d,b,rfl,w,c,by omega⟩,u,y⟩

#print axioms otherIndex
#print axioms partner
#print axioms wide
#print axioms indicatorNN
#print axioms isOn
#print axioms present
#print axioms second
#print axioms avoid
#print axioms force
#print axioms packed
end Closure607
