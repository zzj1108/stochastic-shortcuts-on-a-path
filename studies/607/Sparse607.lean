import Edge607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Sparse607
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Hinge607 Unit605 Box607 Joint607 Closure607 Transfer606
variable {i k j l : I} {m : Int}
theorem scaleLoss (m : Int) (b : 6≤m ∧ m≤10) :
    80≤loss m ∧ (m≠10 → 136≤loss m) ∧ (m≤8 → 168≤loss m) ∧
    (m≤7 → 176≤loss m) ∧ (m=6 → 190≤loss m) := by
  have e : m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  rcases e with y|y|y|y|y <;> subst m <;> unfold loss fac <;> decide
theorem noOne (v : I → Int) (s : five v=11) (t : Split v) (g : Split601.size v≤3)
    (b : ∀ j, v j≤5) : Split601.size v=3 ∧ ∀ j, v j≠1 ∨ (∃ k, v k=5) := by
  obtain ⟨k,c⟩ := maxCell v
  have a := pigeon v s k c
  have := many v s t;have := b k
  have q : Split601.size v=3 := by
    apply Classical.byContradiction;intro h
    rw [show Split601.size v=2 by omega] at a;omega
  refine ⟨q,?_⟩;intro j
  by_cases r : v j=1
  · right;apply Classical.byContradiction;intro h
    have u (l : I) : v l≤4*nz (v l)-(if l=j then 3 else 0) := by
      by_cases e : l=j
      · rw [e,r,if_pos rfl];decide
      have d : v l≠5 := fun y => h ⟨l,y⟩
      have := b l;rw [if_neg e];unfold nz;split <;> omega
    have := sum5 _ _ u;have := unit5 j 3;simp only [Split601.size,five] at *
    omega
  exact Or.inl r
variable (p : Duo G z z')
include p
theorem distinct (y : 6≤cell G z z' i j) (t : 6≤cell G z z' k l) (d : i≠k) : j≠l := by
  intro e;subst l
  have a := two (fun x => cell G z z' x j) (fun x => (allCell p x j).2.1) d
  rw [colSum p] at a;dsimp only at a;omega
theorem twoLarge (y : 6≤cell G z z' i j ∧ cell G z z' i j≤10)
    (t : 6≤cell G z z' k l ∧ cell G z z' k l≤10) (d : i≠k) :
    M G z+M G z'≤1020 ∧ (cell G z z' i j≠10 → M G z+M G z'≤1015) ∧
    (cell G z z' i j≠10 → cell G z z' k l≠10 → M G z+M G z'≤1010) := by
  have h := massBound p.H i k d;have g := massBound p.J j l (distinct p y.1 t.1 d)
  have a := large p i j y;have b := large p k l t;unfold dues at a b;omega
theorem noDouble (s : 1021≤M G z+M G z') (a : cell G z z' i j=10)
    (d : i≠k) (g : Split (cell G z z' k)) (l : I) : cell G z z' k l≤5 := by
  apply Classical.byContradiction;intro h
  have := twoLarge p (i:=i) (j:=j) (k:=k) (l:=l) (by omega) ⟨by omega,(g l).2⟩ d;omega
theorem capThin (s : 1021≤M G z+M G z') (a : cell G z z' i j=10)
    (q : Split (cell G z z' i)) (l : I) (u : cell G z z' i l=1) :
    11≤1+5*(Row604.active G z z'-1) := by
  have w (k : I) : cell G z z' k l≤5*indicator G z z' k-(if k=i then 4 else 0) := by
    by_cases d : k=i
    · rw [d,u,present _ _ _ _ q,if_pos rfl];decide
    rw [if_neg d];unfold indicator;split
    · next g => have := noDouble p s a (Ne.symm d) g l;omega
    next g => rw [avoid p (Ne.symm d) g (by omega : cell G z z' i l≠0)];decide
  have y := sum5 _ _ w;rw [colSum p] at y
  have t := unit5 i 4;simp only [Row604.active,five] at t y ⊢;omega
theorem fill (s : 1021≤M G z+M G z') (a : cell G z z' i j=10)
    (q : Split (cell G z z' i)) (t : Row604.active G z z'=3)
    (g : Split (cell G z z' k)) (l : I) (y : cell G z z' k l≠0) :
    cell G z z' i l≠0 := by
  intro h
  have w (x : I) : cell G z z' x l≤5*indicator G z z' x-(if x=i then 5 else 0) := by
    by_cases d : x=i
    · rw [d,h,present _ _ _ _ q,if_pos rfl];decide
    rw [if_neg d];unfold indicator;split
    · next f => have := noDouble p s a (Ne.symm d) f l;omega
    next b =>
      have e : k≠x := by intro v;subst x;contradiction
      rw [avoid p e b y];decide
  have v := sum5 _ _ w;rw [colSum p] at v
  have := unit5 i 5;simp only [Row604.active,five] at this v t;omega
theorem noTen (s : 1021≤M G z+M G z') (q : Split (cell G z z' i))
    (t : Row604.active G z z'=3) (j : I) : cell G z z' i j≤9 := by
  apply Classical.byContradiction;intro b
  have a : cell G z z' i j=10 := by have := q j;omega
  obtain ⟨k,d,g⟩ := second p q
  have f := capacity p k g
  have r := (noOne _ (rowSum p k) g (by omega) (noDouble p s a d g)).1
  have w (l : I) : nz (cell G z z' k l)+(if l=j then 9 else 0)≤cell G z z' i l := by
    by_cases e : l=j
    · rw [e,a,if_pos rfl];unfold nz;split <;> decide
    rw [if_neg e];have := q l;unfold nz;split
    · omega
    next y => have := fill p s a q t g l y;omega
  have y := sum5 _ _ w;rw [rowSum p] at y
  have := unit5 j 9;simp only [five,Split601.size] at y r this;omega
theorem triple (s : 1021≤M G z+M G z') (t : Row604.active G z z'=3) :
    33000≤five (cost false G z z') := by
  have f (k : I) : 11000*indicator G z z' k≤cost false G z z' k := by
    unfold indicator;split
    · next g =>
      have := capacity p k g
      rw [Int.mul_one];exact (Plain606.row p k g (by omega) (noTen p s g t)).2 (by omega)
    rw [Int.mul_zero];exact Plain606.costNN p k
  have := sum5 _ _ f;simp only [Row604.active,five] at this t ⊢;omega
theorem floor (s : 1021≤M G z+M G z') (q : Split (cell G z z' i))
    (u : ¬∀ j, Split (cell G z z' j)) : 32000≤five (cost false G z z') := by
  have := capacity p i q;have := many _ (rowSum p i) q
  by_cases h : Row604.active G z z'=2
  · obtain ⟨k,j,l,m,b,v,w⟩ := packed p q h
    have := full p b;have := (scaleLoss m ⟨v,w⟩).1;omega
  by_cases h : Row604.active G z z'=3
  · have := triple p s h;omega
  have := Boundary606.per p (Profile606.limited p u);omega
theorem sparse (q : Split (cell G z z' i)) (u : ¬∀ j, Split (cell G z z' j)) :
    M G z+M G z'≤1020 := by
  apply Classical.byContradiction;intro h
  obtain ⟨k,g⟩ := Sharp605.opposite p i q
  have v : ¬∀ j, Split (cell G z' z j) := fun a => u (Profile606.oppSplit a)
  have := floor p (by omega) q u;have := floor (Q604.reverse p) (by omega) g v
  have := combined p false;omega

#print axioms scaleLoss
#print axioms noOne
#print axioms distinct
#print axioms twoLarge
#print axioms noDouble
#print axioms capThin
#print axioms fill
#print axioms noTen
#print axioms triple
#print axioms floor
#print axioms sparse
end Sparse607
