import Tensor602
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Column602
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601 Tensor602

def Paid (v : I → Int) (g : Int) := ∀ i l, i≠l → g≤20*(v i*v l)
def Regular (v : I → Int) := ∀ i, v i=2 ∨ v i=3
def Split (v : I → Int) := ∀ i, 0≤v i ∧ v i≤10

theorem another (j : I) : ∃ i : I, j≠i := by
  by_cases h : j=0
  · exact ⟨1,by rw [h];decide⟩
  exact ⟨0,h⟩
theorem leastTwo (v : I → Int) (s : five v=11) (j : I) (t : 0≤v j) :
    ∃ l, j≠l ∧ v l≤2 := by
  apply Classical.byContradiction;intro h
  have k (l : I) : (if l=j then 0 else 3)≤v l := by
    split
    · next e => rw [e];exact t
    · next e => have a : ¬v l≤2 := fun y => h ⟨l,Ne.symm e,y⟩;omega
  have a := sum5 _ _ k
  rw [s] at a
  rcases cases5 j with e|e|e|e|e <;> subst j <;> revert a <;> decide
theorem zeroCap (v : I → Int) (g : Int) (h : Paid v g) (i : I) (t : v i=0) : g≤0 := by
  obtain ⟨l,u⟩ := another i
  have a := h i l u;rw [t,Int.zero_mul] at a;omega
theorem oneCap (v : I → Int) (g : Int) (s : five v=11) (h : Paid v g) (i : I) (t : v i=1) :
    g≤40 := by
  obtain ⟨l,u,k⟩ := leastTwo v s i (by omega)
  have a := h i l u;rw [t,Int.one_mul] at a;omega
theorem twoCap (v : I → Int) (g : Int) (s : five v=11) (h : Paid v g) (i : I) (t : v i=2) :
    g≤80 := by
  obtain ⟨l,u,k⟩ := leastTwo v s i (by omega)
  have a := h i l u;rw [t] at a;omega
theorem cap80 (v : I → Int) (g : Int) (s : five v=11) (t : ∀ i, 0≤v i) (h : Paid v g) :
    g≤80 := by
  obtain ⟨l,_,u⟩ := leastTwo v s 0 (t 0)
  have a := t l
  have w : v l=0 ∨ v l=1 ∨ v l=2 := by omega
  rcases w with y|y|y
  · have := zeroCap v g h l y;omega
  · have := oneCap v g s h l y;omega
  exact twoCap v g s h l y

theorem many (v : I → Int) (s : five v=11) (t : Split v) : 2≤size v := by
  obtain ⟨j,h⟩ := maxCell v
  have a := pigeon v s j h
  have b := (Split601.bounds v).1
  have c := Int.mul_nonneg b (show 0≤10-v j by have := t j;omega)
  rw [Int.mul_sub,Int.mul_comm (size v) 10] at c;omega
theorem dist20 (v : I → Int) (s : five v=11) (t : Split v) : 20≤Tensor602.dist v := by
  have a (i : I) : 10*nz (v i)≤v i*(11-v i) := by
    unfold nz;split
    · next e => rw [e];decide
    · next e =>
      have := t i
      have k := Int.mul_nonneg (show 0≤v i-1 by omega) (show 0≤10-v i by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_comm (v i) 11,Int.mul_comm (v i) 10] at k ⊢;omega
  have b := sum5 _ _ a;have d := many v s t
  simp only [size,Tensor602.dist,five] at b d ⊢;omega

theorem smallRange (v : I → Int) (s : five v=11) (m : Int) (t : ∀ i, m≤v i) (j : I) :
    v j≤11-4*m := by
  have a := t 0;have a := t 1;have a := t 2;have a := t 3;have a := t 4
  unfold five at s;rcases cases5 j with e|e|e|e|e <;> subst j <;> omega
theorem dist68 (v : I → Int) (s : five v=11) (t : ∀ i, 1≤v i) : 68≤Tensor602.dist v := by
  have a (i : I) : 3*v i+7≤v i*(11-v i) := by
    have k := Int.mul_nonneg (show 0≤v i-1 by have := t i;omega)
      (show 0≤7-v i by have := smallRange v s 1 t i;omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_comm (v i) 11,Int.mul_comm (v i) 7] at k ⊢;omega
  have b := sum5 _ _ a
  simp only [Tensor602.dist,five] at b s ⊢;omega
theorem regular (v : I → Int) (s : five v=11) (t : ∀ i, 2≤v i) : Regular v := by
  intro i;have := t i;have := smallRange v s 2 t i;omega
theorem dist96 (v : I → Int) (s : five v=11) (t : Regular v) : Tensor602.dist v=96 := by
  have a (i : I) : v i*(11-v i)=6*v i+6 := by
    rcases t i with e|e <;> rw [e] <;> decide
  simp only [Tensor602.dist,five,a] at s ⊢;omega
theorem columnGap (v : I → Int) (g : Int) (s : five v=11) (t : Split v) (h : Paid v g) :
    20≤Tensor602.dist v-g ∨ (Regular v ∧ Tensor602.dist v=96 ∧ g≤80) := by
  by_cases y : ∃ i, v i=0
  · obtain ⟨i,a⟩ := y
    have := zeroCap v g h i a;have := dist20 v s t;left;omega
  have u (i : I) : 1≤v i := by have := t i;have a : v i≠0 := fun e => y ⟨i,e⟩;omega
  by_cases z : ∃ i, v i=1
  · obtain ⟨i,a⟩ := z
    have := oneCap v g s h i a;have := dist68 v s u;left;omega
  have k := regular v s (fun i => by have := u i;have a : v i≠1 := fun e => z ⟨i,e⟩;omega)
  exact Or.inr ⟨k,dist96 v s k,cap80 v g s (fun i => (t i).1) h⟩


theorem cost16 (v : I → Int) (g : Int) (s : five v=11) (t : Split v) (h : Paid v g) :
    16≤Tensor602.dist v-g := by
  rcases columnGap v g s t h with b|⟨_,b,c⟩ <;> omega
theorem lowCost (v : I → Int) (g : Int) (s : five v=11) (t : Split v) (h : Paid v g)
    (e : Tensor602.dist v-g<20) : Regular v ∧ 77≤g ∧ g≤80 := by
  rcases columnGap v g s t h with b|⟨a,b,c⟩
  · omega
  exact ⟨a,by omega,c⟩
theorem uniqueBig (v : I → Int) (s : five v=11) (t : Regular v) :
    ∃ i, v i=3 ∧ ∀ l, l≠i → v l=2 := by
  have a := t 0;have a := t 1;have a := t 2;have a := t 3;have a := t 4
  unfold five at s
  have k : ∃ i, v i=3 := by
    apply Classical.byContradiction;intro h
    have u (i : I) : v i≠3 := fun e => h ⟨i,e⟩
    have b := u 0;have b := u 1;have b := u 2;have b := u 3;have b := u 4;omega
  obtain ⟨i,e⟩ := k
  refine ⟨i,e,?_⟩;intro l h
  rcases cases5 i with b|b|b|b|b <;> rcases cases5 l with d|d|d|d|d <;>
    subst l <;> subst i <;> first | contradiction | omega

theorem activity (v : I → Int) (h : ∀ i, v i≠0) : size v=5 := by
  have a (i : I) : nz (v i)=1 := if_neg (h i)
  simp [size,five,a]
theorem splitOnly (v : I → Int) (s : five v=11) (t : Split v) :
    (∃ i, v i=1) ∨ ∃ i, 2≤v i ∧ v i≤9 := by
  apply Classical.byContradiction;intro h
  have a (i : I) : v i=0 ∨ v i=10 := by
    have := t i
    have b : v i≠1 := fun e => h (Or.inl ⟨i,e⟩)
    have c : ¬(2≤v i ∧ v i≤9) := fun e => h (Or.inr ⟨i,e⟩)
    omega
  have u := a 0;have u := a 1;have u := a 2;have u := a 3;have u := a 4;unfold five at s;omega
theorem interior (m : Int) (h : 2≤m ∧ m≤9) : 18≤m*(11-m) := by
  have a := Int.mul_nonneg (show 0≤m-2 by omega) (show 0≤9-m by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm m 9,Int.mul_comm m 11] at a ⊢;omega

theorem exact5 (v : I → Int) (k : Int) (h : ∀ i, k≤v i) (s : five v≤5*k) (i : I) :
    v i=k := by
  have a := h 0;have a := h 1;have a := h 2;have a := h 3;have a := h 4
  unfold five at s;rcases cases5 i with e|e|e|e|e <;> subst i <;> omega
theorem gap5 (v : I → Int) (k : Int) (h : ∀ i, k≤v i) :
    5*k≤five v := by have b := sum5 _ _ h;simp only [five] at b ⊢;omega

variable (p : Pair G z z')
include p
theorem paidCol (j : I) : Paid (col G z z' j) (gain G z z' j) :=
  fun i l e => productBound p i l j e
theorem gainBound (j : I) : gain G z z' j≤80 :=
  cap80 _ _ (colSum p j) (fun i => (allCell p i j).2.1) (paidCol p j)
theorem deadGain (i j : I) (h : cell G z z' i j=0) : gain G z z' j=0 :=
  Int.le_antisymm (zeroCap _ _ (paidCol p j) i h) (gainNN j)
theorem wholeRow (i j : I) (h : cell G z z' i j=11) : missed G z z' i=0 := by
  rw [mismatchFree p i];intro k
  by_cases a : cell G z z' i k=0
  · exact Or.inl a
  have t := eq11 _ (fun l => (allCell p i l).2.1) (rowSum p i) j h k a
  rw [t];exact Or.inr h
theorem splitRow (i : I) (h : missed G z z' i≠0) : Split (cell G z z' i) := by
  intro j;have := allCell p i j
  have a : cell G z z' i j≠11 := fun e => h (wholeRow p i j e)
  omega
theorem splitCol (h : ∀ i, missed G z z' i≠0) (j : I) : Split (col G z z' j) :=
  fun i => splitRow p i (h i) j
theorem eachCost (h : ∀ i, missed G z z' i≠0) (j : I) : 16≤cost G z z' j :=
  cost16 _ _ (colSum p j) (splitCol p h j) (paidCol p j)
theorem allDead (i : I) (a : missed G z z' i=0) (j : I) : gain G z z' j=0 := by
  rcases (mismatchFree p i).mp a j with b|b
  · exact deadGain p i j b
  obtain ⟨l,h⟩ := another i
  apply deadGain p l j
  apply Classical.byContradiction;intro g
  exact h (eq11 (col G z z' j) (fun t => (allCell p t j).2.1) (colSum p j) i b l g).symm

#print axioms another
#print axioms leastTwo
#print axioms zeroCap
#print axioms oneCap
#print axioms twoCap
#print axioms cap80
#print axioms many
#print axioms dist20
#print axioms smallRange
#print axioms dist68
#print axioms regular
#print axioms dist96
#print axioms columnGap
#print axioms cost16
#print axioms lowCost
#print axioms uniqueBig
#print axioms activity
#print axioms splitOnly
#print axioms interior
#print axioms exact5
#print axioms gap5
#print axioms paidCol
#print axioms gainBound
#print axioms deadGain
#print axioms wholeRow
#print axioms splitRow
#print axioms splitCol
#print axioms eachCost
#print axioms allDead
end Column602
