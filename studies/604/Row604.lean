import Price604
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Row604
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Column602
open Anchor (cell spread charge exc)
def count (v : I → Int) := five (fun j => v j*(11-v j))

theorem chord (v : I → Int) (s : five v=11) : count v≤44+12*Split601.size v := by
  have k (x : I) : v x*(11-v x)≤4*v x+12*nz (v x) := by
    unfold nz;split
    · next h => rw [h];decide
    · have a := gap (v x-3)
      simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm (v x) 3,Int.mul_comm (v x) 11] at a ⊢;omega
  have u := sum5 _ _ k;simp only [five,count,Split601.size] at u s ⊢;omega

theorem chord4 (v : I → Int) (s : five v=11) (j : I) (a : v j=4) : count v≤92 := by
  have k (x : I) : v x*(11-v x)≤8*v x+2-(if x=j then 6 else 0) := by
    split
    · next e => rw [e,a];decide
    have t := gap (v x-1)
    simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_comm (v x) 11] at t ⊢;omega
  have b := unit5 j 6;have u := sum5 _ _ k;simp only [five,count] at u s b ⊢;omega

theorem chord10 (v : I → Int) (s : five v=11) (t : Split v) (j : I) (a : v j=10) :
    ∃ i, v i=1 := by
  have b (i : I) (n : i≠j) : v i≤1 := by
    have u (k : I) : (if k=i then v i else 0)+(if k=j then v j else 0)≤v k := by
      by_cases e : k=i
      · rw [e,if_pos rfl,if_neg n,Int.add_zero];exact Int.le_refl _
      by_cases h : k=j
      · rw [h,if_neg (Ne.symm n),if_pos rfl,Int.zero_add];exact Int.le_refl _
      rw [if_neg e,if_neg h,Int.add_zero];exact (t k).1
    have r := sum5 _ _ u;have w := unit5 i (v i);have y := unit5 j (v j)
    simp only [five] at s r w y;omega
  apply Classical.byContradiction;intro e
  have y (i : I) (n : i≠j) : v i=0 := by
    have h : v i≠1 := fun q => e ⟨i,q⟩
    have := t i;have := b i n;omega
  rw [single v j y] at s;omega

theorem otherSmall (v : I → Int) (s : five v=11) (t : Split v) (k : Split601.size v=4)
    (j : I) (b : v j=4) (w : ∀ i, v i≤v j) : ∃ i, i≠j ∧ (v i=2 ∨ v i=3) := by
  apply Classical.byContradiction;intro u
  have h (i : I) : (v i=0 ∧ nz (v i)=0) ∨ (v i=1 ∧ nz (v i)=1) ∨ (v i=4 ∧ nz (v i)=1) := by
    have a : v i≠2 ∧ v i≠3 := by
      by_cases y : i=j
      · rw [y,b];decide
      exact ⟨fun e => u ⟨i,y,Or.inl e⟩,fun e => u ⟨i,y,Or.inr e⟩⟩
    have := t i;have := w i;unfold nz;split <;> omega
  have a := h 0;have a := h 1;have a := h 2;have a := h 3;have a := h 4
  simp only [five,Split601.size] at s k;omega

theorem numeric (m n l s : Int) (a : 3≤m ∧ m≤10) (b : 2≤n ∧ n≤5)
    (c : 11≤n*m) (d : s≤66+6*n) (e : s≤110-m*(m-1)) (t : s≤44+12*n)
    (p : 200*(m*(11-m))≤60*s+3*l)
    (p3 : m=3 → 20*(33-3*n)≤2*l)
    (p4 : m=4 → s≤92 ∧ 2800-20*s≤6*l ∧ (n=4 → 3000-20*s≤6*l))
    (p10 : m=10 → 2000≤40*s+3*l) : 800≤n*l := by
  have u : m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  have v : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases u with w|w|w|w|w|w|w|w <;> subst m <;>
    rcases v with q|q|q|q <;> subst n <;> omega


variable (p : Duo G z z')
include p
theorem penaltyThree (i j : I) (e : cell G z z' i j=3)
    (t : ∀ l, cell G z z' i l≤cell G z z' i j) :
    20*(33-3*Split601.size (cell G z z' i)) ≤2*fee G z z' i := by
  have a (l : I) : 3*cell G z z' i l-3*nz (cell G z z' i l)≤2*exc G z z' i l := by
    have w := t l;have q := (allCell p i l).2.1;have h := excNN p i l
    by_cases g : cell G z z' i l=2 ∨ cell G z z' i l=3
    · have := smallCell p i l g;unfold nz;split <;> omega
    unfold nz;split <;> omega
  have b := sum5 _ _ a;have k := rowSum p i;have u := paid p i
  simp only [five,Split601.size,charge] at b k u ⊢;omega
theorem penaltyFour (i j : I) (a : Split (cell G z z' i)) (e : cell G z z' i j=4)
    (t : ∀ l, cell G z z' i l≤cell G z z' i j) :
    spread G z z' i≤92 ∧ 2800-20*spread G z z' i≤6*fee G z z' i ∧
      (Split601.size (cell G z z' i)=4 → 3000-20*spread G z z' i≤6*fee G z z' i) := by
  have k := strong p i j;rw [e] at k
  have h : exc G z z' i j≤charge G z z' i := FromRim.bounds _ (excNN p i) j
  refine ⟨chord4 _ (rowSum p i) j e,by omega,?_⟩
  intro u
  obtain ⟨l,y,g⟩ := otherSmall _ (rowSum p i) a u j e t
  have v := smallCell p i l g
  have b (r : I) : (if r=j then exc G z z' i j else 0)+(if r=l then 2 else 0)≤exc G z z' i r := by
    by_cases m : r=j
    · rw [m,if_pos rfl,if_neg (Ne.symm y)];omega
    by_cases n : r=l
    · rw [n,if_pos rfl,if_neg y];omega
    rw [if_neg m,if_neg n,Int.add_zero];exact excNN p i r
  have c := unit5 j (exc G z z' i j);have d := unit5 l 2
  have r := sum5 _ _ b;simp only [charge,five] at r c d k;omega
theorem rowBound (i : I) (a : Split (cell G z z' i)) :
    800≤Split601.size (cell G z z' i)*fee G z z' i := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  have k := rowSum p i
  have b : 3≤cell G z z' i j := by
    have v := sum5 _ _ t
    simp only [five] at v k;omega
  have d := dispersion _ k j
  apply numeric (cell G z z' i j) _ _ (spread G z z' i) ⟨b,(a j).2⟩
    ⟨many _ k a,(Split601.bounds _).2⟩ (pigeon _ k j t) d.1 d.2 (chord _ k) (basic p i j)
    (fun e => penaltyThree p i j e t) (fun e => penaltyFour p i j a e t)
  intro e
  obtain ⟨l,h⟩ := chord10 _ k a j e
  exact singleWidth p i l h

open Classical in
noncomputable def indicator (G : Graph V) (z z' : V → Zone) (i : I) := if Split (cell G z z' i) then (1:Int) else 0
noncomputable def active (G : Graph V) (z z' : V → Zone) := five (indicator G z z')


theorem intact (i : I) (a : ¬Split (cell G z z' i)) : ∃ j, cell G z z' i j=11 := by
  apply Classical.byContradiction;intro e;apply a;intro j
  have := allCell p i j;have b : cell G z z' i j≠11 := fun h => e ⟨j,h⟩;omega
theorem capacity (i : I) (h : Split (cell G z z' i)) :
    Split601.size (cell G z z' i)≤active G z z' := by
  let t := fun k j => indicator G z z' k*cell G z z' k j
  have u (j : I) : 11*nz (cell G z z' i j) ≤ five (fun k => t k j) := by
    have w (k : I) : 0≤t k j := by
      have b := (allCell p k j).2.1
      unfold t indicator;split <;> omega
    by_cases s : cell G z z' i j=0
    · have b := sum5 (fun _ => 0) _ w
      simpa [five,nz,s] using b
    have a (k : I) : t k j=cell G z z' k j := by
      unfold t indicator;split
      · rw [Int.one_mul]
      next e =>
        obtain ⟨l,b⟩ := intact p k e
        by_cases r : cell G z z' k j=0
        · rw [r];decide
        have q := eq11 _ (fun u => (allCell p k u).2.1) (rowSum p k) l b j r
        rw [←q] at b
        have g := eq11 (fun x => cell G z z' x j) (fun x => (allCell p x j).2.1)
          (colSum p j) k b i s
        have y := h j;rw [g,b] at y;omega
    rw [funext a,colSum p j];simp [nz,s]
  have b := sum5 _ _ u
  rw [sumSwap t] at b
  have m (k : I) : five (t k)=11*indicator G z z' k := by
    have q := rowSum p k
    simp only [t,five,← Int.mul_add] at q ⊢
    rw [q,Int.mul_comm]
  simp only [m] at b
  simp only [five,Split601.size,active] at b ⊢;omega

omit p in
theorem actNN (G : Graph V) (z z' : V → Zone) : 0≤active G z z' := by
  have a (i : I) : 0≤indicator G z z' i := by unfold indicator;split <;> decide
  exact gap5 _ 0 a
theorem total : 800*active G z z'≤active G z z'*five (fee G z z') := by
  have a (i : I) : 800*indicator G z z' i≤active G z z'*fee G z z' i := by
    have g := Price604.feeNN G z z' i
    unfold indicator;split
    · next h =>
      have t := Row604.rowBound p i h
      have u := Int.mul_nonneg (show 0≤active G z z'-Split601.size (cell G z z' i) by have := Row604.capacity p i h;omega) g
      rw [Int.sub_mul] at u;omega
    rw [Int.mul_zero];exact Int.mul_nonneg (actNN _ _ _) g
  have v := sum5 _ _ a
  simp only [five,active,Int.mul_add] at v ⊢;exact v
theorem gap40 (i : I) (h : Split (cell G z z' i)) : M G z+M G z'≤1060 := by
  have a := Row604.total p
  have t := Row604.capacity p i h
  have u := many _ (rowSum p i) h
  have v := totalPay p.H p.J
  apply Classical.byContradiction;intro e
  have b := Int.mul_pos (show 0<active G z z' by omega) (show 0<800-five (fee G z z') by omega)
  rw [Int.mul_sub,Int.mul_comm (active G z z') 800] at b;omega
theorem matched (s : 1061≤M G z+M G z') (i : I) : ∃ j, cell G z z' i j=11 := by
  apply intact p i;intro t;have := gap40 p i t;omega

#print axioms chord
#print axioms chord4
#print axioms chord10
#print axioms otherSmall
#print axioms numeric
#print axioms penaltyThree
#print axioms penaltyFour
#print axioms rowBound
#print axioms intact
#print axioms capacity
#print axioms actNN
#print axioms total
#print axioms gap40
#print axioms matched
end Row604
