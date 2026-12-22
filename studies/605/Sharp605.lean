import Unit605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Sharp605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Charges605 Column602 Unit605 Range605
theorem excess (x : Int) (h : 0≤x ∧ x≤5) :
    22*diffPair 5 x≤120+6*fac (5-x) := by
  have c : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  rcases c with e|e|e|e|e|e <;> subst x <;> decide
theorem large (n m s l : Int) (a : 2≤n ∧ n≤5) (b : 5≤m ∧ m≤8)
    (h : 11≤n*m) (u : s≤60+6*n+val m-6*m) (d : s≤110-m*(m-1)) (t : 400*val m≤120*s+l) :
    6000≤n*l := by
  have r : m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  have e : n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  unfold val at *
  rcases r with y|y|y|y <;> subst m <;> rcases e with q|q|q|q <;> subst n <;> omega
theorem unitRemaining (v : I → Int) (p : ∀ i, 0≤v i) (s : five v=11) (j : I) (b : v j=10) :
    ∃ k, k≠j ∧ v k=1 := by
  have g (k : I) : v k≤10 := by
    by_cases h : k=j
    · rw [h,b];omega
    have m := p 0;have m := p 1;have m := p 2;have m := p 3;have m := p 4
    unfold five at s
    rcases cases5 j with w|w|w|w|w <;> rcases cases5 k with f|f|f|f|f <;> subst j <;> subst k <;> first | contradiction | omega
  obtain ⟨k,u⟩ := chord10 v s (fun i => ⟨p i,g i⟩) j b
  exact ⟨k,by intro t;rw [t] at u;omega,u⟩
theorem singletonForces (v : I → Int) (h : five v=11) (g : Split601.size v≤2) (j : I) (b : v j=1) :
    ∃ k, 10≤v k := by
  apply Classical.byContradiction;intro t
  have a (i : I) : v i≤9*nz (v i)-(if i=j then 8 else 0) := by
    by_cases e : i=j
    · rw [e,b,if_pos rfl];decide
    have d : ¬10≤v i := fun x => t ⟨i,x⟩
    rw [if_neg e];unfold nz;split <;> omega
  have k := sum5 _ _ a;have u := unit5 j 8
  simp only [five,Split601.size] at h g k u;omega
variable (p : Duo G z z')
include p
theorem newPrice (i j : I) (x : V) :
    22*diffPair (r G z i x) (u G z z' i x j) ≤
    6*sep G z z' i x+bill G z z' i x+6*fac (r G z i x-u G z z' i x j) := by
  obtain ⟨a,b⟩ := summary p i x
  have f := splitFac _ b _ a j
  have t : 2*diffPair (r G z i x) (u G z z' i x j)≤sep G z z' i x := f
  have d := posFac (r G z i x-u G z z' i x j)
  by_cases q : z x=.block i
  · have s := special p i x q
    have y := (oldBlock p i x q).1
    have g := FromRim.bounds _ b j
    rcases bBit z' x with h|h
    · have k := excess (u G z z' i x j) ⟨b j,by omega⟩
      rw [y] at d ⊢;omega
    have k := payNN G z z' i x;omega
  have := penalty p i x
  have := ordinary p i x q;omega
theorem transverse (i j : I) :
    let m := cell G z z' i j
    440*val m ≤120*spread G z z' i+net G z z' i+120*fac (11-m) := by
  have a := mono G.vs (newPrice p i j)
  have y : S G.vs (fun x => fac (r G z i x-u G z z' i x j))=
      20*fac (11-cell G z z' i j) := by
    have c := compFactor p i j
    simp only [r,u,fac,Int.mul_sub,Int.mul_one] at c ⊢;omega
  rw [scale,add,add,scale,scale,pairTotal p,sepTotal p,y] at a
  dsimp only;unfold val net;omega
theorem nine (i j : I) (a : cell G z z' i j=9) : 3120≤net G z z' i := by
  have k := transverse p i j
  have b := (dispersion _ (rowSum p i) j).2
  change spread G z z' i≤_ at b
  dsimp only [val,fac] at k;rw [a] at b k;omega
theorem good (i : I) (q : Split (cell G z z' i)) (b : ∀ j, cell G z z' i j≤9) :
    6000≤Split601.size (cell G z z' i)*net G z z' i := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  by_cases k : cell G z z' i j≤4
  · exact compact p i q (fun l => by have := t l;omega)
  have g := rowSum p i
  by_cases m : cell G z z' i j=9
  · have u := nine p i j m;have f := many _ g q
    have := Int.mul_nonneg (show 0≤Split601.size (cell G z z' i)-2 by omega) (show 0≤net G z z' i by omega)
    rw [Int.sub_mul] at this;omega
  have := large _ _ _ _ ⟨many _ g q,(Split601.bounds _).2⟩ ⟨by omega,by have := b j;omega⟩
    (pigeon _ g j t) (tangent _ g j (by omega)) (dispersion _ g j).2 (dominant p i j)
  omega
theorem border (i j : I) (b : cell G z z' i j=10) (h : Row604.active G z z'≤2) :
    M G z+M G z'≤1020 := by
  obtain ⟨k,y,a⟩ := unitRemaining (fun k => cell G z z' k j) (fun k => (allCell p k j).2.1) (colSum p j) i b
  have f : Split (cell G z z' k) := by
    apply Classical.byContradiction;intro c
    obtain ⟨l,r⟩ := intact p k c
    have t := eq11 _ (fun s => (allCell p k s).2.1) (rowSum p k) l r j (by omega)
    rw [t] at a;omega
  have u := Row604.capacity p k f
  obtain ⟨l,c⟩ := singletonForces _ (rowSum p k) (by omega) j a
  exact Unit605.double p i j k l b (by have := f l;omega) (Ne.symm y)


theorem splitMax (i : I) (q : Split (cell G z z' i)) (v : 1021≤M G z+M G z') :
    6000≤Row604.active G z z'*net G z z' i := by
  by_cases b : ∀ j, cell G z z' i j≤9
  · have r := good p i q b
    have h := Row604.capacity p i q
    have m := nonnegative G z z' i;have t := Price604.feeNN G z z' i
    have := Int.mul_nonneg (show 0≤Row604.active G z z'-Split601.size (cell G z z' i) by omega) (show 0≤net G z z' i by omega)
    rw [Int.sub_mul] at this;omega
  obtain ⟨j,u⟩ := Classical.not_forall.mp b
  have l : cell G z z' i j=10 := by have := q j;omega
  have y := exceptional p i j q l
  have x : 3≤Row604.active G z z' := by
    apply Classical.byContradiction;intro e;have := border p i j l (by omega);omega
  have := Int.mul_nonneg (show 0≤Row604.active G z z'-3 by omega) (show 0≤net G z z' i by omega)
  rw [Int.sub_mul] at this;omega
theorem all (v : 1021≤M G z+M G z') :
    6000*Row604.active G z z'≤Row604.active G z z'*five (net G z z') := by
  have k (i : I) : 6000*indicator G z z' i≤Row604.active G z z'*net G z z' i := by
    unfold indicator;split
    · next q => rw [Int.mul_one];exact splitMax p i q v
    rw [Int.mul_zero];apply Int.mul_nonneg (actNN _ _ _)
    have := nonnegative G z z' i;have := Price604.feeNN G z z' i;omega
  have a := sum5 _ _ k
  simp only [Row604.active,five,Int.mul_add] at a ⊢;exact a
theorem floor (i : I) (q : Split (cell G z z' i)) (v : 1021≤M G z+M G z') :
    6000≤five (net G z z') := by
  have k := Sharp605.all p v;have a := Row604.capacity p i q
  have b := many _ (rowSum p i) q
  apply Classical.byContradiction;intro e
  have := Int.mul_pos (show 0<Row604.active G z z' by omega) (show 0<6000-five (net G z z') by omega)
  rw [Int.mul_sub,Int.mul_comm (Row604.active G z z') 6000] at this;omega
theorem opposite (i : I) (q : Split (cell G z z' i)) :
    ∃ j, Split (cell G z' z j) := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  have a : cell G z z' i j≠0 := by
    have y := sum5 _ _ t;have k := rowSum p i;simp only [five] at y k;omega
  have r := Q604.reverse p
  refine ⟨j,?_⟩
  apply Classical.byContradiction;intro h
  obtain ⟨l,u⟩ := intact r j h
  have b := eq11 _ (fun k => (allCell r j k).2.1) (rowSum r j) l u i (by rw [←swapCell G z z' i j];exact a)
  have y := q j;rw [swapCell,b,u] at y;omega
theorem weighted (i : I) (q : Split (cell G z z' i)) :
    300≤5*(550-M G z)+6*(550-M G z') := by
  have a := nonneg (build p.H)
  have b : 0≤550-M G z' := by
    have := gap5 _ 0 (nonneg (build p.J));simp only [five,M,delta] at *;omega
  by_cases h : 1021≤M G z+M G z'
  · have := Sharp605.floor p i q h;have := budget p.H p.J;omega
  omega
theorem joint (i : I) (q : Split (cell G z z' i)) : M G z+M G z'≤1045 := by
  obtain ⟨j,b⟩ := opposite p i q
  have := weighted p i q;have := weighted (Q604.reverse p) j b;omega

#print axioms excess
#print axioms large
#print axioms unitRemaining
#print axioms singletonForces
#print axioms newPrice
#print axioms transverse
#print axioms nine
#print axioms good
#print axioms border
#print axioms splitMax
#print axioms all
#print axioms floor
#print axioms opposite
#print axioms weighted
#print axioms joint
end Sharp605
