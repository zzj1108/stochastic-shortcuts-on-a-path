import Profile606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Boundary606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

open Transfer606
open Plain606 (costNN ten)
theorem arith (n m s t : Int) (a : 2≤n ∧ n≤4) (b : 5≤m ∧ m≤9)
    (h : 11≤n*m) (u : s≤60+6*n+val m-6*m) (d : s≤110-m*(m-1))
    (l : 2000*val m≤600*s+t) :
    8000≤t ∧ (n=2 → 14400≤t ∧ (m≠9 → 19200≤t)) := by
  have r : m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  have e : n=2 ∨ n=3 ∨ n=4 := by omega
  unfold val at *
  rcases r with y|y|y|y|y <;> subst m <;> rcases e with q|q|q <;> subst n <;> omega
theorem sparseTwo (v : I → Int) (s : five v=11) (n : Split601.size v=2)
    (p : ∀ j,0≤v j ∧ v j≤9) (j : I) (y : v j=9) :
    headCount 2 v=1 ∧ headCount 3 v=0 ∧ Row604.count v=36 := by
  obtain ⟨a,b,c,d,_,_,g,_⟩ := Profile606.summary _ s p
  obtain ⟨l,m,u,r⟩ := Profile606.wideInfo _ s p j (by omega)
  have z : bulk v=1 := by omega
  have f : big v=18 := by
    let t : I → Int := fun i => if v i≥3 then val (v i) else 0
    have k (x : I) (e : x≠j) : t x=0 := if_neg (by have := Quarter605.oneHeavy _ z j (by omega) x e;omega)
    change five t=_
    rw [FromRim.single t j k];unfold t;rw [y];decide
  have h : 1≤headCount 2 v := by
    have w (i : I) : v i≤nz (v i)+(if v i=2 then (1:Int) else 0)+(if i=j then 8 else 0) := by
      by_cases a : i=j
      · rw [a,y,if_pos rfl];decide
      have := Quarter605.oneHeavy _ z j (by omega) i a
      rw [if_neg a];unfold nz;split <;> split <;> omega
    have k := sum5 _ _ w;have := unit5 j 8
    simp only [Split601.size,headCount,five] at n s k this ⊢;omega
  omega
variable (p : Duo G z z')
include p
theorem three (h : Row604.active G z z'=3) (v : 1021≤M G z+M G z') :
    30000≤five (cost false G z z') := by
  have m : ∃ r : I, ∀ k, k≠r → Split (cell G z z' k) → ∀ l, cell G z z' k l≤9 := by
    by_cases b : ∃ i j, cell G z z' i j=10
    · obtain ⟨i,j,t⟩ := b;exact ⟨i,Bridge605.exceptions p i j t v⟩
    refine ⟨0,?_⟩;intro k _ a l
    have y : cell G z z' k l≠10 := fun t => b ⟨k,l,t⟩
    have := a l;omega
  obtain ⟨r,b⟩ := m
  have w (i : I) : 11000*indicator G z z' i-(if i=r then 3000 else 0)≤cost false G z z' i := by
    unfold indicator;split
    · next q =>
      have t := Row604.capacity p i q
      by_cases s : ∀ j, cell G z z' i j≤9
      · have := (Plain606.row p i q (by omega) s).2 (by omega);split <;> omega
      have y : i=r := by apply Classical.byContradiction;intro k;exact s (b i k q)
      obtain ⟨j,k⟩ := Classical.not_forall.mp s
      rw [if_pos y];have := ten p i j (by have := q j;omega);omega
    have := costNN p i;split <;> omega
  have a := sum5 _ _ w;have t := unit5 r 3000
  simp only [five,Row604.active] at a t h ⊢;omega

theorem detail (i : I) (q : Split (cell G z z' i)) (v : Split601.size (cell G z z' i)≤4)
    (j : I) (t : ∀ k, cell G z z' i k≤cell G z z' i j) (b : cell G z z' i j≤9) :
    8000≤cost false G z z' i ∧ (Split601.size (cell G z z' i)=2 →
       14400≤cost false G z z' i ∧ (cell G z z' i j≠9 → 19200≤cost false G z z' i)) := by
  have a := rowSum p i;have g := many _ a q
  by_cases k : cell G z z' i j≤4
  · have h := (Plain606.fullSmall p i q v (fun l => by have := t l;omega)).1
    have y := pigeon _ a j t
    have r : Split601.size (cell G z z' i)=2 ∨ Split601.size (cell G z z' i)=3 ∨ Split601.size (cell G z z' i)=4 := by omega
    rcases r with u|u|u <;> rw [u] at y h ⊢ <;> omega
  exact arith _ _ _ _ ⟨g,v⟩ ⟨by omega,b⟩ (pigeon _ a j t)
    (Range605.tangent _ a j (by omega)) (dispersion _ a j).2 (Plain606.largest p i j)
theorem low (i : I) (q : Split (cell G z z' i)) (v : Split601.size (cell G z z' i)≤4) :
    8000≤cost false G z z' i := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  by_cases u : cell G z z' i j=10
  · exact ten p i j u
  exact (detail p i q v j t (by have := q j;omega)).1
theorem per (v : ∀ i, Split601.size (cell G z z' i)≤4) :
    8000*Row604.active G z z'≤five (cost false G z z') := by
  have a (i : I) : 8000*indicator G z z' i≤cost false G z z' i := by
    unfold indicator;split
    · next q => rw [Int.mul_one];exact low p i q (v i)
    rw [Int.mul_zero];exact costNN p i
  have k := sum5 _ _ a;simp only [five,Row604.active] at k ⊢;omega
theorem reduction (i : I) (q : Split (cell G z z' i)) (h : 1027≤M G z+M G z') :
    Row604.active G z z'=2 ∧ five (cost false G z z')≤29600 := by
  have a : ¬∀ k, Split (cell G z z' k) := by intro t;have := Profile606.allFive p t;omega
  have b : ¬∀ k, Split (cell G z' z k) := by intro t;have := Profile606.allFive (Q604.reverse p) t;omega
  obtain ⟨j,u⟩ := Sharp605.opposite p i q
  have := Plain606.aggregate (Q604.reverse p) (Profile606.limited (Q604.reverse p) b) j u (by omega)
  have := combined p false;have := per p (Profile606.limited p a)
  have := many _ (rowSum p i) q;have := Row604.capacity p i q
  by_cases g : Row604.active G z z'=3
  · have := Boundary606.three p g (by omega);omega
  omega
theorem nine (i : I) (q : Split (cell G z z' i)) (h : 1027≤M G z+M G z') :
    ∃ j, cell G z z' i j=9 := by
  obtain ⟨s,l⟩ := reduction p i q h
  have f (k : I) (a : Split (cell G z z' k)) :
      14400≤cost false G z z' k ∧ ((¬∃ j, cell G z z' k j=9) → 19200≤cost false G z z' k) := by
    have := Row604.capacity p k a;have := many _ (rowSum p k) a
    obtain ⟨j,t⟩ := maxCell (cell G z z' k)
    have y : cell G z z' k j≤9 := by
      apply Classical.byContradiction;intro e
      have := Sharp605.border p k j (by have := a j;omega) (by omega);omega
    have m := (detail p k a (by omega) j t y).2 (by omega)
    exact ⟨m.1,fun b => m.2 (fun w => b ⟨j,w⟩)⟩
  apply Classical.byContradiction;intro b
  have y (k : I) : 14400*indicator G z z' k+(if k=i then 4800 else 0)≤cost false G z z' k := by
    by_cases t : k=i
    · have := (f i q).2 b;rw [t,if_pos rfl];unfold indicator;split <;> omega
    rw [if_neg t,Int.add_zero];unfold indicator;split
    · next a => rw [Int.mul_one];exact (f k a).1
    rw [Int.mul_zero];exact costNN p k
  have := unit5 i 4800;have := sum5 _ _ y
  simp only [five,Row604.active] at *;omega


theorem binary (i j : I) (a : cell G z z' i j=9) (s : spread G z z' i=36) (x : V) :
    sep G z z' i x=2*diffPair (r G z i x) (u G z z' i x j) := by
  let g := fun y => sep G z z' i y-2*diffPair (r G z i y) (u G z z' i y j)
  have n (y : V) : 0≤g y := by unfold g;have := Transfer606.half p i j y;omega
  have b : S G.vs g=0 := by
    unfold g;rw [sub,scale,sepTotal p,pairTotal p,s,a];decide
  have := vanish G.vs _ n b x (G.all x);unfold g at this;omega
theorem rest (i j : I) (a : cell G z z' i j=9) (x : V) :
    layer 2 G z z' i x+w G z z' i j x≤errorSum G z z' i x := by
  have g (k : I) : (if cell G z z' i k=2 then w G z z' i k x else 0)+
      (if k=j then w G z z' i j x else 0)≤w G z z' i k x := by
    by_cases h : k=j
    · rw [h,a,if_pos rfl,if_neg (by decide : (9:Int)≠2)];omega
    rw [if_neg h];have := wNN p i k x;split <;> omega
  have := sum5 _ _ g;have := unit5 j (w G z z' i j x);simp only [five,layer,errorSum] at *;omega
omit p in
theorem edgeArith (t e c d : Int) (b : 0≤t ∧ t≤5) (h : e+c=20)
    (f : c=2*diffPair 5 t) (u : d+fac t≤e) :
    180*c+120*d≤360*e := by
  have y : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases y with a|a|a|a|a|a <;> subst t <;> simp only [diffPair,fac] at f u <;> omega
theorem special (i j : I) (a : cell G z z' i j=9) (s : spread G z z' i=36) (x : V)
    (b : z x=.block i) : 180*sep G z z' i x+120*layer 2 G z z' i x≤360*errorSum G z z' i x := by
  have h := binary p i j a s x
  have y := rest p i j a x
  have prev := (Charges605.special p i x b).2
  obtain ⟨k,q⟩ := oldBlock p i x b
  obtain ⟨m,g⟩ := Price604.summary p i x
  have := FromRim.bounds _ g j
  have := sepNN p i x;have := penalty p i x;have := smallCap p i x
  rcases bBit z' x with o|o
  · have t : P z' j x=0 := by rcases blk z' j x with n|⟨_,v⟩ <;> omega
    rw [k] at h
    have e : w G z z' i j x=fac (u G z z' i x j) := by simp [Price604.w,t]
    exact edgeArith _ _ _ _ ⟨g j,by omega⟩ (by omega) h (by omega)
  omega
theorem blend (i j : I) (a : cell G z z' i j=9) (s : spread G z z' i=36) (x : V) :
    180*sep G z z' i x+60*layer 2 G z z' i x≤
      5*weight false G z z' i x+4*weight true G z z' i x+32*layer 3 G z z' i x := by
  have h : weight true G z z' i x=core true G z z' i x+15*layer 2 G z z' i x-8*layer 3 G z z' i x := by
    unfold core;simp;omega
  rw [fullPrice,h]
  by_cases q : z x=.block i
  · have := Boundary606.special p i j a s x q;have := layerNN p 3 i x
    rw [monoRow p true i x q,monoRow p false i x q];simp only [Bool.false_eq_true,↓reduceIte];omega
  rw [mixed p false i x q,mixed p true i x q];omega
theorem priced (i : I) (q : Split (cell G z z' i)) (h : 1027≤M G z+M G z') :
    132000≤5*cost false G z z' i+4*cost true G z z' i := by
  obtain ⟨j,a⟩ := nine p i q h
  have s := rowSum p i;have b := Row604.capacity p i q;have := many _ s q;have := (reduction p i q h).1
  have v (k : I) : 0≤cell G z z' i k ∧ cell G z z' i k≤9 := by
    by_cases e : k=j
    · rw [e,a];decide
    have y := Profile606.boundTwo _ (fun x => (q x).1) s j k e;have := q k;omega
  obtain ⟨g,m,w⟩ := sparseTwo _ s (by omega) v j a
  change spread G z z' i=36 at w
  have t := mono G.vs (blend p i j a w)
  rw [add,scale,scale,add,add,scale,scale,scale,sepTotal p,twoMass p,g,w] at t
  have d := threeMass p i;rw [m] at d;unfold Transfer606.cost;omega


theorem intactCharge (i : I) (q : ¬Split (cell G z z' i)) :
    cost true G z z' i=cost false G z z' i := by
  obtain ⟨j,v⟩ := intact p i q
  have t (k : I) : rate true (cell G z z' i k)=rate false (cell G z z' i k) := by
    by_cases h : k=j
    · rw [h,v];decide
    have y : cell G z z' i k=0 := by
      apply Classical.byContradiction;intro u
      exact h (eq11 _ (fun l => (allCell p i l).2.1) (rowSum p i) j v k u)
    rw [y];decide
  unfold Transfer606.cost weight;simp only [flow,t]
theorem jointLower (i : I) (q : Split (cell G z z' i)) (h : 1027≤M G z+M G z') :
    264000≤5*five (cost false G z z')+4*five (cost true G z z') := by
  have s := (reduction p i q h).1
  have t (k : I) : 132000*indicator G z z' k≤5*cost false G z z' k+4*cost true G z z' k := by
    unfold indicator;split
    · next b => rw [Int.mul_one];exact Boundary606.priced p k b h
    next b => rw [intactCharge p k b];have := costNN p k;omega
  have := sum5 _ _ t;simp only [five,Row604.active] at s this ⊢;omega
theorem finalBound (i : I) (q : Split (cell G z z' i)) : M G z+M G z'≤1026 := by
  apply Classical.byContradiction;intro a
  obtain ⟨j,b⟩ := Sharp605.opposite p i q
  have := jointLower p i q (by omega)
  have := jointLower (Q604.reverse p) j b (by omega)
  have := combined p false;have := combined p true;omega

#print axioms arith
#print axioms sparseTwo
#print axioms three
#print axioms detail
#print axioms low
#print axioms per
#print axioms reduction
#print axioms nine
#print axioms binary
#print axioms rest
#print axioms edgeArith
#print axioms special
#print axioms blend
#print axioms priced
#print axioms intactCharge
#print axioms jointLower
#print axioms finalBound
end Boundary606
