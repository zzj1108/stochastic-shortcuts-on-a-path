import Transfer606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Plain606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

open Transfer606
theorem point (t : Int) (_h : 0≤t ∧ t≤5) : diffPair 5 t≤6 := by
  have a := gap (t-2)
  simp only [diffPair,Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul,Int.mul_comm t 2,Int.mul_comm t 5] at *;omega
theorem reduced (x : Int) (g : 0≤x ∧ x≤4) :
    (if x≥3 then val x else 0)=24*hit x+4*Range605.top x := by
  rcases S588.split4 g with e|e|e|e|e <;> subst x <;> decide
theorem narrowBig (v : I → Int) (g : ∀ j,0≤v j ∧ v j≤4) :
    big v=24*bulk v+4*Range605.fours v := by
  simp only [big,bulk,Range605.fours,five,fun j => reduced (v j) (g j)];omega
theorem tinySupport (n k d : Int) (u : 2≤n ∧ n≤4)
    (a : 0≤d ∧ d≤k ∧ k≤n ∧ n+2*k+d≤11 ∧ 11≤2*n+k+d) :
    2≤k ∧ k≤3 := by omega
theorem tinyBound (n k d t : Int) (u : 2≤n ∧ n≤4)
    (a : 0≤d ∧ d≤k ∧ k≤n ∧ n+2*k+d≤11 ∧ 11≤2*n+k+d)
    (b : 400*(5*(24*k+4*d)-k*(88+2*n-2*k-4*d))≤4*t) :
    32000≤n*t ∧ (n≤3 → 14000≤t) := by
  have := tinySupport n k d u a
  have h : n=3 ∨ n=4 := by omega
  have r : k=2 ∨ k=3 := by omega
  rcases h with x|x <;> subst n <;> rcases r with x|x <;> subst k <;> omega
theorem wideBound (n m s t : Int) (a : 2≤n ∧ n≤4) (b : 5≤m ∧ m≤9)
    (h : 11≤n*m) (u : s≤60+6*n+val m-6*m) (d : s≤110-m*(m-1))
    (l : 2000*val m≤600*s+t) :
    28800≤n*t ∧ (n≤3 → 11000≤t) := by
  have r : m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  have e : n=2 ∨ n=3 ∨ n=4 := by omega
  unfold val at *
  rcases r with y|y|y|y|y <;> subst m <;> rcases e with q|q|q <;> subst n <;> omega
variable (p : Duo G z z')
include p
theorem neutral (i : I) (x : V) :
    0≤weight false G z z' i x := by
  rw [fullPrice];by_cases h : z x=.block i
  · rw [monoRow p false i x h];simp;have := penalty p i x;omega
  rw [mixed p false i x h];have := sepNN p i x;omega
theorem costNN (i : I) : 0≤cost false G z z' i := pos G.vs _ (neutral p i)
theorem cellTest (i j : I) (x : V) :
    100*diffPair (r G z i x) (u G z z' i x j)≤30*sep G z z' i x+weight false G z z' i x := by
  have k := Transfer606.half p i j x;have a := penalty p i x
  rw [fullPrice]
  by_cases q : z x=.block i
  · obtain ⟨c,h⟩ := oldBlock p i x q
    have b := (Charges605.special p i x q).2
    rw [monoRow p false i x q];simp only [Bool.false_eq_true,↓reduceIte,Int.sub_zero]
    obtain ⟨s,g⟩ := summary p i x
    have := FromRim.bounds _ g j;have v := point _ ⟨g j,by omega⟩
    rw [c] at k ⊢;rcases bBit z' x with y|y <;> omega
  rw [mixed p false i x q];omega
theorem largest (i j : I) :
    2000*val (cell G z z' i j)≤600*spread G z z' i+cost false G z z' i := by
  have a := mono G.vs (cellTest p i j)
  rw [scale,add,scale,pairTotal p,sepTotal p] at a;unfold val Transfer606.cost;omega
theorem subset (i : I) (b : 2≤bulk (cell G z z' i) ∧ bulk (cell G z z' i)≤3) (x : V) :
    20*(5*pool G z z' i x-bulk (cell G z z' i)*sep G z z' i x)≤4*weight false G z z' i x := by
  have u := poolBound p i x;have h := sepNN p i x;have d := penalty p i x;have f := layerNN p 2 i x
  have g : bulk (cell G z z' i)=2 ∨ bulk (cell G z z' i)=3 := by omega
  rw [fullPrice]
  by_cases a : z x=.block i
  · have k := priced p i x a
    rw [monoRow p false i x a];simp only [Bool.false_eq_true,↓reduceIte,Int.sub_zero]
    rcases g with y|y <;> rw [y] at k ⊢ <;> omega
  rw [mixed p false i x a];rcases g with y|y <;> rw [y] <;> omega
theorem poolSum (i : I) :
    S G.vs (fun x => 5*pool G z z' i x-bulk (cell G z z' i)*sep G z z' i x)=
    20*(5*big (cell G z z' i)-bulk (cell G z z' i)*spread G z z' i) := by
  rw [sub,scale,scale,poolTotal p,sepTotal p,Int.mul_left_comm (bulk _) 20];omega
theorem fullSmall (i : I) (q : Split (cell G z z' i)) (v : Split601.size (cell G z z' i)≤4)
    (b : ∀ j, cell G z z' i j≤4) :
    32000≤Split601.size (cell G z z' i)*cost false G z z' i ∧
      (Split601.size (cell G z z' i)≤3 → 14000≤cost false G z z' i) := by
  have g (j : I) := And.intro (q j).1 (b j)
  have a := rowSum p i;have k := many _ a q
  obtain ⟨f,t,r,h,y,s,_⟩ := Range605.grouped _ a g
  have l := tinySupport _ _ _ ⟨k,v⟩ ⟨f,t,r,h,y⟩
  have u := mono G.vs (subset p i l)
  change spread G z z' i=_ at s
  rw [scale,scale,poolSum p,narrowBig _ g,s] at u
  apply tinyBound _ _ _ _ ⟨k,v⟩ ⟨f,t,r,h,y⟩;unfold Transfer606.cost;omega
theorem row (i : I) (q : Split (cell G z z' i)) (v : Split601.size (cell G z z' i)≤4)
    (b : ∀ j, cell G z z' i j≤9) :
    28800≤Split601.size (cell G z z' i)*cost false G z z' i ∧
      (Split601.size (cell G z z' i)≤3 → 11000≤cost false G z z' i) := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  by_cases k : cell G z z' i j≤4
  · have := fullSmall p i q v (fun l => by have := t l;omega);omega
  have a := rowSum p i
  exact wideBound _ _ _ _ ⟨many _ a q,v⟩ ⟨by omega,b j⟩ (pigeon _ a j t)
    (Range605.tangent _ a j (by omega)) (dispersion _ a j).2 (largest p i j)
theorem ten (i j : I) (a : cell G z z' i j=10) :
    8000≤cost false G z z' i := by
  have y := (dispersion _ (rowSum p i) j).2;change spread G z z' i≤_ at y
  have v := largest p i j;unfold val at v;rw [a] at y v;omega

variable (smallRows : ∀ i, Split601.size (cell G z z' i)≤4)
include smallRows
theorem three (h : Row604.active G z z'=3) (v : 1021≤M G z+M G z') :
    28800≤five (cost false G z z') := by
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
      · have := (Plain606.row p i q (smallRows i) s).2 (by omega);split <;> omega
      have y : i=r := by apply Classical.byContradiction;intro k;exact s (b i k q)
      obtain ⟨j,k⟩ := Classical.not_forall.mp s
      rw [if_pos y];have := ten p i j (by have := q j;omega);omega
    have := costNN p i;split <;> omega
  have a := sum5 _ _ w;have t := unit5 r 3000
  simp only [five,Row604.active] at a t h ⊢;omega
theorem otherRows (v : 1021≤M G z+M G z') (h : Row604.active G z z'≠3) (i : I) :
    28800*indicator G z z' i≤Row604.active G z z'*cost false G z z' i := by
  unfold indicator;split
  · next q =>
    rw [Int.mul_one]
    by_cases s : ∀ j, cell G z z' i j≤9
    · have b := (Plain606.row p i q (smallRows i) s).1;have u := Row604.capacity p i q
      have := Int.mul_nonneg (show 0≤Row604.active G z z'-Split601.size (cell G z z' i) by omega) (costNN p i)
      rw [Int.sub_mul] at this;omega
    obtain ⟨j,k⟩ := Classical.not_forall.mp s
    have e : cell G z z' i j=10 := by have := q j;omega
    have := ten p i j e
    have m : 4≤Row604.active G z z' := by
      apply Classical.byContradiction;intro t;have := Sharp605.border p i j e (by omega);omega
    have := Int.mul_nonneg (show 0≤Row604.active G z z'-4 by omega) (costNN p i)
    rw [Int.sub_mul] at this;omega
  rw [Int.mul_zero];exact Int.mul_nonneg (actNN _ _ _) (costNN p i)
theorem aggregate (i : I) (q : Split (cell G z z' i)) (v : 1021≤M G z+M G z') :
    28800≤five (cost false G z z') := by
  by_cases h : Row604.active G z z'=3
  · exact three p smallRows h v
  have a : 28800*Row604.active G z z'≤Row604.active G z z'*five (cost false G z z') := by
    have t := sum5 _ _ (otherRows p smallRows v h)
    simp only [Row604.active,five,Int.mul_add] at t ⊢;exact t
  have b := Row604.capacity p i q;have c := many _ (rowSum p i) q
  apply Classical.byContradiction;intro e
  have := Int.mul_pos (show 0<Row604.active G z z' by omega) (show 0<28800-five (cost false G z z') by omega)
  rw [Int.mul_sub,Int.mul_comm (Row604.active G z z') 28800] at this;omega

#print axioms point
#print axioms reduced
#print axioms narrowBig
#print axioms tinySupport
#print axioms tinyBound
#print axioms wideBound
#print axioms neutral
#print axioms costNN
#print axioms cellTest
#print axioms largest
#print axioms subset
#print axioms poolSum
#print axioms fullSmall
#print axioms row
#print axioms ten
#print axioms three
#print axioms otherRows
#print axioms aggregate
end Plain606
