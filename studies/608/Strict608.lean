import Charge608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Strict608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608 Mask608 Moment608 Select608 Cone608 Charge608
open Transfer606 (headCount)
theorem bonus (s : Int) (w : 0≤s ∧ s≤10) (f : s=0 ∨ 4≤s) :
    10*(s-1)+10≤4*fac s+2*(if s=2 then (1:Int) else 0) := by
  have e : s=0 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 := by omega
  rcases e with a|a|a|a|a|a|a|a <;> subst s <;> decide
theorem more (v : I → Int) (q : Split v) (h : Mask) (e : ∀ j, h j=true ↔ v j=3) (j : I)
    (g : v j=0 ∨ 4≤v j) :
    10*(outside h v-5+nr h)+10≤4*outer h v+2*headCount 2 v := by
  have d (r : I) : 10*(drop h v r-1+pick h (fun _ => 1) r)+(if r=j then 10 else 0)≤
      4*drop h (fun t => fac (v t)) r+2*bin v r := by
    unfold bin drop pick
    by_cases a : r=j
    · subst r;simp only [if_pos rfl,if_neg (show h j≠true by intro t;have := (e j).mp t;omega)]
      have := bonus _ (q j) g;omega
    rw [if_neg a];by_cases c : h r=true
    · simp [c,(e r).mp c]
    simp only [if_neg c]
    have := (Select608.point _ (q r) (fun t => c ((e r).mpr t))).1;omega
  have := sum5 _ _ d;have := unit5 j 10
  simp only [outer,outside,nr,headCount,five,bin] at *;omega
theorem tiny (v : I → Int) (q : Split v) (h : five v=11) (e : ∃ j, v j=3) (j : I)
    (g : v j=0 ∨ 4≤v j) : 60≤value false (nr (threes v)) (threes v) v := by
  have a := Select608.small v q h e;have r := a.range;have u := a.count
  have d := more v q (threes v) (by intro i;simp [threes]) j g
  have t := splitSum (threes v) v;obtain ⟨c,y⟩ := threeValues v
  have b : nr (threes v)=1 ∨ nr (threes v)=2 ∨ nr (threes v)=3 := by split at u <;> omega
  unfold value;rw [c,y,show outside (threes v) v=11-3*nr (threes v) by omega]
  rcases b with w|w|w <;> rw [w] at d ⊢ <;> simp [Cone608.test,fac] <;> omega
theorem major (v : I → Int) (p : Split v) (y : five v=11) (q : ¬∃ j, v j=3)
    (i : I) (g : ∀ j, v j≤v i) (b : v i≠9) :
    54≤value (decide (v i=10)) 0 (one i) v := by
  have m : 4≤v i := by
    have := sum5 _ _ g;have e : v i≠3 := fun a => q ⟨i,a⟩
    simp only [five] at this y;omega
  have f (j : I) (s : one i j=true) : v j≠2 := by simp [one] at s;rw [s];omega
  have d : nr (one i)=1 := oneValue (fun _ => 1) i
  have w := Select608.tail v (one i) p f (fun j u => False.elim (q ⟨j,u⟩));dsimp only at w
  have a := splitSum (one i) v;rw [oneValue] at a
  have e : v i=4 ∨ v i=5 ∨ v i=6 ∨ v i=7 ∨ v i=8 ∨ v i=10 := by have := p i;omega
  unfold value;rw [oneValue,show outside (one i) v=11-v i by omega]
  rcases e with t|t|t|t|t|t <;> rw [t] at a ⊢ <;> simp [Cone608.test,fac] <;> omega
theorem nineSupport (v : I → Int) (p : Split v) (y : five v=11)
    (i : I) (t : v i=9) : Split601.size v≤3 := by
  have u (j : I) : nz (v j)+(if j=i then 8 else 0)≤v j := by
    by_cases e : j=i
    · rw [e,t,if_pos rfl];decide
    have := p j;rw [if_neg e];unfold nz;split <;> omega
  have := sum5 _ _ u;have := unit5 i 8;simp only [five,Split601.size] at *;omega
variable (p : Duo G z z')
include p
theorem compare (i : I) (x : V) (g : ¬∃ j, cell G z z' i j=3) :
    Transfer606.weight false G z z' i x≤10*row G z z' i x := by
  have a (j : I) : 5≤rate (cell G z z' i j) ∧ rate (cell G z z' i j)≤6 := by
    unfold rate;rw [if_neg (show cell G z z' i j≠3 by intro t;exact g ⟨j,t⟩)];split <;> decide
  have pairs (j : I) :
      5*w G z z' i j x≤rate (cell G z z' i j)*w G z z' i j x ∧
      rate (cell G z z' i j)*w G z z' i j x≤6*w G z z' i j x :=
    ⟨Int.mul_le_mul_of_nonneg_right (a j).1 (wNN p i j x),
      Int.mul_le_mul_of_nonneg_right (a j).2 (wNN p i j x)⟩
  have := pairs 0;have := pairs 1;have := pairs 2;have := pairs 3;have := pairs 4
  have := penalty p i x;rw [Transfer606.fullPrice];unfold row
  by_cases t : z x=.block i
  · rw [Transfer606.monoRow p false i x t]
    have y : P z i x=1 := if_pos t
    rw [(Unit605.blockCount p i x y).2];simp only [errorSum,flow,five,y] at *;simp;omega
  rw [Transfer606.mixed p false i x t]
  have y : P z i x=0 := if_neg t
  have d := link (G:=G) (z:=z) (z':=z') i x
  rw [y,(colorRange p.H i x y).2.2] at d
  simp only [price,errorSum,flow,five,y,Int.zero_mul,Int.mul_zero] at *;omega
theorem nine (i : I) (q : Split (cell G z z' i)) (j : I) (t : cell G z z' i j=9)
    (b : ∀ l, cell G z z' i l≤cell G z z' i j) (g : ¬∃ j, cell G z z' i j=3) :
    1100≤cost G z z' i := by
  have h := nineSupport _ q (rowSum p i) j t
  have d := (Plain606.row p i q (by omega) (fun l => by have := b l;omega)).2 h
  have a := mono G.vs (fun x => Strict608.compare p i x g)
  rw [scale] at a;unfold Transfer606.cost at d;unfold Ledger608.cost;omega
theorem strict (i : I) (q : Split (cell G z z' i)) (j : I)
    (e : cell G z z' i j=0 ∨ 4≤cell G z z' i j) : 1080≤cost G z z' i := by
  have w := rowSum p i
  by_cases a : ∃ k, cell G z z' i k=3
  · have := tiny _ q w a j e;have := lower p (Select608.small _ q w a);omega
  obtain ⟨k,d⟩ := maxCell (cell G z z' i)
  by_cases h : cell G z z' i k=9
  · have := nine p i q k h d a;omega
  have := major _ q w a k d h;have := lower p (Select608.wide _ q w a k d);omega
theorem marked (g : ∀ i, Split (cell G z z' i)) (i j : I)
    (e : cell G z z' i j=0 ∨ 4≤cell G z z' i j) : 5080≤five (cost G z z') := by
  have w (k : I) : 1000+(if k=i then 80 else 0)≤cost G z z' k := by
    by_cases t : k=i
    · rw [t,if_pos rfl];exact strict p i (g i) j e
    rw [if_neg t,Int.add_zero];exact thousand p k (g k)
  have := sum5 _ _ w;have := unit5 i 80;simp only [five] at *;omega
theorem regular (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i j : I) :
    1≤cell G z z' i j ∧ cell G z z' i j≤3 := by
  have := g i j
  apply Classical.byContradiction;intro m
  have a := marked p g i j (by omega)
  have b := marked (Q604.reverse p) (Profile606.oppSplit g) j i (by rw [←swapCell];omega)
  have := budget p;omega
theorem ceiling (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i : I) :
    cost G z z' i≤1080 := by
  have w (k : I) : 1000+(if k=i then cost G z z' i-1000 else 0)≤cost G z z' k := by
    by_cases t : k=i
    · rw [t,if_pos rfl];omega
    rw [if_neg t,Int.add_zero];exact thousand p k (g k)
  have a := sum5 _ _ w;have b := unit5 i (cost G z z' i-1000)
  have d : 4000+cost G z z' i≤five (cost G z z') := by simp only [five] at a b ⊢;omega
  have := Charge608.all (Q604.reverse p) (Profile606.oppSplit g)
  have := budget p;omega
theorem localCap (g : ∀ i, Split (cell G z z' i)) (h : 1016≤M G z+M G z') (i : I)
    {m : Mask} {k : Int} {b₀ : Bool} (s : Plan (cell G z z' i) m k b₀) (x : V) :
    row G z z' i x-trial b₀ k m G z z' i x≤80 := by
  let f := fun y => row G z z' i y-trial b₀ k m G z z' i y
  have a (y : V) : (if x=y then f y else 0)≤f y := by
    split;omega
    unfold f;have := pointwise p s y;omega
  have t := mono G.vs a
  rw [Study561.point _ x f G.nodup,if_pos (G.all x)] at t
  unfold f at t;rw [sub,summed p] at t
  have y := ceiling p g h i;unfold Ledger608.cost at y
  have d : 50≤value b₀ k m (cell G z z' i) := s.result;omega

#print axioms bonus
#print axioms more
#print axioms tiny
#print axioms major
#print axioms nineSupport
#print axioms compare
#print axioms nine
#print axioms strict
#print axioms marked
#print axioms regular
#print axioms ceiling
#print axioms localCap
end Strict608
