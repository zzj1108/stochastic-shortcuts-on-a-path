import Dense606
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Profile606
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)

open Transfer606 Dense606
def coin (t a : Int) := if a=t then (1:Int) else 0
def loadVal (a : Int) := if a≥3 then val a else 0
theorem entry (a : Int) (b : 0≤a ∧ a≤9) :
    0≤coin 2 a ∧ coin 2 a≤nz a-hit a ∧ 0≤coin 3 a ∧ coin 3 a≤hit a ∧
    0≤hit a ∧ hit a≤nz a ∧
    val a=loadVal a+10*(nz a-hit a)+8*coin 2 a ∧
    nz a+2*hit a+coin 2 a≤a := by
  by_cases h : 3≤a
  · simp only [loadVal,hit,if_pos h,nz,coin,if_neg (show a≠0 by omega),if_neg (show a≠2 by omega)]
    split <;> omega
  have u : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases u with y|y|y <;> subst a <;> decide
theorem summary (v : I → Int) (h : five v=11) (b : ∀ i,0≤v i ∧ v i≤9) :
    let n := Split601.size v;let k := bulk v;let t := headCount 2 v;let l := headCount 3 v
    0≤t ∧ t≤n-k ∧ 0≤l ∧ l≤k ∧ 0≤k ∧ k≤n ∧
    Row604.count v=big v+10*(n-k)+8*t ∧ n+2*k+t≤11 := by
  have u (i : I) := entry _ (b i)
  have := u 0;have := u 1;have := u 2;have := u 3;have := u 4
  simp only [loadVal,val,coin,Split601.size,headCount,bulk,Row604.count,big,five] at *;omega
theorem entryThree (a : Int) (b : 0≤a ∧ a≤3) :
    hit a=coin 3 a ∧ loadVal a=24*hit a ∧ a=nz a+2*hit a+coin 2 a := by
  have y : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases y with t|t|t|t <;> subst a <;> decide
theorem smallInfo (v : I → Int) (h : five v=11) (b : ∀ i,0≤v i ∧ v i≤3) :
    bulk v=headCount 3 v ∧ big v=24*bulk v ∧ 11=Split601.size v+2*bulk v+headCount 2 v := by
  have u (i : I) := entryThree _ (b i)
  have := u 0;have := u 1;have := u 2;have := u 3;have := u 4
  simp only [loadVal,coin,Split601.size,headCount,bulk,big,five] at *;omega
theorem tiny (n k t g l c : Int) (a : 2≤n ∧ n≤5) (b : 0≤t ∧ t≤n-k)
    (u : 11=n+2*k+t) (d : g=5*(24*k)-k*(24*k+10*(n-k)+8*t))
    (f : (k=1 → 2800*g≤15*l) ∧ (k=2 → 800*g≤6*l+800*t) ∧ (k=3 → 400*g≤3*l+1200*t))
    (q : l+600*t-960*k≤c) : 5920≤c := by
  have h : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases h with e|e|e <;> subst k <;> omega
theorem lower (a : Int) (h : 0≤a ∧ a≤8) : 24*hit a≤loadVal a := by
  have q : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases q with e|e|e|e|e|e|e|e|e <;> subst a <;> decide
theorem boundTwo (v : I → Int) (p : ∀ i,0≤v i) (s : five v=11) (j i : I) (e : i≠j) :
    v i+v j≤11 := by
  have d (x : I) : (if x=i then v i else 0)+(if x=j then v j else 0)≤v x := by
    by_cases u : x=i
    · rw [u,if_pos rfl,if_neg e,Int.add_zero];exact Int.le_refl _
    by_cases a : x=j
    · rw [a,if_neg (Ne.symm e),if_pos rfl,Int.zero_add];exact Int.le_refl _
    rw [if_neg u,if_neg a,Int.add_zero];exact p x
  have := sum5 _ _ d;have := unit5 i (v i);have := unit5 j (v j)
  simp only [five] at *;omega
theorem wideInfo (v : I → Int) (h : five v=11) (b : ∀ i,0≤v i ∧ v i≤9) (j : I) (m : 4≤v j) :
    1≤bulk v ∧ headCount 3 v≤bulk v-1 ∧
    val (v j)+24*(bulk v-1)≤big v ∧
    Split601.size v+2*bulk v+headCount 2 v+(v j-3)≤11 := by
  have a (i : I) :
      (if i=j then 1 else 0)≤hit (v i) ∧
      coin 3 (v i)+(if i=j then 1 else 0)≤hit (v i) ∧
      24*hit (v i)+(if i=j then val (v j)-24 else 0)≤loadVal (v i) ∧
      nz (v i)+2*hit (v i)+coin 2 (v i)+(if i=j then v j-3 else 0)≤v i := by
    by_cases t : i=j
    · rw [t,if_pos rfl,if_pos rfl,if_pos rfl]
      simp only [hit,coin,nz,loadVal,if_pos (show v j≥3 by omega),if_neg (show v j≠0 by omega),
        if_neg (show v j≠2 by omega),if_neg (show v j≠3 by omega)];omega
    have := boundTwo _ (fun x => (b x).1) h j i t
    have := lower (v i) ⟨(b i).1,by omega⟩;have := entry (v i) (b i)
    rw [if_neg t,if_neg t,if_neg t];omega
  have := unit5 j 1;have := unit5 j (val (v j)-24);have := unit5 j (v j-3)
  have := a 0;have := a 1;have := a 2;have := a 3;have := a 4
  simp only [coin,loadVal,bulk,headCount,Split601.size,big,five] at *;omega
theorem wide (n k t d m y g l c : Int) (a : 2≤n ∧ n≤5)
    (b : 0≤t ∧ t≤n-k ∧ 0≤d ∧ d≤k-1 ∧ 1≤k ∧ k≤n) (u : n+2*k+t+(m-3)≤11)
    (r : 4≤m ∧ m≤9) (w : val m+24*(k-1)≤y) (f : g=5*y-k*(y+10*(n-k)+8*t))
    (h : (k=1 → 400*g≤3*l) ∧ (k=2 → 400*g≤4*l) ∧ (k=3 → 400*g≤4*l+800*t))
    (q : l+600*t-960*d≤c) : 5920≤c := by
  have x : k=1 ∨ k=2 ∨ k=3 := by omega
  have z : m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  unfold val at w
  rcases x with e|e|e <;> subst k <;> rcases z with i|i|i|i|i|i <;> subst m <;> omega


variable (p : Duo G z z')
include p
theorem split (i : I) (q : Split (cell G z z' i)) : 5920≤cost true G z z' i := by
  obtain ⟨j,t⟩ := maxCell (cell G z z' i)
  by_cases e : cell G z z' i j=10
  · rw [Dense606.full p i j e];have := Plain606.ten p i j e;omega
  have b (k : I) : 0≤cell G z z' i k ∧ cell G z z' i k≤9 := by
    have := t k;have := q k;have := q j;omega
  have h := rowSum p i
  have a := many _ h q;have y := (Split601.bounds (cell G z z' i)).2
  obtain ⟨u,g,m,d,_,v,s,_⟩ := Profile606.summary _ h b
  have r := Transfer606.mass p i
  by_cases f : cell G z z' i j≤3
  · have z (k : I) : cell G z z' i k≤3 := by have := t k;omega
    obtain ⟨x,k,w⟩ := smallInfo _ h (fun k => ⟨(q k).1,z k⟩)
    have l := narrowBound p i z
    rw [←x] at r
    apply tiny _ _ _ _ _ _ ⟨a,y⟩ ⟨u,g⟩ w _ l r
    unfold gain;rw [s,k]
  obtain ⟨l,c,z,w⟩ := wideInfo _ h b j (by omega)
  apply wide _ _ _ _ _ _ _ _ _ ⟨a,y⟩ ⟨u,g,m,c,l,v⟩ w ⟨by omega,(b j).2⟩ z _ (Dense606.bound p i) r
  unfold gain;rw [s]
theorem dense (g : ∀ i, Split (cell G z z' i)) : 29600≤five (cost true G z z') := by
  have := gap5 _ 5920 (fun i => Profile606.split p i (g i));omega
omit p in
theorem oppSplit (g : ∀ i, Split (cell G z z' i)) (j : I) : Split (cell G z' z j) := by
  intro i;rw [swapCell];exact g i j
theorem allFive (g : ∀ i, Split (cell G z z' i)) : M G z+M G z'≤1026 := by
  have := dense p g;have := dense (Q604.reverse p) (oppSplit g)
  have := combined p true;omega
theorem limited (a : ¬∀ i, Split (cell G z z' i)) (i : I) :
    Split601.size (cell G z z' i)≤4 := by
  by_cases t : Split (cell G z z' i)
  · obtain ⟨j,b⟩ := Classical.not_forall.mp a
    have u (k : I) : indicator G z z' k+(if k=j then 1 else 0)≤1 := by
      by_cases h : k=j
      · rw [h,if_pos rfl];unfold indicator;rw [if_neg b];omega
      rw [if_neg h];unfold indicator;split <;> omega
    have := sum5 _ _ u;have := unit5 j 1;have := Row604.capacity p i t
    simp only [Row604.active,five] at *;omega
  obtain ⟨j,b⟩ := intact p i t
  have r (k : I) : nz (cell G z z' i k)=(if k=j then 1 else 0) := by
    by_cases m : k=j
    · rw [m,b,if_pos rfl];decide
    have g : cell G z z' i k=0 := by
      apply Classical.byContradiction;intro u
      exact m (eq11 _ (fun l => (allCell p i l).2.1) (rowSum p i) j b k u)
    rw [g,if_neg m];decide
  have f := unit5 j 1;simp only [Split601.size,five,r] at f ⊢;omega
theorem fallback (i : I) (t : Split (cell G z z' i)) : M G z+M G z'≤1028 := by
  by_cases a : ∀ k, Split (cell G z z' k)
  · have := allFive p a;omega
  by_cases b : ∀ k, Split (cell G z' z k)
  · have := allFive (Q604.reverse p) b;omega
  by_cases v : 1021≤M G z+M G z'
  · obtain ⟨j,u⟩ := Sharp605.opposite p i t
    have := Plain606.aggregate p (limited p a) i t v
    have := Plain606.aggregate (Q604.reverse p) (limited (Q604.reverse p) b) j u (by omega)
    have := combined p false;omega
  omega


#print axioms entry
#print axioms summary
#print axioms entryThree
#print axioms smallInfo
#print axioms tiny
#print axioms lower
#print axioms boundTwo
#print axioms wideInfo
#print axioms wide
#print axioms split
#print axioms dense
#print axioms oppSplit
#print axioms allFive
#print axioms limited
#print axioms fallback
end Profile606
