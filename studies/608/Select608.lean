import Cone608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Select608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608 Mask608 Cone608
open Transfer606 (headCount)
def bin (v : I → Int) (j : I) := if v j=2 then (1:Int) else 0
def chips (v : I → Int) (w : I → Int) := five (fun j => if v j=2 then fac (w j) else 0)
structure Plan (v : I → Int) (h : Mask) (k : Int) (high : Bool) : Prop where
  range : 0≤k ∧ k≤3
  count : nr h=(if k=0 then 1 else k)
  free : ∀ j, h j=true → v j≠2
  group : ∀ j, v j=3 ↔ k≠0 ∧ h j=true
  tall : high=true → ∃ j, v j=10 ∧ h j=true
  result : 50≤test high k (Mask608.inside h v) (outside h v) (inter h v) (outer h v) (2*headCount 2 v)
def threes (v : I → Int) : Mask := fun j => decide (v j=3)
def one (i : I) : Mask := fun j => decide (j=i)
theorem point (s : Int) (w : 0≤s ∧ s≤10) (e : s≠3) :
    10*(s-1)≤4*fac s+2*(if s=2 then (1:Int) else 0) ∧
    4*(s-1)≤fac s+2*(if s=2 then (1:Int) else 0) := by
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 := by omega
  rcases e with a|a|a|a|a|a|a|a|a|a|a <;> subst s <;> first | contradiction | decide
theorem tail (v : I → Int) (h : Mask) (p : Split v) (e : ∀ j, h j=true → v j≠2)
    (c : ∀ j, v j=3 → h j=true) :
    let y := outside h v-5+nr h
    10*y≤4*outer h v+2*headCount 2 v ∧ 4*y≤outer h v+2*headCount 2 v ∧
    0≤outer h v+2*headCount 2 v := by
  have f (j : I) : let a := drop h v j-1+pick h (fun _ => 1) j
                   let b := drop h (fun i => fac (v i)) j
                   10*a≤4*b+2*bin v j ∧ 4*a≤b+2*bin v j ∧ 0≤b+2*bin v j := by
    dsimp only;unfold bin drop pick
    cases u : h j
    · have := point _ (p j) (fun r => by have := c j r;rw [u] at this;contradiction);have := posFac (v j)
      simp only [Bool.false_eq_true,↓reduceIte];split <;> omega
    simp [e j u]
  have := f 0;have := f 1;have := f 2;have := f 3;have := f 4
  simp only [outer,outside,nr,headCount,five,bin] at *;omega
theorem threeValues (v : I → Int) :
    Mask608.inside (threes v) v=3*nr (threes v) ∧ inter (threes v) v=6*nr (threes v) := by
  have a (j : I) : pick (threes v) v j=3*pick (threes v) (fun _ => 1) j ∧
      pick (threes v) (fun y => fac (v y)) j=6*pick (threes v) (fun _ => 1) j := by
    by_cases e : v j=3 <;> simp [pick,threes,e,fac]
  have := a 0;have := a 1;have := a 2;have := a 3;have := a 4
  simp only [inter,Mask608.inside,nr,five] at *;omega
theorem small (v : I → Int) (p : Split v) (y : five v=11) (q : ∃ j, v j=3) :
    Plan v (threes v) (nr (threes v)) false := by
  let h := threes v
  have f : ∀ j, h j=true → v j≠2 := by intro j;simp [h,threes];omega
  obtain ⟨j,a⟩ := q
  have m : 1≤nr h := by
    have b (i : I) : 0≤pick h (fun _ => 1) i := by unfold pick;split <;> simp
    have w := FromRim.bounds _ b j
    have d : pick h (fun _ => 1) j=1 := by simp [pick,h,threes,a]
    rw [d] at w;exact w
  have c := threeValues v;change Mask608.inside h v=3*nr h ∧ inter h v=6*nr h at c
  have b := splitSum h v;have := (selected h v (fun j => (p j).1)).2
  have d : 1≤nr h ∧ nr h≤3 := by omega
  change Plan v h (nr h) false
  refine ⟨by omega,by rw [if_neg (by omega : nr h≠0)],f,?_,by simp,?_⟩
  · intro i;simp [h,threes,show nr (threes v)≠0 by exact Int.ne_of_gt m]
  have w := tail v h p f (by intro j;simp [h,threes]);dsimp only at w
  rw [show outside h v=11-Mask608.inside h v by omega,c.2]
  exact evalSmall _ _ _ _ d (by omega) c.1
theorem oneValue (v : I → Int) (i : I) : Mask608.inside (one i) v=v i := by
  unfold Mask608.inside;rw [FromRim.single _ i]
  · simp [pick,one]
  intro j t;simp [pick,one,t]
theorem wide (v : I → Int) (p : Split v) (y : five v=11) (q : ¬∃ j, v j=3) (i : I)
    (g : ∀ j, v j≤v i) : Plan v (one i) 0 (decide (v i=10)) := by
  have m : 4≤v i := by
    have := sum5 _ _ g;have e : v i≠3 := fun a => q ⟨i,a⟩
    simp only [five] at this y;omega
  have f (j : I) (s : one i j=true) : v j≠2 := by simp [one] at s;rw [s];omega
  have d : nr (one i)=1 := oneValue (fun _ => 1) i
  refine ⟨by decide,by rw [d];decide,f,?_,?_,?_⟩
  · intro j;simp [show v j≠3 by intro a;exact q ⟨j,a⟩]
  · intro t;exact ⟨i,of_decide_eq_true t,by simp [one]⟩
  have w := tail v (one i) p f (fun j u => False.elim (q ⟨j,u⟩));dsimp only at w
  have a := splitSum (one i) v;rw [oneValue] at a
  rw [oneValue,show outside (one i) v=11-v i by omega,inter,oneValue]
  exact evalWide _ _ _ ⟨m,(p i).2⟩ (by omega) w.2.2
theorem existsPlan (v : I → Int) (p : Split v) (y : five v=11) : ∃ h k b, Plan v h k b := by
  by_cases q : ∃ j, v j=3
  · exact ⟨_,_,_,small v p y q⟩
  obtain ⟨i,t⟩ := maxCell v
  exact ⟨_,_,_,wide v p y q i t⟩
variable {v : I → Int} {h : Mask} {k : Int} {b₀ : Bool}
theorem capChips (s : Plan v h k b₀) (y : I → Int) : 0≤chips v y ∧ chips v y≤outer h y := by
  constructor
  · apply gap5 _ 0;intro j;dsimp only;split;exact posFac _;decide
  apply sum5;intro j;dsimp only;unfold drop;cases t : h j
  · simp only [Bool.false_eq_true,↓reduceIte];split;omega;exact posFac _
  simp [s.free j t]
theorem triples (s : Plan v h k b₀) (y : I → Int) :
    five (fun j => if v j=3 then fac (y j) else 0)=if k=0 then 0 else inter h y := by
  by_cases e : k=0
  · simp [s.group,e,five]
  simp only [inter,Mask608.inside,pick,s.group,e,ne_eq,not_false_eq_true,true_and,↓reduceIte];rfl
theorem state (s : Plan v h k b₀) (y : I → Int) (p : ∀ j,0≤y j) :
    State k (Mask608.inside h y) (outside h y) (inter h y) (outer h y) (chips v y) := by
  have d := Mask608.bounds h y p;have a := convex h y;rw [s.count] at a
  exact ⟨s.range,selected h y p,⟨d.1,d.2.1⟩,d.2.2,capChips s y,a⟩

#print axioms point
#print axioms tail
#print axioms threeValues
#print axioms small
#print axioms oneValue
#print axioms wide
#print axioms existsPlan
#print axioms capChips
#print axioms triples
#print axioms state
end Select608
