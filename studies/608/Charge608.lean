import Select608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Charge608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608 Mask608 Moment608 Select608 Cone608
def trial (b₀ : Bool) (k : Int) (h : Mask) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  test b₀ k (amount h G z z' i x) (rest h G z z' i x) (inter h (u G z z' i x))
    (outer h (u G z z' i x)) (mass 2 G z z' i x)
def value (b₀ : Bool) (k : Int) (h : Mask) (v : I → Int) :=
  test b₀ k (Mask608.inside h v) (outside h v) (inter h v)
    (outer h v) (2*Transfer606.headCount 2 v)
variable {i : I} {h : Mask} {k : Int} {b₀ : Bool}
theorem cashValue (s : Plan (cell G z z' i) h k b₀) (x : V) :
    power G z z' i x=cash k (inter h (u G z z' i x)) (outer h (u G z z' i x)) (mass 2 G z z' i x) := by
  have a := triples s (u G z z' i x)
  change mass 3 G z z' i x=_ at a
  unfold power cash;rw [Mask608.splitFac,a];unfold raw;split <;> omega
variable (p : Duo G z z')
include p
theorem tall (s : Plan (cell G z z' i) h k b₀) (x : V) (f : b₀=true) :
    rest h G z z' i x≤1 := by
  obtain ⟨j,e,d⟩ := s.tall f
  have g := (summary p i x).2
  have a (y : I) : 0≤pick h (u G z z' i x) y := by unfold pick;split;exact g y;decide
  have v := FromRim.bounds _ a j
  have q : pick h (u G z z' i x) j=u G z z' i x j := if_pos d
  rw [q] at v;change u G z z' i x j≤amount h G z z' i x at v
  have := Unit605.firstCap p i j e x;have := agree p i h x;omega
theorem allowed (s : Plan (cell G z z' i) h k b₀) (x : V) :
    State k (amount h G z z' i x) (rest h G z z' i x) (inter h (u G z z' i x))
      (outer h (u G z z' i x)) (mass 2 G z z' i x) :=
  state s _ (summary p i x).2
theorem mixedCost (s : Plan (cell G z z' i) h k b₀) (x : V) (a : P z i x=0) :
    trial b₀ k h G z z' i x≤row G z z' i x := by
  rw [normal p i x a,←agree p i h,cashValue s];exact Cone608.mixed (allowed p s x) _
theorem pureCost (s : Plan (cell G z z' i) h k b₀) (x : V) (a : P z i x=1) (c : B z' x=0) :
    trial b₀ k h G z z' i x≤row G z z' i x := by
  rw [pure p i x a c,cashValue s]
  exact monochrome (allowed p s x) ((agree p i h x).trans (Unit605.blockCount p i x a).1) (tall p s x)
theorem sameCost (s : Plan (cell G z z' i) h k b₀) (x : V) (a : P z i x=1) (c : B z' x=1) :
    trial b₀ k h G z z' i x≤row G z z' i x := by
  obtain ⟨y,d⟩ := same p i x a c
  rw [y];apply Cone608.common (allowed p s x) ((agree p i h x).trans (Unit605.blockCount p i x a).1)
  · rw [Mask608.splitFac];exact d
  exact simultaneous p i x a c
theorem pointwise (s : Plan (cell G z z' i) h k b₀) (x : V) :
    trial b₀ k h G z z' i x≤row G z z' i x := by
  rcases blk z i x with a|⟨a,_⟩
  · exact mixedCost p s x a
  rcases bBit z' x with c|c
  · exact pureCost p s x a c
  exact sameCost p s x a c
theorem summed (i : I) (b₀ : Bool) (k : Int) (h : Mask) :
    S G.vs (trial b₀ k h G z z' i)=20*value b₀ k h (cell G z z' i) := by
  unfold trial value Cone608.test
  by_cases e : k=0
  · simp only [if_pos e,add,sub,scale,Moment608.cross p,Moment608.second p,Moment608.external p,Moment608.double p]
    cases b₀ <;> simp <;> omega
  simp only [if_neg e,add,sub,scale,Moment608.first p,Moment608.cross p,Moment608.second p,
    Moment608.internal p,Moment608.external p,Moment608.double p]
  by_cases c : k=1
  · rw [if_pos c,if_pos c];omega
  rw [if_neg c,if_neg c];split <;> omega
theorem lower (s : Plan (cell G z z' i) h k b₀) :
    20*value b₀ k h (cell G z z' i)≤cost G z z' i := by
  have a := mono G.vs (pointwise p s);rw [summed p] at a;exact a
theorem thousand (i : I) (e : Split (cell G z z' i)) : 1000≤cost G z z' i := by
  obtain ⟨h,k,b,s⟩ := existsPlan _ e (rowSum p i)
  have a := lower p s;have d : 50≤value b k h (cell G z z' i) := s.result;omega
theorem all (q : ∀ i, Split (cell G z z' i)) : 5000≤five (cost G z z') := by
  have := sum5 (fun _ => (1000:Int)) _ (fun i => thousand p i (q i));simp only [five] at this ⊢;omega
theorem dense (q : ∀ i, Split (cell G z z' i)) : M G z+M G z'≤1016 := by
  have := Charge608.all p q
  have := Charge608.all (Q604.reverse p) (Profile606.oppSplit q)
  have := budget p;omega

#print axioms cashValue
#print axioms tall
#print axioms allowed
#print axioms mixedCost
#print axioms pureCost
#print axioms sameCost
#print axioms pointwise
#print axioms summed
#print axioms lower
#print axioms thousand
#print axioms all
#print axioms dense
end Charge608
