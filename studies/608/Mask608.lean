import Ledger608
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Mask608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Ledger608
abbrev Mask := I → Bool
def pick (h : Mask) (v : I → Int) (j : I) := if h j then v j else 0
def drop (h : Mask) (v : I → Int) (j : I) := if h j then 0 else v j
def nr (h : Mask) := five (pick h (fun _ => 1))
def inside (h : Mask) (v : I → Int) := five (pick h v)
def outside (h : Mask) (v : I → Int) := five (drop h v)
def inter (h : Mask) (v : I → Int) := inside h (fun j => fac (v j))
def outer (h : Mask) (v : I → Int) := outside h (fun j => fac (v j))
theorem splitSum (h : Mask) (v : I → Int) : inside h v+outside h v=five v := by
  have a (j : I) : pick h v j+drop h v j=v j := by unfold pick drop;split <;> omega
  have := a 0;have := a 1;have := a 2;have := a 3;have := a 4
  simp only [inside,outside,five];omega
theorem splitFac (h : Mask) (v : I → Int) :
    inter h v+outer h v=five (fun j => fac (v j)) := splitSum _ _
theorem selected (h : Mask) (v : I → Int) (g : ∀ j,0≤v j) :
    0≤inside h v ∧ 0≤outside h v := by
  constructor
  · apply gap5 _ 0;intro j;unfold pick;split
    · exact g j
    decide
  apply gap5 _ 0;intro j;unfold drop;split
  · decide
  exact g j
theorem bounds (h : Mask) (v : I → Int) (g : ∀ j,0≤v j) :
    0≤inter h v ∧ inter h v≤fac (inside h v) ∧ 0≤outer h v ∧ outer h v≤fac (outside h v) := by
  have c := selected h (fun j => fac (v j)) (fun _ => posFac _)
  refine ⟨c.1,?_,c.2,?_⟩
  · have p (j : I) : 0≤pick h v j := by unfold pick;split;exact g j;decide
    have y (j : I) : fac (pick h v j)=pick h (fun j => fac (v j)) j := by
      unfold pick;split;rfl;decide
    have := fiveFac _ p;simp only [y] at this;exact this
  have p (j : I) : 0≤drop h v j := by unfold drop;split;decide;exact g j
  have y (j : I) : fac (drop h v j)=drop h (fun j => fac (v j)) j := by
    unfold drop;split;decide;rfl
  have := fiveFac _ p;simp only [y] at this;exact this
theorem convex (h : Mask) (v : I → Int) : 2*(inside h v-nr h)≤inter h v := by
  have a (j : I) : 2*(pick h v j-pick h (fun _ => 1) j)≤pick h (fun j => fac (v j)) j := by
    unfold pick;split
    · have k := posFac (v j-1)
      simp only [fac,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at k ⊢;omega
    decide
  have := sum5 _ _ a;simp only [inter,inside,nr,five] at *;omega
def setOfMask (h : Mask) (z z' : V → Zone) (i : I) (x : V) :=
  inside h (fun j => part z z' i j x)
def amount (h : Mask) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  inside h (u G z z' i x)
variable (p : Duo G z z')
include p
theorem partition (i : I) (y : V) : five (fun j => part z z' i j y)=W z i y := by
  simp only [five,part,meet,←Int.mul_add]
  change W z i y*R z' y=_
  rw [←sameRim p];rcases rim z i y with a|⟨a,b⟩ <;> simp_all
theorem subset (i : I) (h : Mask) (x : V) : 0≤setOfMask h z z' i x ∧ setOfMask h z z' i x≤W z i x := by
  have y := selected h (fun j => part z z' i j x) (fun j => by have := (Free604.stablePart p i j).1 x;dsimp only;omega)
  have e := splitSum h (fun j => part z z' i j x);rw [partition p] at e
  unfold setOfMask;omega
theorem stable (i : I) (h : Mask) : Stable G z (setOfMask h z z' i) := by
  refine ⟨?_,?_,?_⟩
  · intro x;have := subset p i h x;have := (stableColor p.H i).1 x;omega
  · intro x;exact Int.le_trans (subset p i h x).2 ((stableColor p.H i).2.1 x)
  intro x y
  have a (j : I) : A G (fun t => pick h (fun l => part z z' i l t) j) x=
      2*pick h (fun l => part z z' i l x) j := by
    unfold pick;cases q : h j
    · simp [A,fixed]
    simp only [↓reduceIte];exact (Free604.stablePart p i j).2.2 x y
  unfold setOfMask inside five;simp only [plusA,a,Int.mul_add]
theorem size (i : I) (h : Mask) :
    S G.vs (setOfMask h z z' i)=5*inside h (cell G z z' i) := by
  have a (j : I) : S G.vs (fun t => pick h (fun l => part z z' i l t) j)=
      5*pick h (cell G z z' i) j := by
    unfold pick;cases q : h j
    · simp [fixed]
    simp only [↓reduceIte];exact totalPart p i j
  unfold setOfMask inside five;simp only [add,a,Int.mul_add]
omit p in
theorem action (G : Graph V) (z z' : V → Zone) (i : I) (h : Mask) :
    freq G z (setOfMask h z z' i)=amount h G z z' i := by
  funext x
  have a (j : I) : F z x*A G (fun t => pick h (fun l => part z z' i l t) j) x=
      pick h (u G z z' i x) j := by
    unfold pick;cases q : h j
    · simp [A,fixed]
    simp only [↓reduceIte];rfl
  unfold setOfMask amount inside five freq;simp only [plusA,Int.mul_add,a]

#print axioms splitSum
#print axioms splitFac
#print axioms selected
#print axioms bounds
#print axioms convex
#print axioms partition
#print axioms subset
#print axioms stable
#print axioms size
#print axioms action
end Mask608
