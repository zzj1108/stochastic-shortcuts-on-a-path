import P607
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Ledger608
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Transfer606 (mirror headCount)
def rate (a : Int) : Int := if a=3 then 15 else if a=2 then 5 else 6
def flow (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  (2*P z i x-1)*(rate (cell G z z' i j)*w G z z' i j x)
def pull (G : Graph V) (z z' : V → Zone) (i j : I) := S G.vs (flow G z z' i j)
def row (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  6*rep G z i x+five (fun j => flow G z z' i j x)
def cost (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (row G z z' i)
theorem rateRange (m : Int) : 0≤rate m ∧ rate m≤15 := by
  unfold rate;split <;> repeat' first | split | decide
theorem account (G : Graph V) (z z' : V → Zone) (i : I) :
    cost G z z' i=6*S G.vs (rep G z i)+five (pull G z z' i) := by
  unfold cost row;simp only [pull,five,add,scale]
theorem total (H : LocalData G z) (z' : V → Zone) :
    five (cost G z z')=120*(550-M G z)+five (fun i => five (pull G z z' i)) := by
  have a := sumRep H;rw [sumFive] at a
  simp only [account,five] at a ⊢;omega
variable (p : Duo G z z')
include p
theorem cancel (i j : I) (x : V) :
    flow G z z' i j x+flow G z' z j i x≤0 := by
  unfold flow
  rw [←swapCell G z z' i j,←mirror p]
  have a := Int.mul_nonneg (rateRange (cell G z z' i j)).1 (wNN p i j x)
  rcases blk z i x with h|⟨h,_⟩ <;> rcases blk z' j x with k|⟨k,_⟩ <;> rw [h,k]
  · omega
  · omega
  · omega
  have y : w G z z' i j x=0 := by
    unfold Price604.w;rw [Unit605.common p i j x h k,h,k];decide
  rw [y,Int.mul_zero];omega
theorem pair (i j : I) :
    pull G z z' i j+pull G z' z j i≤0 := by
  have a := mono G.vs (cancel p i j);rw [add,fixed,Int.mul_zero] at a;exact a
theorem noGain :
    five (fun i => five (pull G z z' i))+five (fun j => five (pull G z' z j))≤0 := by
  have a (i : I) : five (pull G z z' i)+five (fun j => pull G z' z j i)≤0 := by
    have y := sum5 _ _ (pair p i);simp only [five] at y ⊢;omega
  rw [←sumSwap (pull G z' z)]
  have t := sum5 _ _ a
  simp only [five] at t ⊢;omega

theorem budget : five (cost G z z')+five (cost G z' z)≤120*(1100-M G z-M G z') := by
  have := noGain p;rw [total p.H,total p.J];omega
def raw (G : Graph V) (z z' : V → Zone) (i : I) (x : V) (j : I) :=
  fac (u G z z' i x j)
def mass (n : Int) (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  five (fun j => if cell G z z' i j=n then raw G z z' i x j else 0)
def power (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  6*five (raw G z z' i x)+9*mass 3 G z z' i x-mass 2 G z z' i x
omit p in
theorem fuel (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :
    power G z z' i x=five (fun j => rate (cell G z z' i j)*raw G z z' i x j) := by
  have h (a u : Int) : rate a*u=6*u+9*(if a=3 then u else 0)-(if a=2 then u else 0) := by
    unfold rate;split <;> repeat' first | omega | split
  simp only [power,mass,h,five];omega
theorem normal (i : I) (x : V) (g : P z i x=0) :
    row G z z' i x=6*fac (r G z i x)-power G z z' i x := by
  rw [fuel,(colorRange p.H i x g).2.2]
  simp only [row,five,flow,Price604.w,raw,g,Int.mul_zero,Int.zero_mul,Int.sub_zero];omega
theorem pure (i : I) (x : V) (g : P z i x=1) (v : B z' x=0) :
    row G z z' i x=power G z z' i x := by
  have a (j : I) : P z' j x=0 := by
    have b := FromRim.bounds (fun k => P z' k x) (fun k => by
      dsimp only;rcases blk z' k x with y|⟨y,_⟩ <;> omega) j
    change P z' j x≤B z' x at b
    rcases blk z' j x with y|⟨y,_⟩ <;> omega
  rw [fuel];unfold row;rw [(Unit605.blockCount p i x g).2]
  simp only [five,flow,Price604.w,raw,g,a,Int.mul_zero,Int.sub_zero];omega
theorem same (i : I) (x : V) (g : P z i x=1) (v : B z' x=1) :
    row G z z' i x=0 ∧ five (raw G z z' i x)=20 := by
  have a := link (G:=G) (z:=z) (z':=z') i x
  rw [(Unit605.blockCount p i x g).1,g,v] at a
  have := Transfer606.sepNN p i x;have := (penalty p i x).1
  have e : errorSum G z z' i x=0 := by unfold fac at a;omega
  have y (j : I) : w G z z' i j x=0 := by
    have h := FromRim.bounds (fun k => w G z z' i k x) (fun k => wNN p i k x) j
    change w G z z' i j x≤errorSum G z z' i x at h
    have := wNN p i j x;omega
  constructor
  · unfold row;rw [(Unit605.blockCount p i x g).2];simp [five,flow,y]
  have t : sep G z z' i x=0 := by unfold fac at a;omega
  unfold sep quad at t
  rw [(Unit605.blockCount p i x g).1] at t;unfold raw
  have : fac 5=20 := by decide
  omega

#print axioms rateRange
#print axioms account
#print axioms total
#print axioms cancel
#print axioms pair
#print axioms noGain
#print axioms budget
#print axioms fuel
#print axioms normal
#print axioms pure
#print axioms same
end Ledger608
