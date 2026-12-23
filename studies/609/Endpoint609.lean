import Exchange609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Endpoint609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609 Exchange609
def difference (z z' : V → Zone) (t : V) : Int := if B z t=B z' t then 0 else 1
def both (z z' : V → Zone) (t : V) := B z t*B z' t
def either (z z' : V → Zone) (t : V) := B z t+B z' t-both z z' t
theorem mass (G : Graph V) (z : V → Zone) : S G.vs (B z)=M G z := by
  unfold B M five;rw [add,add,add,add]
omit [DecidableEq V] in
theorem bits (z z' : V → Zone) (t : V) :
    2*both z z' t+difference z z' t=B z t+B z' t ∧
    either z z' t=both z z' t+difference z z' t := by
  unfold both either difference both
  rcases bBit z t with a|a <;> rcases bBit z' t with b|b <;> rw [a,b] <;> decide
theorem sizes (G : Graph V) (z z' : V → Zone) :
    2*S G.vs (both z z')+S G.vs (difference z z')=M G z+M G z' ∧
    S G.vs (either z z')=S G.vs (both z z')+S G.vs (difference z z') := by
  have h := congrArg (S G.vs) (funext (fun x => (bits z z' x).1))
  have k := congrArg (S G.vs) (funext (fun x => (bits z z' x).2))
  rw [add,scale,add,mass,mass] at h
  rw [add] at k
  exact ⟨h,k⟩
variable (d : Frame G z z')
theorem decompose (t : V) :
    B z t+B z' t=2*keeps d t+flips d t+2*(P z d.a t+P z d.b t+P z d.c t) := by
  have e := expand d t pct
  rw [(values d t).2.2.2.1] at e
  simp only [A0,B0,C0,pureEq d.pair.H,pureEq d.pair.J] at e
  exact e
theorem switches (t : V) : difference z z' t=flips d t := by
  have := decompose d t
  have u : flips d t=0 ∨ flips d t=1 := by unfold flips flipCount;split <;> simp
  have := bBit z t;have := bBit z' t
  unfold difference;split <;> omega

-- print checks
#print axioms mass
#print axioms bits
#print axioms sizes
#print axioms decompose
#print axioms switches
end Endpoint609
