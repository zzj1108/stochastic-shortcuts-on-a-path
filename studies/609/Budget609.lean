import Endpoint609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Budget609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609 Exchange609 Endpoint609
variable (d : Frame G z z')
def number (i : Int) :=
  S G.vs (fun t => occurs i (A0 d t) (B0 d t) (C0 d t))
theorem numberNN (i : Int) : 0≤number d i := by
  apply pos;intro x;unfold occurs;split <;> decide
theorem localBill (t : V) :
    20*occurs 4 (A0 d t) (B0 d t) (C0 d t)+
    8*occurs 3 (A0 d t) (B0 d t) (C0 d t)+3*E0 d t≤J0 d t :=
  (values d t).2.2.2.2.1
theorem globalBill :
    20*number d 4+8*number d 3+3*S G.vs (E0 d)≤
    20*(3*(1100-M G z-M G z')-284-4*loss3 d) := by
  have h := mono G.vs (localBill d)
  rw [add,add,scale,scale,scale,Moments609.totalJ] at h
  exact h

-- print checks
#print axioms numberNN
#print axioms localBill
#print axioms globalBill
end Budget609
