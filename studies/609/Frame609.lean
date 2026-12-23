import Order609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Frame609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609
structure Frame (G : Graph V) (z z' : V → Zone) where
  pair : Duo G z z'
  two : Row604.active G z z'=2
  i : I
  k : I
  j : I
  l : I
  a : I
  b : I
  c : I
  box : Box G z z' i k j l 10
  order : Five i k a b c
variable (d : Frame G z z')
def nextF : Frame G z z' := {d with a:=d.b,b:=d.c,c:=d.a,order:=cycle d.order}
def X (t : V) := u G z z' d.i t d.j
def Y (t : V) := u G z z' d.k t d.l
def L (t : V) := u G z z' d.i t d.l
def N (t : V) := u G z z' d.k t d.j
def A0 := r G z d.a
def B0 := r G z d.b
def C0 := r G z d.c
def loss3 := delta G z d.a+delta G z d.b+delta G z d.c
def commonF (t : V) := common (A0 d t) (B0 d t) (C0 d t)
def G0 (t : V) := bill (X d t) (Y d t) (L d t) (N d t) (A0 d t) (B0 d t) (C0 d t)
def J0 (t : V) := slack (X d t) (Y d t) (L d t) (N d t) (A0 d t) (B0 d t) (C0 d t)
def Q0 (t : V) := correct (X d t) (Y d t) (L d t) (N d t) (A0 d t) (B0 d t) (C0 d t) (F z t)
def E0 (t : V) := rest (X d t) (Y d t) (L d t) (N d t)
def flips (t : V) := flipCount (X d t) (Y d t) (L d t) (N d t)
def keeps (t : V) := pct (X d t)+pct (Y d t)
theorem turn : loss3 (nextF d)=loss3 d := by unfold loss3 nextF;dsimp only;omega
theorem rows (t : V) : r G z d.i t=X d t+L d t ∧ r G z d.k t=Y d t+N d t :=
  ⟨close d.pair d.box t,close d.pair d.box.rotate t⟩
theorem cols (t : V) : r G z' d.j t=X d t+N d t ∧ r G z' d.l t=Y d t+L d t := by
  rw [close (Q604.reverse d.pair) d.box.rev,close (Q604.reverse d.pair) d.box.rev.rotate]
  simp only [X,Y,N,L,transfer d.pair,and_self]
theorem inputs (t : V) :
    X d t+Y d t+L d t+N d t+A0 d t+B0 d t+C0 d t=5*F z t := by
  have h := positions d.pair.H t
  rw [reorder d.order] at h
  rw [(rows d t).1,(rows d t).2] at h
  unfold A0 B0 C0;omega
theorem values (t : V) :
    claim (X d t) (Y d t) (L d t) (N d t) (A0 d t) (B0 d t) (C0 d t) (F z t) :=
  localBound _ _ _ _ _ _ _ _ (cellBounds d.pair d.i d.j t).1 (cellBounds d.pair d.k d.l t).1
    (cellBounds d.pair d.i d.l t).1 (cellBounds d.pair d.k d.j t).1
    (rangeR d.pair d.a t).1 (rangeR d.pair d.b t).1 (rangeR d.pair d.c t).1
    (unitCap d.pair d.i d.l d.box.B t) (unitCap d.pair d.k d.j d.box.C t)
    (inputs d t) (fBit z t)
include d in
theorem mirror {i j : I} (eq : W z i=W z' j) : r G z i=r G z' j := by
  unfold r freq;rw [farEq d.pair,eq]
theorem expand (t : V) (f : Int → Int) :
    five (fun i => f (r G z i t))+five (fun j => f (r G z' j t))=
    f (X d t+L d t)+f (Y d t+N d t)+f (X d t+N d t)+f (Y d t+L d t)+
    2*(f (A0 d t)+f (B0 d t)+f (C0 d t)) := by
  obtain ⟨a,b,c,o,h,u,v⟩ := align d.pair d.order d.two d.box
  rw [reorder d.order,reorder o]
  rw [(rows d t).1,(rows d t).2,(cols d t).1,(cols d t).2,←mirror d h,←mirror d u,←mirror d v]
  unfold A0 B0 C0;omega
theorem totalG : S G.vs (G0 d)=20*(1100-M G z-M G z') := by
  have e (t : V) : G0 d t=five (fun i => rep G z i t)+five (fun j => rep G z' j t) := by
    have h := expand d t Local609.fee
    simp only [feeEq d.pair.H,feeEq d.pair.J] at h
    exact h.symm
  rw [funext e,add,sumRep d.pair.H,sumRep d.pair.J];omega
theorem totalCommon : S G.vs (commonF d)=20*loss3 d := by
  unfold commonF common A0 B0 C0 loss3
  rw [add,add,feeSum d.pair.H,feeSum d.pair.H,feeSum d.pair.H];omega

-- print checks
#print axioms turn
#print axioms rows
#print axioms cols
#print axioms inputs
#print axioms values
#print axioms mirror
#print axioms expand
#print axioms totalG
#print axioms totalCommon
end Frame609
