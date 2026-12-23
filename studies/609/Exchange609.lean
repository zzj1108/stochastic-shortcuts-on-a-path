import Moments609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Exchange609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609 Moments609
variable (d : Frame G z z')
theorem nonnegative : 0≤S G.vs (E0 d) :=
  pos _ _ (fun t => (values d t).1.1)
theorem pressure : 3*S G.vs (E0 d)≤20*(3*(1100-M G z-M G z')-284-4*loss3 d) := by
  have h : ∀ t, 3*E0 d t≤J0 d t := fun t => (values d t).1.2
  have a := mono G.vs h;rw [scale,totalJ] at a;exact a
theorem lower : 284+4*loss3 d≤3*(1100-M G z-M G z') := by
  have := pressure d;have := nonnegative d;omega
theorem commonZero (e : delta G z d.b=0) :
    M G z+M G z'≤1000 := by
  have h (t : V) : 0≤Q0 d t := (values d t).2.1 (saturated d.pair.H d.b e t)
  have := pos G.vs _ h;rw [totalQ,e] at this;omega
include d
theorem restrict (s : 1001≤M G z+M G z') : 1≤delta G z d.b := by
  have := Study574.nonneg (build d.pair.H) d.b
  have := commonZero d;omega
theorem allPositive (s : 1001≤M G z+M G z') :
    1≤delta G z d.a ∧ 1≤delta G z d.b ∧ 1≤delta G z d.c :=
  ⟨restrict (nextF (nextF d)) s,restrict d s,restrict (nextF d) s⟩
theorem edge (s : 1001≤M G z+M G z') :
    M G z+M G z'=1001 ∧ delta G z d.a=1 ∧ delta G z d.b=1 ∧ delta G z d.c=1 := by
  have := allPositive d s;have g := lower d;unfold loss3 at g;omega
theorem pairs :
    let a := delta G z d.a
    let b := delta G z d.b
    let c := delta G z d.c
    (a+b=0 ∨ 3≤a+b) ∧ (a+c=0 ∨ 3≤a+c) ∧ (b+c=0 ∨ 3≤b+c) := by
  obtain ⟨_,_,_,_,u,v,w⟩ := d.order
  have h := build d.pair.H
  exact ⟨gapPair h _ _ u,gapPair h _ _ v,gapPair h _ _ w⟩
theorem bound : M G z+M G z'≤1000 := by
  apply Classical.byContradiction;intro h
  have := edge d (by omega);have := (pairs d).1;omega
theorem low (s : 999≤M G z+M G z') : loss3 d≤4 := by
  have := lower d;omega
theorem profile (s : 999≤M G z+M G z') :
    (delta G z d.a=0 ∧ delta G z d.b=0 ∨ delta G z d.a=0 ∧ delta G z d.c=0 ∨
      delta G z d.b=0 ∧ delta G z d.c=0) ∧ (loss3 d=0 ∨ loss3 d=3 ∨ loss3 d=4) := by
  have h := build d.pair.H
  have := Study574.nonneg h d.a;have := Study574.nonneg h d.b;have := Study574.nonneg h d.c
  have u := pairs d;dsimp only at u;have g := low d s;unfold loss3 at g ⊢;omega
theorem intersection :
    20*S G.vs (keeps d)+12*S G.vs (flips d)+S G.vs (E0 d)=3600 := by
  have u (t : V) : fac (X d t)+fac (Y d t)=20*keeps d t+12*flips d t+E0 d t :=
    (values d t).2.2.1
  have := congrArg (S G.vs) (funext u)
  rw [add,xx,yy,add,add,scale,scale] at this;omega
omit d in
theorem labelSum (H : LocalData G z) :
    S G.vs (fun t => five (fun i => pct (r G z i t)))=M G z := by
  simp only [five,add,pureSum H,M,delta];omega
theorem combine :
    M G z+M G z'=2*(330-loss3 d+S G.vs (keeps d))+S G.vs (flips d) := by
  have h (t : V) :
      five (fun i => pct (r G z i t))+five (fun j => pct (r G z' j t))=
      2*keeps d t+flips d t+2*(pct (A0 d t)+pct (B0 d t)+pct (C0 d t)) := by
    rw [expand d t pct,(values d t).2.2.2.1];rfl
  have a := congrArg (S G.vs) (funext h)
  rw [add,labelSum d.pair.H,labelSum d.pair.J,add,add,scale,scale,add,add] at a
  unfold A0 B0 C0 at a
  rw [pureSum d.pair.H,pureSum d.pair.H,pureSum d.pair.H] at a
  unfold loss3;omega
theorem conservation :
    2*S G.vs (flips d)+S G.vs (E0 d)+20*loss3 d=10*(1020-M G z-M G z') := by
  have := combine d;have := intersection d;omega

-- print checks
#print axioms nonnegative
#print axioms pressure
#print axioms lower
#print axioms commonZero
#print axioms restrict
#print axioms allPositive
#print axioms edge
#print axioms pairs
#print axioms bound
#print axioms low
#print axioms profile
#print axioms intersection
#print axioms labelSum
#print axioms combine
#print axioms conservation
end Exchange609
