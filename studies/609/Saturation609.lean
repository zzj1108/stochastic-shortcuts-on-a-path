import Defect609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Saturation609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609 Moments609 Exchange609 Endpoint609 Budget609
variable (d : Frame G z z')
def shared (t : V) := L d t*N d t
def jointT (t : V) := B0 d t*shared d t
theorem twenty : S G.vs (shared d)=20 := by
  unfold shared L N
  rw [twoCells d.pair _ _ _ _ d.box.row,d.box.B,d.box.C];decide
theorem tightQ (s : M G z+M G z'=1000) (b : delta G z d.b=0) (t : V) : Q0 d t=0 := by
  have h (x : V) : 0≤Q0 d x := (values d x).2.1 (saturated d.pair.H d.b b x)
  exact vanish G.vs _ h (by rw [totalQ,b];omega) t (G.all t)
theorem localCount (s : M G z+M G z'=1000) (b : delta G z d.b=0) (t : V) :
    flips d t+2*shared d t=L d t+N d t-B0 d t*(L d t+N d t)+2*jointT d t ∧
    0≤jointT d t ∧ jointT d t≤shared d t :=
  (values d t).2.2.2.2.2 (saturated d.pair.H d.b b t) (tightQ d s b t)
theorem changeCount (s : M G z+M G z'=1000) (b : delta G z d.b=0) :
    S G.vs (difference z z')=60+2*S G.vs (jointT d) ∧
    0≤S G.vs (jointT d) ∧ S G.vs (jointT d)≤20 := by
  have h := localCount d s b
  have r := congrArg (S G.vs) (funext (fun t => (h t).1))
  rw [add,scale,twenty,add,sub,small,bs,scale] at r
  have a := pos G.vs _ (fun t => (h t).2.1)
  have c := mono G.vs (fun t => (h t).2.2)
  rw [twenty] at c;rw [funext (switches d)];omega
include d in
theorem interval (s : M G z+M G z'=1000) :
    ∃ t : Int, 0≤t ∧ t≤20 ∧ S G.vs (difference z z')=60+2*t := by
  have pick (f : Frame G z z') (b : delta G z f.b=0) :
      ∃ t : Int, 0≤t ∧ t≤20 ∧ S G.vs (difference z z')=60+2*t :=
    ⟨_,(changeCount f s b).2.1,(changeCount f s b).2.2,(changeCount f s b).1⟩
  rcases (profile d (by omega)).1 with h|h|h
  · exact pick d h.2
  · exact pick (nextF d) h.2
  exact pick d h.1
theorem accounts (s : M G z+M G z'=1000) :
    ∃ t : Int, 0≤t ∧ t≤20-5*loss3 d ∧ S G.vs (difference z z')=60+2*t ∧
      S G.vs (both z z')=470-t ∧ S G.vs (either z z')=530+t ∧
      S G.vs (E0 d)=80-20*loss3 d-4*t := by
  obtain ⟨t,a,b,c⟩ := interval d s
  have h := conservation d;rw [←funext (switches d)] at h
  have := sizes G z z';have := nonnegative d
  exact ⟨t,by omega⟩
theorem four (s : M G z+M G z'=1000) (b : loss3 d=4) :
    S G.vs (difference z z')=60 ∧ S G.vs (E0 d)=0 ∧ number d 4=0 ∧ number d 3=0 := by
  obtain ⟨_,w⟩ := accounts d s
  have := globalBill d;have := numberNN d 4;have := numberNN d 3;omega
theorem three (s : M G z+M G z'=1000) (b : loss3 d=3) :
    S G.vs (difference z z')≤70 ∧ S G.vs (E0 d)≤20 := by
  obtain ⟨_,w⟩ := accounts d s;omega

-- print checks
#print axioms twenty
#print axioms tightQ
#print axioms localCount
#print axioms changeCount
#print axioms interval
#print axioms accounts
#print axioms four
#print axioms three
end Saturation609
