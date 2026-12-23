import Frame609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Moments609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609
variable (d : Frame G z z')
theorem big : S G.vs (fun t => X d t+Y d t)=5400 := by
  unfold X Y;rw [add,cellMean d.pair,cellMean d.pair,d.box.A,d.box.D];decide
theorem small : S G.vs (fun t => L d t+N d t)=540 := by
  unfold L N;rw [add,cellMean d.pair,cellMean d.pair,d.box.B,d.box.C];decide
theorem xx : S G.vs (fun t => fac (X d t))=1800 := by
  unfold X;rw [Hinge607.inner d.pair,d.box.A];decide
theorem yy : S G.vs (fun t => fac (Y d t))=1800 := by
  unfold Y;rw [Hinge607.inner d.pair,d.box.D];decide
theorem xy : S G.vs (fun t => X d t * Y d t)=2000 := by
  unfold X Y;rw [twoCells d.pair _ _ _ _ d.box.row,d.box.A,d.box.D];decide
theorem rowMix {i k j l : I} (p : Duo G z z') (b : Box G z z' i k j l 10) :
    S G.vs (fun t => u G z z' i t j*u G z z' i t l)=200 := by
  have w := products p i j
  change S G.vs (fun t => u G z z' i t j*(r G z i t-u G z z' i t j))=20*(_*_) at w
  simp only [close p b,b.A,show ∀ a b : Int, a+b-a=b from fun a b => by omega] at w
  exact w
theorem rs : S G.vs (fun t => (X d t+Y d t)*(L d t+N d t))=800 := by
  unfold X Y L N
  simp only [Int.add_mul,Int.mul_add,add,rowMix d.pair d.box,rowMix d.pair d.box.rotate]
  have a := twoCells d.pair d.i d.k d.j d.j d.box.row
  have b := twoCells d.pair d.k d.i d.l d.l (Ne.symm d.box.row)
  rw [d.box.A,d.box.C] at a;rw [d.box.D,d.box.B] at b
  rw [a,b];decide
theorem bs : S G.vs (fun t => B0 d t*(L d t+N d t))=440 := by
  have h := d.order.2.2.1
  unfold B0 L N
  simp only [Int.mul_add,add,mixedPair d.pair d.b d.i d.l h.1,
    mixedPair d.pair d.b d.k d.j h.2,d.box.B,d.box.C]
  decide
theorem color (H : LocalData G z) (i : I) :
    S G.vs (fun t => fac (r G z i t))=2200 :=
  Moment608.quad H (stableColor H i) 11 (build H |>.rim i)
theorem commonMoments :
    S G.vs (fun t => fac (A0 d t)+fac (B0 d t)+fac (C0 d t))=6600 := by
  unfold A0 B0 C0;rw [add,add,color d.pair.H,color d.pair.H,color d.pair.H];decide
theorem totalJ : S G.vs (J0 d)=20*(3*(1100-M G z-M G z')-284-4*loss3 d) := by
  have a := totalG d;unfold G0 at a
  have b := totalCommon d;unfold commonF at b
  unfold J0 slack
  rw [sub,sub,add,add,add,add,sub,scale,scale,scale,scale,scale,scale]
  rw [a,b,big,small,xx,yy,xy,rs];omega
theorem totalQ : S G.vs (Q0 d)=60*(1000-M G z-M G z')+280*delta G z d.b := by
  have a := totalG d;unfold G0 at a
  have v : S G.vs (fun t => fac (B0 d t))=2200 := color d.pair.H d.b
  have h : S G.vs (B0 d)=2970 := rimMass d.pair.H d.b
  have w : S G.vs (fun t => pct (B0 d t))=110-delta G z d.b := pureSum d.pair.H d.b
  unfold Q0 correct
  rw [sub,sub,add,sub,add,sub,sub,sub,add,scale,scale,scale,scale,scale,scale,scale,scale,scale,scale]
  rw [a,farMass d.pair.H,add,xx,yy,rs,small,bs,h,v,commonMoments,w];omega

-- print checks
#print axioms big
#print axioms small
#print axioms xx
#print axioms yy
#print axioms xy
#print axioms rowMix
#print axioms rs
#print axioms bs
#print axioms color
#print axioms commonMoments
#print axioms totalJ
#print axioms totalQ
end Moments609
