import Local609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Pair609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
theorem united (h : Stable G z a) (k : Stable G z b)
    (d : ∀ x, a x=0 ∨ b x=0) : Stable G z (fun x => a x+b x) := by
  refine ⟨?_,?_,?_⟩
  · intro x;have := h.1 x;have := k.1 x;have := d x;dsimp only;omega
  · intro x;have := h.2.1 x;have := k.2.1 x;have := d x;dsimp only;omega
  intro x t;rw [plusA,h.2.2 x t,k.2.2 x t];dsimp only;omega
theorem linear (H : LocalData G z) (h : Stable G z a) {m : Int} (e : S G.vs a=5*m) :
    S G.vs (freq G z a)=270*m := by
  obtain ⟨n,l,t⟩ := valency H h
  rw [show n=m by omega] at t
  exact (stableMoments H h _ e t).1
theorem pair (H : LocalData G z) (h : Stable G z a) (k : Stable G z b)
    (d : ∀ x, a x=0 ∨ b x=0) {m n : Int} (e : S G.vs a=5*m) (f : S G.vs b=5*n) :
    S G.vs (fun x => freq G z a x*freq G z b x)=20*(m*n) := by
  have v := Moment608.quad H (united h k d) (m+n) (by rw [add,e,f];omega)
  have eq (x : V) : freq G z (fun x => a x+b x) x=freq G z a x+freq G z b x := by
    unfold freq;rw [plusA,Int.mul_add]
  simp only [eq,addFac,add,scale,Moment608.quad H h m e,Moment608.quad H k n f] at v
  omega
theorem positions (H : LocalData G z) (x : V) :
    five (fun i => r G z i x)=5*F z x := by
  have e : five (fun i => r G z i x)=F z x*five (fun i => A G (W z i) x) := by
    simp only [five,r,freq,Int.mul_add]
  rw [e,FromRim.total H,coreRule H]
  rcases fBit z x with a|a
  · rw [a];simp
  have b : C z x=0 := by
    unfold F at a;rw [evalB] at a;cases h : z x <;> simp [C,Q,ind,h] at a ⊢
  have c : R z x=0 := by
    unfold F at a;rw [evalB] at a;rw [evalR];cases h : z x <;> simp [Q,ind,h] at a ⊢
  rw [a,b,c];decide
theorem rimMass (H : LocalData G z) (i : I) :
    S G.vs (r G z i)=2970 := linear H (stableColor H i) (m:=11) (build H |>.rim i)
theorem farMass (H : LocalData G z) : S G.vs (F z)=2970 := by
  have y := congrArg (S G.vs) (funext (positions H))
  simp only [five,add,rimMass H,scale] at y;omega
theorem feeEq (H : LocalData G z) (i : I) (x : V) :
    Local609.fee (r G z i x)=rep G z i x :=
  (rangeR (show Duo G z z from ⟨H,H,rfl⟩) i x).2.2.symm
theorem pureEq (H : LocalData G z) (i : I) (x : V) :
    pct (r G z i x)=P z i x := by
  rcases blk z i x with h|⟨h,_⟩
  · obtain ⟨_,u,_⟩ := colorRange H i x h
    rw [h];unfold pct;split <;> omega
  have a := (Unit605.blockCount (show Duo G z z from ⟨H,H,rfl⟩) i x h).1
  rw [h,a];decide
theorem pureSum (H : LocalData G z) (i : I) :
    S G.vs (fun x => pct (r G z i x))=110-delta G z i := by
  simp only [pureEq H,delta];change S G.vs (P z i)=_;omega
theorem feeSum (H : LocalData G z) (i : I) :
    S G.vs (fun x => Local609.fee (r G z i x))=20*delta G z i := by
  simp only [feeEq H];exact repeats (build H) i
theorem saturated (H : LocalData G z) (i : I) (t : delta G z i=0) (x : V) :
    r G z i x=0 ∨ r G z i x=1 ∨ r G z i x=5 := by
  have y := feeSum H i
  rw [t,Int.mul_zero] at y
  have q (v : V) : 0≤Local609.fee (r G z i v) := by
    unfold Local609.fee;split;exact Int.le_refl 0;exact posFac _
  have e := vanish G.vs _ q y x (G.all x)
  unfold Local609.fee fac at e
  split at e
  · omega
  have := Int.mul_eq_zero.mp e;omega
variable (p : Duo G z z')
include p
theorem cellMean (i j : I) :
    S G.vs (fun x => u G z z' i x j)=270*cell G z z' i j :=
  linear p.H (stablePart p i j) (totalPart p i j)
theorem mixedPair (i k j : I) (h : i≠k) :
    S G.vs (fun x => r G z i x*u G z z' k x j)=20*(11*cell G z z' k j) := by
  apply pair p.H (stableColor p.H i) (stablePart p k j) _ ((build p.H).rim i) (totalPart p k j)
  intro x;rcases Tensor602.disjoint z i k h x with t|t
  · exact Or.inl t
  exact Or.inr (by simp [part,meet,t])
theorem twoCells (i k j l : I) (h : i≠k) :
    S G.vs (fun x => u G z z' i x j*u G z z' k x l)=20*(cell G z z' i j*cell G z z' k l) := by
  apply pair p.H (stablePart p i j) (stablePart p k l) _ (totalPart p i j) (totalPart p k l)
  intro x;rcases Tensor602.disjoint z i k h x with t|t <;> simp [part,meet,t]

-- print checks
#print axioms united
#print axioms linear
#print axioms pair
#print axioms positions
#print axioms rimMass
#print axioms farMass
#print axioms feeEq
#print axioms pureEq
#print axioms pureSum
#print axioms feeSum
#print axioms saturated
#print axioms cellMean
#print axioms mixedPair
#print axioms twoCells
end Pair609
