import Common601
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Anchor
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 FromRim

def cell (G : Graph V) (z z' : V → Zone) (i j : I) := width G z z' i j/5
def exc (G : Graph V) (z z' : V → Zone) (i j : I) :=
  let m := cell G z z' i j
  m*m-m-dot G (P z i) (P z' j)
def charge (G : Graph V) (z z' : V → Zone) (i : I) := five (exc G z z' i)
def spread (G : Graph V) (z z' : V → Zone) (i : I) :=
  five (fun j => cell G z z' i j*(11-cell G z z' i j))
def mass (G : Graph V) (z z' : V → Zone) (i j : I) :=
  dot G (P z i) (FromRim.residual G z' j)
def rep (G : Graph V) (z' : V → Zone) (j : I) (x : V) :=
  let b := FromRim.residual G z' j x
  b*(b-1)

structure Pair (G : Graph V) (z z' : V → Zone) : Prop where
  H : Painted G z
  J : LocalData G z'
  c : C z=C z'
variable (p : Pair G z z')
include p
theorem sameRim : R z=R z' := by
  funext x;have t := coreEq p.H x;rw [p.c,p.J.near] at t
  unfold R at t ⊢;omega
theorem farEq : F z=F z' := by
  funext x;have t := parts z x;rw [p.c,sameRim p] at t;have := parts z' x;omega
theorem st (j : I) : Stable G z (W z' j) := by
  unfold Stable;rw [sameRim p]
  refine ⟨indBit z' _,?_,?_⟩
  · intro y;have := rBit z' y;rcases rim z' j y with a|⟨a,u⟩ <;> omega
  intro x t;rw [(build p.J).rule]
  rw [evalR] at t;cases e : z' x <;> simp [C,ind,P,FromRim.residual,e] at t ⊢
theorem allCell (i j : I) :
    width G z z' i j=5*cell G z z' i j ∧
    0≤cell G z z' i j ∧ cell G z z' i j≤11 ∧
    ∀ x, traceC G z (meet (W z i) (W z' j)) x=cell G z z' i j*C z x := by
  have a := stableMeet (stableColor p.H i) (st p j) p.H
  obtain ⟨m,t,u⟩ := valency p.H a
  have k : width G z z' i j=5*m := t
  have w : cell G z z' i j=m := by unfold cell;omega
  have h : 0≤width G z z' i j := nonnegDot G (indBit z _) (indBit z' _)
  have f (x : V) : meet (W z i) (W z' j) x≤W z i x := by
    unfold meet
    rcases rim z i x with b|⟨b,_⟩ <;> rcases rim z' j x with c|⟨c,_⟩ <;> rw [b,c] <;> decide
  have d := mono G.vs f;rw [t,p.H.rim] at d
  rw [w];exact ⟨k,by omega,by omega,u⟩
theorem rowSum (i : I) : five (cell G z z' i)=11 := by
  have k := widthSum p.H (sameRim p) i
  simp only [five,fun j => (allCell p i j).1] at k ⊢;omega
theorem colSum (j : I) : five (fun i => cell G z z' i j)=11 := by
  have k (x : V) : R z x*W z' j x=W z' j x := by
    rw [sameRim p]
    rcases rim z' j x with a|⟨a,b⟩
    · rw [a,Int.mul_zero]
    · rw [b,Int.one_mul]
  have t := congrArg (S G.vs) (funext k)
  rw [(build p.J).rim] at t
  have b : five (fun i => width G z z' i j)=55 := by
    unfold R at t;simp only [five,width,dot,Int.add_mul,add] at t ⊢;exact t
  simp only [five,fun i => (allCell p i j).1] at b ⊢;omega
theorem incid (i j : I) :
    5*dot G (P z i) (P z' j)+mass G z z' i j=50*cell G z z' i j := by
  have a (x : V) : P z i x*A G (W z' j) x=5*(P z i x*P z' j x)+P z i x*FromRim.residual G z' j x := by
    by_cases k : z x=.block i
    · have f : F z' x=1 := by rw [←farEq p];unfold F;rw [evalB];simp [k,Q,ind]
      rw [(build p.J).rule]
      unfold F at f;rw [evalB] at f
      cases e : z' x <;> simp [P,W,C,ind,k,e,Q] at f ⊢
    · simp [P,ind,k]
  have q (x : V) : W z' j x*A G (P z i) x=10*(W z i x*W z' j x) := by
    by_cases k : z' x=.rim j
    · obtain ⟨l,h⟩ := S600.inRim (sameRim p).symm x j k
      rw [profile p.H l i x h]
      simp [W,ind,h,k];split <;> decide
    · simp [W,ind,k]
  have t := pairing G (P z i) (W z' j)
  have h := (allCell p i j).1
  unfold width dot at h
  unfold dot at t;unfold mass dot
  rw [funext a,funext q,add,scale,scale] at t;omega
theorem massEq (i j : I) :
    let m := cell G z z' i j
    mass G z z' i j=5*(m*(11-m)+exc G z z' i j) := by
  dsimp only [exc];have := incid p i j
  rw [Int.mul_sub,Int.mul_comm (cell G z z' i j) 11];omega


theorem collision (i j : I) (x : V) :
    let t := freq G z (meet (W z i) (W z' j)) x
    t*(t-1)=20*(P z i x*P z' j x)+P z i x*rep G z' j x := by
  dsimp only
  have v (y : V) : meet (W z i) (W z' j) y≤W z i y ∧ meet (W z i) (W z' j) y≤W z' j y ∧
      W z i y+W z' j y-R z y≤meet (W z i) (W z' j) y := by
    have a := stableColor p.H i;have b := st p j
    have := a.2.1 y;have := b.2.1 y;have := rBit z y
    unfold meet;rcases a.1 y with h|h <;> rcases b.1 y with k|k <;> rw [h,k] <;> omega
  have a := amono G (fun y => (v y).1) x
  have b := amono G (fun y => (v y).2.1) x
  have k := within _ _ _ (fun y => (v y).2.2) G x
  have h := stableMeet (stableColor p.H i) (st p j) p.H
  have n := nnA G (meet (W z i) (W z' j)) (fun y => by have := h.1 y;omega) x
  by_cases q : P z i x=1
  · have d : z x=.block i := by unfold P ind at q;split at q <;> simp_all
    have f : F z x=1 := by unfold F;rw [evalB];simp [d,Q,ind]
    rw [p.H.rule,rimEq p.H,evalR] at k
    simp only [C,Q,ind,W,P,d,if_true] at k
    simp at k
    simp only [W] at b
    have e : A G (meet (W z i) (W z' j)) x=A G (W z' j) x := by exact Int.le_antisymm b (by simp only [W];omega)
    unfold freq;rw [f,e,q,(build p.J).rule]
    rw [farEq p] at f
    unfold F at f;rw [evalB] at f
    cases g : z' x <;> simp [P,C,W,ind,rep,FromRim.residual,g,Q] at f ⊢
    split <;> decide
  have y : P z i x=0 := by have t := blk z i x;omega
  rw [y];simp only [Int.zero_mul,Int.add_zero];unfold freq
  rcases fBit z x with e|e
  · simp [e]
  rw [e,Int.one_mul]
  have u := farCounts p.H i x e
  have t : Q z x=0 ∨ Q z x=1 := indBit z .mixed x
  have m : A G (meet (W z i) (W z' j)) x=0 ∨ A G (meet (W z i) (W z' j)) x=1 := by omega
  rcases m with g|g <;> rw [g] <;> decide
theorem repeated (i j : I) :
    dot G (P z i) (rep G z' j)=20*exc G z z' i j := by
  have u := allCell p i j
  have k := factorial p.H (stableMeet (stableColor p.H i) (st p j) p.H) _ u.1 u.2.2.2
  have t := collision p i j
  dsimp only at t;rw [funext t,add,scale] at k
  dsimp only [dot,exc];omega
theorem excNN (i j : I) : 0≤exc G z z' i j := by
  have k : 0≤dot G (P z i) (rep G z' j) := by
    unfold dot;apply pos;intro x
    have a : 0≤rep G z' j x := gap _
    have := blk z i x
    rcases this with q|⟨q,_⟩ <;> rw [q] <;> omega
  rw [repeated p] at k;omega

theorem splitRows (i : I) :
    missed G z z' i=spread G z z' i+charge G z z' i := by
  have t := (build p.J).row
  have k : five (mass G z z' i)=5*missed G z z' i := by
    have w (x : V) := congrArg (fun y => P z i x*y) (t x)
    have r := congrArg (S G.vs) (funext w)
    simp only [mass,dot,missed,five,Int.mul_add,Int.mul_left_comm _ 5,add,scale] at r ⊢
    exact r
  have y := massEq p i
  simp only [charge,spread,five,y] at k ⊢;omega
theorem budget (j : I) : five (fun i => exc G z z' i j) ≤ delta G z' j := by
  have h (x : V) : B z x*rep G z' j x≤rep G z' j x := by
    have c : 0≤rep G z' j x := gap _
    rcases bBit z x with b|b <;> rw [b] <;> omega
  have k := mono G.vs h
  have v : S G.vs (rep G z' j)=20*delta G z' j := repeats (build p.J) j
  have t : five (fun i => dot G (P z i) (rep G z' j))≤20*delta G z' j := by
    rw [v] at k
    simp only [B,five,dot,Int.add_mul,add] at k ⊢;exact k
  simp only [five,repeated p] at t ⊢;omega
theorem totalBudget : five (charge G z z')≤550-M G z' := by
  have t := Strength.sum5 _ _ (budget p)
  simp only [charge,M,delta,five] at t ⊢
  omega


theorem ceilings (i j : I) :
    let m := cell G z z' i j
    5*(m*(11-m))≤missed G z z' i+5*exc G z z' i j ∧
    10*(m*(11-m))≤3*missed G z z' i := by
  have a (x : V) : FromRim.residual G z' j x≤rep G z' j x/2+Q z' x ∧
      4*FromRim.residual G z' j x-rep G z' j x≤6*Q z' x := by
    have t := (build p.J).range j x
    by_cases h : z' x=.mixed
    · unfold rep;rw [show Q z' x=1 by simp [Q,ind,h]]
      rcases S588.split4 t with e|e|e|e|e <;> rw [e] <;> decide
    · simp [rep,FromRim.residual,Q,ind,h]
  have b (x : V) :
      2*(P z i x*FromRim.residual G z' j x)≤P z i x*rep G z' j x+2*(P z i x*Q z' x) ∧
      4*(P z i x*FromRim.residual G z' j x)-P z i x*rep G z' j x ≤6*(P z i x*Q z' x) := by
    have := a x
    rcases blk z i x with e|⟨e,_⟩ <;> rw [e] <;> omega
  have u := mono G.vs (fun x => (b x).1)
  have v := mono G.vs (fun x => (b x).2)
  have k := massEq p i j;have h := repeated p i j
  dsimp only [mass,dot,missed,add,sub,scale] at k h ⊢
  simp only [add,sub,scale] at u v
  omega
theorem excLe (i j : I) : exc G z z' i j≤charge G z z' i := by
  have u := excNN p i 0;have u := excNN p i 1;have u := excNN p i 2
  have u := excNN p i 3;have u := excNN p i 4
  unfold charge five
  rcases cases5 j with e|e|e|e|e <;> subst j <;> omega


theorem excUpper (i j : I) :
    let m := cell G z z' i j
    exc G z z' i j≤3*(m*(11-m)) := by
  have u (x : V) : P z i x*rep G z' j x≤3*(P z i x*FromRim.residual G z' j x) := by
    unfold rep
    rcases blk z i x with h|⟨h,_⟩ <;> rw [h] <;>
      rcases S588.split4 ((build p.J).range j x) with t|t|t|t|t <;> rw [t] <;> decide
  have k := mono G.vs u
  rw [scale] at k
  have t := repeated p i j;have v := massEq p i j
  dsimp only [dot,mass] at t v ⊢;omega

theorem mismatchFree (i : I) : missed G z z' i=0 ↔ ∀ j, cell G z z' i j=0 ∨ cell G z z' i j=11 := by
  constructor
  · intro a j
    have h := (ceilings p i j).2
    have u := allCell p i j
    by_cases e : cell G z z' i j=0
    · exact Or.inl e
    by_cases f : cell G z z' i j=11
    · exact Or.inr f
    have := Int.mul_pos (show 0<cell G z z' i j by omega) (show 0<11-cell G z z' i j by omega)
    omega
  · intro a
    have u (j : I) : cell G z z' i j*(11-cell G z z' i j)=0 ∧ exc G z z' i j=0 := by
      have b := excUpper p i j;have c := excNN p i j
      dsimp only at b
      rcases a j with d|d <;> rw [d] at b ⊢ <;> omega
    rw [splitRows p];simp only [spread,charge,five,fun j => (u j).1,fun j => (u j).2];decide

#print axioms sameRim
#print axioms farEq
#print axioms st
#print axioms allCell
#print axioms rowSum
#print axioms colSum
#print axioms incid
#print axioms massEq
#print axioms collision
#print axioms repeated
#print axioms excNN
#print axioms splitRows
#print axioms budget
#print axioms totalBudget
#print axioms ceilings
#print axioms excLe
#print axioms excUpper
#print axioms mismatchFree
end Anchor
