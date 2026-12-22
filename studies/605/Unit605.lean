import Range605
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Unit605
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604
open Anchor (cell spread charge exc rep)
open Tensor602 (part)

open Charges605 Column602 Packing603
omit [DecidableEq V] in
theorem swapPart (z z' : V → Zone) (i j : I) : part z z' i j=part z' z j i := by
  funext x;exact Int.mul_comm _ _
theorem swapCell (G : Graph V) (z z' : V → Zone) (i j : I) : cell G z z' i j=cell G z' z j i := by
  unfold cell width dot;rw [show (fun x => W z i x*W z' j x)=(fun x => W z' j x*W z i x) from funext (fun _ => Int.mul_comm _ _)]
theorem swapOverlap (G : Graph V) (z z' : V → Zone) (i j : I) : overlap G z z' i j=overlap G z' z j i := by
  unfold overlap dot;rw [show (fun x => P z i x*P z' j x)=(fun x => P z' j x*P z i x) from funext (fun _ => Int.mul_comm _ _)]
theorem partCost (a t : Int) :
    fac a=2*diffPair a t+fac t+fac (a-t) := by have := subFac a t;omega
theorem floorCost (a t : Int) : 2*diffPair a t≤fac a := by
  have := partCost a t;have := posFac t;have := posFac (a-t);omega
theorem massBound (H : LocalData G z) (i k : I) (u : i≠k) :
    delta G z i+delta G z k≤550-M G z := by
  have b (t : I) : (if t=i then delta G z i else 0)+(if t=k then delta G z k else 0)≤delta G z t := by
    by_cases h : t=i
    · rw [h,if_pos rfl,if_neg u];omega
    by_cases m : t=k
    · rw [m,if_pos rfl,if_neg (Ne.symm u)];omega
    rw [if_neg h,if_neg m,Int.add_zero];exact nonneg (build H) t
  have a := sum5 _ _ b;have y := unit5 i (delta G z i);have w := unit5 k (delta G z k)
  simp only [five,M,delta] at a y w ⊢;omega
variable (p : Duo G z z')
include p
theorem transfer (i j : I) (x : V) :
    u G z z' i x j=u G z' z j x i := by unfold u freq;rw [farEq p,swapPart]
theorem firstCap (i j : I) (e : cell G z z' i j=10) (x : V) :
    u G z z' i x j≤r G z i x ∧ r G z i x≤u G z z' i x j+1 := by
  have s := Q603.complement (stableColor p.H i) (Free604.stablePart p i j) (Q603.subOld _ _ i j)
  have a : S G.vs (fun x => W z i x-part z z' i j x)=5*1 := by
    rw [sub,(build p.H).rim,totalPart p,e];decide
  have w := widthCap s 1 a x
  have k : freq G z (fun x => W z i x-part z z' i j x) x=r G z i x-u G z z' i x j := by
    simp only [freq,r,u,minusA,Int.mul_sub]
  rw [k] at w
  obtain ⟨q,d⟩ := summary p i x
  have := FromRim.bounds _ d j;omega
theorem band (i j : I) (e : cell G z z' i j=10) (x : V) :
    let t := u G z z' i x j
    (t≤r G z i x ∧ r G z i x≤t+1) ∧ (t≤r G z' j x ∧ r G z' j x≤t+1) := by
  refine ⟨firstCap p i j e x,?_⟩
  rw [transfer p];exact firstCap (Q604.reverse p) j i (by rw [←swapCell,e]) x
theorem blockCount (i : I) (x : V) (a : P z i x=1) :
    r G z i x=5 ∧ rep G z i x=0 := by
  have b : z x=.block i := by unfold P ind at a;split at a <;> first | assumption | contradiction
  exact ⟨(oldBlock p i x b).1,by simp [rep,FromRim.residual,b]⟩
theorem common (i j : I) (x : V) (a : P z i x=1) (b : P z' j x=1) :
    u G z z' i x j=5 := by
  have c : z x=.block i := by unfold P ind at a;split at a <;> first | assumption | contradiction
  have d : z' x=.block j := by unfold P ind at b;split at b <;> first | assumption | contradiction
  exact (onBlock p i j x c).trans (p.J.mono x j d)
theorem edge (i j : I) (e : cell G z z' i j=10) (x : V) (a : P z i x=1) (b : P z' j x=0) :
    u G z z' i x j=4 ∧ r G z' j x=4 ∧ rep G z' j x=12 := by
  have y := band p i j e x;have g := blockCount p i x a
  obtain ⟨t,d,w⟩ := colorRange p.J j x b
  have c : r G z' j x=4 := by omega
  rw [c] at w;exact ⟨by omega,c,w.symm⟩
def changeBit (z z' : V → Zone) (i j : I) (x : V) :=
  P z i x+P z' j x-2*(P z i x*P z' j x)
theorem accounting (i j : I) (e : cell G z z' i j=10) (x : V) :
    2*diffPair (r G z i x) (u G z z' i x j)+2*diffPair (r G z' j x) (u G z' z j x i)+
      4*changeBit z z' i j x ≤ rep G z i x+rep G z' j x := by
  unfold changeBit;rw [←transfer p]
  rcases blk z i x with h|⟨h,_⟩ <;> rcases blk z' j x with g|⟨g,_⟩ <;> rw [h,g]
  · have a := floorCost (r G z i x) (u G z z' i x j)
    have b := floorCost (r G z' j x) (u G z z' i x j)
    rw [(colorRange p.H i x h).2.2] at a;rw [(colorRange p.J j x g).2.2] at b;omega
  · obtain ⟨t,y,b⟩ := edge (Q604.reverse p) j i (by rw [←swapCell,e]) x g h
    obtain ⟨r1,r2⟩ := blockCount (Q604.reverse p) j x g
    rw [transfer p,t,y,b,r1,r2];decide
  · obtain ⟨t,y,b⟩ := edge p i j e x h g
    obtain ⟨r1,r2⟩ := blockCount p i x h
    rw [t,y,b,r1,r2];decide
  obtain ⟨a,b⟩ := blockCount p i x h
  obtain ⟨c,d⟩ := blockCount (Q604.reverse p) j x g
  rw [common p i j x h g,a,b,c,d];decide
theorem charge10 (i j : I) (e : cell G z z' i j=10) :
    800+4*S G.vs (changeBit z z' i j)≤20*(delta G z i+delta G z' j) := by
  have k := mono G.vs (accounting p i j e)
  have l : S G.vs (rep G z i)=20*delta G z i := repeats (build p.H) i
  have g : S G.vs (rep G z' j)=20*delta G z' j := repeats (build p.J) j
  rw [add,add,scale,scale,scale,add,pairTotal p,pairTotal (Q604.reverse p),←swapCell G z z' i j,e,l,g] at k
  omega


omit p [DecidableEq V] in
theorem bitRange (z z' : V → Zone) (i j : I) (x : V) :
    0≤changeBit z z' i j x ∧ (changeBit z z' i j x=0 ↔ P z i x=P z' j x) := by
  unfold changeBit
  rcases blk z i x with h|⟨h,_⟩ <;> rcases blk z' j x with g|⟨g,_⟩ <;> rw [h,g] <;> decide
omit p in
theorem bitSum (G : Graph V) (z z' : V → Zone) (i j : I) :
    S G.vs (changeBit z z' i j)=220-delta G z i-delta G z' j-2*overlap G z z' i j := by
  unfold changeBit delta overlap dot;rw [sub,add,scale];omega
theorem cost40 (i j : I) (e : cell G z z' i j=10) : 40≤delta G z i+delta G z' j := by
  have := charge10 p i j e
  have := pos G.vs _ (fun x => (bitRange z z' i j x).1);omega
theorem rigidity (i j : I) (e : cell G z z' i j=10) (h : delta G z i+delta G z' j=40) :
    P z i=P z' j ∧ delta G z i=20 ∧ delta G z' j=20 ∧ overlap G z z' i j=90 := by
  have k := charge10 p i j e
  have g := pos G.vs _ (fun x => (bitRange z z' i j x).1)
  have t : S G.vs (changeBit z z' i j)=0 := by omega
  have a : P z i=P z' j := funext (fun x => (bitRange _ _ _ _ _).2.mp
    (vanish G.vs _ (fun y => (bitRange z z' i j y).1) t x (G.all x)))
  have b : delta G z i=delta G z' j := by unfold delta;rw [a]
  have := bitSum G z z' i j;exact ⟨a,by omega,by omega,by omega⟩
theorem overlapTrade (i j : I) (e : cell G z z' i j=10) :
    210≤3*(delta G z i+delta G z' j)+overlap G z z' i j := by
  have k := charge10 p i j e;rw [bitSum] at k;omega
theorem distinct10 (i j k l : I) (a : cell G z z' i j=10) (b : cell G z z' k l=10)
    (u : i≠k) : j≠l := by
  intro h;subst j
  have f (y : I) : (if y=i then 10 else 0)+(if y=k then 10 else 0)≤cell G z z' y l := by
    by_cases w : y=i
    · rw [w,if_pos rfl,if_neg u,a];decide
    by_cases v : y=k
    · rw [v,if_neg (Ne.symm u),if_pos rfl,b];decide
    rw [if_neg w,if_neg v,Int.add_zero];exact (allCell p y l).2.1
  have t := sum5 _ _ f;have := colSum p l;have := unit5 i 10;have := unit5 k 10
  simp only [five] at *;omega
theorem double (i j k l : I) (a : cell G z z' i j=10) (b : cell G z z' k l=10)
    (u : i≠k) : M G z+M G z'≤1020 := by
  have h := massBound p.H i k u
  have g := massBound p.J j l (distinct10 p i j k l a b u)
  have := cost40 p i j a;have := cost40 p k l b;omega

#print axioms swapPart
#print axioms swapCell
#print axioms swapOverlap
#print axioms partCost
#print axioms floorCost
#print axioms massBound
#print axioms transfer
#print axioms firstCap
#print axioms band
#print axioms blockCount
#print axioms common
#print axioms edge
#print axioms accounting
#print axioms charge10
#print axioms bitRange
#print axioms bitSum
#print axioms cost40
#print axioms rigidity
#print axioms overlapTrade
#print axioms distinct10
#print axioms double
end Unit605
