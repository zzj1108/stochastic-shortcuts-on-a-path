import Free604
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Price604
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Column602 FromRim Strength Q601 Free604
open Anchor (cell rep spread exc charge)
open Tensor602 (part)
def fac (t : Int) := t*(t-1)
def quad (r : Int) (v : I → Int) : Int := fac r-five (fun j => fac (v j))
def diffPair (r a : Int) := a*(r-a)
theorem posFac (t : Int) : 0≤fac t := gap t
theorem addFac (a b : Int) : fac (a+b)=fac a+fac b+2*(a*b) := by
  simp only [fac,Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_comm b a];omega
theorem subFac (r a : Int) : fac r-fac a-fac (r-a)=2*diffPair r a := by
  have k := addFac a (r-a);rw [show a+(r-a)=r by omega] at k;unfold diffPair;omega
theorem fiveFac (v : I → Int) (p : ∀ i,0≤v i) :
    five (fun i => fac (v i)) ≤ fac (five v) := by
  have a := p 0;have b := p 1;have c := p 2;have d := p 3;have e := p 4
  have := Int.mul_nonneg a b
  have := Int.mul_nonneg (show 0≤v 0+v 1 by omega) c
  have := Int.mul_nonneg (show 0≤v 0+v 1+v 2 by omega) d
  have := Int.mul_nonneg (show 0≤v 0+v 1+v 2+v 3 by omega) e
  simp only [five,addFac];omega
theorem splitFac (v : I → Int) (p : ∀ i,0≤v i) (r : Int) (t : five v=r) (j : I) :
    2*diffPair r (v j)≤quad r v := by
  let u := fun i => v i-(if i=j then v j else 0)
  have n (i : I) : 0≤u i := by
    unfold u;split
    · next e => rw [e];omega
    simpa using p i
  have k (i : I) : fac (u i)=fac (v i)-(if i=j then fac (v j) else 0) := by
    unfold u;split
    · next e => rw [e];simp [fac]
    simp
  have h := fiveFac u n
  have d : five u=r-v j := by
    have a := unit5 j (v j);simp only [u,five] at t a ⊢;omega
  rw [d,funext k] at h
  have a := unit5 j (fac (v j));have b := subFac r (v j)
  simp only [five,quad] at h a ⊢;omega
theorem rowCosts (r u c l e w : Int)
    (a : 0≤u ∧ u≤r) (b : 2*diffPair r u≤c) (d : 0≤e ∧ e≤l)
    (k : 0≤w ∧ w≤e)
    (h : (0≤r ∧ r≤4 ∧ l=fac r ∧ c+e=l) ∨
         (r=5 ∧ c+e=20 ∧ e=l ∧ w=fac u) ∨
         (r=5 ∧ c=0 ∧ e=0 ∧ l=0)) :
    10*diffPair r u≤3*c+3*l ∧
    (u≤1 → 10*diffPair r u≤2*c+3*l) ∧
    5*diffPair r u-c+5*(e-w)≤6*l := by
  rcases h with f|⟨i,t,g,m⟩|f
  · omega
  · have v : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
    subst r;rcases v with x|x|x|x|x|x <;> subst u <;> simp only [fac,diffPair] at * <;> omega
  omega

def price (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  rep G z i x+P z i x*five (fun j => rep G z' j x)
def r (G : Graph V) (z : V → Zone) (i : I) := freq G z (W z i)
def u (G : Graph V) (z z' : V → Zone) (i : I) (x : V) (j : I) := freq G z (part z z' i j) x
def w (G : Graph V) (z z' : V → Zone) (i j : I) (x : V) :=
  fac (u G z z' i x j)-20*(P z i x*P z' j x)
def errorSum (G : Graph V) (z z' : V → Zone) (i : I) (x : V) := five (fun j => w G z z' i j x)
def sep (G : Graph V) (z z' : V → Zone) (i : I) (x : V) :=
  quad (r G z i x) (u G z z' i x)
def fee (G : Graph V) (z z' : V → Zone) (i : I) := S G.vs (price G z z' i)
theorem payNN (G : Graph V) (z z' : V → Zone) (i : I) (x : V) : 0≤price G z z' i x := by
  have a (y : V → Zone) (j : I) : 0≤rep G y j x := gap _
  have t := gap5 _ 0 (a z')
  have b : 0≤P z i x := by have := blk z i x;omega
  unfold price;have k := Int.mul_nonneg b (show 0≤five (fun j => rep G z' j x) by omega)
  have := a z i;omega


theorem sumFive (G : Graph V) (a : I → V → Int) :
    S G.vs (fun x => five (fun i => a i x))=five (fun i => S G.vs (a i)) := by
  simp only [five,add]
theorem feeNN (G : Graph V) (z z' : V → Zone) (i : I) : 0≤fee G z z' i :=
  pos G.vs _ (payNN G z z' i)
theorem sumRep (H : LocalData G z) :
    S G.vs (fun x => five (fun i => rep G z i x))=20*(550-M G z) := by
  have g (i : I) : S G.vs (rep G z i)=20*delta G z i := repeats (build H) i
  rw [sumFive];simp only [five,g,delta,M];omega
theorem totalPay (H : LocalData G z) (J : LocalData G z') :
    five (fee G z z')≤20*(1100-M G z-M G z') := by
  have a (x : V) :
      five (fun i => price G z z' i x) ≤five (fun i => rep G z i x)+five (fun j => rep G z' j x) := by
    have b (j : I) : 0≤rep G z' j x := gap _
    have k := gap5 _ 0 b
    have e : B z x*five (fun j => rep G z' j x)≤five (fun j => rep G z' j x) := by
      rcases bBit z x with u|u <;> rw [u] <;> omega
    simp only [five,B,price,Int.add_mul] at e ⊢;omega
  have t := mono G.vs a;rw [add,sumRep H,sumRep J,sumFive] at t
  unfold fee;omega
theorem colorRange (H : LocalData G z) (i : I) (x : V) (b : P z i x=0) :
    0≤r G z i x ∧ r G z i x≤4 ∧ fac (r G z i x)=rep G z i x := by
  have k := (build H).range i x
  have e : r G z i x=FromRim.residual G z i x := by
    unfold r freq
    rcases fBit z x with a|a
    · have t : z x≠.mixed := by intro u;unfold F at a;rw [evalB] at a;simp [Q,ind,u] at a
      simp [a,FromRim.residual,t]
    rw [a,Int.one_mul,(build H).rule,b]
    unfold F at a;rw [evalB] at a;cases v : z x <;> simp [Q,ind,C,W,v] at a ⊢
  rw [e];exact ⟨k.1,k.2,rfl⟩

variable (p : Duo G z z')
include p
theorem summary (i : I) (x : V) :
    five (u G z z' i x)=r G z i x ∧ ∀ j,0≤u G z z' i x j :=
  ⟨cellPartition p i x,fun j => (cellBounds p i j x).1⟩
theorem valueW (i j : I) (x : V) (h : z x=.block i) :
    w G z z' i j x=rep G z' j x := by
  have t : F z' x=1 := by rw [←farEq p];unfold F;rw [evalB];simp [Q,ind,h]
  unfold w u;rw [onBlock p i j x h,(build p.J).rule]
  unfold F at t;rw [evalB] at t
  cases e : z' x <;> simp [C,W,P,ind,fac,Q,rep,FromRim.residual,h,e] at t ⊢
  split <;> decide
theorem wNN (i j : I) (x : V) : 0≤w G z z' i j x := by
  by_cases h : z x=.block i
  · rw [valueW p i j x h];exact gap _
  simp only [w,show P z i x=0 by simp [P,ind,h],Int.zero_mul,Int.mul_zero,Int.sub_zero]
  exact posFac _
theorem penalty (i : I) (x : V) :
    0≤errorSum G z z' i x ∧ errorSum G z z' i x≤price G z z' i x := by
  have g := gap5 _ 0 (fun j => wNN p i j x)
  unfold errorSum price;refine ⟨by omega,?_⟩
  by_cases h : z x=.block i
  · have k : rep G z i x=0 := by simp [rep,FromRim.residual,h]
    simp only [k,show P z i x=1 from if_pos h,Int.one_mul,Int.zero_add,fun j => valueW p i j x h,Int.le_refl]
  have w0 : P z i x=0 := if_neg h
  have k := fiveFac _ (summary p i x).2
  rw [(summary p i x).1,(colorRange p.H i x w0).2.2] at k
  simp only [w,w0,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero];exact k
theorem cellPayment (i j : I) (x : V) :
    w G z z' i j x≤errorSum G z z' i x :=
  FromRim.bounds _ (fun k => wNN p i k x) j


omit p in
theorem link (i : I) (x : V) : sep G z z' i x+errorSum G z z' i x =
    fac (r G z i x)-20*(P z i x*B z' x) := by
  simp only [sep,errorSum,quad,w,five,B,Int.mul_add];omega
theorem oldBlock (i : I) (x : V) (h : z x=.block i) :
    r G z i x=5 ∧ errorSum G z z' i x=price G z z' i x := by
  have b : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  constructor
  · unfold r freq;rw [b,(build p.H).rule];simp [C,P,W,ind,h,FromRim.residual]
  have k : rep G z i x=0 := by simp [rep,FromRim.residual,h]
  simp only [price,errorSum,k,show P z i x=1 from if_pos h,Int.one_mul,Int.zero_add,fun j => valueW p i j x h]
theorem prices (i j : I) (x : V) :
    let v := diffPair (r G z i x) (u G z z' i x j); let c := sep G z z' i x
    let l := price G z z' i x
    10*v≤3*c+3*l ∧ (u G z z' i x j≤1 → 10*v≤2*c+3*l) ∧
    5*v-c+5*(errorSum G z z' i x-w G z z' i j x)≤6*l := by
  obtain ⟨t,k⟩ := summary p i x
  have a := FromRim.bounds _ k j;rw [t] at a
  apply rowCosts _ _ _ _ _ _ ⟨k j,a⟩ (splitFac _ k _ t j) (penalty p i x)
    ⟨wNN p i j x,cellPayment p i j x⟩
  have b := link (G:=G) (z:=z) (z':=z') i x;unfold sep at b
  by_cases y : z x=.block i
  · have q := oldBlock p i x y
    rw [q.1,show P z i x=1 from if_pos y] at b
    rw [q.1,q.2]
    rcases bBit z' x with a|a
    · right;left;rw [a,q.2] at b
      refine ⟨rfl,by unfold fac at b;omega,rfl,?_⟩
      have v : P z' j x=0 := by have := blk z' j x;omega
      simp [w,v]
    right;right
    have m : z' x≠.mixed := by intro v;rw [evalB,v] at a;contradiction
    have t : price G z z' i x=0 := by simp [price,rep,FromRim.residual,y,m,five]
    rw [a,q.2,t] at b;unfold fac at b;omega
  left
  have n : P z i x=0 := if_neg y
  have z1 := colorRange p.H i x n
  rw [n] at b;simp only [price,n,Int.zero_mul,Int.add_zero]
  exact ⟨z1.1,z1.2.1,z1.2.2.symm,by omega⟩
theorem sumW (i j : I) : S G.vs (w G z z' i j)=20*exc G z z' i j := by
  have a := cellFactor p i j
  unfold w;rw [sub,scale];unfold u fac;rw [a];simp only [exc,dot];omega
theorem sumError (i : I) : S G.vs (errorSum G z z' i)=20*charge G z z' i := by
  unfold errorSum;simp only [charge,five,add,sumW p];omega
theorem excNN (i j : I) : 0≤exc G z z' i j := by
  have k := pos G.vs _ (wNN p i j);rw [sumW p] at k;omega
theorem paid (i : I) : 20*charge G z z' i≤fee G z z' i := by
  rw [←sumError p];exact mono G.vs (fun x => (penalty p i x).2)
theorem sepTotal (i : I) : S G.vs (sep G z z' i)=20*spread G z z' i := by
  have a (j : I) : S G.vs (fun x => fac (u G z z' i x j)) =
      20*(cell G z z' i j*cell G z z' i j)-20*cell G z z' i j := cellFactor p i j
  have b : S G.vs (fun x => fac (r G z i x))=2200 := colorFactor p i
  have t := rowSum p i
  unfold sep;simp only [quad,spread,sub,five,add,a,b,Int.mul_sub,fun (j : I) => Int.mul_comm (cell G z z' i j) 11] at t ⊢
  omega
theorem pairTotal (i j : I) :
    S G.vs (fun x => diffPair (r G z i x) (u G z z' i x j))=
      20*(cell G z z' i j*(11-cell G z z' i j)) := products p i j
theorem basic (i j : I) :
    200*(cell G z z' i j*(11-cell G z z' i j))≤60*spread G z z' i+3*fee G z z' i := by
  have a := mono G.vs (fun x => (prices p i j x).1)
  rw [scale,add,scale,scale,pairTotal p,sepTotal p] at a;unfold fee;omega
theorem singleWidth (i j : I) (e : cell G z z' i j=1) :
    2000≤40*spread G z z' i+3*fee G z z' i := by
  have a := mono G.vs (fun x => (prices p i j x).2.1 (unitCap p i j e x))
  rw [scale,add,scale,scale,pairTotal p,sepTotal p,e] at a;unfold fee;omega
theorem strong (i j : I) :
    100*(cell G z z' i j*(11-cell G z z' i j))-20*spread G z z' i+
    100*(charge G z z' i-exc G z z' i j)≤6*fee G z z' i := by
  have a := mono G.vs (fun x => (prices p i j x).2.2)
  rw [add,sub,scale,scale,sub,pairTotal p,sepTotal p,sumError p,sumW p,scale] at a;unfold fee;omega


theorem smallCell (i j : I) (a : cell G z z' i j=2 ∨ cell G z z' i j=3) :
    cell G z z' i j≤exc G z z' i j := by
  rcases a with k|k
  · have h := forbidden p i j (by omega);unfold Packing603.overlap at h
    simp only [exc,k,h];decide
  have h := atThree p i j k;unfold Packing603.overlap at h
  simp only [exc,k];omega

#print axioms posFac
#print axioms addFac
#print axioms subFac
#print axioms fiveFac
#print axioms splitFac
#print axioms rowCosts
#print axioms payNN
#print axioms sumFive
#print axioms feeNN
#print axioms sumRep
#print axioms totalPay
#print axioms colorRange
#print axioms summary
#print axioms valueW
#print axioms wNN
#print axioms penalty
#print axioms cellPayment
#print axioms link
#print axioms oldBlock
#print axioms prices
#print axioms sumW
#print axioms sumError
#print axioms excNN
#print axioms paid
#print axioms sepTotal
#print axioms pairTotal
#print axioms basic
#print axioms singleWidth
#print axioms strong
#print axioms smallCell
end Price604
