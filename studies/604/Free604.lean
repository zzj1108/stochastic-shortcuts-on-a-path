import P603
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Free604
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 FromRim Strength
open Anchor (cell exc charge spread rep)
open Tensor602 (part col)
open Packing603 (overlap capSet capBit capIff)
structure Duo (G : Graph V) (z z' : V → Zone) : Prop where
  H : LocalData G z
  J : LocalData G z'
  c : C z=C z'

theorem coreRule (H : LocalData G z) (x : V) : A G (C z) x=2*C z x+R z x := H.near x
theorem rimRule (H : LocalData G z) (x : V) : A G (R z) x=50*C z x-3*R z x+5 := by
  have u := total H x
  rw [coreRule H] at u;unfold R at *;simp only [five,plusA] at u ⊢;omega
theorem farRule (H : LocalData G z) (x : V) : A G (F z) x=52*F z x+54*R z x := by
  have t : F z=fun y => 1-C z y-R z y := by funext y;have := parts z y;omega
  have u : A G (fun _ => 1) x=57 := by simp [A,G.deg]
  have := parts z x
  conv => lhs;rw [t,minusA,minusA,u,coreRule H,rimRule H]
  omega
theorem onCore (H : LocalData G z) (x y : V) (c : C z x=1) (j : G.a x y=1) :
    F z y=0 := by
  apply localZero G _ x y (fun t => by have := fBit z t;omega) _ j
  rw [farRule H]
  have := parts z x;have := rBit z x;have := fBit z x;omega
theorem atCore (H : LocalData G z) (s : Stable G z a) (x : V) (c : C z x=1) :
    A G (traceC G z a) x + 3*A G a x=S G.vs a := by
  have m (y : V) : G.a x y*A G a y=G.a x y*(traceC G z a y+2*a y) := by
    rcases G.bit x y with d|d
    · simp [d]
    have t := onCore H x y c d
    have k := parts z y
    have e := s.1 y;have f := s.2.1 y
    rcases indBit z .core y with h|h
    · change C z y=0 at h
      have l := s.2.2 y (by omega)
      unfold traceC cut;rw [h];simp [l]
    · change C z y=1 at h
      have g : a y=0 := by omega
      unfold traceC cut;rw [h];simp [g]
  have u : A G (A G a) x=A G (fun y => traceC G z a y+2*a y) x :=
    congrArg (S G.vs) (funext m)
  rw [plusA,timesA] at u
  have p := linearWalk G a x
  have k := parts z x;have t := s.2.1 x;have e := s.1 x;have f := fBit z x
  omega
theorem contract (H : LocalData G z) (s : Stable G z a) (n : Int)
    (p : ∀ x, -(n*C z x) ≤ dev G z a x ∧ dev G z a x ≤ n*C z x) (x : V) :
    -((2*n/3)*C z x)≤dev G z a x ∧ dev G z a x ≤ (2*n/3)*C z x := by
  have t : C z x=0 ∨ C z x=1 := indBit z .core x
  rcases t with h|h
  · have := p x;rw [h,Int.mul_zero] at this ⊢;omega
  have top := amono G (a:=dev G z a) (b:=fun y => n*C z y) (fun y => (p y).2) x
  have bot := amono G (a:=fun y => (-n)*C z y) (b:=dev G z a)
    (fun y => by dsimp only;rw [Int.neg_mul];exact (p y).1) x
  have u : R z x=0 := by have := parts z x;have := fBit z x;have := rBit z x;omega
  have v : A G (dev G z a) x= -3*dev G z a x := by
    have w := atCore H s x h
    have e : traceC G z a x=A G a x := by unfold traceC cut;rw [h,Int.one_mul]
    unfold dev
    rw [minusA,timesA,timesA,coreRule H,u,h,e];omega
  rw [v,timesA,coreRule H,u,h] at top bot
  rw [h,Int.mul_one];omega
theorem exactCore (H : LocalData G z) (s : Stable G z a) (x : V) :
    5*traceC G z a x=S G.vs a*C z x := by
  have p (y : V) : -(275*C z y) ≤ dev G z a y ∧ dev G z a y ≤ 275*C z y := by
    have k := amono G s.2.1 y
    rw [rimRule H] at k
    have f : S G.vs (R z)=275 := by unfold R;simp only [five,add,(build H).rim];decide
    have t := mono G.vs s.2.1
    have b := pos G.vs a (fun x => by have := s.1 x;omega)
    have c := nnA G a (fun x => by have := s.1 x;omega) y
    have r := rBit z y
    have u : C z y=0 ∨ C z y=1 := indBit z .core y
    unfold dev traceC cut
    rcases u with d|d <;> rw [d] at k ⊢ <;> omega
  have p1 := contract H s _ p
  have p2 := contract H s _ p1
  have p3 := contract H s _ p2
  have p4 := contract H s _ p3
  have p5 := contract H s _ p4
  have p6 := contract H s _ p5
  have p7 := contract H s _ p6
  have p8 := contract H s _ p7
  have p9 := contract H s _ p8
  have p10 := contract H s _ p9
  have p11 := contract H s _ p10
  have p12 := contract H s _ p11
  have p13 := contract H s _ p12
  have p14 := contract H s _ p13
  have t := p14 x
  have u : C z x=0 ∨ C z x=1 := indBit z .core x
  unfold dev at t
  rcases u with d|d <;> rw [d] at t ⊢ <;> omega
theorem corePoint (H : LocalData G z) : ∃ x, C z x=1 := by
  apply Classical.byContradiction;intro h
  have a : C z=fun _ => 0 := by
    funext x
    have k : C z x=0 ∨ C z x=1 := indBit z .core x
    exact k.resolve_right (fun t => h ⟨x,t⟩)
  have := H.size;rw [a,fixed,Int.mul_zero] at this;omega

theorem valency (H : LocalData G z) (s : Stable G z a) :
    ∃ m : Int, S G.vs a=5*m ∧ ∀ x, traceC G z a x=m*C z x := by
  obtain ⟨x,h⟩ := corePoint H
  have t := exactCore H s x
  rw [h,Int.mul_one] at t
  refine ⟨traceC G z a x,t.symm,?_⟩
  intro y;have := exactCore H s y;rw [←t,Int.mul_assoc] at this;omega
theorem stableMeet (s : Stable G z a) (t : Stable G z b) (H : LocalData G z) :
    Stable G z (meet a b) := by
  have both (x : V) : meet a b x≤a x ∧ meet a b x≤b x ∧
      a x+b x-R z x≤meet a b x ∧ (meet a b x=0 ∨ meet a b x=1) := by
    have m := s.2.1 x;have n := t.2.1 x
    have k := rBit z x
    unfold meet
    rcases s.1 x with e|e <;> rcases t.1 x with f|f <;> rw [e,f] <;> omega
  refine ⟨fun x => (both x).2.2.2,fun x => Int.le_trans (both x).1 (s.2.1 x),?_⟩
  intro x r
  have c : C z x=0 := by rw [evalR] at r;cases e : z x <;> simp [C,ind,e] at r ⊢
  have u := amono G (fun y => (both y).1) x
  have v := amono G (fun y => (both y).2.1) x
  have l := within a b (R z) (fun y => (both y).2.2.1) G x
  have p := nnA G (meet a b) (fun y => by have := (both y).2.2.2;omega) x
  rw [s.2.2 x r] at u l
  rw [t.2.2 x r] at v l
  rw [rimRule H,r,c] at l
  have e := both x
  omega

theorem stableMoments (H : LocalData G z) (s : Stable G z a) (m : Int) (k : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) :
    S G.vs (freq G z a)=270*m ∧
    dot G (freq G z a) (freq G z a)=250*m+20*(m*m) := by
  have u := decomp s m d
  have t := totalA G a
  rw [funext u,add,add,scale,scale,H.size,k] at t
  have j (x : V) :
      A G a x*A G a x=(m*m)*C z x+4*a x+freq G z a x*freq G z a x ∧
      a x*A G a x=2*a x ∧ a x*a x=a x := by
    have r := u x
    by_cases p : R z x=1
    · have c : C z x=0 ∧ F z x=0 := by
        have g := parts z x;have y := fBit z x
        have b : C z x=0 ∨ C z x=1 := indBit z .core x
        omega
      rw [s.2.2 x p,c.1];unfold freq;rw [c.2]
      rcases s.1 x with h|h <;> rw [h] <;> simp
    have b := supportR s x (by have := rBit z x;omega)
    rw [b] at r ⊢
    have y := parts z x;have w := rBit z x
    have c : C z x=0 ∨ C z x=1 := indBit z .core x
    rcases c with e|e
    · rw [e] at r ⊢;simp at r;rw [r];simp
    · have g : freq G z a x=0 := by unfold freq;rw [show F z x=0 by omega];simp
      rw [e,g] at r ⊢;simp at r;rw [r];simp
  have v := energy G a
  unfold dot at v ⊢
  rw [funext (fun x => (j x).1),funext (fun x => (j x).2.1),funext (fun x => (j x).2.2),
    add,add,scale,scale,scale,H.size,k] at v
  simp only [Int.mul_assoc,Int.mul_left_comm m 5,Int.mul_comm (m*m) 5] at v
  omega

theorem factorial (H : LocalData G z) (s : Stable G z a) (m : Int) (k : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) :
    S G.vs (fun x => freq G z a x*(freq G z a x-1))=20*(m*m)-20*m := by
  obtain ⟨t,u⟩ := stableMoments H s m k d
  unfold dot at u;simp only [Int.mul_sub,Int.mul_one,sub,t,u];omega


theorem walkFar (H : LocalData G z) (s : Stable G z a) (m : Int) (t : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) (x : V) :
    A G (freq G z a) x = 50*a x+5*m-m*(5*C z x+R z x)-3*freq G z a x := by
  have h := linearWalk G a x
  have e := congrArg (fun g => A G g x) (funext (decomp s m d))
  dsimp only at e
  rw [plusA,plusA,timesA,timesA,coreRule H,decomp s m d] at e
  rw [t,decomp s m d] at h
  simp only [Int.mul_add,Int.mul_left_comm m] at e ⊢
  omega

theorem rimFar (H : LocalData G z) (s : Stable G z a) (m : Int) (t : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) (x : V) (h : R z x=1) :
    A G (freq G z a) x=50*a x+4*m := by
  have g := parts z x;have k := fBit z x
  have l : C z x=0 ∨ C z x=1 := indBit z .core x
  rw [walkFar H s m t d,h,show C z x=0 by omega]
  unfold freq;rw [show F z x=0 by omega];simp;omega


theorem stableColor (H : LocalData G z) (i : I) : Stable G z (W z i) := by
  refine ⟨indBit z _ ,fun y => ?_,fun y r => ?_⟩
  · have := rBit z y;rcases rim z i y with k|⟨k,u⟩ <;> omega
  rw [(build H).rule]
  rw [evalR] at r
  cases e : z y <;> simp [e,C,ind,Q,P,FromRim.residual] at r ⊢

variable (p : Duo G z z')
include p
theorem sameRim : R z=R z' := by
  funext x;have t := coreRule p.H x;rw [p.c,p.J.near] at t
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
  have d := mono G.vs f;rw [t,(build p.H).rim] at d
  rw [w];exact ⟨k,by omega,by omega,u⟩
theorem rowSum (i : I) : five (cell G z z' i)=11 := by
  have a (x : V) : W z i x*R z' x=W z i x := by
    rw [←sameRim p];rcases rim z i x with h|⟨h,w⟩ <;> simp_all
  have b := congrArg (S G.vs) (funext a)
  rw [(build p.H).rim] at b
  have k : five (width G z z' i)=55 := by
    unfold R at b;simp only [five,width,dot,Int.mul_add,add] at b ⊢;exact b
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
theorem stablePart (i j : I) : Stable G z (part z z' i j) :=
  stableMeet (stableColor p.H i) (st p j) p.H
theorem totalPart (i j : I) : S G.vs (part z z' i j)=5*cell G z z' i j := (allCell p i j).1
theorem cellBounds (i j : I) (x : V) :
    0≤freq G z (part z z' i j) x ∧
    freq G z (part z z' i j) x≤F z x*A G (W z i) x ∧
    freq G z (part z z' i j) x≤F z x*A G (W z' j) x ∧
    F z x*(A G (W z i) x + A G (W z' j) x - A G (R z) x)≤freq G z (part z z' i j) x := by
  have v (y : V) : 0≤part z z' i j y ∧ part z z' i j y≤W z i y ∧ part z z' i j y≤W z' j y ∧
      W z i y+W z' j y-R z y≤part z z' i j y := by
    have a := stableColor p.H i;have b := st p j
    have := a.2.1 y;have := b.2.1 y;have := rBit z y
    unfold part meet;rcases a.1 y with h|h <;> rcases b.1 y with k|k <;> rw [h,k] <;> omega
  unfold freq;rcases fBit z x with e|e <;> simp only [e,Int.zero_mul,Int.one_mul,Int.le_refl]
  · simp
  exact ⟨nnA G _ (fun y => (v y).1) x,amono G (fun y => (v y).2.1) x,
    amono G (fun y => (v y).2.2.1) x,within _ _ _ (fun y => (v y).2.2.2) G x⟩

theorem onBlock (i j : I) (x : V) (h : z x=.block i) :
    freq G z (part z z' i j) x=A G (W z' j) x := by
  have k : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  have a := cellBounds p i j x
  rw [k,(build p.H).rule,rimRule p.H,evalR] at a
  simp [P,Q,W,ind,h,C,FromRim.residual] at a ⊢;omega
theorem inside (i j : I) (y : V) (t : capSet z z' i j y=1) :
    part z z' i j y=0 ∧ A G (part z z' i j) y=5 := by
  obtain ⟨u,v⟩ := (capIff z z' i j y).mp t
  have h := onBlock p i j y u
  have k : F z y=1 := by unfold F;rw [evalB];simp [Q,ind,u]
  unfold freq at h
  rw [k,Int.one_mul,p.J.mono y j v] at h
  exact ⟨Packing603.outside (stablePart p i j) y k,h⟩
theorem necessary (i j : I) (y : V) (t : capSet z z' i j y=1) :
    3≤cell G z z' i j := by
  have h := inside p i j y t
  have w := Packing603.packing (stablePart p i j) y h.1
  rw [h.2,totalPart p] at w;omega
theorem forbidden (i j : I) (h : cell G z z' i j≤2) : overlap G z z' i j=0 := by
  have k (x : V) : capSet z z' i j x=0 := by
    rcases capBit z z' i j x with e|e
    · exact e
    have := necessary p i j x e;omega
  change S G.vs (capSet z z' i j)=0;rw [funext k,fixed,Int.mul_zero]
theorem atThree (i j : I) (h : cell G z z' i j=3) : overlap G z z' i j≤3 := by
  have k (x : V) (t : capSet z z' i j x=1) :
      part z z' i j x=0 ∧ 3*A G (part z z' i j) x=S G.vs (part z z' i j) := by
    have a := inside p i j x t
    exact ⟨a.1,by rw [a.2,totalPart p,h];decide⟩
  have u := Packing603.perfectFamily (stablePart p i j) (capBit z z' i j) k 15 (by rw [totalPart p,h];decide)
  change S G.vs (capSet z z' i j)≤3;omega


theorem cellFactor (i j : I) : let u := freq G z (part z z' i j)
    S G.vs (fun x => u x*(u x-1))=20*(cell G z z' i j*cell G z z' i j)-20*cell G z z' i j :=
  factorial p.H (stablePart p i j) _ (totalPart p i j) (allCell p i j).2.2.2
theorem colorFactor (i : I) : let r := freq G z (W z i)
    S G.vs (fun x => r x*(r x-1))=2200 := by
  have t : S G.vs (W z i)=5*11 := by rw [(build p.H).rim];decide
  have u (x : V) : traceC G z (W z i) x=11*C z x := by
    unfold traceC cut
    by_cases h : z x=.core
    · rw [p.H.balanced x h i];simp [C,ind,h]
    simp [C,ind,h]
  have a := factorial p.H (stableColor p.H i) _ t u;omega
theorem compFactor (i j : I) : let r := freq G z (W z i);let u := freq G z (part z z' i j)
    let m := cell G z z' i j
    S G.vs (fun x => (r x-u x)*(r x-u x-1))=20*((11-m)*(11-m))-20*(11-m) := by
  let c := fun x => W z i x-part z z' i j x
  have s : Stable G z c := Q603.complement (stableColor p.H i) (stablePart p i j) (Q603.subOld _ _ i j)
  have k : S G.vs c=5*(11-cell G z z' i j) := by
    unfold c;rw [sub,(build p.H).rim,totalPart p];omega
  obtain ⟨m,t,d⟩ := valency p.H s
  have w : m=11-cell G z z' i j := by omega
  rw [w] at d
  have a := factorial p.H s _ k d
  simp only [freq,c,minusA,Int.mul_sub] at a ⊢;exact a
theorem products (i j : I) :
    let r := freq G z (W z i);let u := freq G z (part z z' i j);let m := cell G z z' i j
    S G.vs (fun x => u x*(r x-u x))=20*(m*(11-m)) := by
  have a := cellFactor p i j;have b := colorFactor p i;have c := compFactor p i j
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,sub,add,Int.mul_comm (freq G z (W z i) _) (freq G z (part z z' i j) _),
    Int.mul_comm (cell G z z' i j) 11] at a b c ⊢
  omega
theorem cellPartition (i : I) (x : V) :
    five (fun j => freq G z (part z z' i j) x)=freq G z (W z i) x := by
  have u (y : V) : five (fun j => part z z' i j y)=W z i y := by
    simp only [five,part,meet,←Int.mul_add]
    change W z i y*R z' y=_
    rw [←sameRim p]
    rcases rim z i y with a|⟨a,b⟩ <;> simp_all
  have a := congrArg (fun g => F z x*A G g x) (funext u)
  simp only [five,plusA,Int.mul_add,freq] at a ⊢;exact a
theorem unitCap (i j : I) (e : cell G z z' i j=1) (x : V) :
    freq G z (part z z' i j) x≤1 := by
  have u := Packing603.widthCap (stablePart p i j) _ (totalPart p i j) x;rw [e] at u;omega

#print axioms coreRule
#print axioms rimRule
#print axioms farRule
#print axioms onCore
#print axioms atCore
#print axioms contract
#print axioms exactCore
#print axioms corePoint
#print axioms valency
#print axioms stableMeet
#print axioms stableMoments
#print axioms factorial
#print axioms walkFar
#print axioms rimFar
#print axioms stableColor
#print axioms sameRim
#print axioms farEq
#print axioms st
#print axioms allCell
#print axioms rowSum
#print axioms colSum
#print axioms stablePart
#print axioms totalPart
#print axioms cellBounds
#print axioms onBlock
#print axioms inside
#print axioms necessary
#print axioms forbidden
#print axioms atThree
#print axioms cellFactor
#print axioms colorFactor
#print axioms compFactor
#print axioms products
#print axioms cellPartition
#print axioms unitCap
end Free604
