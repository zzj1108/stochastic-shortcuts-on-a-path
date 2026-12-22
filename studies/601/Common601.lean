import P600
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Q601
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
def Bit (u : V → Int) := ∀ x, u x=0 ∨ u x=1
def Sub (u v : V → Int) := ∀ x, u x≤v x
def Stable (G : Graph V) (z : V → Zone) (u : V → Int) :=
  Bit u ∧ Sub u (R z) ∧ ∀ x, R z x=1 → A G u x=2*u x
def cut (u b : V → Int) (x : V) := u x*b x
def traceC (G : Graph V) (z : V → Zone) (u : V → Int) := cut (C z) (A G u)
def dev (G : Graph V) (z : V → Zone) (u : V → Int) (x : V) :=
  5*traceC G z u x-S G.vs u*C z x
omit [DecidableEq V] in
theorem indBit (z : V → Zone) (t : Zone) : Bit (ind z t) := by
  intro x;unfold ind;split <;> simp
omit [DecidableEq V] in
theorem rBit (z : V → Zone) : Bit (R z) := by
  intro x;rw [evalR];cases z x <;> simp
omit [DecidableEq V] in
theorem bBit (z : V → Zone) : Bit (B z) := by
  intro x;rw [evalB];cases z x <;> simp
omit [DecidableEq V] in
theorem fBit (z : V → Zone) : Bit (F z) := by
  intro x;unfold F;rw [evalB];cases h : z x <;> simp [Q,ind,h]
theorem nnA (G : Graph V) (a : V → Int) (p : ∀ x, 0≤a x) (x : V) : 0≤A G a x := by
  apply pos
  intro y;rcases G.bit x y with t|t <;> rw [t] <;> have := p y <;> omega
theorem localZero (G : Graph V) (a : V → Int) (x y : V) (p : ∀ t, 0≤a t)
    (e : A G a x=0) (j : G.a x y=1) : a y=0 := by
  have n (t : V) : 0≤G.a x t*a t := by
    rcases G.bit x t with h|h <;> rw [h] <;> have := p t <;> omega
  have k := vanish G.vs _ n e y (G.all y);rw [j,Int.one_mul] at k;exact k
theorem onCore (H : Painted G z) (x y : V) (c : C z x=1) (j : G.a x y=1) :
    F z y=0 := by
  apply localZero G _ x y (fun t => by have := fBit z t;omega) _ j
  rw [far H]
  have := parts z x;have := rBit z x;have := fBit z x;omega
theorem atCore (H : Painted G z) (s : Stable G z a) (x : V) (c : C z x=1) :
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
theorem contract (H : Painted G z) (s : Stable G z a) (n : Int)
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
    rw [minusA,timesA,timesA,coreEq H,u,h,e];omega
  rw [v,timesA,coreEq H,u,h] at top bot
  rw [h,Int.mul_one];omega
theorem exactCore (H : Painted G z) (s : Stable G z a) (x : V) :
    5*traceC G z a x=S G.vs a*C z x := by
  have p (y : V) : -(275*C z y) ≤ dev G z a y ∧ dev G z a y ≤ 275*C z y := by
    have k := amono G s.2.1 y
    rw [rimEq H] at k
    have f : S G.vs (R z)=275 := by unfold R;simp only [five,add,H.rim];decide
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
theorem corePoint (H : Painted G z) : ∃ x, C z x=1 := by
  apply Classical.byContradiction;intro h
  have a : C z=fun _ => 0 := by
    funext x
    have k : C z x=0 ∨ C z x=1 := indBit z .core x
    exact k.resolve_right (fun t => h ⟨x,t⟩)
  have := H.core;rw [a,fixed,Int.mul_zero] at this;omega

theorem valency (H : Painted G z) (s : Stable G z a) :
    ∃ m : Int, S G.vs a=5*m ∧ ∀ x, traceC G z a x=m*C z x := by
  obtain ⟨x,h⟩ := corePoint H
  have t := exactCore H s x
  rw [h,Int.mul_one] at t
  refine ⟨traceC G z a x,t.symm,?_⟩
  intro y;have := exactCore H s y;rw [←t,Int.mul_assoc] at this;omega
theorem stableColor (H : Painted G z) (i : I) : Stable G z (W z i) := by
  refine ⟨indBit z _ ,fun y => ?_,fun y r => ?_⟩
  · have := rBit z y;rcases rim z i y with k|⟨k,u⟩ <;> omega
  rw [H.rule]
  rw [evalR] at r
  cases e : z y <;> simp [e,C,ind,Q,P] at r ⊢

theorem stableMeet (s : Stable G z a) (t : Stable G z b) (H : Painted G z) :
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
  rw [rimEq H,r,c] at l
  have e := both x
  omega

theorem shared (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I) :
    Stable G z (meet (W z i) (W z' j)) := by
  have b := stableColor J j
  have t : Stable G z (W z' j) := by unfold Stable;rw [r];exact b
  exact stableMeet (stableColor H i) t H

theorem sameCore (H : Painted G z) (J : Painted G z') (r : R z=R z') : C z=C z' := by
  funext x;have := rimEq H x;rw [r,rimEq J] at this;omega

theorem sameFar (H : Painted G z) (J : Painted G z') (r : R z=R z') : F z=F z' := by
  funext x;have := parts z x;rw [r,sameCore H J r] at this;have := parts z' x;omega


def freq (G : Graph V) (z : V → Zone) (u : V → Int) (x : V) := F z x*A G u x
theorem supportR (s : Stable G z a) (x : V) (e : R z x=0) : a x=0 := by
  have := s.1 x;have := s.2.1 x;omega

theorem decomp (s : Stable G z a) (m : Int) (d : ∀ x, traceC G z a x=m*C z x) (x : V) :
    A G a x=m*C z x+2*a x+freq G z a x := by
  have k := d x
  unfold traceC cut at k
  unfold freq F
  rw [evalB]
  cases e : z x with
  | rim i =>
    have c := s.2.2 x (by rw [evalR,e])
    simp [Q,ind,C,e,c]
  | _ =>
    have u := supportR s x (by rw [evalR,e])
    simp [Q,C,ind,e,u] at k ⊢ <;> omega

theorem stableMoments (H : Painted G z) (s : Stable G z a) (m : Int) (k : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) :
    S G.vs (freq G z a)=270*m ∧
    dot G (freq G z a) (freq G z a)=250*m+20*(m*m) := by
  have u := decomp s m d
  have t := totalA G a
  rw [funext u,add,add,scale,scale,H.core,k] at t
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
    add,add,scale,scale,scale,H.core,k] at v
  simp only [Int.mul_assoc,Int.mul_left_comm m 5,Int.mul_comm (m*m) 5] at v
  omega

theorem factorial (H : Painted G z) (s : Stable G z a) (m : Int) (k : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) :
    S G.vs (fun x => freq G z a x*(freq G z a x-1))=20*(m*m)-20*m := by
  obtain ⟨t,u⟩ := stableMoments H s m k d
  unfold dot at u;simp only [Int.mul_sub,Int.mul_one,sub,t,u];omega


theorem farCounts (H : Painted G z) (i : I) (x : V) (p : F z x=1) :
    A G (W z i) x=5*P z i x+Q z x := by
  have q : C z x=0 ∨ C z x=1 := indBit z .core x
  have := rBit z x;have := parts z x;have := rim z i x
  rw [H.rule];omega

omit [DecidableEq V] in
theorem bounded (z : V → Zone) (i : I) (x : V) :
    (P z i x=1 ∧ Q z x=0) ∨ (P z i x=0 ∧ (Q z x=0 ∨ Q z x=1)) := by
  have := indBit z .mixed x
  by_cases h : z x=.block i
  · simp [P,Q,ind,h]
  exact Or.inr ⟨if_neg h,this⟩

theorem upperCross (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I) (x : V) :
    let t := freq G z (meet (W z i) (W z' j)) x
    t*(t-1)=20*(P z i x*P z' j x) := by
  dsimp only
  have u := sameFar H J r
  have h := bounded z i x;have l := bounded z' j x
  have bh := blk z i x;have bl := blk z' j x
  rcases fBit z x with p|p
  · have b1 : B z x=0 := by have := bBit z x;have e : Q z x=0 ∨ Q z x=1 := indBit z .mixed x;unfold F at p;omega
    have b2 : P z i x=0 := by omega
    simp [freq,p,b2]
  have wa := stableColor H i;have wb := stableColor J j
  have v (y : V) : meet (W z i) (W z' j) y≤W z i y ∧
      meet (W z i) (W z' j) y≤W z' j y ∧ W z i y+W z' j y-R z y≤meet (W z i) (W z' j) y := by
    have := wa.2.1 y;have b := wb.2.1 y;rw [←r] at b;have := rBit z y
    unfold meet;rcases wa.1 y with e|e <;> rcases wb.1 y with f|f <;> rw [e,f] <;> omega
  have a := amono G (fun y => (v y).1) x
  have b := amono G (fun y => (v y).2.1) x
  have k := within _ _ _ (fun y => (v y).2.2) G x
  have n := nnA G (a:=meet (W z i) (W z' j)) (fun y => by have := (shared H J r i j).1 y;omega) x
  have q := farCounts H i x p;have o := farCounts J j x (u ▸ p)
  have c : A G (R z) x=5 := by
    have t : C z x=0 ∨ C z x=1 := indBit z .core x
    have := parts z x;have := rBit z x;rw [rimEq H];omega
  unfold freq;rw [p,Int.one_mul]
  by_cases m : P z i x=1 ∧ P z' j x=1
  · have y : A G (meet (W z i) (W z' j)) x=5 := by omega
    rw [y,m.1,m.2];decide
  have g : P z i x*P z' j x=0 := by
    rcases bh with s|⟨s,_⟩ <;> rcases bl with t|⟨t,_⟩ <;> rw [s,t] <;> omega
  have y : A G (meet (W z i) (W z' j)) x=0 ∨ A G (meet (W z i) (W z' j)) x=1 := by omega
  rcases y with y|y <;> rw [y,g] <;> decide

theorem blockOverlap (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I) :
    ∃ m : Int, dot G (W z i) (W z' j)=5*m ∧
      dot G (P z i) (P z' j)=m*m-m ∧ 0≤m ∧ m≤11 := by
  have v := shared H J r i j
  obtain ⟨m,t,u⟩ := valency H v
  have y := factorial H v m t u
  have p := pos G.vs (meet (W z i) (W z' j)) (fun x => by have := v.1 x;omega)
  have a (x : V) : meet (W z i) (W z' j) x≤W z i x := by
    unfold meet
    rcases rim z i x with b|⟨b,_⟩ <;> rcases rim z' j x with c|⟨c,_⟩ <;> rw [b,c] <;> decide
  have b := mono G.vs a
  rw [H.rim] at b
  have l := upperCross H J r i j
  dsimp only at l
  rw [funext l,scale] at y
  exact ⟨m,t,by unfold dot;omega,by omega,by omega⟩


theorem commute (G : Graph V) (a b : V → Int) : dot G a b=dot G b a := by
  unfold dot;congr 1;funext x;exact Int.mul_comm _ _
theorem nonnegDot (G : Graph V) {a b : V → Int} (p : Bit a) (t : Bit b) :
    0≤dot G a b := by
  unfold dot;apply pos;intro x
  rcases p x with k|k <;> rcases t x with l|l <;> rw [k,l] <;> decide
theorem crossInc (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I) :
    5*dot G (P z i) (P z' j)+dot G (P z i) (Q z')=10*dot G (W z i) (W z' j) := by
  have p (x : V) : P z i x*A G (W z' j) x=5*(P z i x*P z' j x)+P z i x*Q z' x := by
    by_cases k : z x=.block i
    · have a : F z' x=1 := by rw [←sameFar H J r];unfold F;rw [evalB];simp [k,Q,ind]
      rw [farCounts J j x a]
      simp [P,ind,k]
    · simp [P,ind,k]
  have q (x : V) : W z' j x*A G (P z i) x=10*(W z i x*W z' j x) := by
    by_cases k : z' x=.rim j
    · obtain ⟨l,h⟩ := S600.inRim r.symm x j k
      rw [profile H l i x h]
      simp [W,ind,h,k];split <;> decide
    · simp [W,ind,k]
  have t := pairing G (P z i) (W z' j)
  unfold dot at t ⊢
  rw [funext p,funext q,add,scale,scale] at t;exact t

def missed (G : Graph V) (z z' : V → Zone) (i : I) := dot G (P z i) (Q z')
def width (G : Graph V) (z z' : V → Zone) (i j : I) := dot G (W z i) (W z' j)
theorem missCap (H : Painted G z) (z' : V → Zone) (i : I) :
    0≤missed G z z' i ∧ missed G z z' i≤110 := by
  refine ⟨nonnegDot G (indBit z _) (indBit z' _),?_⟩
  rw [←(sizes H i).1]
  unfold missed dot;apply mono;intro x
  have t : P z i x=0 ∨ P z i x=1 := indBit z _ x
  have h : Q z' x=0 ∨ Q z' x=1 := indBit z' _ x
  rcases t with e|e <;> rcases h with k|k <;> rw [e,k] <;> decide
theorem missExact (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I) :
    ∃ m : Int, 0≤m ∧ m≤11 ∧ width G z z' i j=5*m ∧
      missed G z z' i=5*(m*(11-m)) := by
  obtain ⟨m,a,b,l,u⟩ := blockOverlap H J r i j
  have t := crossInc H J r i j
  refine ⟨m,l,u,a,?_⟩
  unfold missed;rw [Int.mul_sub,Int.mul_comm m 11];omega
theorem widthSum (H : Painted G z) (r : R z=R z') (i : I) :
    five (width G z z' i)=55 := by
  have k (x : V) : W z i x*R z' x=W z i x := by
    rw [←r]
    rcases rim z i x with a|⟨a,b⟩
    · rw [a,Int.zero_mul]
    · rw [b,Int.mul_one]
  have t := congrArg (S G.vs) (funext k)
  rw [H.rim] at t
  unfold R at t
  simp only [five,width,dot,Int.mul_add,add] at t ⊢;exact t

theorem fork (m q : Int) (a : 0≤m) (b : m≤11) (c : q=5*(m*(11-m))) (d : 0<q)
    (u : q≤110) : 5≤5*m ∧ (5*m≤10 ∨ 45≤5*m) := by
  have y : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨
      m=9 ∨ m=10 ∨ m=11 := by omega
  rcases y with a|a|a|a|a|a|a|a|a|a|a|a <;> subst m <;> omega

theorem packing (v : I → Int) (s : five v=55)
    (h : ∀ i, 5≤v i ∧ (v i≤10 ∨ 45≤v i)) : False := by
  have := h 0;have := h 1;have := h 2;have := h 3;have := h 4;unfold five at s;omega
theorem missZero (H : Painted G z) (J : Painted G z') (r : R z=R z') (i : I) :
    missed G z z' i=0 := by
  have t := missCap H z' i
  apply Classical.byContradiction;intro p
  apply packing _ (widthSum H r i)
  intro j
  obtain ⟨m,a,b,c,d⟩ := missExact H J r i j
  rw [c];exact fork m _ a b d (by omega) t.2

theorem contain (H : Painted G z) (J : Painted G z') (r : R z=R z') (x : V)
    (p : B z x=1) : B z' x=1 := by
  obtain ⟨i,h⟩ : ∃ i, z x=.block i := by
    rw [evalB] at p;cases e : z x <;> simp [e] at p ⊢
  have t (y : V) : 0≤P z i y*Q z' y := by
    unfold P Q ind;split <;> split <;> decide
  have y := vanish G.vs _ t (missZero H J r i) x (G.all x)
  have f := congrFun (sameFar H J r) x
  have q : P z i x=1 := if_pos h
  rw [q,Int.one_mul] at y
  unfold F at f;have c : Q z x=0 := by simp [Q,ind,h]
  omega
theorem identical (H : Painted G z) (J : Painted G z') (r : R z=R z') :
    B z=B z' := by
  funext x
  have := contain H J r x;have := contain J H r.symm x
  have := bBit z x;have := bBit z' x;omega
theorem noDistance (H : FromRim.LocalData G z) (J : FromRim.LocalData G z')
    (h : 536≤M G z) (j : 536≤M G z') (r : R z=R z') :
    B z=B z' ∧ ∀ i, ∃ k, W z i=W z' k ∧ P z i=P z' k := by
  have s := S593.restore (FromRim.build H) h
  have t := S593.restore (FromRim.build J) j
  have q := identical s t r
  exact ⟨q,S600.rigid s t r q⟩


theorem colorPoint (H : Painted G z) (i : I) : ∃ x, z x=.rim i := by
  apply Classical.byContradiction;intro h
  have t : W z i=fun _ => 0 := funext (fun x => if_neg (fun a => h ⟨x,a⟩))
  have := H.rim i;rw [t,fixed,Int.mul_zero] at this;omega
theorem separate (H : Painted G z) (i j : I) (h : W z i=W z j) : i=j := by
  obtain ⟨x,a⟩ := colorPoint H i
  have b := congrFun h x
  by_cases k : i=j
  · exact k
  simp [W,ind,a,k] at b

structure Relabel (z z' : V → Zone) where
  forward : I → I
  back : I → I
  left : ∀ i, back (forward i)=i
  right : ∀ j, forward (back j)=j
  colors : ∀ i, W z i=W z' (forward i)
  blocks : ∀ i, P z i=P z' (forward i)

theorem bijective (H : Painted G z) (J : Painted G z') (r : R z=R z') :
    Nonempty (Relabel z z') := by
  have b := identical H J r
  have t := S600.rigid H J r b
  have u := S600.rigid J H r.symm b.symm
  let l := fun i => Classical.choose (t i)
  let k := fun j => Classical.choose (u j)
  have e (i : I) : W z i=W z' (l i) ∧ P z i=P z' (l i) := Classical.choose_spec (t i)
  have g (j : I) : W z' j=W z (k j) := (Classical.choose_spec (u j)).1
  exact ⟨⟨l,k,fun i => separate H _ _ ((g (l i)).symm.trans (e i).1.symm),
    fun j => separate J _ _ ((e (k j)).1.symm.trans (g j).symm),
    fun i => (e i).1,fun i => (e i).2⟩⟩
theorem global (H : FromRim.LocalData G z) (J : FromRim.LocalData G z')
    (h : 536≤M G z) (j : 536≤M G z') (r : R z=R z') :
    C z=C z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') := by
  have s := S593.restore (FromRim.build H) h
  have t := S593.restore (FromRim.build J) j
  have q := identical s t r
  refine ⟨sameCore s t r,q,?_,bijective s t r⟩
  funext x
  have u := congrFun (sameFar s t r) x
  unfold F at u;rw [q] at u;omega


theorem mapsUnique (H : Painted G z) (J : Painted G z') (p q : Relabel z z') :
    p.forward=q.forward ∧ p.back=q.back := by
  constructor
  · funext i;exact separate J _ _ ((p.colors i).symm.trans (q.colors i))
  · funext i
    have x := p.colors (p.back i)
    have y := q.colors (q.back i)
    rw [p.right] at x;rw [q.right] at y
    exact separate H _ _ (x.trans y.symm)
theorem equalCoreSuffices (H : Painted G z) (J : Painted G z') (k : C z=C z') : R z=R z' := by
  funext x;have t := coreEq H x;rw [k,coreEq J] at t;omega
theorem fixedCore (H : FromRim.LocalData G z) (J : FromRim.LocalData G z')
    (h : 536≤M G z) (j : 536≤M G z') (c : C z=C z') :
    Nonempty (Relabel z z') ∧ ∀ p q : Relabel z z', p.forward=q.forward ∧ p.back=q.back := by
  have s := S593.restore (FromRim.build H) h
  have t := S593.restore (FromRim.build J) j
  exact ⟨bijective s t (equalCoreSuffices s t c),mapsUnique s t⟩
theorem equalBlocks (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I)
    (x : V) (p : z x=.rim i) (q : z' x=.rim j) :
    W z i=W z' j ∧ P z i=P z' j := by
  obtain ⟨k,u,v⟩ := S600.rigid H J r (identical H J r) i
  have h := congrFun u x
  have y : j=k := by by_cases y : j=k;exact y;simp [W,ind,p,q,y] at h
  rw [y];exact ⟨u,v⟩
theorem agreeAt (H : Painted G z) (J : Painted G z') (r : R z=R z') (i j : I)
    (x y : V) (p : z x=.rim i) (q : z' x=.rim j) :
    (z y=.rim i ↔ z' y=.rim j) ∧ (z y=.block i ↔ z' y=.block j) := by
  have a := congrFun (equalBlocks H J r i j x p q).1 y
  have b := congrFun (equalBlocks H J r i j x p q).2 y
  unfold W ind at a;unfold P ind at b
  constructor
  · split at a <;> split at a <;> first | omega | simp_all
  · split at b <;> split at b <;> first | omega | simp_all
theorem alternative (H : FromRim.LocalData G z) (J : FromRim.LocalData G z')
    (r : R z=R z') (k : ¬ Nonempty (Relabel z z')) :
    M G z≤535 ∨ M G z'≤535 := by
  by_cases a : 536≤M G z
  · by_cases b : 536≤M G z'
    · exact False.elim (k (global H J a b r).2.2.2)
    · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem splitProduct (x y k : Int) (e : x*(k-x)=y*(k-y)) : x=y ∨ x+y=k := by
  have h : (x-y)*(k-x-y)=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm y x] at e ⊢;omega
  rcases Int.mul_eq_zero.mp h with t|t <;> omega
theorem strictPair (v : I → Int) (p : ∀ i, 0<v i) (i j : I) : v i+v j<five v ∨ i=j := by
  by_cases e : i=j
  · exact Or.inr e
  have a := p 0;have b := p 1;have c := p 2;have d := p 3;have u := p 4
  rcases FromRim.cases5 i with h|h|h|h|h <;> rcases FromRim.cases5 j with f|f|f|f|f <;>
    subst i <;> subst j <;> first | (exact False.elim (e rfl)) | (left;simp only [five];omega)
theorem constantProfile (v : I → Int) (k : Int) (s : five v=k) (p : ∀ i, 0<v i)
    (e : ∀ i j, v i*(k-v i)=v j*(k-v j)) : ∀ i, 5*v i=k := by
  intro i
  have a (j : I) : v j=v i := by
    rcases splitProduct _ _ _ (e j i) with m|m
    · exact m
    rcases strictPair v p j i with n|n
    · omega
    · rw [n]
  unfold five at s;rw [a 0,a 1,a 2,a 3,a 4] at s;omega
theorem abstractObstruction (v : I → Int) (k q : Int) (s : five v=k)
    (p : ∀ i, 0≤v i) (e : ∀ i, 5*(v i*(k-v i))=q)
    (n : k%5≠0) : q=0 := by
  by_cases y : q=0
  · exact y
  have t (i : I) : 0<v i := by
    have u := e i;have h := p i
    by_cases b : v i=0
    · rw [b,Int.zero_mul] at u;omega
    · omega
  have a := constantProfile v k s t (fun i j => by have := e i;have := e j;omega) 0
  omega

#print axioms indBit
#print axioms rBit
#print axioms bBit
#print axioms fBit
#print axioms nnA
#print axioms localZero
#print axioms onCore
#print axioms atCore
#print axioms contract
#print axioms exactCore
#print axioms corePoint
#print axioms valency
#print axioms stableColor
#print axioms stableMeet
#print axioms shared
#print axioms sameCore
#print axioms sameFar
#print axioms supportR
#print axioms decomp
#print axioms stableMoments
#print axioms factorial
#print axioms farCounts
#print axioms bounded
#print axioms upperCross
#print axioms blockOverlap
#print axioms commute
#print axioms nonnegDot
#print axioms crossInc
#print axioms missCap
#print axioms missExact
#print axioms widthSum
#print axioms fork
#print axioms packing
#print axioms missZero
#print axioms contain
#print axioms identical
#print axioms noDistance
#print axioms colorPoint
#print axioms separate
#print axioms bijective
#print axioms global
#print axioms mapsUnique
#print axioms equalCoreSuffices
#print axioms fixedCore
#print axioms equalBlocks
#print axioms agreeAt
#print axioms alternative
#print axioms splitProduct
#print axioms strictPair
#print axioms constantProfile
#print axioms abstractObstruction
end Q601
