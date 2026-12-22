import P601
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Tensor602
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601
def part (z z' : V → Zone) (i j : I) := meet (W z i) (W z' j)
def gain (G : Graph V) (z z' : V → Zone) (j : I) := dot G (Q z) (P z' j)
def col (G : Graph V) (z z' : V → Zone) (j : I) (i : I) := cell G z z' i j
def dist (v : I → Int) := five (fun i => v i*(11-v i))
def cost (G : Graph V) (z z' : V → Zone) (j : I) := dist (col G z z' j)-gain G z z' j
theorem walkFar (H : Painted G z) (s : Stable G z a) (m : Int) (t : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) (x : V) :
    A G (freq G z a) x = 50*a x+5*m-m*(5*C z x+R z x)-3*freq G z a x := by
  have h := linearWalk G a x
  have e := congrArg (fun g => A G g x) (funext (decomp s m d))
  dsimp only at e
  rw [plusA,plusA,timesA,timesA,coreEq H,decomp s m d] at e
  rw [t,decomp s m d] at h
  simp only [Int.mul_add,Int.mul_left_comm m] at e ⊢
  omega

theorem rimFar (H : Painted G z) (s : Stable G z a) (m : Int) (t : S G.vs a=5*m)
    (d : ∀ x, traceC G z a x=m*C z x) (x : V) (h : R z x=1) :
    A G (freq G z a) x=50*a x+4*m := by
  have g := parts z x;have k := fBit z x
  have l : C z x=0 ∨ C z x=1 := indBit z .core x
  rw [walkFar H s m t d,h,show C z x=0 by omega]
  unfold freq;rw [show F z x=0 by omega];simp;omega

theorem polar (H : Painted G z) (s : Stable G z a) (t : Stable G z b)
    (m n : Int) (r : S G.vs a=5*m) (h : S G.vs b=5*n)
    (d : ∀ x, traceC G z a x=m*C z x) :
    dot G (freq G z a) (freq G z b)=50*dot G a b+20*(m*n) := by
  have k (x : V) : freq G z a x*A G b x=freq G z a x*freq G z b x := by
    unfold freq;rcases fBit z x with e|e <;> simp [e]
  have l (x : V) : b x*A G (freq G z a) x=50*(a x*b x)+(4*m)*b x := by
    rcases rBit z x with e|e
    · simp [supportR t x e]
    rw [rimFar H s m r d x e,Int.mul_add,Int.mul_left_comm,Int.mul_comm (b x) (a x),Int.mul_comm (b x) _]
  have v := pairing G (freq G z a) b
  unfold dot at v ⊢;rw [funext k,funext l,add,scale,scale,h] at v
  rw [v];simp only [Int.mul_assoc,Int.mul_left_comm m 5];omega

omit [DecidableEq V] in
theorem disjoint (z : V → Zone) (i l : I) (h : i≠l) (x : V) : W z i x=0 ∨ W z l x=0 := by
  by_cases e : z x=.rim i
  · right;simp [W,ind,e,h]
  left;simp [W,ind,e]

variable (p : Pair G z z')
include p
theorem stablePart (i j : I) : Stable G z (part z z' i j) :=
  stableMeet (stableColor p.H i) (st p j) p.H
theorem totalPart (i j : I) : S G.vs (part z z' i j)=5*cell G z z' i j := (allCell p i j).1
theorem tensor (i j l k : I) :
    dot G (freq G z (part z z' i j)) (freq G z (part z z' l k)) =
    50*dot G (part z z' i j) (part z z' l k)+20*(cell G z z' i j*cell G z z' l k) :=
  polar p.H (stablePart p i j) (stablePart p l k) _ _ (totalPart p i j) (totalPart p l k)
    (allCell p i j).2.2.2
theorem offTensor (i j l k : I) (u : i≠l ∨ j≠k) :
    dot G (freq G z (part z z' i j)) (freq G z (part z z' l k)) =
      20*(cell G z z' i j*cell G z z' l k) := by
  have h (x : V) : part z z' i j x*part z z' l k x=0*C z x := by
    unfold part meet
    rcases u with g|g
    · rcases disjoint z i l g x with b|b <;> simp [b]
    · rcases disjoint z' j k g x with b|b <;> simp [b]
  rw [tensor p];unfold dot;rw [funext h,scale];simp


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

theorem atGain (i j : I) (x : V) (h : z x=.mixed) (u : z' x=.block j) :
    freq G z (part z z' i j) x=1 := by
  have t := cellBounds p i j x
  have k : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  rw [k,farCounts p.H i x k,p.J.mono x j u,rimEq p.H,evalR] at t
  simp [P,C,Q,ind,h] at t;omega

theorem productBound (i l j : I) (h : i≠l) :
    gain G z z' j≤20*(cell G z z' i j*cell G z z' l j) := by
  rw [← offTensor p i j l j (Or.inl h)]
  unfold gain dot;apply mono;intro x
  have u := Int.mul_nonneg (cellBounds p i j x).1 (cellBounds p l j x).1
  by_cases a : z x=.mixed
  · by_cases b : z' x=.block j
    · rw [atGain p i j x a b,atGain p l j x a b];simp [Q,P,ind,a,b]
    simp [P,ind,b];exact u
  simp [Q,ind,a];exact u

omit p in
theorem gainNN (j : I) : 0≤gain G z z' j :=
  nonnegDot G (indBit z _) (indBit z' _)
theorem colAccount (j : I) :
    delta G z' j=cost G z z' j+five (fun i => exc G z z' i j) := by
  have f (x : V) : P z' j x=B z x*P z' j x+Q z x*P z' j x := by
    rw [← Int.add_mul,← show F z x=B z x+Q z x from rfl,farEq p]
    by_cases h : z' x=.block j
    · unfold F;rw [evalB];simp [P,Q,ind,h]
    simp [P,ind,h]
  have q := congrArg (S G.vs) (funext f)
  have b := colSum p j
  simp only [delta,cost,dist,col,exc,gain,B,dot,five,Int.add_mul,add,Int.mul_sub,
    fun (i : I) => Int.mul_comm (cell G z z' i j) 11] at q b ⊢
  omega
theorem globalAccount :
    550-M G z'=five (cost G z z')+five (charge G z z') := by
  have a := sumSwap (exc G z z')
  have h : five (delta G z')=550-M G z' := by simp only [delta,M,five];omega
  rw [←h,funext (colAccount p)]
  simp only [five,charge] at a ⊢;omega
theorem rowAccount :
    550-M G z'=five (missed G z z')-five (gain G z z') := by
  rw [globalAccount p,funext (splitRows p)]
  have a := sumSwap (fun i j => cell G z z' i j*(11-cell G z z' i j))
  simp only [cost,col,dist,spread,five] at a ⊢;omega


theorem massOnQ (i j : I) :
    dot G (Q z) (freq G z (part z z' i j))=220*cell G z z' i j := by
  have k := (stableMoments p.H (stablePart p i j) _ (totalPart p i j) (allCell p i j).2.2.2).1
  have e (x : V) : freq G z (part z z' i j) x=Q z x*freq G z (part z z' i j) x+
      P z i x*A G (W z' j) x := by
    have a := cellBounds p i j x
    by_cases u : z x=.block i
    · have t : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,u]
      rw [t,farCounts p.H i x t,rimEq p.H,evalR] at a
      simp [P,Q,ind,u,C] at a ⊢;omega
    by_cases v : z x=.mixed
    · simp [Q,P,ind,u,v]
    simp [Q,P,ind,u,v]
    rcases fBit z x with b|b
    · rw [b] at a;omega
    rw [b,farCounts p.H i x b] at a;simp [P,Q,ind,u,v] at a;omega
  have v (x : V) : P z i x*A G (W z' j) x=5*(P z i x*P z' j x)+P z i x*FromRim.residual G z' j x := by
    by_cases u : z x=.block i
    · have f : F z' x=1 := by rw [←farEq p];unfold F;rw [evalB];simp [u,Q,ind]
      rw [(build p.J).rule]
      unfold F at f;rw [evalB] at f
      cases d : z' x <;> simp [P,W,C,ind,u,d,Q] at f ⊢
    simp [P,ind,u]
  rw [funext e,add,funext v,add,scale] at k
  have w := incid p i j;unfold mass dot at w;unfold dot;omega

theorem tensorOnQ (i j l k : I) (u : i≠l) :
    dot G (cut (Q z) (freq G z (part z z' i j))) (freq G z (part z z' l k)) =
      20*(cell G z z' i j*cell G z z' l k) := by
  rw [←offTensor p i j l k (Or.inl u)]
  unfold dot;congr 1;funext x;unfold cut
  rcases show Q z x=0 ∨ Q z x=1 from indBit z .mixed x with e|e
  · have t (r s : I) (v : P z r x=0) : freq G z (part z z' r s) x=0 := by
      have g := cellBounds p r s x
      rcases fBit z x with a|a
      · rw [a] at g;omega
      rw [a,farCounts p.H r x a,v,e] at g;omega
    have d : P z i x=0 ∨ P z l x=0 := by
      by_cases w : z x=.block i
      · right;simp [P,ind,w,u]
      left;simp [P,ind,w]
    rcases d with r|r
    · simp [t i j r]
    simp [t l k r]
  rw [e,Int.one_mul]


theorem onRainbow (i j : I) (x : V) (h : z x=.mixed) :
    freq G z (part z z' i j) x=0 ∨ freq G z (part z z' i j) x=1 := by
  have k : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  have a := cellBounds p i j x
  rw [k,farCounts p.H i x k] at a
  simp [P,Q,ind,h] at a;omega

theorem onBlock (i j : I) (x : V) (h : z x=.block i) :
    freq G z (part z z' i j) x=A G (W z' j) x := by
  have k : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  have a := cellBounds p i j x
  rw [k,farCounts p.H i x k,rimEq p.H,evalR] at a
  simp [P,Q,ind,h,C] at a;omega
theorem onOther (i j l : I) (x : V) (h : z x=.block l) (r : i≠l) :
    freq G z (part z z' i j) x=0 := by
  have k : F z x=1 := by unfold F;rw [evalB];simp [Q,ind,h]
  have a := cellBounds p i j x
  rw [k,farCounts p.H i x k] at a
  simp [P,Q,ind,h,Ne.symm r] at a;omega
theorem massOnBlock (i j : I) :
    dot G (P z i) (A G (W z' j))=50*cell G z z' i j := by
  have v (x : V) : P z i x*A G (W z' j) x=5*(P z i x*P z' j x)+P z i x*FromRim.residual G z' j x := by
    by_cases u : z x=.block i
    · have f : F z' x=1 := by rw [←farEq p];unfold F;rw [evalB];simp [u,Q,ind]
      rw [(build p.J).rule]
      unfold F at f;rw [evalB] at f
      cases d : z' x <;> simp [P,W,C,ind,u,d,Q] at f ⊢
    simp [P,ind,u]
  unfold dot;rw [funext v,add,scale];exact incid p i j

#print axioms walkFar
#print axioms rimFar
#print axioms polar
#print axioms disjoint
#print axioms stablePart
#print axioms totalPart
#print axioms tensor
#print axioms offTensor
#print axioms cellBounds
#print axioms atGain
#print axioms productBound
#print axioms gainNN
#print axioms colAccount
#print axioms globalAccount
#print axioms rowAccount
#print axioms massOnQ
#print axioms tensorOnQ
#print axioms onRainbow
#print axioms onBlock
#print axioms onOther
#print axioms massOnBlock
end Tensor602
