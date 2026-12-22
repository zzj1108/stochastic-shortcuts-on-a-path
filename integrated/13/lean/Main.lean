import Std
namespace Paths
variable {V : Type}
def S (l : List V) (f : V → Int) := (l.map f).sum
theorem add (l : List V) (f g : V → Int) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons a t ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem sub (l : List V) (f g : V → Int) :
    S l (fun x => f x - g x) = S l f - S l g := by
  induction l with
  | nil => simp [S]
  | cons a t ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List V) (a : Int) (f : V → Int) :
    S l (fun x => a * f x) = a * S l f := by
  induction l with
  | nil => simp [S]
  | cons u t ih =>
    simp only [S,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]
theorem fixed (l : List V) (a : Int) : S l (fun _ => a) = l.length * a := by
  induction l with
  | nil => simp [S]
  | cons u t ih =>
    simp only [S,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega
theorem mono (l : List V) {f g : V → Int} (h : ∀ x, f x ≤ g x) : S l f ≤ S l g := by
  induction l with
  | nil => simp [S]
  | cons x t ih => simp only [S,List.map_cons,List.sum_cons] at *; have := h x; omega
theorem swap (l m : List V) (f : V → V → Int) :
    S l (fun x => S m (f x)) = S m (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil => change (0:Int)=S m (fun _ => 0); rw [fixed,Int.mul_zero]
  | cons x t ih =>
    have e : ∀ y, S (x::t) (fun z => f z y) = f x y + S t (fun z => f z y) :=
      fun _ => rfl
    simp only [e,add]
    change S m (f x)+S t (fun z => S m (f z)) = _
    rw [ih]
variable [DecidableEq V]
structure Graph (V : Type) [DecidableEq V] where
  vs : List V
  nodup : vs.Nodup
  all : ∀ x : V, x ∈ vs
  size : vs.length=3250
  a : V → V → Int
  bit : ∀ x y, a x y=0 ∨ a x y=1
  loop : ∀ x, a x x=0
  sym : ∀ x y, a x y=a y x
  deg : ∀ x, S vs (a x)=57
  walk : ∀ x y, S vs (fun z => a x z * a z y) + a x y =
    (if x=y then 56 else 0) + 1
def A (G : Graph V) (f : V → Int) (x : V) := S G.vs (fun y => G.a x y*f y)
def dot (G : Graph V) (f g : V → Int) := S G.vs (fun x => f x*g x)
variable (G : Graph V)
theorem plusA (f g : V → Int) (x : V) :
    A G (fun y => f y+g y) x=A G f x+A G g x := by
  simp only [A,Int.mul_add,add]
theorem minusA (f g : V → Int) (x : V) :
    A G (fun y => f y-g y) x=A G f x-A G g x := by
  simp only [A,Int.mul_sub,sub]
theorem timesA (b : Int) (f : V → Int) (x : V) :
    A G (fun y => b*f y) x=b*A G f x := by
  unfold A
  rw [← scale]
  congr 1
  funext y
  rw [Int.mul_left_comm]
theorem totalA (f : V → Int) : S G.vs (A G f) = 57*S G.vs f := by
  unfold A
  rw [swap G.vs G.vs (fun x y => G.a x y*f y),← scale]
  congr 1
  funext y
  have p (x : V) : G.a x y*f y=f y*G.a y x := by rw [G.sym x y,Int.mul_comm]
  simp only [p,scale,G.deg]
  exact Int.mul_comm _ _
end Paths
open Paths
namespace Study561
variable {V : Type} [DecidableEq V]
theorem point (l : List V) (x : V) (f : V → Int) (h : l.Nodup) :
    S l (fun y => if x=y then f y else 0) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons y t ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    change (if x=y then f y else 0) + S t _ = _
    rw [ih v]
    by_cases e : x=y
    · subst y; simp [u]
    · simp [e]
theorem linearWalk (G : Graph V) (f : V → Int) (x : V) :
    A G (A G f) x+A G f x=56*f x+S G.vs f := by
  have a : A G (A G f) x = S G.vs (fun y =>
      S G.vs (fun z => G.a x z*G.a z y)*f y) := by
    unfold A
    simp only [← scale]
    rw [swap G.vs G.vs (fun z y => G.a x z * (G.a z y * f y))]
    congr 1
    funext y
    rw [Int.mul_comm,← scale]
    congr 1
    funext z
    rw [← Int.mul_assoc,Int.mul_comm (f y)]
  rw [a]
  unfold A
  rw [← add]
  have e (y : V) : S G.vs (fun z => G.a x z*G.a z y)*f y + G.a x y*f y =
      56*(if x=y then f y else 0)+f y := by
    rw [← Int.add_mul,G.walk]
    split <;> omega
  simp only [e,add,scale,point G.vs x f G.nodup,if_pos (G.all x)]
theorem pairing (G : Graph V) (f g : V → Int) :
    dot G f (A G g) = dot G g (A G f) := by
  unfold dot A
  simp only [← scale]
  rw [swap G.vs G.vs (fun x y => f x*(G.a x y*g y))]
  congr 1
  funext y
  congr 1
  funext x
  rw [G.sym x y,← Int.mul_assoc,Int.mul_comm _ (g y),Int.mul_comm (f x)]
theorem energy (G : Graph V) (f : V → Int) :
    dot G (A G f) (A G f) + dot G f (A G f) =
    56*dot G f f + S G.vs f*S G.vs f := by
  rw [pairing G (A G f) f]
  unfold dot
  rw [← add,← scale,← scale G.vs (S G.vs f),← add]
  congr 1
  funext x
  rw [← Int.mul_add,linearWalk,Int.mul_add,Int.mul_left_comm,Int.mul_comm (f x) (S G.vs f)]

-- audit
#print axioms point
#print axioms linearWalk
#print axioms pairing
#print axioms energy
end Study561
namespace Study562
open Study561
variable {V : Type} [DecidableEq V] (G : Graph V)
theorem forward (w p : V → Int) (k : Int) (s : S G.vs w=0)
    (h : ∀ x, A G w x=2*w x+k*p x) (x : V) :
    k*(A G p x+3*p x)=50*w x := by
  have e := linearWalk G w x
  have t : A G w = fun y => 2*w y+k*p y := funext h
  rw [t,plusA,timesA,timesA,h,s] at e
  dsimp only at e
  rw [Int.mul_add,Int.mul_left_comm k 3]
  omega
theorem back (w p : V → Int) (k : Int) (s : S G.vs p=0)
    (h : ∀ x, k*(A G p x+3*p x)=50*w x) (x : V) :
    A G w x=2*w x+k*p x := by
  have e := linearWalk G p x
  have t := congrArg (fun f => A G f x) (funext h)
  simp only [timesA,plusA,Int.mul_add,Int.mul_left_comm k 3] at t
  have r := h x
  rw [Int.mul_add,Int.mul_left_comm k 3] at r
  have u := congrArg (fun n => k*n) e
  simp only [s,Int.add_zero,Int.mul_add,Int.mul_left_comm k 56] at u
  omega
theorem obstruction (w p : V → Int) (k : Int) (s : S G.vs w=0)
    (h : ∀ x, A G w x=2*w x+k*p x) (x : V) (v : w x=1) : k ∣ 50 := by
  have e := forward G w p k s h x
  rw [v,Int.mul_one] at e
  exact ⟨_,e.symm⟩

-- audit
#print axioms forward
#print axioms back
#print axioms obstruction
end Study562
namespace Study563
open Study561
abbrev I := Fin 5
inductive Zone where
  | core | rim (i : I) | block (i : I) | mixed
  deriving DecidableEq
variable {V : Type} [DecidableEq V]
def ind (z : V → Zone) (t : Zone) (x : V) : Int := if z x=t then 1 else 0
abbrev C (z : V → Zone) := ind z .core
abbrev W (z : V → Zone) (i : I) := ind z (.rim i)
abbrev P (z : V → Zone) (i : I) := ind z (.block i)
abbrev Q (z : V → Zone) := ind z .mixed
structure Painted (G : Graph V) (z : V → Zone) : Prop where
  core : S G.vs (C z)=5
  rim : ∀ i, S G.vs (W z i)=55
  rule : ∀ i x, A G (W z i) x=11*C z x+2*W z i x+5*P z i x+Q z x
theorem self (G : Graph V) (z : V → Zone) (t : Zone) :
    dot G (ind z t) (ind z t)=S G.vs (ind z t) := by
  unfold dot
  congr 1
  funext x
  unfold ind
  split <;> decide
theorem sizes {G : Graph V} {z : V → Zone} (H : Painted G z) (i : I) :
    S G.vs (P z i)=110 ∧ S G.vs (Q z)=2420 := by
  have a := totalA G (W z i)
  rw [funext (H.rule i)] at a
  simp only [add,scale,H.core,H.rim] at a
  have q (x : V) : A G (W z i) x * A G (W z i) x =
      121*C z x + 4*W z i x + 25*P z i x + Q z x := by
    rw [H.rule]
    cases e : z x <;> simp [C,W,P,Q,ind,e] <;> split <;> decide
  have k (x : V) : W z i x * A G (W z i) x = 2*W z i x := by
    rw [H.rule]
    cases e : z x <;> simp [C,W,P,Q,ind,e] <;> split <;> decide
  have b := energy G (W z i)
  rw [self] at b
  unfold dot at b
  simp only [q,k,add,scale,H.core,H.rim] at b
  omega

-- audit
#print axioms self
#print axioms sizes
end Study563
namespace Study564
open Study561 Study562 Study563
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
theorem contrast (H : Painted G z) (i j : I) (x : V) :
    A G (P z i) x-A G (P z j) x=
    10*(W z i x-W z j x)-3*(P z i x-P z j x) := by
  have a := forward G (fun y => W z i y-W z j y) (fun y => P z i y-P z j y)
    5 (by rw [sub,H.rim,H.rim]; decide)
    (fun y => by rw [minusA,H.rule,H.rule]; dsimp only; omega) x
  rw [minusA] at a
  omega
theorem incidence (H : Painted G z) (i j : I) :
    dot G (W z i) (A G (P z j)) = if i=j then 550 else 0 := by
  rw [pairing]
  have e (x : V) : P z j x * A G (W z i) x=(if i=j then 5 else 0)*P z j x := by
    rw [H.rule]
    by_cases b : z x=.block j
    · simp [P,W,C,Q,ind,b,eq_comm]; split <;> decide
    · simp [P,ind,b]
  unfold dot
  simp only [e,scale,(sizes H j).1]
  split <;> decide

-- audit
#print axioms contrast
#print axioms incidence
end Study564
namespace Study565
open Study563 Study564
variable {V : Type}
theorem pos (l : List V) (f : V → Int) (h : ∀ x, 0≤f x) : 0≤S l f := by
  have a := mono l (f:=fun _ => 0) (g:=f) h
  rw [fixed,Int.mul_zero] at a
  exact a
theorem vanish (l : List V) (f : V → Int) (h : ∀ x, 0≤f x)
    (u : S l f=0) (x : V) (hx : x ∈ l) : f x=0 := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    change f y+S t f=0 at u
    have a := pos t f h
    have b := h y
    rcases List.mem_cons.mp hx with e|e
    · subst y; omega
    · exact ih (by omega) e
variable [DecidableEq V] {G : Graph V} {z : V → Zone}
theorem nn (G : Graph V) (z : V → Zone) (t : Zone) (x : V) :
    0≤A G (ind z t) x := by
  apply pos
  intro y
  have := G.bit x y
  unfold ind
  split <;> simp <;> omega
theorem zero (H : Painted G z) (i j : I) (ne : i≠j) (x : V) (e : z x=.rim i) :
    A G (P z j) x=0 := by
  have h := incidence H i j
  rw [if_neg ne] at h
  have u := vanish G.vs (fun y => W z i y * A G (P z j) y)
    (fun y => Int.mul_nonneg (by unfold W ind; split <;> decide) (nn G z _ y)) h x (G.all x)
  simpa only [W,ind,e,if_true,Int.one_mul] using u
theorem profile (H : Painted G z) (i j : I) (x : V) (e : z x=.rim i) :
    A G (P z j) x=if i=j then 10 else 0 := by
  split
  · rename_i h
    subst j
    obtain ⟨k,hk⟩ : ∃ k : I, i≠k := by
      by_cases r : i=0
      · exact ⟨1,by rw [r]; decide⟩
      · exact ⟨0,r⟩
    have a := contrast H i k x
    rw [zero H i k hk x e] at a
    simpa [W,P,ind,e,hk] using a
  · rename_i h
    exact zero H i j h x e

-- audit
#print axioms pos
#print axioms vanish
#print axioms nn
#print axioms zero
#print axioms profile
end Study565
namespace Study566
open Study563 Study564
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
def five (f : I → Int) := f 0+f 1+f 2+f 3+f 4
theorem offsets (H : Painted G z) (i j : I) (x : V) (u : z x=.block j) :
    A G (P z i) x=A G (P z j) x+(if i=j then 0 else 3) := by
  have a := contrast H i j x
  by_cases e : i=j
  · simp [e]
  · have s : P z i x=0 := by simp [P,ind,u,Ne.symm e]
    have t : P z j x=1 := by simp [P,ind,u]
    rw [s,t,show W z i x=0 by simp [W,ind,u],show W z j x=0 by simp [W,ind,u]] at a
    rw [if_neg e]; omega
theorem mixed (H : Painted G z) (i j : I) (x : V) (u : z x=.mixed) :
    A G (P z i) x=A G (P z j) x := by
  have a := contrast H i j x
  rw [show P z i x=0 by simp [P,ind,u],show P z j x=0 by simp [P,ind,u],
      show W z i x=0 by simp [W,ind,u],show W z j x=0 by simp [W,ind,u]] at a
  omega
theorem count (H : Painted G z) (j : I) (x : V) (u : z x=.block j) :
    five (fun i => A G (P z i) x)=5*A G (P z j) x+12 := by
  have k : ∀ b : I, five (fun i => if i=b then 0 else 3)=12 := by decide
  specialize k j
  simp only [five] at k ⊢
  rw [offsets H 0 j x u,offsets H 1 j x u,offsets H 2 j x u,
      offsets H 3 j x u,offsets H 4 j x u]
  omega
theorem mixCount (H : Painted G z) (x : V) (u : z x=.mixed) :
    five (fun i => A G (P z i) x)=5*A G (P z 0) x := by
  simp only [five]
  simp only [mixed H 1 0 x u,mixed H 2 0 x u,mixed H 3 0 x u,mixed H 4 0 x u]
  omega

-- audit
#print axioms offsets
#print axioms mixed
#print axioms count
#print axioms mixCount
end Study566
namespace Study567
open Study561 Study563 Study566
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
def E (G : Graph V) (z : V → Zone) (i : I) := dot G (P z i) (A G (P z i))
theorem entry (H : Painted G z) (i j : I) :
    dot G (P z i) (A G (P z j))=E G z i+(if i=j then 0 else 330) := by
  by_cases h : i=j
  · simp [h,E]
  have r (x : V) : P z i x*A G (P z j) x =
      P z i x*A G (P z i) x + 3*P z i x := by
    by_cases u : z x=.block i
    · rw [offsets H j i x u,if_neg (Ne.symm h),show P z i x=1 by simp [P,ind,u]]
      omega
    · rw [show P z i x=0 by simp [P,ind,u]]; simp
  unfold E dot
  simp only [r,add,scale,(sizes H i).1,if_neg h]
  omega
theorem equal (H : Painted G z) (i j : I) : E G z i=E G z j := by
  have m := pairing G (P z i) (P z j)
  rw [entry H,entry H] at m
  by_cases e : i=j
  · rw [e]
  · rw [if_neg e,if_neg (Ne.symm e)] at m; omega
theorem column (H : Painted G z) (i : I) :
    five (fun j => dot G (P z j) (A G (P z i)))=5*E G z i+1320 := by
  have a (j : I) := (pairing G (P z j) (P z i)).trans (entry H i j)
  have e : ∀ j : I, five (fun k => if j=k then 0 else 330)=1320 := by decide
  specialize e i
  simp only [five,a] at e ⊢
  omega
theorem unionCount (H : Painted G z) (l : List I) (u : l.Nodup) (b : I) :
    S l (fun i => S l (fun j => dot G (P z i) (A G (P z j)))) =
    (l.length:Int)*(l.length*(E G z b + 330) - 330) := by
  have a (i j : I) : dot G (P z i) (A G (P z j)) =
      (E G z b+330)-(if i=j then 330 else 0) := by
    rw [entry H,equal H i b]
    split <;> omega
  have r (m : List I) (v : ∀ i ∈ m, i ∈ l) :
      S m (fun i => S l (fun j => dot G (P z i) (A G (P z j)))) =
      (m.length:Int)*(l.length*(E G z b+330)-330) := by
    induction m with
    | nil => simp [S]
    | cons i t ih =>
      have p := Study561.point l i (fun _ => 330) u
      rw [if_pos (v i (by simp))] at p
      have h : S l (fun j => dot G (P z i) (A G (P z j))) =
          (l.length:Int)*(E G z b+330)-330 := by
        simp only [a,sub,fixed,p]
      specialize ih (fun j hj => v j (by simp [hj]))
      change S l (fun j => dot G (P z i) (A G (P z j)))+S t _ = _
      rw [h,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_comm]
  exact r l (fun _ h => h)

-- audit
#print axioms entry
#print axioms equal
#print axioms column
#print axioms unionCount
end Study567
namespace Study568
open Study561 Study563 Study565 Study566
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
def R (z : V → Zone) := fun x => five (fun i => W z i x)
theorem unit (i : I) : five (fun j => if i=j then 1 else 0)=1 := by
  revert i; decide
omit [DecidableEq V] in
theorem evalR (z : V → Zone) (x : V) :
    R z x=match z x with | .rim _ => 1 | _ => 0 := by
  cases e : z x with
  | rim i => simpa only [R,five,W,ind,e,Zone.rim.injEq] using unit i
  | _ => simp [R,five,W,ind,e]
theorem rimEq (H : Painted G z) (x : V) :
    A G (R z) x=50*C z x-3*R z x+5 := by
  have p : five (fun i => P z i x)=match z x with | .block _ => 1 | _ => 0 := by
    cases e : z x with
    | block i => simpa only [five,P,ind,e,Zone.block.injEq] using unit i
    | _ => simp [five,P,ind,e]
  have a : C z x + R z x + five (fun i => P z i x)+Q z x=1 := by
    rw [p,evalR]; cases e : z x <;> simp [C,Q,ind,e]
  unfold R at a ⊢
  simp only [R,five,plusA,H.rule] at a ⊢
  omega
theorem coreEq (H : Painted G z) (x : V) : A G (C z) x=2*C z x+R z x := by
  have s : S G.vs (R z)=275 := by unfold R; simp only [five,add,H.rim]; decide
  have t : A G (fun _ => 5) x=285 := by
    unfold A
    simp only [Int.mul_comm _ (5:Int),scale,G.deg]; decide
  have e := linearWalk G (R z) x
  rw [funext (rimEq H),plusA,minusA,timesA,timesA,rimEq H,t,s] at e
  dsimp only at e
  omega
theorem coreZero (H : Painted G z) (i : I) (x : V) (e : z x=.core) :
    A G (P z i) x=0 := by
  have m : dot G (C z) (A G (P z i))=0 := by
    rw [pairing]
    have f (y : V) : P z i y*A G (C z) y=0 := by
      rw [coreEq H,evalR]; cases b : z y <;> simp [P,C,ind,b]
    simp only [dot,f,fixed,Int.mul_zero]
  have u := vanish _ (fun y => C z y*A G (P z i) y)
    (fun y => Int.mul_nonneg (by unfold C ind; split <;> decide) (nn G z _ y)) m x (G.all x)
  simpa only [C,ind,e,if_true,Int.one_mul] using u

-- audit
#print axioms unit
#print axioms evalR
#print axioms rimEq
#print axioms coreEq
#print axioms coreZero
end Study568
namespace Study569
open Study563 Study565 Study566 Study567 Study568
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
def B (z : V → Zone) (x : V) := five (fun i => P z i x)
omit [DecidableEq V] in
theorem evalB (z : V → Zone) (x : V) :
    B z x=match z x with | .block _ => 1 | _ => 0 := by
  cases e : z x with
  | block i => simpa only [B,five,P,ind,e,Zone.block.injEq] using unit i
  | _ => simp [B,five,P,ind,e]
theorem blockSum (H : Painted G z) (i : I) :
    dot G (B z) (A G (P z i))=5*E G z i+1320 := by
  have e := column H i
  simp only [dot,B,five,Int.add_mul,add] at e ⊢
  exact e
theorem mixedSum (H : Painted G z) (i : I) :
    dot G (Q z) (A G (P z i))=4400-5*E G z i := by
  let h := A G (P z i)
  have a (x : V) : h x = Q z x*h x+B z x*h x+10*W z i x := by
    rw [evalB]
    cases e : z x with
    | core => simp [Q,W,ind,e,h,coreZero H i x e]
    | rim j =>
      simp only [h,profile H j i x e]
      by_cases r : j=i <;> simp [Q,W,ind,e,r]
    | _ => simp [Q,W,ind,e]
  have k := congrArg (S G.vs) (funext a)
  have t := blockSum H i
  unfold dot at *
  simp only [h,add,scale,H.rim,totalA,(sizes H i).1] at k
  omega
theorem shortfall (H : Painted G z) (i : I) :
    2*S G.vs (Q z)-dot G (Q z) (A G (P z i))=440+5*E G z i := by
  rw [(sizes H i).2,mixedSum H]; omega

-- audit
#print axioms evalB
#print axioms blockSum
#print axioms mixedSum
#print axioms shortfall
end Study569
namespace Study570
open Study561 Study563 Study565 Study566 Study567 Study568 Study569
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone}
def D (G : Graph V) (z : V → Zone) (i : I) (x : V) :=
  let h := A G (P z i) x
  h*h - 3*(Q z x*h) - 7*(B z x*h) + 6*(P z i x*h) +
    2*Q z x + 12*(B z x-P z i x) - 100*W z i x
theorem costBlock (H : Painted G z) (i j : I) (x : V) (e : z x=.block j) :
    D G z i x=A G (P z j) x*(A G (P z j) x-1) := by
  unfold D
  rw [evalB,e]
  simp only [offsets H i j x e]
  by_cases r : i=j
  · subst i
    simp [Q,P,W,ind,e,Int.mul_sub]
    <;> omega
  · simp [Q,P,W,ind,e,r,Ne.symm r,Int.mul_sub,Int.add_mul,Int.mul_add]
    <;> omega
theorem costMixed (H : Painted G z) (i : I) (x : V) (e : z x=.mixed) :
    D G z i x=(A G (P z 0) x-1)*(A G (P z 0) x-2) := by
  unfold D
  rw [evalB,e]
  simp only [mixed H i 0 x e]
  simp [Q,P,W,ind,e,Int.mul_sub,Int.sub_mul]
  <;> omega
theorem costRim (H : Painted G z) (i j : I) (x : V) (e : z x=.rim j) :
    D G z i x=0 := by
  unfold D
  rw [evalB,e]
  simp only [profile H j i x e]
  by_cases r : j=i <;> simp [Q,P,W,ind,e,r]
theorem costCore (H : Painted G z) (i : I) (x : V) (e : z x=.core) :
    D G z i x=0 := by
  unfold D
  rw [evalB,e]
  simp only [coreZero H i x e]
  simp [Q,P,W,ind,e]
theorem balance (H : Painted G z) (i : I) :
    S G.vs (D G z i) = 440 - 15*E G z i := by
  have b : S G.vs (B z)=550 := by
    unfold B
    simp only [five,add,(sizes H _).1]
    decide
  have q := energy G (P z i)
  rw [self,(sizes H i).1] at q
  have t := mixedSum H i
  have u := blockSum H i
  unfold E dot at *
  unfold D
  simp only [add,sub,scale,b,(sizes H i).1,(sizes H i).2,H.rim]
  omega

-- audit
#print axioms costBlock
#print axioms costMixed
#print axioms costRim
#print axioms costCore
#print axioms balance
end Study570
namespace Study571
open Study563 Study565 Study567 Study570
variable {V : Type}
theorem evenKernel (k : V → V → Int) (d : ∀ x, k x x=0)
    (s : ∀ x y, k x y=k y x) (l : List V) :
    S l (fun x => S l (k x)) % 2=0 := by
  induction l with
  | nil => simp [S]
  | cons x t ih =>
    have q (y : V) : S (x::t) (k y)=k x y+S t (k y) := by
      change k y x+S t (k y)=_
      rw [s y x]
    change (S (x::t) (k x)+S t (fun y => S (x::t) (k y))) % 2=0
    simp only [q,d,add]
    omega
theorem gap (a : Int) : 0≤a*(a-1) := by
  by_cases e : a≤0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos e (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)
variable [DecidableEq V] {G : Graph V} {z : V → Zone}
theorem parity (G : Graph V) (f : V → Int) : dot G f (A G f)%2=0 := by
  have e := evenKernel (fun x y => f x*(G.a x y*f y))
    (fun x => by simp [G.loop]) (fun x y => by
      dsimp only
      rw [G.sym x y,← Int.mul_assoc,Int.mul_comm _ (f y),Int.mul_comm (f x)]) G.vs
  simpa only [dot,A,← scale] using e
theorem positive (H : Painted G z) (i : I) (x : V) : 0≤D G z i x := by
  cases e : z x with
  | core => rw [costCore H i x e]; decide
  | rim j => rw [costRim H i j x e]; decide
  | block j => rw [costBlock H i j x e]; exact gap _
  | mixed =>
    rw [costMixed H i x e]
    have a := gap (A G (P z 0) x-1)
    rw [show A G (P z 0) x-1-1=A G (P z 0) x-2 by omega] at a
    exact a
theorem cap (H : Painted G z) (i : I) : E G z i≤28 ∧ E G z i%2=0 := by
  have e := pos G.vs _ (positive H i)
  rw [balance H] at e
  have q : E G z i%2=0 := parity G (P z i)
  omega

-- audit
#print axioms evenKernel
#print axioms gap
#print axioms parity
#print axioms positive
#print axioms cap
end Study571
namespace Study574
open Study561 Study563 Study565 Study566
variable {V : Type} [DecidableEq V]
structure Loose (G : Graph V) (z : V → Zone) (f : I → V → Int) : Prop where
  core : S G.vs (C z)=5
  rim : ∀ i, S G.vs (W z i)=55
  rule : ∀ i x, A G (W z i) x=11*C z x+2*W z i x+5*P z i x+f i x
  range : ∀ i x, 0≤f i x ∧ f i x≤4
  off : ∀ i x, z x≠.mixed → f i x=0
  row : ∀ x, five (fun i => f i x)=5*Q z x
def delta (G : Graph V) (z : V → Zone) (i : I) := 110-S G.vs (P z i)
variable {G : Graph V} {z : V → Zone} {f : I → V → Int}
theorem moments (H : Loose G z f) (i : I) :
    S G.vs (f i)=2420+5*delta G z i ∧
    dot G (f i) (f i)=2420+25*delta G z i := by
  have a := totalA G (W z i)
  rw [funext (H.rule i)] at a
  simp only [add,scale,H.core,H.rim] at a
  have k (x : V) : W z i x*A G (W z i) x=2*W z i x := by
    by_cases e : z x=.rim i
    · rw [H.rule,H.off i x (by simp [e])]
      simp [W,P,C,ind,e]
    · simp [W,ind,e]
  have q (x : V) : A G (W z i) x*A G (W z i) x =
      121*C z x+4*W z i x+25*P z i x+f i x*f i x := by
    rw [H.rule]
    by_cases m : z x=.mixed
    · simp [C,W,P,ind,m]
    · rw [H.off i x m]
      cases e : z x <;> simp [C,W,P,ind,e] <;> split <;> decide
  have b := energy G (W z i)
  rw [self] at b
  unfold dot at *
  simp only [q,k,add,scale,H.core,H.rim] at b
  unfold delta
  omega
theorem repeats (H : Loose G z f) (i : I) :
    S G.vs (fun x => f i x*(f i x-1))=20*delta G z i := by
  have a := moments H i
  unfold dot at a
  simp only [Int.mul_sub,Int.mul_one,sub]
  omega
theorem cost (H : Loose G z f) (i : I) (x : V) : 0≤f i x*(f i x-1) := by
  have h := H.range i x
  by_cases e : f i x=0
  · simp [e]
  · exact Int.mul_nonneg (by omega) (by omega)
theorem nonneg (H : Loose G z f) (i : I) : 0≤delta G z i := by
  have u := pos G.vs _ (cost H i)
  rw [repeats H i] at u
  omega
theorem full (H : Loose G z f) (i : I) (u : delta G z i=0) (x : V) : f i x≤1 := by
  have t := repeats H i
  rw [u,Int.mul_zero] at t
  have s := vanish _ _ (cost H i) t x (G.all x)
  have a := Int.mul_eq_zero.mp s
  omega

-- audit
#print axioms moments
#print axioms repeats
#print axioms cost
#print axioms nonneg
#print axioms full
end Study574
namespace Study575
open Study561 Study563 Study574
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
theorem cross (H : Loose G z f) (i j : I) (ne : i≠j) :
    dot G (f i) (f j)=2420 := by
  have a (x : V) : W z i x * A G (A G (W z j)) x = 55*W z i x := by
    by_cases e : z x=.rim i
    · have u := linearWalk G (W z j) x
      rw [H.rim,H.rule j x,H.off j x (by simp [e])] at u
      have r : W z j x=0 := by simp [W,ind,e,ne]
      rw [r,show C z x=0 by simp [C,ind,e],show P z j x=0 by simp [P,ind,e]] at u
      rw [show W z i x=1 by simp [W,ind,e]]; omega
    · rw [show W z i x=0 by simp [W,ind,e]]; simp
  have b (x : V) : A G (W z i) x*A G (W z j) x=121*C z x+f i x*f j x := by
    rw [H.rule,H.rule]
    by_cases e : z x=.mixed
    · simp [C,W,P,ind,e]
    rw [H.off i x e,H.off j x e]
    cases u : z x with
    | rim k | block k =>
      by_cases a : k=i
      · subst k; simp [W,C,P,ind,u,ne]
      · simp [W,C,P,ind,u,a]
    | _ => simp [W,C,P,ind,u]
  have h := pairing G (A G (W z j)) (W z i)
  have c (x : V) : A G (W z j) x*A G (W z i) x=121*C z x+f i x*f j x := by
    rw [Int.mul_comm,b]
  unfold dot at *
  simp only [a,c,add,scale,H.core,H.rim] at h
  omega
def diff (f : I → V → Int) (i j : I) (x : V) := f i x-f j x
theorem dist (H : Loose G z f) (i j : I) (ne : i≠j) :
    dot G (diff f i j) (diff f i j)=25*(delta G z i+delta G z j) := by
  have a := (moments H i).2
  have b := (moments H j).2
  have c := cross H i j ne
  have d := cross H j i (Ne.symm ne)
  unfold dot at *
  simp only [diff,Int.mul_sub,Int.sub_mul,sub]
  omega

-- audit
#print axioms cross
#print axioms dist
end Study575
namespace Study576
open Study561 Study563 Study574 Study575
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
theorem residual (H : Loose G z f) (i j : I) (x : V) :
    A G (diff f i j) x+3*diff f i j x =
    5*(10*(W z i x-W z j x)-3*(P z i x-P z j x)-
        A G (fun y => P z i y-P z j y) x) := by
  let w := fun y => W z i y-W z j y
  let p := fun y => P z i y-P z j y
  have r (y : V) : A G w y=2*w y+5*p y+diff f i j y := by
    unfold w p diff
    rw [minusA,H.rule,H.rule]
    omega
  have s : S G.vs w=0 := by unfold w; rw [sub,H.rim,H.rim]; decide
  have a := linearWalk G w x
  rw [funext r,plusA,plusA,timesA,timesA,r,s] at a
  change A G (diff f i j) x+3*diff f i j x=5*(10*w x-3*p x-A G p x)
  dsimp only at a
  omega
theorem modular (H : Loose G z f) (i j : I) (x : V) :
    (A G (diff f i j) x-2*diff f i j x)%5=0 ∧
    -4≤diff f i j x ∧ diff f i j x≤4 := by
  have a := residual H i j x
  have b := H.range i x
  have c := H.range j x
  have u : diff f i j x=f i x-f j x := rfl
  omega

-- audit
#print axioms residual
#print axioms modular
end Study576
namespace Study577
open Study561 Study565
variable {V : Type} [DecidableEq V]
def supp (d : V → Int) (x : V) : Int := if d x=0 then 0 else 1
theorem localBound (G : Graph V) (d : V → Int) (x : V) (hx : d x≠0)
    (r : -4≤d x ∧ d x≤4) (y : V) (modu : (A G d y-2*d y)%5=0) :
    2*G.a x y≤A G (supp d) y+supp d y := by
  have n (z : V) : 0≤G.a y z*supp d z := by
    have e := G.bit y z
    unfold supp; split <;> simp <;> omega
  have v : 0≤supp d y := by unfold supp; split <;> decide
  rcases G.bit x y with a|a
  · have k : 0≤A G (supp d) y := pos G.vs _ n
    omega
  have b : G.a y x=1 := (G.sym y x).trans a
  let f := fun z => G.a y z*supp d z-(if x=z then (1:Int) else 0)
  have p (z : V) : 0≤f z := by
    by_cases u : x=z
    · subst z; simp [f,b,supp,hx]
    · simpa only [f,if_neg u,Int.sub_zero] using n z
  have h : S G.vs f=A G (supp d) y-1 := by
    unfold f A
    rw [sub,point G.vs x (fun _ => 1) G.nodup,if_pos (G.all x)]
  have m := pos G.vs f p
  apply Int.le_of_not_gt
  intro l
  have zero : S G.vs f=0 := by omega
  have ny : d y=0 := by
    by_cases j : d y=0
    · exact j
    · have k : supp d y=1 := if_neg j
      omega
  have e (z : V) : G.a y z*d z=if x=z then d z else 0 := by
    by_cases u : x=z
    · subst z; simp [b]
    rw [if_neg u]
    have q := vanish G.vs f p zero z (G.all z)
    simp only [f,if_neg u,Int.sub_zero] at q
    by_cases j : d z=0
    · simp [j]
    · simp [supp,j] at q
      rw [q,Int.zero_mul]
  have t : A G d y=d x := by
    unfold A
    simp only [e,point G.vs x d G.nodup,if_pos (G.all x)]
  omega
theorem support (G : Graph V) (d : V → Int) (x : V) (hx : d x≠0)
    (r : -4≤d x ∧ d x≤4) (m : ∀ y, (A G d y-2*d y)%5=0) :
    58≤S G.vs (supp d) ∧ 58≤dot G d d := by
  have k (y : V) : 2*G.a x y≤G.a x y*(A G (supp d) y+supp d y) := by
    have h := localBound G d x hx r y (m y)
    rcases G.bit x y with a|a
    · simp [a]
    · rw [a,Int.one_mul]; rw [a] at h; exact h
  have u := mono G.vs k
  have v := linearWalk G (supp d) x
  rw [show supp d x=1 by exact if_neg hx] at v
  rw [scale,G.deg] at u
  change 2*57≤A G (fun y => A G (supp d) y+supp d y) x at u
  rw [plusA] at u
  have a (y : V) : supp d y≤d y*d y := by
    unfold supp
    split
    · rename_i t; simp [t]
    · rename_i t
      by_cases j : 0<d y
      · have c := Int.mul_nonneg (show 0≤d y-1 by omega) (show 0≤d y by omega)
        rw [Int.sub_mul,Int.one_mul] at c
        omega
      · have c := Int.mul_nonneg_of_nonpos_of_nonpos (show d y+1≤0 by omega) (show d y≤0 by omega)
        rw [Int.add_mul,Int.one_mul] at c
        omega
  have s := mono G.vs a
  unfold dot
  omega

-- audit
#print axioms localBound
#print axioms support
end Study577
namespace Study578
open Study563 Study574 Study575 Study576 Study577
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
theorem gapPair (H : Loose G z f) (i j : I) (ne : i≠j) :
    delta G z i+delta G z j=0 ∨ 3≤delta G z i+delta G z j := by
  have a := dist H i j ne
  by_cases p : ∀ x, diff f i j x=0
  · unfold dot at a
    simp only [p,Int.zero_mul,fixed,Int.mul_zero] at a
    omega
  · obtain ⟨x,u⟩ := Classical.not_forall.mp p
    have s := support G (diff f i j) x u (modular H i j x).2
        (fun y => (modular H i j y).1)
    omega
theorem test (H : Loose G z f) (i j : I) (ne : i≠j) :
    (S G.vs (P z i)=110 → S G.vs (P z j)=110 ∨ S G.vs (P z j)≤107) ∧
    (S G.vs (P z i)=109 → S G.vs (P z j)≤108) := by
  have u := gapPair H i j ne
  have v := nonneg H j
  unfold delta at *
  omega

-- audit
#print axioms gapPair
#print axioms test
end Study578
namespace Study579
open Study563 Study565 Study566 Study574 Study575
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
theorem agree (H : Loose G z f) (i j : I) (a : delta G z i=0) (b : delta G z j=0)
    (x : V) : f i x=f j x := by
  by_cases e : i=j
  · rw [e]
  have d := dist H i j e
  rw [a,b] at d
  have p (y : V) : 0≤diff f i j y*diff f i j y := by
    by_cases h : 0≤diff f i j y
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have t := vanish G.vs _ p (by unfold dot at d; simpa using d) x (G.all x)
  have v := Int.mul_eq_zero.mp t
  unfold diff at v
  omega
theorem fourOfFive (H : Loose G z f) (b : I)
    (h : ∀ i, i≠b → delta G z i=0) : Painted G z := by
  refine ⟨H.core,H.rim,?_⟩
  intro i x
  rw [H.rule]
  by_cases m : z x=.mixed
  · obtain ⟨j,k⟩ : ∃ j : I, j≠b := by
      by_cases r : b=0
      · exact ⟨1,by rw [r]; decide⟩
      · exact ⟨0,Ne.symm r⟩
    have a (t : I) : f t x=if t=b then f b x else f j x := by
      split
      · rename_i e; rw [e]
      · rename_i e; exact agree H t j (h t e) (h j k) x
    have s : five (fun t => f t x)=4*f j x+f b x := by
      rw [funext a]
      have c (u v : Int) : ∀ l : I, five (fun t => if t=l then u else v)=4*v+u := by
        intro l
        have g : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by
          revert l; decide
        rcases g with r|r|r|r|r <;> rw [r] <;> simp [five] <;> omega
      exact c _ _ b
    have q := H.row x
    rw [s] at q
    have y : Q z x=1 := by simp [Q,ind,m]
    have u := H.range b x
    rw [a i]
    split <;> omega
  · rw [H.off i x m,show Q z x=0 by simp [Q,ind,m]]

-- audit
#print axioms agree
#print axioms fourOfFive
end Study579
namespace Study580
open Study563 Study566 Study567 Study571 Study574 Study578 Study579
def ok (a b : Int) := a+b=0 ∨ 3≤a+b
theorem high (a b c d e : Int) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (d0 : 0≤d) (e0 : 0≤e) (h : a+b+c+d+e≤5)
    (p : ok a b) (q : ok a c) (r : ok a d) (s : ok a e) :
    a=0 ∨ 3≤a := by
  unfold ok at *
  omega
theorem sparse (v : I → Int) (n : ∀ i, 0≤v i) (g : ∀ i j, i≠j → ok (v i) (v j))
    (h : five v≤5) : ∃ b : I, ∀ i, i≠b → v i=0 := by
  unfold five at h
  have a := high _ _ _ _ _ (n 0) (n 1) (n 2) (n 3) (n 4) h
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  have b := high _ _ _ _ _ (n 1) (n 0) (n 2) (n 3) (n 4) (by omega)
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  have c := high _ _ _ _ _ (n 2) (n 0) (n 1) (n 3) (n 4) (by omega)
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  have d := high _ _ _ _ _ (n 3) (n 0) (n 1) (n 2) (n 4) (by omega)
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  have e := high _ _ _ _ _ (n 4) (n 0) (n 1) (n 2) (n 3) (by omega)
    (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide)) (g _ _ (by decide))
  have cases5 : ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  refine ⟨if v 0≠0 then 0 else if v 1≠0 then 1 else if v 2≠0 then 2 else
    if v 3≠0 then 3 else 4, ?_⟩
  intro i hi
  rcases cases5 i with r|r|r|r|r <;> subst i <;> (repeat' first | split at hi | exact (hi rfl).elim | omega)
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
def M (G : Graph V) (z : V → Zone) := five (fun i => S G.vs (P z i))
theorem recover (H : Loose G z f) (h : 545≤M G z) : Painted G z := by
  have a : five (delta G z)≤5 := by
    simp only [M,five,delta] at h ⊢
    omega
  obtain ⟨b,u⟩ := sparse (delta G z) (nonneg H) (gapPair H) a
  exact fourOfFive H b u
theorem threshold (H : Loose G z f) (h : 545≤M G z) :
    M G z=550 ∧ S G.vs (Q z)=2420 ∧ (∀ i x, f i x=Q z x) ∧
    ∀ i j, S G.vs (P z i)=110 ∧ E G z i=E G z j ∧ E G z i≤28 ∧ E G z i%2=0 := by
  have T := recover H h
  have k (i : I) := (sizes T i).1
  refine ⟨by simp only [M,five,k]; decide,(sizes T 0).2,?_,?_⟩
  · intro i x
    have a := H.rule i x
    have b := T.rule i x
    omega
  · exact fun i j => ⟨k i,equal T i j,cap T i⟩

-- audit
#print axioms high
#print axioms sparse
#print axioms recover
#print axioms threshold
end Study580
