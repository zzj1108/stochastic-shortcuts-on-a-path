import Saturation609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace P609
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Saturation609 Order609 Frame609 Exchange609 Endpoint609 Budget609 Defect609
variable (p : Duo G z z')
include p
theorem matchedAll (h : ∀ i, ¬Split (cell G z z' i)) : Nonempty (Relabel z z') := by
  have m (i : I) : ∃ j, W z i=W z' j := by
    obtain ⟨j,w⟩ := Row604.intact p i (h i)
    exact ⟨j,Q604.matchRim p i j w⟩
  let f := fun i => Classical.choose (m i)
  have eq (i : I) : W z i=W z' (f i) := Classical.choose_spec (m i)
  have surj (j : I) : ∃ i, f i=j := by
    obtain ⟨x,k⟩ := Q604.colorPoint p.J j
    have r : R z x=1 := by rw [sameRim p,evalR,k]
    rw [evalR] at r
    cases v : z x <;> simp [v] at r
    next i =>
      have a := congrFun (eq i) x
      refine ⟨i,?_⟩
      apply Classical.byContradiction;intro u
      simp [W,ind,v,k,Ne.symm u] at a
  let g := fun j => Classical.choose (surj j)
  have t (j : I) : f (g j)=j := Classical.choose_spec (surj j)
  exact ⟨⟨f,g,fun i => Q604.separate p.H _ _ ((eq (g (f i))).trans (by rw [t,eq i])),
    t,eq,fun i => Q604.matchBlock p i _ (eq i)⟩⟩
theorem rangeActive (u : ¬Nonempty (Relabel z z')) :
    2≤Row604.active G z z' ∧ Row604.active G z z'≤5 := by
  have y : ∃ i, Split (cell G z z' i) :=
    Classical.byContradiction (fun w => u (matchedAll p (fun i q => w ⟨i,q⟩)))
  obtain ⟨i,a⟩ := y
  have := Row604.capacity p i a;have := many _ (rowSum p i) a
  refine ⟨by omega,?_⟩
  have b (i : I) : Row604.indicator G z z' i≤1 := by unfold Row604.indicator;split <;> decide
  have := b 0;have := b 1;have := b 2;have := b 3;have := b 4
  unfold Row604.active five;omega
theorem getFrame (h : Row604.active G z z'=2) (s : 965≤M G z+M G z') :
    Nonempty (Frame G z z') := by
  have y : ∃ i, Split (cell G z z' i) := by
    apply Classical.byContradiction;intro u
    have t (i : I) : Row604.indicator G z z' i=0 := if_neg (fun q => u ⟨i,q⟩)
    simp [Row604.active,five,t] at h
  obtain ⟨i,q⟩ := y
  obtain ⟨k,j,l,b⟩ := Q607.smallSwitch p i q h s
  obtain ⟨a,v,c,o⟩ := arrange i k b.row
  exact ⟨⟨p,h,i,k,j,l,a,v,c,b,o⟩⟩
theorem twoRows (h : Row604.active G z z'=2) : M G z+M G z'≤1000 := by
  by_cases s : 965≤M G z+M G z'
  · obtain ⟨d⟩ := getFrame p h s;exact Exchange609.bound d
  omega
theorem comparison (h : Row604.active G z z'≤2) (s : 1001≤M G z+M G z') :
    M G z=M G z' ∧ B z=B z' ∧ Q z=Q z' ∧ Nonempty (Relabel z z') ∧
    ∀ t u : Relabel z z', t.forward=u.forward ∧ t.back=u.back := by
  have m : Nonempty (Relabel z z') := by
    apply Classical.byContradiction;intro y
    have := rangeActive p y;have := twoRows p (by omega);omega
  exact ⟨Q605.sameM m,Q605.sameB m,Q605.sameQ p m,m,Q604.unique p⟩
theorem frontier (u : ¬Nonempty (Relabel z z')) (s : 1001≤M G z+M G z') :
    Row604.active G z z'=3 ∨ Row604.active G z z'=4 ∨ Row604.active G z z'=5 := by
  have t : ¬Row604.active G z z'≤2 := fun h => u (comparison p h s).2.2.2.1
  have := rangeActive p u;omega

theorem endpoint (h : Row604.active G z z'=2) (s : M G z+M G z'=1000) :
    ∃ d : Frame G z z', (loss3 d=0 ∨ loss3 d=3 ∨ loss3 d=4) ∧
    ∃ t : Int, 0≤t ∧ t≤20-5*loss3 d ∧ S G.vs (difference z z')=60+2*t ∧
      S G.vs (both z z')=470-t ∧ S G.vs (either z z')=530+t ∧
      S G.vs (E0 d)=80-20*loss3 d-4*t := by
  obtain ⟨d⟩ := getFrame p h (by omega)
  exact ⟨d,(profile d (by omega)).2,accounts d s⟩
theorem lastTwo (h : Row604.active G z z'=2) (s : 999≤M G z+M G z') :
    ∃ i j a b : I, i≠j ∧ a≠b ∧ W z i=W z' a ∧ W z j=W z' b ∧
      S G.vs (P z i)=110 ∧ S G.vs (P z j)=110 := by
  obtain ⟨d⟩ := getFrame p h (by omega)
  obtain ⟨a,b,c,o,u,v,w⟩ := align d.pair d.order d.two d.box
  obtain ⟨_,_,_,_,ab,ac,bc⟩ := o
  obtain ⟨_,_,_,_,e,f,g⟩ := d.order
  have t := (profile d s).1;unfold delta at t
  rcases t with k|k|k
  · exact ⟨d.a,d.b,a,b,e,ab,u,v,by omega⟩
  · exact ⟨d.a,d.c,a,c,f,ac,u,w,by omega⟩
  exact ⟨d.b,d.c,b,c,g,bc,v,w,by omega⟩
theorem odd (h : Row604.active G z z'≤2) : M G z+M G z'≠1001 := by
  intro s;have := (comparison p h (by omega)).1;omega
omit p in
theorem fromGraph (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : Row604.active G z z'=2) :
    M G z+M G z'≤1000 ∧ (M G z+M G z'=1000 →
      ∃ t : Int, 0≤t ∧ t≤20 ∧ S G.vs (difference z z')=60+2*t ∧
        S G.vs (both z z')=470-t ∧ S G.vs (either z z')=530+t) := by
  have a : Duo G z z' := ⟨H,J,e⟩
  refine ⟨twoRows a h,?_⟩
  intro s;obtain ⟨_,u,t,w⟩ := endpoint a h s;exact ⟨t,by omega⟩

-- print checks
#print axioms matchedAll
#print axioms rangeActive
#print axioms getFrame
#print axioms twoRows
#print axioms comparison
#print axioms frontier
#print axioms endpoint
#print axioms lastTwo
#print axioms odd
#print axioms fromGraph
end P609

open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Refine
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Strength FromRim Q601 Free604 Price604 Split601 Row604 Column602
open Anchor (cell spread charge exc rep)
open Tensor602 (part)
open Charges605 (hit bulk val)
open Unit605 (swapCell transfer)


open Box607 Local609
open Pair609 Order609 Frame609 Exchange609 Endpoint609 Saturation609
def turnX (x s : Int) : Int := if x=4 ∧ s=1 then 1 else 0
def resX (x s : Int) := fac x-20*pct x-12*turnX x s
def propX (x p q b : Int) : Prop :=
  0≤resX x (p+q) ∧ 0≤x*(p*q-b*(p*q)) ∧
  4*(x*(p*q-b*(p*q)))≤6*(p*q-b*(p*q))+resX x (p+q) ∧
  5*pct x+4*turnX x (p+q)+x*(p*q-b*(p*q))=x-b*x
instance (x p q b : Int) : Decidable (propX x p q b) := by unfold propX;infer_instance
def detail (x y p q a b c o : Int) : Prop :=
  (b=0 ∨ b=1 ∨ b=5) → correct x y p q a b c o=0 →
  propX x p q b ∧ propX y p q b ∧
  resX x (p+q)+resX y (p+q)=rest x y p q
instance (x y p q a b c o : Int) : Decidable (detail x y p q a b c o) := by
  unfold detail;infer_instance
def probe (p q : Int) : Bool :=
  run (5-p-q) fun x => run (5-p-q-x) fun y =>
  run (5-p-q-x-y) fun a => run (5-p-q-x-y-a) fun b =>
  decide (detail x y p q a b (5-p-q-x-y-a-b) 1)
theorem refinement : run 1 (fun p => run 1 (probe p))=true := by decide +kernel
theorem boundsX (x y p q a b c o : Int)
    (x0 : 0≤x) (y0 : 0≤y) (p0 : 0≤p) (q0 : 0≤q)
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (p1 : p≤1) (q1 : q≤1) (shape : x+y+p+q+a+b+c=5*o) (z : o=0 ∨ o=1) :
    detail x y p q a b c o := by
  rcases z with m|m
  · have : x=0 := by omega
    have : y=0 := by omega
    have : p=0 := by omega
    have : q=0 := by omega
    have : a=0 := by omega
    have : b=0 := by omega
    have : c=0 := by omega
    subst_vars; decide
  have h := read (read refinement p0 p1) q0 q1
  unfold probe at h
  have v := read (read (read (read h x0 (by omega)) y0 (by omega)) a0 (by omega)) b0 (by omega)
  rw [m,show c=5-p-q-x-y-a-b by omega]
  exact of_decide_eq_true v

variable (d : Frame G z z')
def residue (U : V → Int) (t : V) := resX (U t) (L d t+N d t)
theorem facts (s : M G z+M G z'=1000) (w : delta G z d.b=0) (t : V) :
    propX (X d t) (L d t) (N d t) (B0 d t) ∧
    propX (Y d t) (L d t) (N d t) (B0 d t) ∧
    residue d (X d) t+residue d (Y d) t=E0 d t :=
  boundsX _ _ _ _ _ _ _ _ (cellBounds d.pair d.i d.j t).1 (cellBounds d.pair d.k d.l t).1
    (cellBounds d.pair d.i d.l t).1 (cellBounds d.pair d.k d.j t).1
    (rangeR d.pair d.a t).1 (rangeR d.pair d.b t).1 (rangeR d.pair d.c t).1
    (unitCap d.pair d.i d.l d.box.B t) (unitCap d.pair d.k d.j d.box.C t)
    (inputs d t) (fBit z t) (saturated d.pair.H d.b w t) (tightQ d s w t)
theorem single (U : V → Int) (f : ∀ t, propX (U t) (L d t) (N d t) (B0 d t))
    (m : S G.vs U=2700) (r : S G.vs (fun t => fac (U t))=1800)
    (b : S G.vs (fun t => B0 d t*U t)=2200)
    (j : S G.vs (jointT d)=19) :
    S G.vs (residue d U)=0 ∨ 8≤S G.vs (residue d U) := by
  have z := pos G.vs _ (fun t => (f t).1)
  have v := pos G.vs _ (fun t => (f t).2.1)
  have h := mono G.vs (fun t => (f t).2.2.1)
  have m1 := congrArg (S G.vs) (funext (fun t => (f t).2.2.2))
  unfold jointT Saturation609.shared at j
  have l := twenty d;unfold Saturation609.shared at l
  rw [scale,add,scale,sub,l,j] at h
  rw [add,add,scale,scale,sub,m,b] at m1
  unfold residue resX
  rw [sub,sub,r,scale,scale]
  unfold resX at h z
  rw [sub,sub,r,scale,scale] at h
  rw [sub,sub,r,scale,scale] at z
  omega

include d in
theorem no98 (s : M G z+M G z'=1000) : S G.vs (difference z z')≠98 := by
  intro k
  obtain ⟨t,_,b,g,_,_,f⟩ := accounts d s
  have n := build d.pair.H
  have := Study574.nonneg n d.a;have := Study574.nonneg n d.b;have := Study574.nonneg n d.c
  unfold loss3 at b f
  have w : delta G z d.b=0 := by omega
  have j : S G.vs (jointT d)=19 := by have := changeCount d s w;omega
  have e := facts d s w
  have a := congrArg (S G.vs) (funext (fun x => (e x).2.2))
  rw [add] at a
  have h := d.order.2.2.1
  have X1 := single d (X d) (fun x => (e x).1)
    (by unfold X;rw [cellMean d.pair,d.box.A];decide) (Moments609.xx d)
    (by unfold B0 X;rw [mixedPair d.pair _ _ _ h.1,d.box.A];decide) j
  have Y1 := single d (Y d) (fun x => (e x).2.1)
    (by unfold Y;rw [cellMean d.pair,d.box.D];decide) (Moments609.yy d)
    (by unfold B0 Y;rw [mixedPair d.pair _ _ _ h.2,d.box.D];decide) j
  omega
theorem exclude98 (H : LocalData G z) (J : LocalData G z') (e : C z=C z')
    (h : Row604.active G z z'=2) (s : M G z+M G z'=1000) :
    S G.vs (difference z z')≠98 := by
  obtain ⟨u⟩ := P609.getFrame ⟨H,J,e⟩ h (by omega)
  exact no98 u s

-- print checks
#print axioms refinement
#print axioms boundsX
#print axioms facts
#print axioms single
#print axioms no98
#print axioms exclude98
end Refine

namespace Support609
open FromRim Frame609 Exchange609 Endpoint609
variable {V : Type} [DecidableEq V] {G : Graph V} {z z' : V → Zone}
theorem energyBound (G : Graph V) (f : V → Int) :
    Code.wt G f ≤ dot G f f := by
  apply mono
  intro t
  have a := Code.sq (f t)
  by_cases e : f t=0
  · simp [Code.U,e]
  have b : f t*f t≠0 := fun w => (Int.mul_eq_zero.mp w).elim e e
  unfold Code.U;split <;> omega
theorem stronger (h : LocalData G z) (i j : I) (e : i≠j) :
    delta G z i+delta G z j=0 ∨ 4≤delta G z i+delta G z j := by
  have b := build h
  have a := Study574.nonneg b i;have c := Study574.nonneg b j
  by_cases u : delta G z i+delta G z j=0
  · exact Or.inl u
  have w := S587.lower b i j e (by omega)
  have t := Int.le_trans w (energyBound G _)
  rw [Study575.dist b i j e] at t;omega
theorem onlyTwo (d : Frame G z z') (s : 999≤M G z+M G z') :
    loss3 d=0 ∨ loss3 d=4 := by
  obtain ⟨_,_,_,_,u,v,w⟩ := d.order
  have := stronger d.pair.H _ _ u;have := stronger d.pair.H _ _ v
  have := stronger d.pair.H _ _ w
  have t := profile d s;unfold loss3 at t ⊢;omega
theorem allFull (d : Frame G z z') (s : M G z+M G z'=1000)
    (h : S G.vs (difference z z')≠60) :
    delta G z d.a=0 ∧ delta G z d.b=0 ∧ delta G z d.c=0 := by
  have v := onlyTwo d (by omega)
  have e : loss3 d≠4 := fun t => h (Saturation609.four d s t).1
  have a := build d.pair.H
  have := Study574.nonneg a d.a;have := Study574.nonneg a d.b;have := Study574.nonneg a d.c
  unfold loss3 at v e;omega
#print axioms energyBound
#print axioms stronger
#print axioms onlyTwo
#print axioms allFull
end Support609
