import P602
open Paths Study561 Study563 Study565 Study566 Study567 Study574 Study575 Study576 Study577 Study578 Study579 Study580
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Study564 Study568 Study569 Study570 Study571 S594 S599
namespace Packing603
variable {V : Type} [DecidableEq V] {G : Graph V} {z : V → Zone} {f : I → V → Int}
variable {z' : V → Zone} {a b : V → Int}
set_option maxHeartbeats 5000000
open Q601 Anchor FromRim Strength Split601 Tensor602 Column602
def mark (G : Graph V) (a : V → Int) (y x : V) := G.a y x*a x
def cover (G : Graph V) (a : V → Int) (y x : V) :=
  mark G a y x + a x*A G (mark G a y) x

theorem memberBound (G : Graph V) (u : V → Int) (h : ∀ x, 0≤u x) (x : V) :
    u x≤S G.vs u := by
  have a (y : V) : (if x=y then u y else 0)≤u y := by split;exact Int.le_refl _;exact h y
  have k := mono G.vs a;rw [point _ _ _ G.nodup,if_pos (G.all x)] at k;exact k

theorem oneHot (G : Graph V) (u : V → Int) (h : Bit u) (x : V) (p : u x=1) (t : S G.vs u≤1)
    (y : V) (q : u y=1) : y=x := by
  have g (z : V) : 0≤u z-(if x=z then u z else 0) := by split <;> have := h z <;> omega
  have v := memberBound G _ g y
  rw [sub,point _ _ _ G.nodup,if_pos (G.all x)] at v
  by_cases a : x=y
  · exact a.symm
  rw [if_neg a] at v;omega

theorem existsBit (G : Graph V) (u : V → Int) (h : Bit u) (p : 0<S G.vs u) :
    ∃ x, u x=1 := by
  apply Classical.byContradiction;intro g
  have a (x : V) : u x=0 := by have := h x;have b : u x≠1 := fun t => g ⟨x,t⟩;omega
  rw [funext a,fixed,Int.mul_zero] at p;omega
theorem existsOther (G : Graph V) (u : V → Int) (h : Bit u) (p : 2≤S G.vs u) (x : V) :
    ∃ y, u y=1 ∧ y≠x := by
  apply Classical.byContradiction;intro g
  have t (y : V) : u y≤if x=y then u y else 0 := by
    split
    · exact Int.le_refl _
    next e => have := h y;have b : u y≠1 := fun t => g ⟨y,t,Ne.symm e⟩;omega
  have w := mono G.vs t;rw [point _ _ _ G.nodup,if_pos (G.all x)] at w;have := h x;omega
theorem markBit (G : Graph V) (h : Bit a) (y : V) : Bit (mark G a y) := by
  intro x;unfold mark;rcases G.bit y x with e|e <;> rcases h x with l|l <;> rw [e,l] <;> decide
theorem markIff (G : Graph V) (h : Bit a) (y x : V) :
    mark G a y x=1 ↔ G.a y x=1 ∧ a x=1 := by
  unfold mark;rcases G.bit y x with e|e <;> rcases h x with l|l <;> rw [e,l] <;> decide
theorem uniqueMark (G : Graph V) (h : Bit a) (y x : V) (u : A G a y≤1)
    (p : G.a y x=1) (q : a x=1) (w : V) (j : G.a y w=1) (k : a w=1) : w=x :=
  oneHot G _ (markBit G h y) x ((markIff G h y x).mpr ⟨p,q⟩) u w ((markIff G h y w).mpr ⟨j,k⟩)
theorem twoStep (G : Graph V) (y x : V) (h : x≠y) : A G (G.a y) x+G.a y x=1 := by
  have a := G.walk x y;rw [if_neg h] at a;unfold A
  have k (w : V) : G.a x w*G.a y w=G.a x w*G.a w y := by rw [G.sym y w]
  rw [funext k,G.sym y x];omega
theorem noTriangle (G : Graph V) (x y z : V) (a : G.a x y=1) (b : G.a y z=1) :
    G.a x z=0 := by
  have h : x≠y := by intro e;rw [e,G.loop] at a;omega
  have k := twoStep G y x h
  rw [G.sym y x,a] at k
  rcases G.bit x z with e|e
  · exact e
  have v := localZero G (G.a y) x z (fun t => by have := G.bit y t;omega) (by omega) e
  omega


theorem atMostOne (G : Graph V) (h : Bit a) (x : V) (p : A G a x=1) :
    ∃ y, G.a x y=1 ∧ a y=1 := by
  obtain ⟨y,q⟩ := existsBit G _ (markBit G h x) (show 0<A G a x by omega)
  exact ⟨y,(markIff G h x y).mp q⟩
theorem neighbour (s : Stable G z a) (x : V) (e : a x=1) (y : V) :
    ∃ t, G.a x t=1 ∧ a t=1 ∧ t≠y := by
  have k := s.2.2 x (by have := rBit z x;have := s.2.1 x;omega)
  obtain ⟨t,h,u⟩ := existsOther G _ (markBit G s.1 x) (show 2≤A G a x by omega) y
  exact ⟨t,((markIff G s.1 x t).mp h).1,((markIff G s.1 x t).mp h).2,u⟩
theorem distanceTwo (G : Graph V) (x y w : V) (n : y≠x) (p : G.a x w=1) (q : G.a w y=1)
    (v : V) (a : G.a x v=1) (b : G.a v y=1) : v=w := by
  have t := twoStep G y x (Ne.symm n)
  have k := G.bit y x
  exact uniqueMark G (a:=G.a y) (G.bit y) x w (by omega) p ((G.sym y w).trans q)
    v a ((G.sym y v).trans b)
theorem outside (s : Stable G z a) (y : V) (h : F z y=1) : a y=0 := by
  have := parts z y;have := rBit z y;have k : C z y=0 ∨ C z y=1 := indBit z .core y
  exact supportR s y (by omega)
theorem coverCaps (G : Graph V) (h : Bit a) (y : V) (n : a y=0) (x : V) :
    0≤cover G a y x ∧ cover G a y x≤a x := by
  have l := nnA G (mark G a y) (fun t => by have := markBit G h y t;omega) x
  unfold cover
  rcases h x with e|e
  · simp [mark,e]
  have u (w : V) : mark G a y w≤G.a y w := by
    unfold mark;rcases G.bit y w with a|a <;> rcases h w with b|b <;> rw [a,b] <;> decide
  have t := amono G u x
  have k := twoStep G y x (by intro p;rw [p,n] at e;omega)
  have := G.bit y x
  rw [show mark G a y x=G.a y x by simp [mark,e],e];omega
theorem sumCover (s : Stable G z a) (y : V) :
    S G.vs (cover G a y)=3*A G a y := by
  have h (x : V) : mark G a y x*A G a x=2*mark G a y x := by
    rcases s.1 x with e|e
    · simp [mark,e]
    have k := s.2.2 x (by have := s.2.1 x;have := rBit z x;omega)
    rw [k,e];omega
  have t := pairing G a (mark G a y)
  unfold dot at t;rw [funext h,scale] at t
  unfold cover;rw [add,t];change A G a y+2*A G a y=_;omega
theorem packing (s : Stable G z a) (y : V) (n : a y=0) :
    3*A G a y≤S G.vs a := by
  rw [←sumCover s];exact mono G.vs (fun x => (coverCaps G s.1 y n x).2)
theorem tight (s : Stable G z a) (y : V) (n : a y=0) (t : 3*A G a y=S G.vs a) :
    cover G a y=a := by
  have h (x : V) : 0≤a x-cover G a y x := by have := coverCaps G s.1 y n x;omega
  have b : S G.vs (fun x => a x-cover G a y x)=0 := by rw [sub,sumCover s,t];omega
  funext x;have := vanish G.vs _ h b x (G.all x);omega
theorem perfect (s : Stable G z a) (y : V) (n : a y=0) (t : 3*A G a y=S G.vs a)
    (x : V) (e : a x=1) : mark G a y x+A G (mark G a y) x=1 := by
  have k := congrFun (tight s y n t) x
  unfold cover at k;rw [e,Int.one_mul] at k;exact k


theorem avoids (G : Graph V) (x v u y : V) (n : a y=0)
    (d : G.a y x=1) (e : G.a x v=1) (f : G.a v u=1) (g : u≠x) (t : a v=1) :
    G.a y v=0 ∧ G.a y u=0 := by
  refine ⟨noTriangle G y x v d e,?_⟩
  rcases G.bit y u with j|j
  · exact j
  have k := distanceTwo G y v x (by intro q;rw [q,n] at t;omega) d e u j ((G.sym u v).trans f)
  exact False.elim (g k)
theorem forcedThird (s : Stable G z a) (x v u r y : V) (n : a y=0) (t : 3*A G a y=S G.vs a)
    (d : G.a y x=1) (e : G.a x v=1) (f : G.a v u=1) (g : u≠x)
    (b : a v=1) (c : a u=1) (k : G.a u r=1) (l : a r=1) (m : r≠v) : G.a y r=1 := by
  obtain ⟨j,i⟩ := avoids G x v u y n d e f g b
  have h := perfect s y n t u c
  rw [show mark G a y u=0 by simp [mark,i],Int.zero_add] at h
  obtain ⟨w,o,p⟩ := atMostOne G (markBit G s.1 y) u h
  obtain ⟨p1,p2⟩ := (markIff G s.1 y w).mp p
  have hv : w≠v := by intro q;rw [q,j] at p1;omega
  have rv : w=r := by
    apply Classical.byContradiction;intro q
    have hh (i : V) : (if v=i then (1:Int) else 0)+(if w=i then 1 else 0)+(if r=i then 1 else 0)≤
        G.a u i*a i := by
      by_cases av : v=i
      · subst i;simp [hv,m,G.sym u v,f,b]
      by_cases aw : w=i
      · subst i;simp [av,Ne.symm q,o,p2]
      by_cases ar : r=i
      · subst i;simp [av,aw,k,l]
      simp only [if_neg av,if_neg aw,if_neg ar]
      rcases G.bit u i with a|a <;> rcases s.1 i with y|y <;> rw [a,y] <;> decide
    have w1 := mono G.vs hh
    have g1 (x : V) : S G.vs (fun i => if x=i then (1:Int) else 0)=1 :=
      (point G.vs x (fun _ => 1) G.nodup).trans (if_pos (G.all x))
    rw [add,add,g1,g1,g1] at w1
    have g2 := s.2.2 u (by have := s.2.1 u;have := rBit z u ;omega)
    unfold A at g2;omega
  rw [←rv];exact p1

theorem disjointPerfect (s : Stable G z a) (x y w : V) (e : a x=1)
    (n : a y=0) (t : 3*A G a y=S G.vs a)
    (l : a w=0) (m : 3*A G a w=S G.vs a)
    (u : G.a y x=1) (v : G.a w x=1) : y=w := by
  obtain ⟨b,k,b1,_⟩ := neighbour s x e x
  obtain ⟨c,f,c1,g⟩ := neighbour s b b1 x
  obtain ⟨r,i,r1,j⟩ := neighbour s c c1 b
  have hy := forcedThird s x b c r y n t u k f g b1 c1 i r1 j
  have hw := forcedThird s x b c r w l m v k f g b1 c1 i r1 j
  apply Classical.byContradiction;intro h
  have q := distanceTwo G y w x (Ne.symm h) u ((G.sym x w).trans v) r hy ((G.sym r w).trans hw)
  have d := noTriangle G x b c k f
  rw [q,G.sym c x,d] at i;omega

theorem packAt (s : Stable G z a) (x : V) (h : F z x=1) :
    3*freq G z a x≤S G.vs a := by
  unfold freq;rw [h,Int.one_mul];exact packing s x (outside s x h)
theorem widthCap (s : Stable G z a) (m : Int) (t : S G.vs a=5*m) (x : V) :
    3*freq G z a x≤5*m := by
  rcases fBit z x with e|e
  · have k := pos G.vs a (fun x => by have := s.1 x;omega)
    unfold freq;rw [e];omega
  rw [←t];exact packAt s x e
theorem cellCap (p : Pair G z z') (i j : I) (x : V) :
    3*freq G z (part z z' i j) x≤5*cell G z z' i j :=
  widthCap (stablePart p i j) _ (totalPart p i j) x


theorem capacityOne (s : Stable G z a) (u : Bit b) (r : ∀ y, b y=1 → a y=0 ∧ 3*A G a y=S G.vs a)
    (x : V) (e : a x=1) : A G b x≤1 := by
  apply Classical.byContradiction;intro p
  obtain ⟨y,h⟩ := existsBit G _ (markBit G u x) (show 0<A G b x by omega)
  obtain ⟨v,w,k⟩ := existsOther G _ (markBit G u x) (show 2≤A G b x by omega) y
  obtain ⟨j,l⟩ := (markIff G u x y).mp h
  obtain ⟨m,n⟩ := (markIff G u x v).mp w
  exact k (disjointPerfect s x v y e (r v n).1 (r v n).2 (r y l).1 (r y l).2
    ((G.sym v x).trans m) ((G.sym y x).trans j))

theorem perfectFamily (s : Stable G z a) (u : Bit b) (r : ∀ y, b y=1 → a y=0 ∧ 3*A G a y=S G.vs a)
    (m : Int) (t : S G.vs a=m) : m*S G.vs b≤3*m := by
  have h (x : V) : a x*A G b x≤a x := by
    rcases s.1 x with e|e
    · simp [e]
    rw [e,Int.one_mul];exact capacityOne s u r x e
  have k (x : V) : 3*(b x*A G a x)=m*b x := by
    rcases u x with e|e
    · simp [e]
    rw [e,Int.one_mul,Int.mul_one,(r x e).2,t]
  have d : dot G a (A G b)≤m := t ▸ mono G.vs h
  rw [pairing] at d
  have f := congrArg (S G.vs) (funext k)
  rw [scale,scale] at f;unfold dot at d;omega

def capSet (z z' : V → Zone) (i j : I) := meet (P z i) (P z' j)
def overlap (G : Graph V) (z z' : V → Zone) (i j : I) := dot G (P z i) (P z' j)
omit [DecidableEq V] in
theorem capBit (z z' : V → Zone) (i j : I) : Bit (capSet z z' i j) := by
  intro x;unfold capSet meet P ind;split <;> split <;> decide
omit [DecidableEq V] in
theorem capIff (z z' : V → Zone) (i j : I) (x : V) :
    capSet z z' i j x=1 ↔ z x=.block i ∧ z' x=.block j := by
  unfold capSet meet P ind;split <;> split <;> simp_all
theorem overlapNN (G : Graph V) (z z' : V → Zone) (i j : I) :
    0≤overlap G z z' i j := nonnegDot G (indBit z _) (indBit z' _)
variable (p : Pair G z z')
include p
theorem inside (i j : I) (y : V) (t : capSet z z' i j y=1) :
    part z z' i j y=0 ∧ A G (part z z' i j) y=5 := by
  obtain ⟨u,v⟩ := (capIff z z' i j y).mp t
  have h := onBlock p i j y u
  have k : F z y=1 := by unfold F;rw [evalB];simp [Q,ind,u]
  unfold freq at h
  rw [k,Int.one_mul,p.J.mono y j v] at h
  exact ⟨outside (stablePart p i j) y k,h⟩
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
  have u := perfectFamily (stablePart p i j) (capBit z z' i j) k 15 (by rw [totalPart p,h];decide)
  change S G.vs (capSet z z' i j)≤3;omega
theorem positiveWidth (i j : I) (h : 0<overlap G z z' i j) : 3≤cell G z z' i j := by
  by_cases a : cell G z z' i j≤2
  · rw [forbidden p i j a] at h;omega
  omega

#print axioms memberBound
#print axioms oneHot
#print axioms existsBit
#print axioms existsOther
#print axioms markBit
#print axioms markIff
#print axioms uniqueMark
#print axioms twoStep
#print axioms noTriangle
#print axioms atMostOne
#print axioms neighbour
#print axioms distanceTwo
#print axioms outside
#print axioms coverCaps
#print axioms sumCover
#print axioms packing
#print axioms tight
#print axioms perfect
#print axioms avoids
#print axioms forcedThird
#print axioms disjointPerfect
#print axioms packAt
#print axioms widthCap
#print axioms cellCap
#print axioms capacityOne
#print axioms perfectFamily
#print axioms capBit
#print axioms capIff
#print axioms overlapNN
#print axioms inside
#print axioms necessary
#print axioms forbidden
#print axioms atThree
#print axioms positiveWidth
end Packing603
