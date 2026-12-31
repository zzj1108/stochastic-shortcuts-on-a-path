import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
namespace S874

structure Geometry (V : Type) where
  A : V → V → Prop
  sym : ∀ {x y}, A x y → A y x
  tri : ∀ {x y z}, A x y → A x z → ¬ A y z
  unique : ∀ {x y a b}, x ≠ y → A x a → A y a → A x b → A y b → a=b

namespace Geometry
variable {V : Type} (G : Geometry V)

-- The oriented corner is A,x,B, and a,b is its matched edge.
-- A face step through C goes from (a,b) to (a',b').
def face (x A B C a b a' b' : V) : Prop :=
  G.A x C ∧ G.A A a ∧ G.A a b ∧ G.A b B ∧
  G.A A a' ∧ G.A a' b' ∧ G.A b' B ∧
  ∃ c, G.A C c ∧ G.A b c ∧ G.A a' c

-- Star order x,b,A,B,a,x on the fixed pentagon. This is an
-- edge-relation description. Externality is proved in the paper.
def lap (x A B a b C D : V) : Prop :=
  G.A x C ∧ G.A x D ∧ ∃ c a' b' t,
    G.A C c ∧ G.A b c ∧ G.A c a' ∧ G.A A a' ∧
    G.A a' b' ∧ G.A b' B ∧ G.A b' t ∧ G.A a t ∧ G.A D t

theorem cornerRotation (x A B a b C D : V)
    (h : G.A A a ∧ G.A a b ∧ G.A b B) :
    G.lap x A B a b C D ↔
    ∃ a' b', G.face x A B C a b a' b' ∧ G.face x A B D a' b' a b := by
  constructor
  · rintro ⟨p,q,c,u,v,t,f,r,s,j,k,l,m,n,o⟩
    exact ⟨u,v,⟨p,h.1,h.2.1,h.2.2,j,k,l,c,f,r,G.sym s⟩,
      q,j,k,l,h.1,h.2.1,h.2.2,t,o,m,n⟩
  · rintro ⟨u,v,⟨p,_,_,_,j,k,l,c,f,r,s⟩,q,_,_,_,_,_,_,t,o,m,n⟩
    exact ⟨p,q,c,u,v,t,f,r,G.sym s,j,k,l,m,n,o⟩

-- At a label used by two distinct far pairs, their other ends are
-- adjacent. The two meeting points therefore need different parents.
theorem splitParents {u v w t s z : V} (ne : u≠z)
    (uv : G.A u t) (vt : G.A v t) (us : G.A u s) (ws : G.A w s)
    (vw : G.A v w) (zt : G.A z t) (zs : G.A z s) : False := by
  have a := G.unique ne uv zt us zs
  subst s
  exact G.tri (G.sym vt) (G.sym ws) vw

-- For a four-label group, the two far partners of the fixed child
-- need not be adjacent. The contact cap separates their centres.
theorem distinctParents {u t s z : V} (ne : u≠z) (d : t≠s)
    (a : G.A u t) (b : G.A u s) (c : G.A z t) (e : G.A z s) : False :=
  d (G.unique ne a c b e)

structure Ring15 (G : Geometry V) where
  u : Fin 15 → V
  t : Fin 15 → V
  z : Fin 15 → V
  parent : Nat → V
  inj : ∀ {i j}, u i=u j → i=j
  atParent : ∀ i, G.A (u i) (parent (i.val%3))
  away : ∀ i j, t i ≠ parent (j%3)
  near : ∀ i, G.A (u i) (t i)
  next : ∀ i, G.A (u (i+1)) (t i)
  chord : ∀ i, G.A (u i) (u (i+2))
  branch : ∀ i, G.A (z i) (t i)
  external : ∀ i j, u i ≠ z j

namespace Ring15
variable {G : Geometry V} (R : G.Ring15)
theorem noRepeat (i : Fin 15) : R.t i≠R.t (i+1) := by
  intro e
  have a := R.near i
  rw [e] at a
  have c := R.next (i+1)
  rw [(by decide +kernel : ∀ j : Fin 15, j+1+1=j+2) i] at c
  exact G.tri (G.sym a) (G.sym c) (R.chord i)
theorem adjacent (i : Fin 15) : R.z i≠R.z (i+1) := by
  intro e
  have a := R.branch i
  rw [e] at a
  exact G.distinctParents (R.external _ _) (R.noRepeat i) (R.next i) (R.near _) a (R.branch _)

theorem separate {i j k : Fin 15} (r : i.val%3=j.val%3)
    (a : G.A (R.u i) (R.t k)) (b : G.A (R.u j) (R.t k)) : i=j := by
  have g := R.atParent i
  rw [r] at g
  exact R.inj (G.unique (R.away k j.val) (G.sym a) (G.sym g) (G.sym b) (G.sym (R.atParent j)))
theorem allDistinct (i j : Fin 15) (h : R.t i=R.t j) : i=j := by
  have a := R.near i
  have b := R.next i
  rw [h] at a b
  have p : ∀ i j : Fin 15, i.val%3=j.val%3 ∨ i.val%3=(j+1).val%3 ∨
      (i+1).val%3=j.val%3 := by decide +kernel
  rcases p i j with d|d|d
  · exact R.separate d a (R.near j)
  · have e := R.separate d a (R.next j)
    subst i
    exact False.elim (R.noRepeat j h.symm)
  · have e := R.separate d b (R.near j)
    subst j
    exact False.elim (R.noRepeat i h)

theorem threeParents : ∃ k, R.z k≠R.z 0 ∧ R.z k≠R.z 1 := by
  apply Classical.byContradiction
  intro h
  have step (i : Fin 15) : R.z i = R.z (i+2) := by
    have o : ∀ j, R.z j=R.z 0 ∨ R.z j=R.z 1 := by
      intro j
      by_cases e : R.z j=R.z 0
      · exact .inl e
      exact .inr (Classical.byContradiction fun f => h ⟨j,e,f⟩)
    have a := R.adjacent i
    have b := R.adjacent (i+1)
    rw [(by decide +kernel : ∀ j : Fin 15, j+1+1=j+2) i] at b
    rcases o i with e|e <;> rcases o (i+1) with f|f <;> rcases o (i+2) with g|g <;> first | exact e.trans g.symm | exact False.elim (a (e.trans f.symm)) | exact False.elim (b (f.trans g.symm))
  exact R.adjacent 0 ((step 0).trans ((step 2).trans ((step 4).trans ((step 6).trans
    ((step 8).trans ((step 10).trans ((step 12).trans (step 14))))))))
end Ring15
end Geometry


-- Two supplementary parents would alternate on the twelve missing pairs.
theorem opposite {V : Type} (f : Nat → V)
    (two : ∀ i j k, f i=f j ∨ f i=f k ∨ f j=f k)
    (diff : ∀ i, f i≠f (i+1)) (i : Nat) : f i=f (i+6) := by
  have step (j : Nat) : f j=f (j+2) :=
    ((two j (j+1) (j+2)).resolve_left (diff j)).resolve_right (diff (j+1))
  exact (step i).trans ((step (i+2)).trans (step (i+4)))

theorem noTwoSmall {V : Type} (G : Geometry V) (f g : Nat → V)
    (a : ∀ i j k, f i=f j ∨ f i=f k ∨ f j=f k)
    (b : ∀ i j k, g i=g j ∨ g i=g k ∨ g j=g k)
    (d : ∀ i, f i≠f (i+1)) (e : ∀ i, g i≠g (i+1))
    (i j : Nat) (x y : V) (xy : x≠y) (fg : f i≠g j)
    (h : G.A (f i) x) (k : G.A (g j) x)
    (l : G.A (f (i+6)) y) (m : G.A (g (j+6)) y) : False := by
  rw [←opposite f a d] at l
  rw [←opposite g b e] at m
  exact xy (G.unique fg h k l m)

-- Edge types record the ordered lengths of the claw orbits at the
-- two ends of a pentagon edge when its weight is less than twenty.
namespace Five
inductive Kind where
  | out4 | in4 | outLong | inLong | high | mid
  deriving DecidableEq, BEq, Repr
open Kind
def first : Kind → Nat
  | out4 | outLong => 3
  | in4 => 4
  | inLong => 5
  | _ => 0
def last : Kind → Nat
  | in4 | inLong => 3
  | out4 => 4
  | outLong => 5
  | _ => 0
def cap : Kind → Nat
  | out4 | in4 => 10
  | outLong | inLong => 8
  | high => 5
  | mid => 6
-- Mid means 20..23, high means >=24. A period-four end
-- must see a second twelve or a high. A longer end sees a high.
def ok (a b : Kind) : Bool :=
  match last a, first b with
  | 0, 0 => true
  | 0, 3 | 3, 0 => true
  | 0, _ => a==high
  | _, 0 => b==high
  | 3, 3 => !(a==in4 && b==out4)
  | 4, 4 => true
  | _, _ => false
def words (a b c d e : Kind) : Bool := ok a b && ok b c && ok c d && ok d e && ok e a
def tw (a : Kind) := if a==out4 || a==in4 then 1 else 0
instance (p : Kind → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p out4 ∧ p in4 ∧ p outLong ∧ p inLong ∧ p high ∧ p mid)
    ⟨fun ⟨h,i,j,k,l,m⟩ x => by cases x <;> assumption,fun h => ⟨h _,h _,h _,h _,h _,h _⟩⟩

theorem pentagon : ∀ a b c d e : Kind, words a b c d e = true →
    cap a+cap b+cap c+cap d+cap e ≤ 41 ∧
    tw a+tw b+tw c+tw d+tw e ≤ 3 := by decide +kernel

def lower : Kind → Nat
  | out4 | in4 => 12
  | outLong | inLong => 15
  | mid => 20
  | high => 24
theorem cost (a : Kind) (w : Nat) (low : lower a≤w) : 120 ≤ cap a*w := by
  cases a <;> simp [cap,lower] at * <;> omega

structure Mark where
  a : Kind
  b : Kind
  c : Kind
  d : Kind
  e : Kind
  compatible : words a b c d e = true
def points (z : Mark) := cap z.a+cap z.b+cap z.c+cap z.d+cap z.e
def total (L : List Mark) := (L.map points).sum
theorem perLabel (z : Mark) : points z ≤ 41 :=
  (pentagon z.a z.b z.c z.d z.e z.compatible).1
theorem openSum (L : List Mark) : total L ≤ 41*L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    have a := perLabel h
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Counts of short (two-cycle) and long open labels belong to the
-- same pentagon. Each long label has five heavy edges.
structure Record where
  fixed : Nat
  short : List Mark
  long : Nat
  labels : fixed+short.length+long=55
  pairs : 2 ∣ short.length
  noSingle : long=0 ∨ 3≤long
def score (D : Record) := total D.short + 30*D.long
theorem atPentagon (D : Record) : score D+8*D.fixed ≤ 2222 := by
  have a := openSum D.short
  have b := D.labels
  have c := D.pairs
  have d := D.noSingle
  unfold score
  omega
theorem across (L : List Record) :
    (L.map score).sum+8*(L.map Record.fixed).sum ≤ 2222*L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    have e := atPentagon h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

structure Edge where
  k : Kind
  w : Nat
  low : lower k ≤ w
def debit (E : Edge) := 2*(cap E.k*E.w)
theorem edgeFloor (L : List Edge) : 240*L.length≤(L.map debit).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    have a := cost h.k _ h.low
    simp only [List.map_cons,List.sum_cons,List.length_cons,debit] at *
    omega
theorem joint (H : List Record) (E : List Edge) (P I : Nat)
    (count : H.length=58094400) (f : (H.map Record.fixed).sum=12*P)
    (inc : I=E.length+15*P) (allocation : (E.map debit).sum=(H.map score).sum) :
    240*I≤129085756800+3504*P ∧ (537857321≤I → 0<P) := by
  have a := edgeFloor E
  have b := across H
  omega
theorem localSum (L : List Mark) (E : List Edge) (N : Nat)
    (labels : 5*L.length = 6*N) (alloc : (E.map debit).sum = total L) :
    200*E.length ≤ 41*N := by
  have a := openSum L
  have b := edgeFloor E
  omega
end Five


-- Row balance at small weight.
theorem smallCases (m n w : Nat) (d : 3≤m) (b : m≤n)
    (low : 3*n≤w) (upper : w<20)
    (six : n=6 → w=18 ∧ m=3) (five : n=5 → m=5 → 20≤w)
    (small : m≤4 → n≤5 → w=m*n ∧ m<n) :
    m=3 ∧ ((n=4 ∧ w=12) ∨ (n=5 ∧ w=15) ∨ (n=6 ∧ w=18)) := by
  by_cases r : n=6
  · have v := six r;omega
  have t := small (by omega) (by omega)
  rcases (show n=4 ∨ n=5 by omega) with rfl|rfl <;> omega

-- Opposite labels for the two extra incidences in the length-five case.
theorem charge25 (w cross ext rest : Nat) (split : w=10+cross+ext+rest)
    (reverse : 10≤cross) (contacts : 20≤cross+2*ext) : 25≤w := by omega
theorem remainder (w r : Nat) (split : w=12+r) (extra : r=0 ∨ 12≤r) :
    w=12 ∨ 24≤w := by omega

theorem mean18 (s t h m r q : Nat) (floor : 24*h≤m) (other : 20*r≤q)
    (marked : 30*s+36*t≤2*m) :
    18*(s+t+h+r) ≤ 15*s+18*t+m+q := by omega
theorem mean20 (t h m r q : Nat) (floor : 24*h≤m) (other : 20*r≤q)
    (marked : 36*t≤2*m) :
    20*(t+h+r) ≤ 18*t+m+q := by omega

theorem moreParents (a b c d : Nat)
    (pairs : 5≤a+b ∧ 5≤a+c ∧ 5≤a+d ∧ 5≤b+c ∧ 5≤b+d ∧ 5≤c+d) :
    11≤a+b+c+d := by omega

theorem shell (s l z e n : Nat)
    (sz : 56≤s) (extra : l≤z) (degrees : 4*s+84+z ≤ 2*e+l)
    (cost : 200*e≤41*n) (ten : 10∣n) : 760≤n := by omega

-- For a support with minimum degree five and every degree-five
-- neighbour of degree at least seven, 12 E is at least 35 s.
theorem density (e s a : Nat)
    (ind : 5*a ≤ e) (high : 6*s ≤ 2*e+a)
    (excess : 5*a ≤ 7*(2*e+a-6*s)) : 35*s ≤ 12*e := by omega
theorem tiny (s a h : Nat) (small : s≤38) (split : a+h≤s)
    (low : 0<a → 21≤a ∧ 21≤h) : a=0 := by omega
theorem regularCase (e s a n : Nat)
    (pop : 38≤s) (only : s=38 → a=0)
    (hi : 6*s≤2*e+a) (packing : 35*s≤12*e)
    (sum : 20*e≤3*n) (ten : 10∣n) : 760≤n := by omega
theorem fiveCase (e s n : Nat)
    (pop : 43≤s) (packing : 35*s≤12*e)
    (sum : 18*e≤3*n) (ten : 10∣n) : 760≤n := by omega

theorem count (c p : Nat) (h : p≤c)
    (v : 760*(c-p)+10*p≤2662660000) :
    760*c≤2662660000+750*p ∧ (3503501≤c → 0<p) := by omega

-- Conditional upper bounds, also valid for a union of chosen open
-- components if e counts their support edges WITH multiplicity.
theorem concentration (i p big e r : Nat)
    (otherEdges : i=15*p+e+r)
    (available : 10*p+big≤2662660000)
    (other : 200*r≤41*(2662660000-10*p-big)) :
    200*i+41*big≤109169060000+200*e+2590*p := by omega

theorem saving (large rest n e i p : Nat)
    (cap : large+rest+96*p≤2222*58094400)
    (cost : 30*n ≤ large)
    (edges : 240*(i-15*p-e)≤rest) :
    240*i+30*n≤129085756800+240*e+3504*p := by omega

theorem largest (i p n e : Nat) (edges : e≤92625)
    (a : 200*i+41*n≤109169060000+200*e+2590*p)
    (b : 240*i+30*n≤129085756800+240*e+3504*p) :
    200*i+41*n≤109187585000+2590*p ∧
    240*i+30*n≤129107986800+3504*p := by omega

theorem exampleLimit (i n : Nat)
    (a : 200*i+41*n≤109187585000)
    (large : 500000000≤i) (ten : 10∣n) : n≤224087430 := by omega

-- A normal form for the inputs still obtained on paper. The last
-- disjunction on small supports comes from two-layer expansion and
-- the exclusion of a six-regular Moore graph.
structure Interior (s e n : Nat) where
  a : Nat
  h : Nat
  split : a+h≤s
  ind : 5*a≤e
  hi : 6*s≤2*e+a
  excess : 5*a≤7*(2*e+a-6*s)
  small : s≤38 → 0<a → 21≤a ∧ 21≤h
  moore : a=0 → 38≤s
  l : Nat
  j : Nat
  g : Nat
  m : Nat
  r : Nat
  q : Nat
  classes : e=l+j+g+r
  weight : 3*n=15*l+18*j+m+q
  recv : 24*g≤m
  other : 20*r≤q
  marks : 30*l+36*j≤2*m
  ring : 0<l → 43≤s

theorem interiorBound {s e n : Nat} (D : Interior s e n) (ten : 10∣n) : 760≤n := by
  have pk := density e s D.a D.ind D.hi D.excess
  have ce := D.classes
  have w := D.weight
  by_cases l : D.l=0
  · have k := mean20 D.j D.g D.m D.r D.q D.recv D.other (by have := D.marks; omega)
    have sm (b : s≤38) := tiny s D.a D.h b D.split (D.small b)
    have pop : 38≤s := by
      by_cases t : s≤38
      · exact D.moore (sm t)
      omega
    exact regularCase e s D.a n pop (fun h => sm (by omega)) D.hi pk (by omega) ten
  · have k := mean18 D.l D.j D.g D.m D.r D.q D.recv D.other D.marks
    exact fiveCase e s n (D.ring (by omega)) pk (by omega) ten

theorem componentFloor (L : List Five.Mark) (E : List Five.Edge) (s n : Nat)
    (ten : 10∣n)
    (casesU : Nonempty (Interior s E.length n) ∨
      (56≤s ∧ 4*s+84≤2*E.length ∧ 5*L.length=6*n ∧
        (E.map Five.debit).sum=Five.total L)) : 760≤n := by
  rcases casesU with d|⟨sz,deg,labels,alloc⟩
  · obtain ⟨u⟩ := d
    exact interiorBound u ten
  · exact shell s 0 0 E.length n sz (by omega) (by omega)
      (Five.localSum L E n labels alloc) ten

theorem allComponents (openOrders : List Nat) (p : Nat)
    (mass : openOrders.sum+10*p=2662660000)
    (bounds : ∀ n ∈ openOrders, 760≤n) :
    760*(openOrders.length+p)≤2662660000+750*p ∧
    (3503501≤openOrders.length+p → 0<p) := by
  have sums (l : List Nat) (b : ∀ n ∈ l, 760≤n) : 760*l.length≤l.sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have h := b a (by simp)
      have k := ih (fun n hn => b n (by simp [hn]))
      simp only [List.length_cons,List.sum_cons]
      omega
  have t := sums openOrders bounds
  exact count _ _ (by omega) (by omega)

-- Transport an orbit across any one spoke, with no assumption on
-- the orbit size or component count.
def steps {X : Type} (f : X → X) : Nat → X → X
  | 0 => id
  | k+1 => fun x => f (steps f k x)

theorem rotate {X Y : Type} (f : X → X) (g : Y → Y) (u : X → Y)
    (inj : ∀ a b, u a=u b → a=b) (comm : ∀ a, u (f a)=g (u a))
    (a : X) (n : Nat) : steps f n a=a ↔ steps g n (u a)=u a := by
  have h : u (steps f n a)=steps g n (u a) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [steps, comm, ih]
  rw [←h]
  exact ⟨fun e => congrArg u e, inj _ _⟩

end S874

#print axioms S874.Geometry.cornerRotation
#print axioms S874.Geometry.splitParents
#print axioms S874.Geometry.distinctParents
#print axioms S874.Geometry.Ring15.noRepeat
#print axioms S874.Geometry.Ring15.adjacent
#print axioms S874.Geometry.Ring15.separate
#print axioms S874.Geometry.Ring15.allDistinct
#print axioms S874.Geometry.Ring15.threeParents
#print axioms S874.opposite
#print axioms S874.noTwoSmall
#print axioms S874.Five.pentagon
#print axioms S874.Five.cost
#print axioms S874.Five.perLabel
#print axioms S874.Five.openSum
#print axioms S874.Five.atPentagon
#print axioms S874.Five.across
#print axioms S874.Five.edgeFloor
#print axioms S874.Five.joint
#print axioms S874.Five.localSum
#print axioms S874.smallCases
#print axioms S874.charge25
#print axioms S874.remainder
#print axioms S874.mean18
#print axioms S874.mean20
#print axioms S874.moreParents
#print axioms S874.shell
#print axioms S874.density
#print axioms S874.tiny
#print axioms S874.regularCase
#print axioms S874.fiveCase
#print axioms S874.count
#print axioms S874.concentration
#print axioms S874.saving
#print axioms S874.largest
#print axioms S874.exampleLimit
#print axioms S874.interiorBound
#print axioms S874.componentFloor
#print axioms S874.allComponents
#print axioms S874.rotate
