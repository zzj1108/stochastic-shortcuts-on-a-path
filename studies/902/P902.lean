import Std
set_option maxHeartbeats 4000000
namespace S902
-- Vertex labels are natural numbers. No finiteness is needed in the geometric part.
structure G where
  adj : Nat → Nat → Prop
  symm : ∀ {x y}, adj x y → adj y x
  noTriangle : ∀ {x y z}, adj x y → adj x z → adj z y → False
  noSquare : ∀ {x y z w}, x ≠ y → adj x z → adj z y → adj x w → adj w y → z = w
  two : ∀ {x y}, x≠y → ¬adj x y → ∃ m, adj m x ∧ adj m y

def trim (g : G) (w : Nat) (p : Nat) : Prop := p≠w ∧ ¬g.adj w p
theorem distinct (g : G) {x y : Nat} (a : g.adj x y) : x≠y := by
  intro e
  subst y
  exact g.noTriangle a a a

theorem disjoint (g : G) {t z p q : Nat} (e : p≠q) (a : g.adj t p)
    (b : g.adj t q) (c : g.adj z p) (d : g.adj z q) : t=z :=
  g.noSquare e (g.symm a) b (g.symm c) d

theorem incompatible (g : G) {z p q : Nat} (a : g.adj z p) (b : g.adj z q) :
    ¬g.adj p q := fun h => g.noTriangle b a h

-- A branch consists of neighbours of a neighbour z of v, other than v itself.
def wing (g : G) (v z p : Nat) := g.adj z p ∧ p≠v

theorem away (g : G) {v z p : Nat} (a : g.adj v z) (b : wing g v z p) :
    ¬g.adj v p := fun h => g.noTriangle h a b.1

theorem split (g : G) {v z w p q : Nat} (a : g.adj v z) (b : g.adj v w)
    (d : z≠w) (u : wing g v z p) (t : wing g v w q) : p≠q := by
  intro e
  subst q
  exact u.2 (g.noSquare d u.1 (g.symm t.1) (g.symm a) b)

theorem clean (g : G) {v z w p : Nat} (a : g.adj v z) (b : g.adj v w)
    (d : z≠w) (u : wing g v z p) : trim g w p :=
  ⟨fun e => away g a u (e.symm ▸ b),fun h => split g a b d u ⟨h,u.2⟩ rfl⟩

theorem mate (g : G) {v z w p : Nat} (a : g.adj v z) (b : g.adj v w)
    (d : z≠w) (u : wing g v z p) :
    ∃ q, wing g v w q ∧ g.adj p q ∧ ∀ r, wing g v w r → g.adj p r → q=r := by
  obtain ⟨n,h⟩ := clean g a b d u
  obtain ⟨q,t,s⟩ := g.two (Ne.symm n) h
  have nv : q≠v := fun e => away g a u (e ▸ s)
  exact ⟨q,⟨g.symm t,nv⟩,g.symm s,fun _ i j =>
    g.noSquare n (g.symm s) t j (g.symm i.1)⟩

theorem offDiag (g : G) {v z w p q s : Nat} (a : g.adj v z) (b : g.adj v w)
    (d : z≠w) (u : wing g v z p) (t : wing g v w q) (h : wing g v w s)
    (m : g.adj p q) (n : q≠s) : ¬g.adj p s :=
  fun k => n (g.noSquare (clean g a b d u).1 m (g.symm t.1) k (g.symm h.1))

theorem third (g : G) {v z w p s x : Nat} (a : g.adj v z) (b : g.adj v w)
    (d : z≠w) (u : wing g v z p) (h : wing g v w s)
    (i : g.adj x p) (j : g.adj x s) :
    ∃ k, g.adj v k ∧ k≠z ∧ k≠w ∧ wing g v k x := by
  have xv : x≠v := fun e => away g a u (e ▸ i)
  have xz : x≠z := fun e => (clean g b a d.symm h).2 (e ▸ j)
  have xw : x≠w := fun e => (clean g a b d u).2 (e ▸ i)
  have far : ¬g.adj v x := fun e =>
    xz (g.noSquare u.2 (g.symm i) (g.symm e) (g.symm u.1) (g.symm a))
  obtain ⟨k,r,t⟩ := g.two xv.symm far
  exact ⟨k,g.symm r,fun e => g.noTriangle u.1 (e ▸ t) i,
    fun e => g.noTriangle h.1 (e ▸ t) j,⟨t,xv⟩⟩

def pet (g : G) :=
  ∃ a b c d e f h i j k : Nat, [a,b,c,d,e,f,h,i,j,k].Nodup ∧
   g.adj a b ∧ g.adj b c ∧ g.adj c d ∧ g.adj d e ∧ g.adj e a ∧
   g.adj a f ∧ g.adj b h ∧ g.adj c i ∧ g.adj d j ∧ g.adj e k ∧
   g.adj f i ∧ g.adj i k ∧ g.adj k h ∧ g.adj h j ∧ g.adj j f

-- No supplied distance tags or distinctness certificate for the ten vertices.
theorem reverse (g : G) {v z w k p q r s x y : Nat}
    (a : g.adj v z) (b : g.adj v w) (c : g.adj v k) (d : z≠w) (e : k≠z) (f : k≠w)
    (P : wing g v z p) (Q : wing g v w q) (R : wing g v z r) (S : wing g v w s)
    (X : wing g v k x) (Y : wing g v k y) (pr : p≠r) (qs : q≠s)
    (pq : g.adj p q) (rs : g.adj r s)
    (xp : g.adj x p) (xs : g.adj x s) (yr : g.adj y r) (yq : g.adj y q) : pet g := by
  have xy : x≠y := by
    intro he
    subst y
    exact g.noTriangle pq (g.symm xp) yq
  refine ⟨z,p,q,w,v,r,x,y,s,k,?_,P.1,pq,g.symm Q.1,g.symm b,a,R.1,g.symm xp,
    g.symm yq,S.1,c,g.symm yr,g.symm Y.1,X.1,xs,g.symm rs⟩
  have := distinct g a
  have := distinct g b
  have := distinct g c
  have F {i l t : Nat} (n : g.adj v i) (o : g.adj v l) (u : wing g v l t) : i≠t :=
    fun he => away g o u (he ▸ n)
  have := F a a P
  have := F a a R
  have := F a b Q
  have := F a b S
  have := F a c X
  have := F a c Y
  have := F b a P
  have := F b a R
  have := F b b Q
  have := F b b S
  have := F b c X
  have := F b c Y
  have := F c a P
  have := F c a R
  have := F c b Q
  have := F c b S
  have := F c c X
  have := F c c Y
  have := split g a b d P Q
  have := split g a b d P S
  have := split g a b d R Q
  have := split g a b d R S
  have := split g c a e X P
  have := split g c a e X R
  have := split g c a e Y P
  have := split g c a e Y R
  have := split g c b f X Q
  have := split g c b f X S
  have := split g c b f Y Q
  have := split g c b f Y S
  have := P.2
  have := Q.2
  have := R.2
  have := S.2
  have := X.2
  have := Y.2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true, and_true]
  repeat' first | constructor | assumption | exact Ne.symm (by assumption)

def tot {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum
abbrev Arm := Nat × Nat
variable {g : G}
-- Consecutive stride-four reversal tests, through the same parent D.
-- The first and fourth children lie in the same original branch R.
def through (g : G) (v D a b : Nat) :=
  ∃ t, wing g v D t ∧ g.adj t a ∧ g.adj t b

theorem spacing (g : G) {v D R a b c d : Nat}
    (vd : g.adj v D) (vr : g.adj v R) (dr : D≠R)
    (A : wing g v R a) (B : b≠D) (C : c≠D) (L : wing g v R d)
    (i : through g v D a b) (j : through g v D b c) (k : through g v D c d) :
    a=d := by
  obtain ⟨t,x,ta,tb⟩ := i
  obtain ⟨u,y,ub,uc⟩ := j
  obtain ⟨s,z,sc,sd⟩ := k
  have eq := g.noSquare B (g.symm tb) (g.symm x.1) (g.symm ub) (g.symm y.1)
  subst u
  have eq' := g.noSquare C (g.symm uc) (g.symm x.1) (g.symm sc) (g.symm z.1)
  subst s
  exact g.noSquare (clean g vd vr dr x).1 ta (g.symm A.1) sd (g.symm L.1)

open Classical in
noncomputable def hit (g : G) (v D : Nat) (p : Arm) : Nat :=
  if through g v D p.1 p.2 then 1 else 0

structure Window (g : G) (v D : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  R : Nat
  vd : g.adj v D
  vr : g.adj v R
  dr : D≠R
  A : wing g v R a
  B : b≠D
  C : c≠D
  L : wing g v R d
  diff : a≠d

variable {v D : Nat}
def firstPair (u : Window g v D) := (u.a,u.b)
def secondPair (u : Window g v D) := (u.b,u.c)
def thirdPair (u : Window g v D) := (u.c,u.d)

theorem noThree (u : Window g v D) :
    hit g v D (firstPair u)+hit g v D (secondPair u)+hit g v D (thirdPair u)≤2 := by
  have n := spacing g u.vd u.vr u.dr u.A u.B u.C u.L
  have d := u.diff
  simp only [hit,firstPair,secondPair,thirdPair]
  split <;> split <;> split <;> first | omega | exact (d (n (by assumption) (by assumption) (by assumption))).elim

theorem permSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem windowSum (xs : List (Window g v D)) :
    tot (xs.map firstPair) (hit g v D)+tot (xs.map secondPair) (hit g v D)+
    tot (xs.map thirdPair) (hit g v D) ≤ 2*xs.length := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := noThree x
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

-- Above, the graph primitives, Petersen embedding and shift arguments
-- are adapted from P901.lean.
theorem strideBound (xs : List (Window g v D))
    (j : (xs.map secondPair).Perm (xs.map firstPair))
    (k : (xs.map thirdPair).Perm (xs.map firstPair)) :
    3*tot (xs.map firstPair) (hit g v D) ≤ 2*xs.length := by
  have t := windowSum xs
  have h : tot (xs.map secondPair) (hit g v D)=tot (xs.map firstPair) (hit g v D) :=
    permSum (j.map _)
  have l : tot (xs.map thirdPair) (hit g v D)=tot (xs.map firstPair) (hit g v D) :=
    permSum (k.map _)
  omega

theorem mergeMiddle (g : G) {v D a b c : Nat} (bd : b≠D)
    (i : through g v D a b) (j : through g v D b c) :
    ∃ t, wing g v D t ∧ g.adj t a ∧ g.adj t b ∧ g.adj t c := by
  obtain ⟨t,x,ta,tb⟩ := i
  obtain ⟨u,y,ub,uc⟩ := j
  have eq := g.noSquare bd (g.symm tb) (g.symm x.1) (g.symm ub) (g.symm y.1)
  subst u
  exact ⟨t,x,ta,tb,uc⟩

theorem nineBan (g : G) {v D a b c : Nat} (bd : b≠D)
    (i : through g v D a b) (j : through g v D b c) : ¬g.adj a c := by
  obtain ⟨_,_,ta,_,tc⟩ := mergeMiddle g bd i j
  exact incompatible g ta tc

theorem flat (g : G) {v D a b c : Nat} (bd : b≠D)
    (i : through g v D a b) (j : through g v D b c) : through g v D c a := by
  obtain ⟨t,x,ta,_,tc⟩ := mergeMiddle g bd i j
  exact ⟨t,x,tc,ta⟩

-- A reused parent on consecutive residual pairs forces an existing
-- middle to be its child.
-- A 9-word is read in ordinary order. This checks one arm.
-- Apply it with the three rotations 0,1,2.
theorem nine (a b c d e f g h i : Nat)
    (ab : a+e≤1) (bc : b+f≤1) (cd : c+g≤1) (de : d+h≤1)
    (ef : e+i≤1) (fg : f+a≤1) (gh : g+b≤1) (hi : h+c≤1) (ia : i+d≤1) :
    a+b+c+d+e+f+g+h+i≤4 ∧
    (a+b+c+d+e+f+g+h+i=4 → 2≤a+b ∨ 2≤d+e ∨ 2≤g+h) := by omega

def Column (a : Nat) := a=0 ∨ a=1 ∨ a=3

theorem profile (a b c d : Nat) (A : Column a) (B : Column b)
    (C : Column c) (D : Column d) (order : d≤c ∧ c≤b ∧ b≤a) :
    a+b+c+d≤8 ∨ (a=3 ∧ b=3 ∧ c=3 ∧ (d=0 ∨ d=1 ∨ d=3)) := by
  unfold Column at *
  omega

-- The internal-child test at a marked track has chords between
-- d_(j-3) and d_(j-1). Here we check the two-chord obstruction.
theorem childClash (g : G) {l m r a b c : Nat}
    (la : g.adj l a) (lb : g.adj l b) (rb : g.adj r b) (rc : g.adj r c)
    (lm : g.adj l m) (mr : g.adj m r) (mb : m≠b) (ac : g.adj a c) : False := by
  have eq := g.noSquare mb (g.symm lm) lb mr rb
  subst r
  exact incompatible g la rc ac

-- Matchings make extension from both ends of a claw segment unique.
theorem forcedLink (g : G) {v z w a b p q u t : Nat}
    (va : ¬g.adj v a) (vb : ¬g.adj v b)
    (vz : g.adj v z) (vw : g.adj v w)
    (P : g.adj z p) (U : g.adj z u) (Q : g.adj w q) (T : g.adj w t)
    (ap : g.adj a p) (au : g.adj a u) (bq : g.adj b q) (bt : g.adj b t)
    (ut : g.adj u t) : g.adj p q := by
  have az : a≠z := fun e => va (e.symm ▸ vz)
  have bw : b≠w := fun e => vb (e.symm ▸ vw)
  have e := g.noSquare az ap (g.symm P) au (g.symm U)
  have f := g.noSquare bw bq (g.symm Q) bt (g.symm T)
  exact e.symm ▸ f.symm ▸ ut

theorem childCount (a b c d e f g h i : Nat)
    (ac : a+c≤1) (bd : b+d≤1) (ce : c+e≤1) (df : d+f≤1) (eg : e+g≤1)
    (fh : f+h≤1) (gi : g+i≤1) (ha : h+a≤1) (ib : i+b≤1) :
    a+b+c+d+e+f+g+h+i≤4 ∧
    (a=1 → d=1 → g=1 → b+c+e+f+h+i=0) := by omega

-- A fixed track. q counts runs of three equal colours (cyclic starts).
-- b counts marked internal children on a period-three track.
theorem filled (E b : Nat) (full : b=3) (coverAll : 3*b+E=9) : E=0 := by omega

theorem threePrice (h m q b a E : Nat) (covering : 2*b+E≤9)
    (profile3 : (a=3 ∧ h≤3 ∧ E=0 ∧ b=3) ∨
      (a=0 ∧ (h≤3 ∨ (h=4 ∧ 3≤m ∧ 2≤q)))) :
    240*h+48*9+18*b+30*a+2*m+6*E ≤ 144*9+48*m+18*q := by omega

-- Retention of core vertices across slides of a long pentagon.
-- The marked case is checked with the distinguished edge at a,b.
namespace Slide
def ht (p : Bool) := if p then 1 else 0
def cleanTurn (a c d f : Bool) := ht (!(a||c||d||f))
def far (a c d f : Bool) := ht (a && !(c||d||f))
def adjMark (a b f : Bool) := ht (!a && (b||f))
def marked (a b c d e f : Bool) : Bool :=
  let next := cleanTurn a c d f + cleanTurn b c e f
  let B := adjMark a b f + adjMark b a c
  let E := far d f a b + far e a b c
  !(a||b||c||d||e||f) || decide (2 + next ≤ 4*B + 2*ht (a&&b) + 3*E)

theorem six : ∀ a b c d e f : Bool, marked a b c d e f = true := by decide +kernel

-- At a clean source, z counts slots leading to clean targets.
-- At a marked source it also pays for both incoming slots.
structure Site where
  clear : Bool
  z : Nat
  fee : Nat
  cap : z≤2
  localFee : z + 2*ht (!clear) ≤ fee

theorem payments (xs : List Site) :
    tot xs Site.z + 2*tot xs (fun p => ht (!p.clear)) ≤ tot xs Site.fee := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := x.localFee
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem allSlots (xs : List Site) :
    tot xs (fun p => 2*ht p.clear) + 2*tot xs (fun p => ht (!p.clear)) = 2*xs.length := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have e : ht x.clear + ht (!x.clear) = 1 := by cases x.clear <;> decide
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem turnBound (xs : List Site)
    (rev : (xs.map Site.z).sum = (xs.map (fun p => 2*ht p.clear)).sum) :
    2*xs.length ≤ tot xs Site.fee := by
  have h := payments xs
  have k := allSlots xs
  unfold tot at *
  omega
end Slide

-- Six consecutive preferred-colour bits, first bit most significant.
namespace Binary
def pot : List Nat := [32,32,32,35,27,27,30,30,27,27,27,30,20,20,24,24,
  20,20,15,15,15,15,10,10,5,5,0,0,8,8,4,4]
open Slide
def phi (x y z t u : Bool) :=
  pot[16*ht x+8*ht y+4*ht z+2*ht t+ht u]?.getD 0

def side (x y z t : Bool) := if y && (x||z) then 4 else ht (!(z&&t))
def val (x y z t u v : Bool) :=
  if y && u then 0 else side x y z t + side v u t z

def slack (x y z t u v : Bool) :=
  20 + 18*ht (x&&y&&z) + phi y z t u v -
    (30*ht x + val x y z t u v + phi x y z t u)

theorem potential : ∀ x y z t u v : Bool,
    30*ht x + val x y z t u v + phi x y z t u + slack x y z t u v =
    20 + 18*ht (x&&y&&z) + phi y z t u v := by decide +kernel

-- A preferred maximal eight-run has a left margin of four zeros and
-- a right margin of at least two. The indicated starts are -4 through 4.
def get (w : List Bool) (i : Nat) := w[i]?.getD false
def localSlack (w : List Bool) (i : Nat) :=
  slack (get w i) (get w (i+1)) (get w (i+2)) (get w (i+3)) (get w (i+4)) (get w (i+5))
def block := List.replicate 4 false ++ List.replicate 8 true ++ List.replicate 2 false

theorem eightSlack : (List.range 9).map (localSlack block)=[18,10,10,0,8,8,8,8,8] ∧
    tot (List.range 9) (localSlack block)=78 := by decide +kernel

structure Step where
  x : Bool
  y : Bool
  z : Bool
  t : Bool
  u : Bool
  v : Bool
def hits (s : Step) := ht s.x
def triple (s : Step) := ht (s.x && s.y && s.z)
def fee (s : Step) := val s.x s.y s.z s.t s.u s.v
def loss (s : Step) := slack s.x s.y s.z s.t s.u s.v
def before (s : Step) := phi s.x s.y s.z s.t s.u
def after (s : Step) := phi s.y s.z s.t s.u s.v

theorem walk (xs : List Step) :
    30*tot xs hits + tot xs fee + tot xs before + tot xs loss =
    20*xs.length + 18*tot xs triple + tot xs after := by
  induction xs with
  | nil => simp [tot]
  | cons s xs ih =>
    have h : 30*hits s + fee s + before s + loss s = 20 + 18*triple s + after s :=
      potential s.x s.y s.z s.t s.u s.v
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem cycle (xs : List Step) (closed : (xs.map before).Perm (xs.map after)) :
    30*tot xs hits + tot xs fee + tot xs loss = 20*xs.length + 18*tot xs triple := by
  have := walk xs
  have := permSum closed
  unfold tot at *
  omega
end Binary
namespace Colour
open Slide Binary
def tag (x D : Nat) : Bool := x==D
def extra (x y D : Nat) := ht (x==y && x != D)
def turn (x y z t : Nat) :=
  if x=y ∨ y=z then 4 else ht (z != t)

-- The cost of a long endpoint is four for a marked neighbour,
-- one for an unmarked next branch and no marked neighbour, else zero.
theorem sideCost (x y z t D : Nat) :
    turn x y z t ≤ side (tag x D) (tag y D) (tag z D) (tag t D) +
    4*(extra x y D+extra y z D) := by
  simp only [turn,side,tag,extra,ht]
  by_cases xy : x=y
  · subst x
    by_cases p : y=D <;> simp [p,Ne.symm] <;> omega
  by_cases yz : y=z
  · subst z
    by_cases p : y=D <;> simp [p] <;> omega
  by_cases zt : z=t
  · subst t; simp [xy,yz]
  by_cases eq : z=D
  · have h : t≠D := fun e => zt (eq.trans e.symm)
    simp [xy,yz,zt,eq,h,h.symm] <;> split <;> omega
  · simp [xy,yz,zt,eq] <;> split <;> omega

def pairFee (x y z t u v : Nat) :=
  if y=u then 0 else turn x y z t + turn v u t z
theorem bothEnds (x y z t u v D : Nat) :
    pairFee x y z t u v ≤
    val (tag x D) (tag y D) (tag z D) (tag t D) (tag u D) (tag v D) +
      4*(extra x y D+extra y z D+extra v u D+extra u t D) := by
  by_cases h : y=u
  · simp [pairFee,h]
  have e : (tag y D && tag u D) = false := by
    by_cases a : y=D
    · have b : u≠D := fun b => h (a.trans b.symm)
      simp [tag,b]
    · simp [tag,a]
  have := sideCost x y z t D
  have := sideCost v u t z D
  simp only [pairFee,val,if_neg h,e,Bool.false_eq_true,if_false]
  omega

def eqn (x y : Nat) := ht (x==y)
def missed (x y D : Nat) := ht (x != D && y != D)
theorem splitCost (x y D : Nat) :
    1 + eqn x y = ht (tag x D) + ht (tag y D) + missed x y D + extra x y D := by
  by_cases p : x=D <;> by_cases q : y=D <;> by_cases s : x=y <;>
    simp_all [eqn,tag,ht,missed,extra]
end Colour

-- Outside periods three and the three exceptional four-profiles.
-- u8 and w7 are maximal runs, u8=fav+other; the data specify
-- placements and colour counts, not a bound on total coverage.
structure Ordinary where
  xs : List Binary.Step
  cyclic : (xs.map Binary.before).Perm (xs.map Binary.after)
  m : Nat
  q : Nat
  fee : Nat
  fav : Nat
  other : Nat
  w7 : Nat
  gaps : Nat
  extra : Nat
  cap : 3*tot xs Binary.hits ≤ 2*xs.length
  split : xs.length+m=2*tot xs Binary.hits+gaps+extra
  gapSlots : 3*(fav+other+w7)≤gaps
  tripleSlots : tot xs Binary.triple + 6*other≤q
  slackSlots : 78*fav≤tot xs Binary.loss
  fees : fee≤tot xs Binary.fee+16*extra

theorem ordinaryPrice (p : Ordinary) :
    240*tot p.xs Binary.hits + p.fee + 222*(p.fav+p.other) + 144*p.w7 ≤
      144*p.xs.length + 48*p.m + 18*p.q := by
  have := Binary.cycle p.xs p.cyclic
  have := p.cap
  have := p.split
  have := p.gapSlots
  have := p.tripleSlots
  have := p.slackSlots
  have := p.fees
  omega

-- Four of the twelve slots are normalized as the last column.
def mask (k : Nat) (i : Nat) := i%4  !=  3 || (k==10 && i%12==3)
def pairs (k : Nat) :=
  tot (List.range 12) fun i => Slide.ht (mask k i && mask k (i+1))
def triples (k : Nat) :=
  tot (List.range 12) fun i => Slide.ht (mask k i && mask k (i+1) && mask k (i+2))
theorem highProfiles : pairs 10=8 ∧ triples 10=6 ∧ pairs 9=6 ∧ triples 9=3 := by
  decide +kernel

theorem longEnds (n h ell fee : Nat)
    (changes : ell+2*h≤2*n) (ends : fee≤8*ell) : fee+16*h≤16*n := by omega

theorem tenPrice (m q fee : Nat) (e : 8≤m) (t : 6≤q) (k : fee≤32) :
    240*10+fee ≤ 144*12+48*m+18*q+212 := by omega

theorem ninePrice (m q fee : Nat) (e : 6≤m) (t : 3≤q) (k : fee≤48) :
    240*9+fee ≤ 144*12+48*m+18*q+138 := by omega

theorem specialPrice : 240*12 ≤ 144*12+48*12+18*12+30*12 := by decide

-- Three circular side words of length k, split at changes into runs.
-- A constant side has one piece and zero changes.
theorem lengths (xs : List Nat) (h : Nat) (bound : ∀ x ∈ xs, x≤h) :
    xs.sum≤xs.length*h := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (by simp)
    have b := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

structure Side (k h : Nat) where
  runs : List Nat
  count : Nat
  total : runs.sum=k
  pieces : ∀ x ∈ runs, x≤h
  changes : (count=0 ∧ runs.length=1) ∨ (runs.length=count ∧ 2≤count)

theorem shortSide {k h : Nat} (s : Side k h) (j : Nat)
    (pos : 1≤j) (b : s.count≤j) : k≤j*h := by
  have w := lengths s.runs h s.pieces
  have r := s.changes
  have t := s.total
  have a : s.runs.length≤j := by omega
  exact t ▸ Nat.le_trans w (Nat.mul_le_mul_right h a)

theorem sideBound {k h : Nat} (a b c : Side k h) (j : Nat)
    (pos : 1≤j) (low : a.count+b.count+c.count<3*(j+1)) : k≤j*h := by
  by_cases x : a.count≤j
  · exact shortSide a j pos x
  by_cases y : b.count≤j
  · exact shortSide b j pos y
  exact shortSide c j pos (by omega)

theorem lowerTrack {k h : Nat} (a b c : Side k h) (maxK : k≤56) :
    17*(3*k) ≤ 84*h + 140*(a.count+b.count+c.count) := by
  have f := sideBound a b c
  have := f 1 (by decide)
  have := f 2 (by decide)
  have := f 3 (by decide)
  have := f 4 (by decide)
  have := f 5 (by decide)
  have := f 6 (by decide)
  omega
-- A record keeps only the fields needed by the global double counts.
-- n,h,m,q as in the text; m3 = n on a marked track. a and s are
-- received and sent special contacts. u,w count long runs.
structure Row where
  n : Nat
  h : Nat
  m : Nat
  q : Nat
  m3 : Nat
  b : Nat
  a : Nat
  s : Nat
  u : Nat
  w : Nat
  t : Nat
  r : Nat
  fee : Nat

inductive Evidence : Row → Prop where
  | three (h m q b a E : Nat) (covering : 2*b+E≤9)
      (form : (a=3 ∧ h≤3 ∧ E=0 ∧ b=3) ∨
        (a=0 ∧ (h≤3 ∨ (h=4 ∧ 3≤m ∧ 2≤q)))) :
      Evidence ⟨9,h,m,q,9,b,a,0,0,0,0,0,2*m+6*E⟩
  | special : Evidence ⟨12,12,12,12,0,0,0,12,0,0,0,0,0⟩
  | ten (m q fee : Nat) (e : 8≤m) (t : 6≤q) (k : fee≤32) :
      Evidence ⟨12,10,m,q,0,0,0,0,0,0,1,0,fee⟩
  | nine (m q fee : Nat) (e : 6≤m) (t : 3≤q) (k : fee≤48) :
      Evidence ⟨12,9,m,q,0,0,0,0,0,0,0,1,fee⟩
  | ordinary (p : Ordinary) :
      Evidence ⟨p.xs.length,tot p.xs Binary.hits,p.m,p.q,0,0,0,0,
        p.fav+p.other,p.w7,0,0,p.fee⟩

def debit (f : Row) :=
  240*f.h+48*f.m3+18*f.b+30*f.a+f.fee+222*f.u+144*f.w
def credit (f : Row) :=
  144*f.n+48*f.m+18*f.q+30*f.s+212*f.t+138*f.r

theorem trackPrice {f : Row} (h : Evidence f) : debit f≤credit f := by
  cases h with
  | three _ _ _ _ _ _ c h =>
    have := threePrice _ _ _ _ _ _ c h
    simp only [debit,credit]; omega
  | special => decide
  | ten _ _ _ e t k =>
    have := tenPrice _ _ _ e t k
    simp only [debit,credit]; omega
  | nine _ _ _ e t k =>
    have := ninePrice _ _ _ e t k
    simp only [debit,credit]; omega
  | ordinary p =>
    have := ordinaryPrice p
    simp only [debit,credit]; omega

structure Track where
  f : Row
  ev : Evidence f
  k : Nat
  size : f.n=3*k
  cap : k≤56
  A : Side k f.h
  B : Side k f.h
  C : Side k f.h
def changes (x : Track) := x.A.count+x.B.count+x.C.count

theorem lowSum (xs : List Track) :
    17*tot (xs.map Track.f) Row.n ≤ 84*tot (xs.map Track.f) Row.h + 140*tot xs changes := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have h : 17*x.f.n ≤ 84*x.f.h+140*changes x := by
      rw [x.size]; exact lowerTrack x.A x.B x.C x.cap
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

open Row
theorem priceSum (xs : List Row) (ev : ∀ x ∈ xs, Evidence x) :
    240*tot xs h+48*tot xs m3+18*tot xs b+30*tot xs a+
      tot xs fee+222*tot xs u+144*tot xs w ≤
    144*tot xs n+48*tot xs m+18*tot xs q+30*tot xs s+212*tot xs t+138*tot xs r := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have i := ih (fun y hy => ev y (List.mem_cons_of_mem _ hy))
    have j := trackPrice (ev x (by simp))
    simp only [tot,List.map_cons,List.sum_cons,debit,credit] at i j ⊢
    omega

-- Input to the summation. The paper constructs these correspondences
-- by sliding marked core positions and recovering the sources of runs.
structure Ledger where
  tracks : List Track
  sites : List Slide.Site
  bijective : (sites.map Slide.Site.z).sum =
    (sites.map (fun p => 2*Slide.ht p.clear)).sum
  sides : tot tracks changes = sites.length
  transfer : tot sites Slide.Site.fee ≤ tot (tracks.map Track.f) fee
  switchEnds : tot (tracks.map Track.f) m = tot (tracks.map Track.f) m3
  distanceTwo : tot (tracks.map Track.f) q = tot (tracks.map Track.f) b
  contacts : tot (tracks.map Track.f) s = tot (tracks.map Track.f) a
  source8 : tot (tracks.map Track.f) t ≤ tot (tracks.map Track.f) u
  source7 : tot (tracks.map Track.f) r ≤ tot (tracks.map Track.f) w

def N (l : Ledger) := tot (l.tracks.map Track.f) n
def H (l : Ledger) := tot (l.tracks.map Track.f) h
def L (l : Ledger) := l.sites.length

theorem sandwich (l : Ledger) :
    17*N l ≤ 84*H l+140*L l ∧
    120*H l+L l+5*tot (l.tracks.map Track.f) t+3*tot (l.tracks.map Track.f) r ≤ 72*N l := by
  have lo := lowSum l.tracks
  have hi := priceSum (l.tracks.map Track.f) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.ev)
  have := Slide.turnBound l.sites l.bijective
  have := l.sides
  have := l.transfer
  have := l.switchEnds
  have := l.distanceTwo
  have := l.contacts
  have := l.source8
  have := l.source7
  unfold N H L
  omega

theorem oddLabels (pairs others : Nat) (size : 2*pairs+others=55)
    (cycles : others=0 ∨ 3≤others) : 3≤others := by omega

theorem minPositions (xs : List Nat) (p : ∀ x ∈ xs, 3≤x) : 3*xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := p x (by simp)
    have := ih (fun y hy => p y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons]; omega

theorem degree57 (l : Ledger) (size : N l=3250*(57*56*55/6)*168)
    (labels : List Nat) (pentagons : labels.length=58094400)
    (count : L l=5*labels.sum) (valid : ∀ x ∈ labels, 3≤x) :
    871416000≤L l ∧ H l≤9578314200 ∧ 6397645800+H l≤N l ∧
    9699690000≤3*H l+5*L l ∧ (L l=871416000 → 1780870000≤H l) := by
  have := sandwich l
  have := minPositions labels valid
  omega

theorem distribution (lo hi c : Nat) (units : lo+hi=95095000)
    (size : 4*lo+101*hi≤c) (cap : c≤9578314200) :
    270937≤lo := by omega

-- Restoring the period-two and fixed-point populations gives a test
-- valid even when the host contains Petersen subgraphs.
structure Pentagon where
  fixed : Nat
  transpositions : Nat
  other : Nat
  size : fixed+2*transpositions+other=55
  large : other=0 ∨ 3≤other

theorem pentagonDeficit (x : Pentagon) : 3≤x.other+3*x.fixed := by
  have := x.size
  have := x.large
  omega

theorem pencil (xs : List Pentagon) :
    3*xs.length≤tot xs Pentagon.other+3*tot xs Pentagon.fixed := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := pentagonDeficit x
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem copies (l : Ledger) (P : Nat) (slots : N l+60*P=15975960000)
    (xs : List Pentagon) (size : xs.length=58094400)
    (fixed : tot xs Pentagon.fixed=12*P) (long : L l=5*tot xs Pentagon.other) :
    67897830000 ≤ 255*P+21*H l+35*L l ∧
    120*H l+L l+4320*P≤1150269120000 ∧
    871416000≤L l+180*P ∧ 120*H l+4140*P≤1149397704000 := by
  have := sandwich l
  have := pencil xs
  omega

theorem positiveTest (l : Ledger) (P : Nat) (slots : N l+60*P=15975960000)
    (small : 21*H l+35*L l<67897830000) : 1≤P := by
  have := sandwich l
  omega

-- On a cyclic track, a flag at i has a backward and a forward slide.
-- Reindexing is a permutation, so slots with clean destinations
-- have cardinality twice the number of clean sites.
theorem twoDirections (a b c : List Nat) (left : a.Perm b) (right : c.Perm b) :
    a.sum+c.sum = 2*b.sum := by
  have := permSum left
  have := permSum right
  omega

-- Numerical side conditions used by the word tests.
theorem tripleAtFour (a b c d e f g h i : Nat)
    (ab : a+e≤1) (bc : b+f≤1) (cd : c+g≤1) (de : d+h≤1)
    (ef : e+i≤1) (fg : f+a≤1) (gh : g+b≤1) (hi : h+c≤1) (ia : i+d≤1)
    (total : a+b+c+d+e+f+g+h+i=4) :
    a+b+c+d=4 ∨ b+c+d+e=4 ∨ c+d+e+f=4 ∨ d+e+f+g=4 ∨ e+f+g+h=4 ∨
      f+g+h+i=4 ∨ g+h+i+a=4 ∨ h+i+a+b=4 ∨ i+a+b+c=4 := by omega

theorem fourGap (a b c : Nat) (A : a=1) (B : b=1) (s : a+b+c≤2) :
    c=0 := by omega

theorem gapSlots (k j : Nat) (K : k=7 ∨ k=8) (J : j<3) (picked : Bool) :
    let t := if picked then k+j else 3+j
    3≤t ∧ t-3<k ∧ (picked=true → k≤t ∧ t+1<k+4) ∧
      (picked=false → t+1<k) := by
  cases picked <;> simp <;> omega

theorem margin (start stop : Nat) (sep : start+12≤stop) : start+4+4<stop := by omega

-- Joint lower bound on all 55 reverse owners at a fixed branch pair.
namespace Joint
theorem supportingLines {k h : Nat} (a b c : Side k h) (kpos : 3≤k) :
    let ell := a.count+b.count+c.count
    (k≤53 → 36*k ≤ 53*(h+2*ell)) ∧
    (k=56 → 37≤h+2*ell ∧ (h+2*ell≤38 →
      (ell=9 ∧ (h=19 ∨ h=20) ∧ a.count=3 ∧ b.count=3 ∧ c.count=3) ∨
      (ell=12 ∧ h=14 ∧ a.count=4 ∧ b.count=4 ∧ c.count=4))) := by
  have f := sideBound a b c
  have := f 1 (by decide)
  have := f 2 (by decide)
  have := f 3 (by decide)
  have := f 4 (by decide)
  have := f 5 (by decide)
  have := f 6 (by decide)
  have := shortSide a 2 (by decide)
  have := shortSide b 2 (by decide)
  have := shortSide c 2 (by decide)
  have := shortSide a 3 (by decide)
  have := shortSide b 3 (by decide)
  have := shortSide c 3 (by decide)
  dsimp
  omega

theorem splitSum (xs : List Track) (lengths : ∀ x ∈ xs, 3≤x.k ∧ x.k≤53) :
    36*tot xs Track.k ≤ 53*(tot (xs.map Track.f) Row.h+2*tot xs changes) := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := lengths x (by simp)
    have z : 36*x.k ≤ 53*(x.f.h+2*changes x) :=
      (supportingLines x.A x.B x.C a).1 b
    have := ih (fun y hy => lengths y (List.mem_cons_of_mem _ hy))
    simp only [tot,List.map_cons,List.sum_cons] at this ⊢
    omega

theorem splitTriple (xs : List Track) (lengths : ∀ x ∈ xs, 3≤x.k ∧ x.k≤53)
    (total : tot xs Track.k=56) :
    39≤tot (xs.map Track.f) Row.h+2*tot xs changes := by
  have := splitSum xs lengths
  omega

theorem threeRuns (a b c h : Nat) (cap : a≤h ∧ b≤h ∧ c≤h) (sz : a+b+c=56)
    (hi : h≤20) : 16≤a ∧ h<a+b ∧ (h=19 → a=18 ∨ a=19) := by omega
theorem fourRuns (a b c d : Nat) (cap : a≤14 ∧ b≤14 ∧ c≤14 ∧ d≤14)
    (sz : a+b+c+d=56) : a=14 ∧ b=14 ∧ c=14 ∧ d=14 := by omega

-- If all positive entries are between 16 and 20, there are three.
theorem incident (deg : Nat) (lo : 16*deg≤56) (hi : 56≤20*deg) : deg=3 := by omega

theorem oddRegular (edges : Nat) (sum : 3*55=2*edges) : False := by omega

-- With only two expensive rows the shared entry cancels. The totals
-- of the remaining 18s and 19s determine their numbers of neighbours.
theorem sameDegrees (a b c d v : Nat)
    (x : 18*a+19*b+v=56) (y : 18*c+19*d+v=56) :
    a+b=c+d := by omega

theorem twoRows (a b c d v link edges : Nat)
    (x : 18*a+19*b+v=56) (y : 18*c+19*d+v=56)
    (sum : 53*3+(a+b+link)+(c+d+link)=2*edges) : False := by
  have := sameDegrees a b c d v x y
  omega

-- r counts rows of score one with four entries of 14, j all
-- positive-score rows, k those of score at least two.
theorem fiveUnits (total r j k : Nat)
    (cost : 37*55+j+k≤total) (sub : k≤j)
    (four : 0<r → 5≤j) (abnormal : r=0 → 2≤k)
    (pair : k=2 → j=2 → False) : 2040≤total := by
  by_cases t : total<2040
  · have : r=0 := by omega
    have := abnormal this
    exact False.elim (pair (by omega) (by omega))
  · omega

theorem pairSum (scores : List Nat) (all : ∀ x ∈ scores, 2040≤x) :
    2040*scores.length ≤ scores.sum := by
  induction scores with
  | nil => simp
  | cons x xs ih =>
    have := all x (by simp)
    have := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,List.sum_cons]; omega

theorem lower57 (l : Ledger) (scores : List Nat)
    (pairs : scores.length=3250*(57*56/2))
    (all : ∀ x ∈ scores, 2040≤x) (charge : scores.sum=3*(H l+2*L l)) :
    3527160000≤H l+2*L l ∧ (L l=871416000 → 1784328000≤H l) := by
  have := pairSum scores all
  omega

theorem partialLine {k h : Nat} (a b c : Side k h) (cap : k≤54) :
    2*k≤3*(h+2*(a.count+b.count+c.count)) := by
  have f := sideBound a b c
  have := f 1 (by decide)
  have := f 2 (by decide)
  have := f 3 (by decide)
  have := f 4 (by decide)
  have := f 5 (by decide)
  omega

-- Contaminated triples contain at least one transposition.
theorem damagedPair (bad f score : Nat) (one : 1≤bad) (units : bad≤f)
    (lo : 37*3*55+bad≤3*score+4*f) : 2040≤score+6*f := by omega

structure Account where
  score : Nat
  closed : Nat
  guarantee : 2040≤score+6*closed

theorem recover (xs : List Account) :
    2040*xs.length≤tot xs Account.score+6*tot xs Account.closed := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := x.guarantee
    simp only [tot,List.map_cons,List.length_cons,List.sum_cons] at ih ⊢
    omega

theorem reverseTest (l : Ledger) (P : Nat) (xs : List Account)
    (pairs : xs.length=5187000) (count : tot xs Account.closed=30*P)
    (inc : tot xs Account.score=3*(H l+2*L l)) :
    3527160000≤H l+2*L l+60*P ∧ (H l+2*L l<3527160000 → 1≤P) := by
  have := recover xs
  omega
end Joint
end S902

#print axioms S902.distinct
#print axioms S902.disjoint
#print axioms S902.incompatible
#print axioms S902.away
#print axioms S902.split
#print axioms S902.clean
#print axioms S902.mate
#print axioms S902.offDiag
#print axioms S902.third
#print axioms S902.reverse
#print axioms S902.spacing
#print axioms S902.noThree
#print axioms S902.permSum
#print axioms S902.windowSum
#print axioms S902.strideBound
#print axioms S902.mergeMiddle
#print axioms S902.nineBan
#print axioms S902.flat
#print axioms S902.nine
#print axioms S902.profile
#print axioms S902.childClash
#print axioms S902.forcedLink
#print axioms S902.childCount
#print axioms S902.filled
#print axioms S902.threePrice
#print axioms S902.Slide.six
#print axioms S902.Slide.payments
#print axioms S902.Slide.allSlots
#print axioms S902.Slide.turnBound
#print axioms S902.Binary.potential
#print axioms S902.Binary.eightSlack
#print axioms S902.Binary.walk
#print axioms S902.Binary.cycle
#print axioms S902.Colour.sideCost
#print axioms S902.Colour.bothEnds
#print axioms S902.Colour.splitCost
#print axioms S902.ordinaryPrice
#print axioms S902.highProfiles
#print axioms S902.longEnds
#print axioms S902.tenPrice
#print axioms S902.ninePrice
#print axioms S902.specialPrice
#print axioms S902.lengths
#print axioms S902.shortSide
#print axioms S902.sideBound
#print axioms S902.lowerTrack
#print axioms S902.trackPrice
#print axioms S902.lowSum
#print axioms S902.priceSum
#print axioms S902.sandwich
#print axioms S902.oddLabels
#print axioms S902.minPositions
#print axioms S902.degree57
#print axioms S902.distribution
#print axioms S902.pentagonDeficit
#print axioms S902.pencil
#print axioms S902.copies
#print axioms S902.positiveTest
#print axioms S902.twoDirections
#print axioms S902.tripleAtFour
#print axioms S902.fourGap
#print axioms S902.gapSlots
#print axioms S902.margin
#print axioms S902.Joint.supportingLines
#print axioms S902.Joint.splitSum
#print axioms S902.Joint.splitTriple
#print axioms S902.Joint.threeRuns
#print axioms S902.Joint.fourRuns
#print axioms S902.Joint.incident
#print axioms S902.Joint.oddRegular
#print axioms S902.Joint.sameDegrees
#print axioms S902.Joint.twoRows
#print axioms S902.Joint.fiveUnits
#print axioms S902.Joint.pairSum
#print axioms S902.Joint.lower57
#print axioms S902.Joint.partialLine
#print axioms S902.Joint.damagedPair
#print axioms S902.Joint.recover
#print axioms S902.Joint.reverseTest
