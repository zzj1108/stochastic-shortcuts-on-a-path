import Std
set_option maxHeartbeats 4000000
namespace S901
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
-- are adapted from P900.lean.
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
theorem twoSteps (g : G) {v D a b c w : Nat} (bd : b≠D) (ac : a≠c)
    (wa : g.adj w a) (wc : g.adj w c) (out : ¬ wing g v D w)
    (i : through g v D a b) (j : through g v D b c) : False := by
  obtain ⟨t,x,ta,_,tc⟩ := mergeMiddle g bd i j
  exact out ((disjoint g ac ta tc wa wc) ▸ x)

-- For the period-six obstruction take p=x0, q=x17, r=x9, s=x8.
theorem antipodal (g : G) (np : ¬pet g) {v z w D p q r s b c : Nat}
    (vz : g.adj v z) (vw : g.adj v w) (vd : g.adj v D)
    (zw : z≠w) (dz : D≠z) (dw : D≠w)
    (P : wing g v z p) (Q : wing g v w q) (R : wing g v z r) (S : wing g v w s)
    (pr : p≠r) (qs : q≠s) (pq : g.adj p q) (rs : g.adj r s)
    (bd : b≠D) (cd : c≠D)
    (i : through g v D p b) (j : through g v D b s)
    (k : through g v D r c) (l : through g v D c q) : False := by
  obtain ⟨x,X,xp,_,xs⟩ := mergeMiddle g bd i j
  obtain ⟨y,Y,yr,_,yq⟩ := mergeMiddle g cd k l
  exact np (reverse g vz vw vd zw dz dw P Q R S X Y pr qs pq rs xp xs yr yq)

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

-- Equality in a stride orbit of length nine (indices now in stride order).
theorem strideTight (a b c d e f g h i : Nat)
    (p : a+b+c≤2) (q : b+c+d≤2) (r : c+d+e≤2)
    (s : d+e+f≤2) (t : e+f+g≤2) (u : f+g+h≤2)
    (v : g+h+i≤2) (w : h+i+a≤2) (x : i+a+b≤2) :
    a+b+c+d+e+f+g+h+i≤6 ∧ (a+b+c+d+e+f+g+h+i=6 →
      a=d ∧ d=g ∧ b=e ∧ e=h ∧ c=f ∧ f=i ∧ a+b+c=2) := by omega

-- One missing even residue, normalized to 0. Antipodal forbids missing 3
-- by the test starting at 1 (1,5,10,14).
theorem adjacentMisses (b c d e f : Nat)
    (B : b≤1) (C : c≤1) (D : d≤1) (E : e≤1) (F : f≤1)
    (even : c+e=2) (odd : b+d+f=2) (ban : b+f+e+c≤3) :
    c=1 ∧ e=1 ∧ d=1 ∧ ((b=0 ∧ f=1) ∨ (b=1 ∧ f=0)) := by omega

theorem smallerPart (f r h k : Nat) (sz : 4*f+r=18) (cyc : r=0 ∨ 3≤r)
    (flatPart : h≤12*f) (rest : k≤2*r) (top : 48≤h+k) :
    f=3 ∧ r=6 ∧ h=36 ∧ k=12 ∧ ¬(k≤4+4) := by omega

theorem largerPart (f r h k : Nat) (sz : 4*f+r=38) (cyc : r=0 ∨ 3≤r)
    (flatPart : h≤12*f) (rest : k≤2*r) (top : 108≤h+k) :
    f=8 ∧ r=6 ∧ h=96 ∧ k=12 ∧ ¬(k≤4+4) := by omega

-- A long run occupies indices 0,...,7. Equal hits have no extensions
-- of the same colour in the next four slots, or in the preceding four.
theorem forcedGap (a b : Nat) (run : a=2) (cap : a+b≤2) : b=0 := by omega

def bit (x y : Nat) := if x=y then 1 else 0
def gap (x y d : Nat) := if x≠d ∧ y≠d then 1 else 0

theorem boundary (x y d : Nat) :
    bit x d + bit y d + gap x y d ≤ 1 + bit x y := by
  unfold bit gap
  split <;> split <;> split <;> split <;> simp_all <;> omega

def left (p : Nat × Nat) := p.1
def right (p : Nat × Nat) := p.2
def cost (p : Nat × Nat) := bit p.1 p.2
def zero (d : Nat) (p : Nat × Nat) := gap p.1 p.2 d

theorem compareList (xs : List (Nat × Nat)) (d : Nat) :
    tot (xs.map left) (fun x => bit x d) + tot (xs.map right) (fun x => bit x d) +
    tot xs (zero d) ≤ xs.length + tot xs cost := by
  induction xs with
  | nil => simp [tot]
  | cons p xs ih =>
    have z := boundary p.1 p.2 d
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,left,right,zero,cost] at ih ⊢
    omega

theorem compareCycle (xs : List (Nat × Nat)) (d : Nat)
    (cyclic : (xs.map left).Perm (xs.map right)) :
    2 * tot (xs.map left) (fun x => bit x d) + tot xs (zero d) ≤ xs.length + tot xs cost := by
  have eq := permSum (cyclic.map (fun x => bit x d))
  have z := compareList xs d
  unfold tot at *
  omega

-- Labelled finite checks. F i gives the fourth-branch mate of child i.
-- The first three parent labels are residues modulo three.
namespace Charts
abbrev Row := List Nat
def par (n x : Nat) := if x<n then x%3 else 3
def atC (p : Row) (i : Nat) := p[i%p.length]?.getD 100
def link (F : Row) (x y : Nat) : Bool :=
  let n := F.length
  if x<n then
    if y<n then (x+1)%n == y || (y+1)%n == x else atC F x == y
  else y<n && atC F y == x

def path (F p : Row) (b : Nat) : Bool :=
  let n := F.length
  decide p.Nodup && (List.range p.length).all fun i =>
    let x := atC p i
    par n x != b && par n x == par n (atC p (i%3)) &&
    (i+1 == p.length || link F x (atC p (i+1)))

def block (F p : Row) (b : Nat) : Bool :=
  path F p b && p.length == F.length && link F (atC p 0) (atC p (p.length-1))

def mates (F p w : Row) (b : Nat) : Bool :=
  (List.range w.length).all fun i =>
    let x := atC w i
    par F.length x == b && link F (atC p i) x && link F (atC p (i+4)) x

def cover (p : Row) (n : Nat) : Bool :=
  (List.range n).all fun i => p.contains i

def F10 : Row := [12,13,14,15,12,13,14,15,12,13,14,16]
def F9  : Row := [12,13,14,15,12,13,14,16,12,13,14,17]
def F12 : Row := [12,13,14,15,12,13,14,15,12,13,14,15]

-- The end vertices have different parents. The last is a D child,
-- and the first already has a different D mate.
def eight (p w : Row) (b : Nat) : Bool :=
  path F10 p b && p.length == 12 && w.length == 8 &&
  mates F10 p w b && atC p 0 == 11 && atC p 11 == 15 &&
  atC F10 11 == 16 && cover (p ++ w) 16 && decide (w.take 4).Nodup

theorem tenPaths :
    eight [11,0,12,8,9,13,5,6,14,2,3,15] [10,1,4,7,10,1,4,7] 1 = true ∧
    eight [11,10,14,2,1,13,5,4,12,8,7,15] [0,9,6,3,0,9,6,3] 0 = true := by
  decide +kernel

-- In the seven test the two excluded end comparisons have child 11
-- as their only possible C witness. Its D mate is 17.
def track7 : Row := [15,3,4,12,0,1,13,9,10,14,6,7,16]
def mid7 : Row := [2,5,8,11,2,5,8]
theorem ninePath :
    path F9 track7 2 = true ∧ track7.length = 13 ∧
    mates F9 (track7.drop 1) mid7 2 = true ∧
    cover (((track7.drop 1).take 11) ++ mid7) 15 = true ∧
    (mid7.take 4).Nodup ∧
    link F9 (atC track7 4) 11 = true ∧ link F9 (atC track7 8) 11 = true ∧
    atC F9 11 = 17 ∧ atC track7 0 = 15 ∧ atC track7 12 = 16 := by
  decide +kernel

def fourTracks : List Row :=
  [List.range 12,[0,1,13,9,10,14,6,7,15,3,4,12],
   [0,11,15,3,2,14,6,5,13,9,8,12],[1,2,14,10,11,15,7,8,12,4,5,13]]

def hasMiddle (F : Row) (b x y : Nat) : Bool :=
  (List.range (F.length*4/3)).any fun z =>
    par F.length z == b && link F x z && link F y z

def missing (F p : Row) (b : Nat) : Row :=
  (List.range p.length).filter fun i =>
    !hasMiddle F b (atC p i) (atC p (i+4))

def verified (F : Row) (tracks : List Row) (miss : Nat) : Bool :=
  (List.range 4).all fun j =>
    let p := tracks[j]?.getD []
    block F p (3-j) && (missing F p (3-j)).length == miss

theorem allFour : verified F12 fourTracks 0 = true := by decide +kernel

def F6 : Row := [18,19,22,23,18,19,20,21,18,19,20,21,22,23,20,21,22,23]
def sixTracks : List Row := [List.range 18,
  [0,1,19,9,10,20,6,7,21,15,16,22,12,13,23,3,4,18],
  [0,17,23,3,2,22,12,11,21,15,14,20,6,5,19,9,8,18],
  [1,2,22,16,17,23,13,14,20,10,11,21,7,8,18,4,5,19]]

theorem allSix : verified F6 sixTracks 6 = true := by decide +kernel

def rowA : Row := [0,14,19,16,6,2,21,4,12,8,23,10]
def rowB : Row := [1,15,5,22,7,3,11,18,13,9,17,20]
def pairCode (x y : Nat) := min x y * 24 + max x y
def residual (p : Row) (b : Nat) :=
  (missing F6 p b).map fun i => pairCode (atC p i) (atC p (i+4))
def labelAt (i : Nat) := atC [3,1,0,2] i
def aligns (q : Row) : Bool :=
  (List.range 12).all fun i =>
    let b := labelAt i
    let p := sixTracks[3-b]?.getD []
    let u := atC q i
    let v := atC q (i+1)
    let w := atC q (i+2)
    (residual p b).contains (pairCode u v) &&
    ((List.range 24).any fun z => link F6 u z && link F6 w z)

theorem residualCycles :
    rowA.length = 12 ∧ rowB.length = 12 ∧ (rowA++rowB).Nodup ∧
    aligns rowA = true ∧ aligns rowB = true := by decide +kernel
end Charts

theorem fit {α : Type} [DecidableEq α] (xs ys : List α) (d : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp d
    have p : a ∈ ys := sub (by simp)
    have w := ih (ys.erase a) k (by
      intro b h
      have diff : b≠a := fun e => n (e ▸ h)
      exact (List.mem_erase_of_ne diff).mpr (sub (List.mem_cons_of_mem _ h)))
    rw [List.length_erase_of_mem p] at w
    have v : ys.length≠0 := by intro h; simp [List.length_eq_zero_iff.mp h] at p
    simp only [List.length_cons]
    omega

-- Translate each gap charge back by three. All three translated starts
-- belong to its own maximal run, even when the chosen label differs.
def offset (n : Nat) (chosen : Bool) := if chosen then n else 3
theorem offsets (n j : Nat) (b : Bool) (len : n=7 ∨ n=8) (J : j<3) :
    3≤offset n b+j ∧ offset n b+j-3<n ∧
    (b=false → offset n b+j+1<n) ∧
    (b=true → n≤offset n b+j ∧ offset n b+j+1<n+4) := by
  cases b <;> simp [offset] <;> omega

theorem nodupSource {α β : Type} {xs : List α} (f : α → β)
    (nd : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    exact List.nodup_cons.mpr ⟨fun e => nd.1 (List.mem_map_of_mem e),ih nd.2⟩

theorem gapsFit (claimed unused : List Nat) (back : Nat → Nat)
    (members : claimed ⊆ unused) (unique : (claimed.map back).Nodup)
    (u w : Nat) (count : claimed.length=3*(u+w)) :
    3*(u+w)≤unused.length := by
  rw [← count]
  exact fit _ _ (nodupSource back unique) members

-- Cyclic adjacency on either residual list. Tightness fixes its parity.
theorem independent12 (a b c d e f g h i j k l : Nat)
    (t0 : a+b≤1) (t1 : b+c≤1) (t2 : c+d≤1) (t3 : d+e≤1)
    (t4 : e+f≤1) (t5 : f+g≤1) (t6 : g+h≤1) (t7 : h+i≤1)
    (t8 : i+j≤1) (t9 : j+k≤1) (ta : k+l≤1) (tb : l+a≤1) :
    a+b+c+d+e+f+g+h+i+j+k+l≤6 ∧ (a+b+c+d+e+f+g+h+i+j+k+l=6 →
      a+b=1 ∧ a=c ∧ c=e ∧ e=g ∧ g=i ∧ i=k ∧ b=d ∧ d=f ∧ f=h ∧ h=j ∧ j=l) := by
  omega

theorem otherBranch (a b c d : Nat) (A : a≤6) (B : b≤6) (C : c≤6) (D : d≤6) :
    a+b≤12 ∧ a+b+c+d≤24 ∧ (a+b=12 → a=6 ∧ b=6) := by omega

-- Incidence input for a single track. Populations m3 and s count
-- positions. p,t,r count tracks. u,w count distinct maximal runs.
structure Face where
  n : Nat
  h : Nat
  m : Nat
  m3 : Nat
  a : Nat
  s : Nat
  p : Nat
  t : Nat
  r : Nat
  u : Nat
  w : Nat
  form :
    (n=9 ∧ m3=9 ∧ s=0 ∧ t=0 ∧ r=0 ∧ u=0 ∧ w=0 ∧
      ((h≤3 ∧ p=0 ∧ a≤3) ∨ (h=4 ∧ p=1 ∧ 3≤m ∧ a=0))) ∨
    (n=12 ∧ m3=0 ∧ a=0 ∧ p=0 ∧ u=0 ∧ w=0 ∧ 2*h≤12+m ∧
      ((h=12 ∧ s=12 ∧ t=0 ∧ r=0) ∨ (h=10 ∧ s=0 ∧ t=1 ∧ r=0) ∨
       (h=9 ∧ s=0 ∧ t=0 ∧ r=1) ∨ (h≤8 ∧ s=0 ∧ t=0 ∧ r=0))) ∨
    (m3=0 ∧ a=0 ∧ p=0 ∧ s=0 ∧ t=0 ∧ r=0 ∧
      3*h≤2*n ∧ 2*h+3*(u+w)≤n+m ∧ 7*u+6*w≤m)

open Face

theorem faceCharge (f : Face) :
    18*f.h + 3*f.p + 16*f.u + 15*f.w + 3*f.a + 4*f.m3 ≤
    11*f.n + 4*f.m + 3*f.s + 16*f.t + 6*f.r := by
  have := f.form
  omega

theorem sumCharge (xs : List Face) :
    18*tot xs h + 3*tot xs p + 16*tot xs u + 15*tot xs w + 3*tot xs a + 4*tot xs m3 ≤
    11*tot xs n + 4*tot xs m + 3*tot xs s + 16*tot xs t + 6*tot xs r := by
  induction xs with
  | nil => simp [tot]
  | cons f xs ih =>
    have := faceCharge f
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

-- Each entry identifies a slot in the output list (a run and, for
-- eights, one of its two possible source triples).
structure Injection (src dst : Nat) where
  used : List Nat
  slots : List Nat
  source : used.length=src
  target : slots.length=dst
  image : used ⊆ slots
  unique : used.Nodup

theorem countSlots {x y : Nat} (f : Injection x y) : x≤y := by
  have h := fit _ _ f.unique f.image
  have := f.source
  have := f.target
  omega

theorem concentration (xs : List Face)
    (flip : tot xs m=tot xs m3) (special : tot xs s=tot xs a)
    (ten : Injection (2*tot xs t) (2*tot xs u)) (nine : Injection (tot xs r) (tot xs w)) :
    18*tot xs h + 3*tot xs p + 9*tot xs r ≤ 11*tot xs n := by
  have := sumCharge xs
  have := countSlots ten
  have := countSlots nine
  omega

theorem degree57 (xs : List Face)
    (flip : tot xs m=tot xs m3) (special : tot xs s=tot xs a)
    (ten : Injection (2*tot xs t) (2*tot xs u)) (nine : Injection (tot xs r) (tot xs w))
    (population : tot xs n=3250*(57*56*55/6)*168) :
    tot xs h≤9763086666 ∧ 6212873334+tot xs h≤tot xs n ∧
    3*tot xs h≤308*95095000 := by
  have := concentration xs flip special ten nine
  omega

-- Three adjacent tests sharing a common fourth label force agreements
-- across all arms when accompanied by a fourth hit.
theorem agreement (x y d : Nat) (h : 2≤bit x d+bit y d) : x=y := by
  unfold bit at h
  split at h <;> split at h <;> simp_all

-- If the whole arm has opposite period four, that arm has no agreement.
theorem blockedArm (a b c d e f g h i : Nat)
    (ab : a+e≤1) (bc : b+f≤1) (cd : c+g≤1) (de : d+h≤1)
    (ef : e+i≤1) (fg : f+a≤1) (gh : g+b≤1) (hi : h+c≤1) (ia : i+d≤1)
    (u : a+b≤1) (v : d+e≤1) (w : g+h≤1) :
    a+b+c+d+e+f+g+h+i≤3 := by
  have := nine a b c d e f g h i ab bc cd de ef fg gh hi ia
  omega

theorem noThreeChords (g : G) {a b c : Nat}
    (ab : g.adj a b) (bc : g.adj b c) (ca : g.adj c a) : False :=
  g.noTriangle (g.symm ca) ab bc

theorem contacts (xs : List Face) :
    3*tot xs a + 9*tot xs p ≤ tot xs m3 := by
  induction xs with
  | nil => simp [tot]
  | cons f xs ih =>
    have loc : 3*f.a+9*f.p≤f.m3 := by
      have := f.form
      omega
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

-- A triple of branches has 56 child indices in each branch.
theorem maxThrees (k l : Nat) (size : 3*k+l=56) (rem : l=0 ∨ 3≤l) :
    9*k≤153 := by omega

theorem grouped (xs : List Face) (q groups : Nat)
    (special : tot xs s=tot xs a)
    (full : 132*(4*groups)≤tot xs s)
    (other : tot xs m3+153*(4*groups)≤153*q) :
    61*(4*groups)≤17*q ∧ (q=95095000 → 4*groups≤26501884) := by
  have := contacts xs
  omega

-- A fixed triple has 54 outside colours, even when its tracks choose
-- their favourite colours separately.
theorem atLeastFour (h : Nat) (pigeon : 168≤54*h) : 4≤h := by omega

theorem manyTriples (H lo hi : Nat) (all : lo+hi=95095000)
    (sizes : 4*lo+103*hi≤H) (bound : 18*H≤11*15975960000) :
    320186≤lo := by omega

-- Transfer the finite path and witness tests to arbitrary host labels.
-- Extend the child naming map on unused labels by a fixed child of D.
namespace Charts
structure Chart (g : G) (F : Row) (size : Nat) where
  root : Nat
  parent : Nat → Nat
  child : Nat → Nat
  base : ∀ i, g.adj root (parent i)
  named : ∀ i, wing g root (parent (par F.length i)) (child i)
  injective : ∀ i j, i<size → j<size → child i=child j → i=j
  edges : ∀ i j, link F i j=true → g.adj (child i) (child j)

variable {F : Row} {size : Nat}

theorem pathEdges (c : Chart g F size) {p : Row} {b : Nat} (h : path F p b=true)
    (i : Nat) (hi : i+1<p.length) :
    g.adj (c.child (atC p i)) (c.child (atC p (i+1))) := by
  simp only [path,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have t := (h.2 i (by omega)).2
  have z : i+1≠p.length := by omega
  simp [z] at t
  exact c.edges _ _ t

theorem runHits (c : Chart g F size) {p w : Row} {b : Nat} (h : mates F p w b=true)
    (i : Nat) (hi : i<w.length) :
    through g c.root (c.parent b) (c.child (atC p i)) (c.child (atC p (i+4))) := by
  simp only [mates,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨eq,l⟩,r⟩ := h i hi
  exact ⟨_,eq ▸ c.named (atC w i),g.symm (c.edges _ _ l),g.symm (c.edges _ _ r)⟩

theorem awayFromParent (c : Chart g F size) (i b : Nat) : c.child i≠c.parent b :=
  fun e => away g (c.base _) (c.named i) (e.symm ▸ c.base b)

theorem otherMate (c : Chart g F size) {x y z : Nat}
    (e : link F x y=true) (same : par F.length y=par F.length z)
    (ne : y≠z) (hy : y<size) (hz : z<size) : ¬g.adj (c.child x) (c.child z) := by
  intro a
  have m := c.named y
  rw [same] at m
  exact ne (c.injective _ _ hy hz (g.noSquare (awayFromParent c x _) (c.edges x y e)
    (g.symm m.1) a (g.symm (c.named z).1)))

theorem openEight (c : Chart g F10 17) : ¬g.adj (c.child 11) (c.child 15) :=
  otherMate c (y:=16) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem excludeSide (c : Chart g F size) {x y z b : Nat}
    (e : link F x y=true) (arm : par F.length y=b)
    (no : ¬g.adj (c.child y) (c.child z)) :
    ¬through g c.root (c.parent b) (c.child x) (c.child z) := by
  obtain rfl := arm
  rintro ⟨w,t,h,k⟩
  have eq := g.noSquare (awayFromParent c x _) (c.edges _ _ e)
    (g.symm (c.named y).1) (g.symm h) (g.symm t.1)
  exact no (eq.symm ▸ k)

theorem sevenEnds (c : Chart g F9 18) :
    ¬through g c.root (c.parent 2) (c.child 0) (c.child 15) ∧
    ¬through g c.root (c.parent 2) (c.child 10) (c.child 16) := by
  constructor
  · apply excludeSide c (y:=11) (by decide) (by decide)
    exact otherMate c (y:=17) (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply excludeSide c (y:=11) (by decide) (by decide)
    exact otherMate c (y:=17) (by decide) (by decide) (by decide) (by decide) (by decide)
end Charts
end S901

#print axioms S901.distinct
#print axioms S901.disjoint
#print axioms S901.incompatible
#print axioms S901.away
#print axioms S901.split
#print axioms S901.clean
#print axioms S901.mate
#print axioms S901.offDiag
#print axioms S901.third
#print axioms S901.reverse
#print axioms S901.spacing
#print axioms S901.noThree
#print axioms S901.permSum
#print axioms S901.windowSum
#print axioms S901.strideBound
#print axioms S901.mergeMiddle
#print axioms S901.nineBan
#print axioms S901.flat
#print axioms S901.twoSteps
#print axioms S901.antipodal
#print axioms S901.nine
#print axioms S901.profile
#print axioms S901.strideTight
#print axioms S901.adjacentMisses
#print axioms S901.smallerPart
#print axioms S901.largerPart
#print axioms S901.forcedGap
#print axioms S901.boundary
#print axioms S901.compareList
#print axioms S901.compareCycle
#print axioms S901.Charts.tenPaths
#print axioms S901.Charts.ninePath
#print axioms S901.Charts.allFour
#print axioms S901.Charts.allSix
#print axioms S901.Charts.residualCycles
#print axioms S901.fit
#print axioms S901.offsets
#print axioms S901.nodupSource
#print axioms S901.gapsFit
#print axioms S901.independent12
#print axioms S901.otherBranch
#print axioms S901.faceCharge
#print axioms S901.sumCharge
#print axioms S901.countSlots
#print axioms S901.concentration
#print axioms S901.degree57
#print axioms S901.agreement
#print axioms S901.blockedArm
#print axioms S901.noThreeChords
#print axioms S901.contacts
#print axioms S901.maxThrees
#print axioms S901.grouped
#print axioms S901.atLeastFour
#print axioms S901.manyTriples
#print axioms S901.Charts.pathEdges
#print axioms S901.Charts.runHits
#print axioms S901.Charts.awayFromParent
#print axioms S901.Charts.otherMate
#print axioms S901.Charts.openEight
#print axioms S901.Charts.excludeSide
#print axioms S901.Charts.sevenEnds
