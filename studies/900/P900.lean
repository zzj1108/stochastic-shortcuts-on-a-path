import Std
set_option maxHeartbeats 2000000
namespace S900
-- Branch lemmas and local charging are adapted from P899.lean.
-- The new orientation uses decreasing ranks, including the spare internal edges.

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

theorem differentBranches (g : G) (np : ¬pet g) {v z w p q r s x y : Nat}
    (a : g.adj v z) (b : g.adj v w) (d : z≠w)
    (P : wing g v z p) (Q : wing g v w q) (R : wing g v z r) (S : wing g v w s)
    (pr : p≠r) (qs : q≠s) (pq : g.adj p q) (rs : g.adj r s)
    (xp : g.adj x p) (xs : g.adj x s) (yr : g.adj y r) (yq : g.adj y q) :
    ∃ k l, g.adj v k ∧ g.adj v l ∧ k≠z ∧ k≠w ∧ l≠z ∧ l≠w ∧
      wing g v k x ∧ wing g v l y ∧ k≠l := by
  obtain ⟨k,c,e,f,X⟩ := third g a b d P S xp xs
  obtain ⟨l,h,i,j,Y⟩ := third g a b d R Q yr yq
  refine ⟨k,l,c,h,e,f,i,j,X,Y,?_⟩
  intro he
  subst l
  exact np (reverse g a b c d e f P Q R S X Y pr qs pq rs xp xs yr yq)

def tot {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

structure EndCell where
  label : Nat
  a : Nat
  b : Nat
  c : Nat
  size : Nat
  fb : Nat
  fc : Nat
  mask : 1≤size ∧ size≤3
  own : 2≤a
  sb : 2≤size → 2≤b ∧ fb=0
  sc : 3≤size → 2≤c ∧ fc=0
  eb : fb≤2*b
  ec : fc≤2*c

def fee (y : EndCell) := y.fb+y.fc
def reserve (y : EndCell) := if y.size=1 then 0 else if y.size=2 then 1 else 3
def overlap (y : EndCell) := y.a*y.b+y.a*y.c+y.b*y.c
theorem endpoint (y : EndCell) : fee y+4*reserve y≤overlap y := by
  have i := Nat.mul_le_mul_right y.b y.own
  have j := Nat.mul_le_mul_right y.c y.own
  have e := y.eb
  have f := y.ec
  unfold fee reserve overlap
  split
  · omega
  · have h := y.mask
    have t := y.sb (by omega)
    split
    · omega
    · have k := y.sc (by omega)
      have := Nat.mul_le_mul t.1 k.1
      omega

theorem endSum (ys : List EndCell) :
    tot ys fee+4*tot ys reserve≤tot ys overlap := by
  induction ys with
  | nil => simp [tot]
  | cons y ys ih =>
    have := endpoint y
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

-- At t outside U, the good arms have pairwise distinct colours.
-- T pays once for each unordered pair of these colours.
structure Hub where
  arms : Nat
  good : Nat
  price : Nat
  size : 2≤arms ∧ arms≤3
  sub : good≤arms
  pairs : good*(good-1)≤2*price

def bills (t : Hub) := t.arms-t.good
def routes (t : Hub) := t.arms-1
theorem hub (t : Hub) : routes t≤bills t+t.price := by
  have a := t.size
  have b := t.sub
  have c := t.pairs
  unfold routes bills
  have : t.good=0 ∨ t.good=1 ∨ t.good=2 ∨ t.good=3 := by omega
  rcases this with h|h|h|h <;> rw [h] at c <;> omega

theorem hubSum (ts : List Hub) : tot ts routes≤tot ts bills+tot ts Hub.price := by
  induction ts with
  | nil => simp [tot]
  | cons t ts ih =>
    have := hub t
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

-- Priority 4 for external middles, 2 and 1 for the two non-anchor
-- pure classes, 0 for anchor endpoints. Every charged arm goes downhill.
abbrev Arm := Nat × Nat
def key (p : Arm) : Arm := (min p.1 p.2, max p.1 p.2)
def eligible (rank : Nat → Nat) (p : Arm) := rank p.2 < rank p.1

theorem sameEdge {rank : Nat → Nat} {p q : Arm} (x : eligible rank p)
    (y : eligible rank q) (h : key p=key q) : p=q := by
  simp only [key,Prod.mk.injEq] at h
  have r : (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1) := by omega
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext a b
  · unfold eligible at x y
    rw [a,b] at x
    omega

theorem simpleKeys {rank : Nat → Nat} {xs : List Arm} (nd : xs.Nodup)
    (ok : ∀ p ∈ xs, eligible rank p) : (xs.map key).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have e := fun p h => ok p (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d e⟩
    intro h
    obtain ⟨p,m,f⟩ := List.mem_map.mp h
    have := sameEdge (e p m) (ok a (by simp)) f
    exact n (this ▸ m)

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

structure EdgeData (inside E : Nat) (ends : List EndCell) (hubs : List Hub) where
  rank : Nat → Nat
  charged : List Arm
  outside : List Arm
  fees : EndCell → List Arm
  size : charged.length=inside+tot hubs bills
  external : outside.length=E
  tally : ∀ y ∈ ends, (fees y).length=fee y
  once : charged.Nodup
  rule : ∀ p ∈ charged, eligible rank p
  allocation : charged.map key ⊆ outside ++ ends.flatMap fees

theorem edgeBound {inside E : Nat} {ends : List EndCell} {hubs : List Hub}
    (d : EdgeData inside E ends hubs) : inside+tot hubs bills≤E+tot ends fee := by
  have h := fit _ _ (simpleKeys d.once d.rule) d.allocation
  have e : ends.map (fun y => (d.fees y).length)=ends.map fee :=
    List.map_congr_left d.tally
  rw [List.length_map,List.length_append,List.length_flatMap,e,d.size,d.external] at h
  exact h

-- Finite incidence inputs. N is the number of routes after deletion.
structure Bill (N shared T E : Nat) where
  ends : List EndCell
  hubs : List Hub
  inside : Nat
  partition : N=inside+tot hubs routes
  sharedCells : shared=tot ends reserve
  disjointCells : tot hubs Hub.price+tot ends overlap≤T
  edges : EdgeData inside E ends hubs

theorem pay {N s T E : Nat} (b : Bill N s T E) : N+4*s≤T+E := by
  have := endSum b.ends
  have := hubSum b.hubs
  have := b.partition
  have := b.sharedCells
  have := b.disjointCells
  have := edgeBound b.edges
  omega

-- Outside the hexagon: i,j,c indicate the three endpoint intersections.
-- N is the retained count after deleting the shared right column. Extra
-- paths with a pure B middle supply distinct unused B-C arms.
structure Side (T E m n l i j c : Nat) where
  large : Nat
  short : Nat
  removed : Nat
  spare : Nat
  nodes : Nat
  largeRows : 270+(18-m)+15*(1-i) ≤ large
  shortRows : 240+(16-n)+14*(1-j) ≤ short+16*c
  loss : removed≤c
  inter : m+l≤20+spare
  total : nodes+removed=large+short+spare
  charges : Bill nodes (i+j+c) T E

theorem side {T E m n l i j c : Nat} (s : Side T E m n l i j c)
    (x : i≤1) (y : j≤1) (z : c≤1) :
    519+11*(1-i)+10*(1-j)+13*(1-c)+l≤T+E+n := by
  have := pay s.charges
  have := s.largeRows
  have := s.shortRows
  have := s.loss
  have := s.inter
  have := s.total
  omega

theorem missing {T E m n l i j c : Nat} (a : Side T E m n l i j c)
    (b : Side T E m l n i c j) (x : i≤1) (y : j≤1) (z : c≤1)
    (miss : i=0 ∨ j=0 ∨ c=0) : 530≤T+E := by
  have := side a x y z
  have := side b x z y
  omega

-- At one pure C endpoint, da and db flag the two direct matches.
-- ia and ib count internal AC and BC routes. Both are 0 at the tip.
-- xa and xb count the spare BC and AC arms. A route through a pure
-- C endpoint with two distinct mates supplies both spare arms.
structure Column where
  tip : Nat
  da : Nat
  db : Nat
  ac : Nat
  bc : Nat
  ia : Nat
  ib : Nat
  xa : Nat
  xb : Nat
  both : Nat
  left : Nat
  right : Nat
  bits : tip≤1 ∧ da≤1 ∧ db≤1
  geometry : ac+da≥16 ∧ bc+db≥16
  inner : ia≤db ∧ ib≤da
  unionA : ac=ia+both+left
  unionB : bc=ib+both+right
  extras : ia≤xa ∧ ib≤xb
  two : da=1 → db=1 → tip=0 → 1≤xa ∧ 1≤xb
  common : tip=1 → da=1 ∧ db=1 ∧ ia=0 ∧ ib=0

def chargeA (p : Column) := p.ac+p.xa+p.right
def chargeB (p : Column) := p.bc+p.xb+p.left
def supplement (p : Column) := chargeA p+chargeB p+2*p.tip-32

theorem price (p : Column) : 32≤chargeA p+chargeB p+2*p.tip := by
  have := p.bits
  have := p.geometry
  have := p.inner
  have := p.unionA
  have := p.unionB
  have := p.extras
  have := p.two
  unfold chargeA chargeB
  omega

theorem tipMatch (p : Column) (t : p.tip=1) :
    15≤p.both+supplement p ∧
    (supplement p=0 → p.both=15 ∧ p.left=0 ∧ p.right=0 ∧ p.ac=15 ∧ p.bc=15) := by
  have := p.common t
  have := p.geometry
  have := p.unionA
  have := p.unionB
  unfold supplement chargeA chargeB
  omega

theorem prices (xs : List Column) :
    32*xs.length+tot xs supplement=tot xs chargeA+tot xs chargeB+2*tot xs Column.tip := by
  induction xs with
  | nil => simp [tot]
  | cons p ps ih =>
    have := price p
    have h : 32+supplement p=chargeA p+chargeB p+2*p.tip := by unfold supplement; omega
    simp only [tot,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem part {α : Type} (xs : List α) (f : α → Nat) (x : α) (h : x ∈ xs) :
    f x≤tot xs f := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [tot,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with e|m
    · subst y; omega
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

-- The two bills refer to the same selection and to the same T,E.
-- alpha and beta signal the tips opposite the B-C and A-C shared cells.
structure Hex (T E : Nat) where
  cols : List Column
  alpha : Nat
  beta : Nat
  m : Nat
  large : Nat
  len : cols.length=15
  unique : tot cols Column.tip≤1
  a : alpha≤1
  b : beta≤1
  bound : m≤17+alpha ∧ m≤17+beta
  product : 269+(18-m)≤large
  A : Bill (large+tot cols chargeA) 3 T E
  B : Bill (large+tot cols chargeB) 3 T E

theorem joint {T E : Nat} (h : Hex T E) :
    1042+2*(18-h.m)+tot h.cols supplement≤2*(T+E)+2*tot h.cols Column.tip := by
  have := pay h.A
  have := pay h.B
  have := prices h.cols
  have := h.len
  have := h.product
  omega

theorem noThird {T E : Nat} (h : Hex T E) (t : tot h.cols Column.tip=0) :
    521+(18-h.m)≤T+E := by
  have := joint h
  omega

theorem findTip (xs : List Column) (s : 0<tot xs Column.tip) :
    ∃ p ∈ xs, p.tip=1 := by
  induction xs with
  | nil => simp [tot] at s
  | cons p ps ih =>
    by_cases k : p.tip=1
    · exact ⟨p,by simp,k⟩
    · have := p.bits
      obtain ⟨q,u,v⟩ := ih (by simp only [tot,List.map_cons,List.sum_cons] at s ⊢; omega)
      exact ⟨q,List.mem_cons_of_mem _ u,v⟩

theorem minimum {T E : Nat} (h : Hex T E) :
    520+(18-h.m)≤T+E ∧
    (T+E=520 → h.alpha=1 ∧ h.beta=1 ∧ h.m=18 ∧ h.large=269 ∧
      (∀ p ∈ h.cols, supplement p=0) ∧
      ∃ p ∈ h.cols, p.tip=1 ∧ p.both=15 ∧ p.left=0 ∧ p.right=0 ∧ p.ac=15 ∧ p.bc=15) := by
  have := joint h
  have := h.unique
  have := h.a
  have := h.b
  have := h.bound
  refine ⟨by omega,?_⟩
  intro j
  have all : ∀ p ∈ h.cols, supplement p=0 := fun p m => by
    have := part h.cols supplement p m
    omega
  obtain ⟨p,u,v⟩ := findTip h.cols (by omega)
  have := pay h.A
  have := pay h.B
  have := prices h.cols
  have := h.len
  have := h.product
  exact ⟨by omega,by omega,by omega,by omega,all,p,u,v,(tipMatch p v).2 (all p u)⟩

-- Three types of incidence input, before any threshold is imposed.
inductive Config (T E : Nat) : Type
  | meet (h : Hex T E)
  | missingPair (m n l i j c : Nat) (u : i≤1 ∧ j≤1 ∧ c≤1)
      (miss : i=0 ∨ j=0 ∨ c=0) (a : Side T E m n l i j c) (b : Side T E m l n i c j)
  | common (N : Nat) (rows : 270+240≤N) (b : Bill N 3 T E)
  | adjacent (m n : Nat) (low : 513+(18-m)+(16-n)≤T+E) (zero : m=0 ∨ n=0)

theorem universal {T E : Nat} (f : Config T E) :
    520≤T+E ∧ 2080≤4*T+4*E ∧ (T+E≤521 → Nonempty (Hex T E)) := by
  cases f with
  | meet h =>
    have := (minimum h).1
    exact ⟨by omega,by omega,fun _ => ⟨h⟩⟩
  | missingPair _ _ _ _ _ _ u miss a b =>
    have := missing a b u.1 u.2.1 u.2.2 miss
    omega
  | common _ rows b => have := pay b; omega
  | adjacent _ _ low zero => omega

theorem global (n T E : Nat) (n0 : 160≤n) (cost : 520*n≤T+E) :
    83200≤T+E ∧ 332800≤4*T+4*E := by omega

-- The equal-cost block, read as paired left and right images on the k wing.
-- Index the eighteen matched pairs by a nodup list I. The witnesses are
-- y, the fifteen grid middles and the two coordinate-label middles.
structure Block (g : G) where
  v : Nat
  z : Nat
  w : Nat
  k : Nat
  vz : g.adj v z
  vw : g.adj v w
  vk : g.adj v k
  zw : z≠w
  kz : k≠z
  kw : k≠w
  I : List Nat
  size : I.length=18
  nd : I.Nodup
  p : Nat → Nat
  q : Nat → Nat
  P : ∀ i ∈ I, wing g v z (p i)
  Q : ∀ i ∈ I, wing g v w (q i)
  D : ∀ i ∈ I, g.adj (p i) (q i)
  ip : ∀ i ∈ I, ∀ j ∈ I, p i=p j → i=j
  iq : ∀ i ∈ I, ∀ j ∈ I, q i=q j → i=j
  y : Nat
  rowLabel : Nat
  colLabel : Nat
  grid : List Nat
  count : grid.length=15
  simple : (y::rowLabel::colLabel::grid).Nodup
  witness : ∀ t ∈ (y::rowLabel::colLabel::grid), wing g v k t ∧
    (∃ i ∈ I, g.adj t (p i)) ∧ (∃ j ∈ I, g.adj t (q j))

variable {g : G}
def witnesses (b : Block g) := b.y::b.rowLabel::b.colLabel::b.grid

theorem fullList (xs ys : List Nat) (nd : ys.Nodup) (sub : ys ⊆ xs)
    (size : xs.length≤ys.length) : xs ⊆ ys := by
  intro i m
  apply Classical.byContradiction
  intro n
  have t := fit (i::ys) xs (List.nodup_cons.mpr ⟨n,nd⟩) (by
    intro j h
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ m
    · exact sub e)
  simp only [List.length_cons] at t
  omega

-- Cover the child indices by injection, once for each of the two sides.
theorem saturation (b : Block g) (a : Nat) (u : g.adj b.v a) (ka : b.k≠a)
    (f : Nat → Nat) (ch : ∀ i ∈ b.I, wing g b.v a (f i))
    (met : ∀ t ∈ witnesses b, ∃ i ∈ b.I, g.adj t (f i)) :
    ∀ i ∈ b.I, ∃ t ∈ witnesses b, g.adj t (f i) := by
  intro i h
  apply Classical.byContradiction
  intro miss
  have ft : ∀ t, ∃ j, t ∈ witnesses b → j ∈ b.I ∧ g.adj t (f j) := by
    intro t
    by_cases w : t ∈ witnesses b
    · obtain ⟨j,m,x⟩ := met t w
      exact ⟨j,fun _ => ⟨m,x⟩⟩
    · exact ⟨i,fun r => (w r).elim⟩
  let F := fun t => Classical.choose (ft t)
  have ok : ∀ t ∈ witnesses b, F t ∈ b.I ∧ g.adj t (f (F t)) :=
    fun t m => Classical.choose_spec (ft t) m
  have inj : ∀ t ∈ witnesses b, ∀ s ∈ witnesses b, F t=F s → t=s := by
    intro t ht s hs e
    have d := (clean g u b.vk ka.symm (ch (F s) (ok s hs).1)).1
    have o := (ok t ht).2
    rw [e] at o
    exact g.noSquare d (g.symm o) (g.symm (b.witness t ht).1.1)
      (g.symm (ok s hs).2) (g.symm (b.witness s hs).1.1)
  have mapN (xs : List Nat) (n : xs.Nodup) (sub : xs ⊆ witnesses b) :
      (xs.map F).Nodup := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨a',d⟩ := List.nodup_cons.mp n
      have s : ts ⊆ witnesses b := fun _ h' => sub (List.mem_cons_of_mem _ h')
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d s⟩
      intro hm
      obtain ⟨j,m,e⟩ := List.mem_map.mp hm
      have := inj j (s m) t (sub (by simp)) e
      exact a' (this ▸ m)
  have sur := fullList b.I ((witnesses b).map F) (mapN _ b.simple (fun _ h' => h'))
    (by
      intro j m
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
      exact (ok t ht).1)
    (by simp [witnesses,b.size,b.count])
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (sur h)
  exact miss ⟨t,ht,e ▸ (ok t ht).2⟩

def arc (b : Block g) (i j : Nat) :=
  ∃ t ∈ witnesses b, g.adj t (b.p i) ∧ g.adj t (b.q j)

theorem arcs (b : Block g) :
    (∀ i ∈ b.I, ∃ j ∈ b.I, arc b i j) ∧ (∀ j ∈ b.I, ∃ i ∈ b.I, arc b i j) := by
  constructor
  · intro i u
    obtain ⟨t,m,d⟩ := saturation b b.z b.vz b.kz b.p b.P
      (fun t h => (b.witness t h).2.1) i u
    obtain ⟨j,n,e⟩ := (b.witness t m).2.2
    exact ⟨j,n,t,m,d,e⟩
  · intro j u
    obtain ⟨t,m,d⟩ := saturation b b.w b.vw b.kw b.q b.Q
      (fun t h => (b.witness t h).2.2) j u
    obtain ⟨i,n,e⟩ := (b.witness t m).2.1
    exact ⟨i,n,t,m,e,d⟩

theorem repeated (g : G) {v z k p t s : Nat} (a : g.adj v z) (c : g.adj v k)
    (e : k≠z) (u : wing g v z p) (X : wing g v k t) (Y : wing g v k s)
    (x : g.adj t p) (y : g.adj s p) : t=s :=
  g.noSquare (clean g a c e.symm u).1 (g.symm x) (g.symm X.1) (g.symm y) (g.symm Y.1)

theorem permutation (b : Block g) {i j r s : Nat}
    (hi : i ∈ b.I) (hj : j ∈ b.I) (hr : r ∈ b.I) (hs : s ∈ b.I)
    (a : arc b i j) (d : arc b r s) : (i=r ↔ j=s) := by
  obtain ⟨x,hx,xi,xj⟩ := a
  obtain ⟨y,hy,yr,ys⟩ := d
  have X := (b.witness x hx).1
  have Y := (b.witness y hy).1
  constructor
  · intro e
    subst r
    have eq := repeated g b.vz b.vk b.kz (b.P i hi) X Y xi yr
    subst y
    exact b.iq j hj s hs (g.noSquare (clean g b.vk b.vw b.kw X).1
      xj (g.symm (b.Q j hj).1) ys (g.symm (b.Q s hs).1))
  · intro e
    subst s
    have eq := repeated g b.vw b.vk b.kw (b.Q j hj) X Y xj ys
    subst y
    exact b.ip i hi r hr (g.noSquare (clean g b.vk b.vz b.kz X).1
      xi (g.symm (b.P i hi).1) yr (g.symm (b.P r hr).1))

theorem longCycles (b : Block g) (np : ¬pet g) {i j : Nat}
    (hi : i ∈ b.I) (hj : j ∈ b.I) (a : arc b i j) :
    i≠j ∧ ¬arc b j i := by
  obtain ⟨x,hx,xi,xj⟩ := a
  have n : i≠j := by
    intro e
    subst j
    exact g.noTriangle (b.D i hi) (g.symm xi) xj
  refine ⟨n,?_⟩
  rintro ⟨y,hy,yj,yi⟩
  exact np (reverse g b.vz b.vw b.vk b.zw b.kz b.kw (b.P i hi) (b.Q i hi)
    (b.P j hj) (b.Q j hj) (b.witness x hx).1 (b.witness y hy).1
    (fun e => n (b.ip i hi j hj e)) (fun e => n (b.iq i hi j hj e))
    (b.D i hi) (b.D j hj) xi xj yj yi)

-- If an external middle t meets c and a B endpoint, no element of
-- the original C set other than c can play the role of that endpoint.
theorem spareRoute (g : G) {z w y a b c : Nat}
    (za : g.adj z a) (wb : g.adj w b) (yc : g.adj y c)
    (ab : g.adj a b) (bc : g.adj b c) (ac : a≠c)
    (bz : b≠z) (by' : b≠y) (az : a≠y) (cz : c≠z) :
    trim g y a ∧ trim g z c ∧ ¬g.adj a c ∧ ¬g.adj w a ∧ ¬g.adj w c := by
  have ay : ¬g.adj y a := fun h => by' (g.noSquare ac ab bc (g.symm h) yc)
  have zc : ¬g.adj z c := fun h => bz (g.noSquare ac ab bc (g.symm za) h)
  exact ⟨⟨az,ay⟩,⟨cz,zc⟩,fun h => g.noTriangle h ab bc,
    fun h => g.noTriangle wb h ab,fun h => g.noTriangle h wb bc⟩

theorem outsideOnly (g : G) {y c q t b : Nat} (cq : c≠q)
    (yc : g.adj y c) (yq : g.adj y q) (tc : g.adj t c) (ty : t≠y)
    (tb : g.adj t b) : b≠q :=
  fun e => ty (g.noSquare cq (g.symm tc) (e ▸ tb) (g.symm yc) yq)

-- The 15 external witnesses at the third tip are k-children. A direct
-- match and a common grid middle cannot coincide. Equal coordinates
-- on opposite sides supply two further children outside the grid.
theorem atTip (g : G) {v k t a b z w : Nat} (vz : g.adj v z) (vw : g.adj v w)
    (zw : z≠w) (za : g.adj z a) (wb : g.adj w b)
    (vk : g.adj v k) (kt : g.adj k t) (ta : g.adj t a) (tb : g.adj t b)
    :
    wing g v k t ∧ wing g v z a ∧ wing g v w b ∧ a≠b ∧ ¬g.adj a b := by
  have av : a≠v := fun h => g.noTriangle vk (g.symm (h ▸ ta)) (g.symm kt)
  have bv : b≠v := fun h => g.noTriangle vk (g.symm (h ▸ tb)) (g.symm kt)
  have A : wing g v z a := ⟨za,av⟩
  have B : wing g v w b := ⟨wb,bv⟩
  have tv : t≠v := fun h => away g vz A (h ▸ ta)
  exact ⟨⟨kt,tv⟩,A,B,split g vz vw zw A B,incompatible g ta tb⟩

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

-- Non-four windows come in full cyclic lists. The shifts by four
-- and eight permute their first-pair list.
structure Region (g : G) (v D m : Nat) where
  fours : Nat
  rem : Nat
  flatHits : Nat
  xs : List (Window g v D)
  splitSize : m=4*fours+rem
  periods : rem=0 ∨ 3≤rem
  flat : flatHits≤12*fours
  length : xs.length=3*rem
  at4 : (xs.map secondPair).Perm (xs.map firstPair)
  at8 : (xs.map thirdPair).Perm (xs.map firstPair)

noncomputable def load {m : Nat} (s : Region g v D m) :=
  s.flatHits+tot (s.xs.map firstPair) (hit g v D)

theorem region {m : Nat} (s : Region g v D m) : load s≤2*m+4*s.fours := by
  have t := windowSum s.xs
  have h : tot (s.xs.map secondPair) (hit g v D)=tot (s.xs.map firstPair) (hit g v D) :=
    permSum (s.at4.map _)
  have k : tot (s.xs.map thirdPair) (hit g v D)=tot (s.xs.map firstPair) (hit g v D) :=
    permSum (s.at8.map _)
  have := s.length
  have := s.splitSize
  have := s.flat
  unfold load
  omega

theorem reuse (a : Region g v D 18) (b : Region g v D 38) :
    load a≤48 ∧ load b≤108 ∧ load a+load b≤156 ∧
    (load a=48 → a.fours=3 ∧ a.rem=6 ∧ a.flatHits=36) := by
  have := region a
  have := region b
  have := a.splitSize
  have := b.splitSize
  have := a.periods
  have := a.flat
  have := b.periods
  have h := windowSum a.xs
  have := a.length
  have j : tot (a.xs.map secondPair) (hit g v D)=tot (a.xs.map firstPair) (hit g v D) :=
    permSum (a.at4.map _)
  have k : tot (a.xs.map thirdPair) (hit g v D)=tot (a.xs.map firstPair) (hit g v D) :=
    permSum (a.at8.map _)
  unfold load at *
  omega

-- Reverse counts for the fully selected AB pair and for the whole graph.
theorem tests (m R : Nat) (full : m=18) (grid : m*(m-5)≤2*R) : 117≤R := by
  subst m
  omega

-- The reverse arcs of an invariant block cannot return through k.
theorem differentReturn (b : Block g) (np : ¬pet g) {i j t : Nat}
    (hi : i ∈ b.I) (hj : j ∈ b.I) (a : arc b i j)
    (p : g.adj t (b.p j)) (q : g.adj t (b.q i)) : ¬g.adj b.k t := by
  intro kt
  have n := (longCycles b np hi hj a).1
  have X : wing g b.v b.k t :=
    ⟨kt, fun e => away g b.vz (b.P j hj) (e ▸ p)⟩
  obtain ⟨x,m,xp,xq⟩ := a
  exact np (reverse g b.vz b.vw b.vk b.zw b.kz b.kw (b.P i hi) (b.Q i hi)
    (b.P j hj) (b.Q j hj) (b.witness x m).1 X
    (fun e => n (b.ip i hi j hj e)) (fun e => n (b.iq i hi j hj e))
    (b.D i hi) (b.D j hj) xp xq p q)

-- Two label neighbours outside the grid. At the tip there are 17
-- available non-direct pairs on each side. Intersection among the two
-- label sets accounts for any shortfall among the common grid middles.
structure Labels (p : Column) where
  rowsA : Nat
  colsA : Nat
  rowsB : Nat
  colsB : Nat
  bits : rowsA≤1 ∧ colsA≤1 ∧ rowsB≤1 ∧ colsB≤1
  left : p.ac+rowsA+colsA=17
  right : p.bc+rowsB+colsB=17

def commonLabels {p : Column} (l : Labels p) :=
  min l.rowsA l.rowsB + min l.colsA l.colsB

theorem fullLabels {p : Column} (l : Labels p) (q : p.tip=1) (h : supplement p=0) :
    l.rowsA=1 ∧ l.colsA=1 ∧ l.rowsB=1 ∧ l.colsB=1 ∧
    1+p.both+commonLabels l=18 := by
  have := (tipMatch p q).2 h
  have := l.bits
  have := l.left
  have := l.right
  unfold commonLabels
  omega

theorem near {T E : Nat} (h : Hex T E) (j : T+E≤521) :
    17≤h.m ∧ (tot h.cols Column.tip=0 → h.alpha=1 ∧ h.beta=1 ∧ h.m=18) ∧
    (∀ p ∈ h.cols, p.tip=1 → ∀ l : Labels p,
        17+(18-h.m) ≤ 1+p.both+commonLabels l ∧
        16+2*(18-h.m) ≤ 1+p.both+commonLabels l) := by
  have := joint h
  have := h.unique
  have := h.bound
  have := h.a
  have := h.b
  refine ⟨by omega,by omega,?_⟩
  intro p u q l
  have v := p.common q
  have := part h.cols supplement p u
  have := l.bits
  have := l.left
  have := l.right
  have := p.unionA
  have := p.unionB
  unfold supplement chargeA chargeB at *
  unfold commonLabels
  omega

-- This local splitting lemma covers all the binary cases. If a C
-- point has both distinct mates a,b, then both pure edges occur on
-- the AB crossing, and if only b is present an internal AC path through
-- b pays for the spare b-C edge.
theorem twoArms (g : G) {z w y a b c : Nat} (za : g.adj z a)
    (wb : g.adj w b) (yc : g.adj y c) (ac : g.adj a c) (bc : g.adj b c)
    (ab : a≠b) (cz : c≠z) (cw : c≠w) (aw : a≠w) (bz : b≠z) :
    trim g w a ∧ trim g z b ∧ ¬g.adj a b ∧ ¬g.adj y a ∧ ¬g.adj y b := by
  have wa : ¬g.adj w a := fun d => cw (g.noSquare ab ac (g.symm bc) (g.symm d) wb)
  have zb : ¬g.adj z b := fun d => cz (g.noSquare ab ac (g.symm bc) (g.symm za) d)
  exact ⟨⟨aw,wa⟩,⟨bz,zb⟩,fun e => g.noTriangle e ac (g.symm bc),
    fun e => g.noTriangle yc e ac,fun e => g.noTriangle yc e bc⟩

theorem globalTests (m R : Nat) (large : 17≤m) (grid : m*(m-5)≤2*R) : 102≤R := by
  have := Nat.mul_le_mul large (show 12≤m-5 by omega)
  omega

end S900

#print axioms S900.distinct
#print axioms S900.disjoint
#print axioms S900.incompatible
#print axioms S900.away
#print axioms S900.split
#print axioms S900.clean
#print axioms S900.mate
#print axioms S900.offDiag
#print axioms S900.third
#print axioms S900.reverse
#print axioms S900.differentBranches
#print axioms S900.endpoint
#print axioms S900.endSum
#print axioms S900.hub
#print axioms S900.hubSum
#print axioms S900.sameEdge
#print axioms S900.simpleKeys
#print axioms S900.fit
#print axioms S900.edgeBound
#print axioms S900.pay
#print axioms S900.side
#print axioms S900.missing
#print axioms S900.price
#print axioms S900.tipMatch
#print axioms S900.prices
#print axioms S900.part
#print axioms S900.joint
#print axioms S900.noThird
#print axioms S900.findTip
#print axioms S900.minimum
#print axioms S900.universal
#print axioms S900.global
#print axioms S900.fullList
#print axioms S900.saturation
#print axioms S900.arcs
#print axioms S900.repeated
#print axioms S900.permutation
#print axioms S900.longCycles
#print axioms S900.spareRoute
#print axioms S900.outsideOnly
#print axioms S900.atTip
#print axioms S900.spacing
#print axioms S900.noThree
#print axioms S900.permSum
#print axioms S900.windowSum
#print axioms S900.region
#print axioms S900.reuse
#print axioms S900.tests
#print axioms S900.differentReturn
#print axioms S900.fullLabels
#print axioms S900.near
#print axioms S900.twoArms
#print axioms S900.globalTests
