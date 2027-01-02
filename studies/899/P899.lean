import Std
set_option maxHeartbeats 2000000
namespace S899

-- Vertex labels are natural numbers. No finiteness is needed in the geometric part.
structure G where
  adj : Nat → Nat → Prop
  symm : ∀ {x y}, adj x y → adj y x
  noTriangle : ∀ {x y z}, adj x y → adj x z → adj z y → False
  noSquare : ∀ {x y z w}, x ≠ y → adj x z → adj z y → adj x w → adj w y → z = w
  two : ∀ {x y}, x≠y → ¬adj x y → ∃ m, adj m x ∧ adj m y

-- Reuse the list pruning and two-fan uniqueness arguments of Study 898.
theorem loseOne {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    xs.length≤(xs.erase x).length+1 := by
  by_cases h : x ∈ xs
  · rw [List.length_erase_of_mem h]
    omega
  · simp [List.erase_of_not_mem h]
-- Prune an opposing centre and any shared endpoint before forming the product.
-- The two tests exclude at most one entry on either side.
def trim (g : G) (w : Nat) (p : Nat) : Prop := p≠w ∧ ¬g.adj w p
theorem single (g : G) {z w a b : Nat} (d : z≠w) (x : g.adj z a) (y : g.adj z b)
    (p : ¬trim g w a) (q : ¬trim g w b) : a=b := by
  by_cases u : a=w
  · subst a
    exact (by apply Classical.byContradiction; intro h; exact q ⟨Ne.symm h,fun t => g.noTriangle y x t⟩)
  by_cases v : b=w
  · subst b
    exact (by apply Classical.byContradiction; intro h; exact p ⟨h,fun t => g.noTriangle x y t⟩)
  have A : g.adj w a := Classical.byContradiction (fun n => p ⟨u,n⟩)
  have B : g.adj w b := Classical.byContradiction (fun n => q ⟨v,n⟩)
  exact g.noSquare d x (g.symm A) y (g.symm B)

theorem prune (xs : List Nat) (d : xs.Nodup) (P : Nat → Prop)
    (one : ∀ u ∈ xs, ∀ v ∈ xs, ¬P u → ¬P v → u=v) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ xs ∧ (∀ u ∈ ys, P u) ∧ xs.length≤ys.length+1 := by
  classical
  by_cases k : ∀ u ∈ xs, P u
  · exact ⟨xs,d,fun _ h => h,k,by omega⟩
  obtain ⟨u,h⟩ := Classical.not_forall.mp k
  have e : u ∈ xs := Classical.byContradiction fun a => h (fun b => (a b).elim)
  have n : ¬P u := fun a => h (fun _ => a)
  refine ⟨xs.erase u,d.erase u,fun _ m => List.mem_of_mem_erase m,?_,loseOne xs u⟩
  intro v hv
  apply Classical.byContradiction
  intro t
  have eq := one v (List.mem_of_mem_erase hv) u e t n
  exact (d.not_mem_erase (a:=u)) (eq ▸ hv)

structure Fan (g : G) (z : Nat) where
  points : List Nat
  simple : points.Nodup
  edge : ∀ p ∈ points, g.adj z p

theorem trimmed (g : G) (z w : Nat) (d : z≠w) (f : Fan g z) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ f.points ∧ (∀ u ∈ ys, trim g w u) ∧
      f.points.length≤ys.length+1 := by
  apply prune f.points f.simple
  exact fun a ha b hb => single g d (f.edge a ha) (f.edge b hb)

-- A path across the two fans has an external middle. At this middle no
-- second pair of the same two trimmed fans can occur.
theorem uniqueBridge (g : G) {z w x p q p' q' : Nat}
    (A : g.adj z p) (B : g.adj w q) (C : g.adj x p) (D : g.adj x q)
    (a : g.adj z p') (b : g.adj w q') (c : g.adj x p') (d : g.adj x q')
    (u : trim g w p) (v : trim g z q) :
    x≠z ∧ x≠w ∧ ¬g.adj z x ∧ ¬g.adj w x ∧ p=p' ∧ q=q' := by
  have m : x≠z := fun e => v.2 (e ▸ D)
  have n : x≠w := fun e => u.2 (e ▸ C)
  exact ⟨m,n,fun e => g.noTriangle A e C,fun e => g.noTriangle B e D,
    g.noSquare m C (g.symm A) c (g.symm a),g.noSquare n D (g.symm B) d (g.symm b)⟩

-- At a single left endpoint exclude the row and column coincidences and
-- a possible direct neighbour. Each can remove at most one entry.
structure Board (g : G) where
  cell : Nat → Prop
  row : Nat → Nat
  col : Nat → Nat
  r : ∀ {z a b}, cell z → cell a → cell b → g.adj z a → g.adj z b → row a=row b → a=b
  c : ∀ {z a b}, cell z → cell a → cell b → g.adj z a → g.adj z b → col a=col b → a=b
  route : ∀ {a b}, cell a → cell b → row a≠row b → col a≠col b → ¬g.adj a b →
    ∃ x, cell x ∧ g.adj x a ∧ g.adj x b

theorem distinct (g : G) {x y : Nat} (a : g.adj x y) : x≠y := by
  intro e
  subst y
  exact g.noTriangle a a a

theorem adjacentEmpty (g : G) {z w p q : Nat}
    (e : g.adj z w) (a : g.adj z p) (b : g.adj w q) (u : trim g w p) (v : trim g z q) :
    ¬g.adj p q := by
  intro d
  exact u.1 (g.noSquare v.1.symm
    a d e b)

theorem sharedLoss (g : G) {z w p q : Nat} (d : z≠w)
    (a : g.adj z p) (b : g.adj w q) (u : ¬trim g w p) (v : ¬trim g z q)
    (sep : p=w → q=z → False) : p=q := by
  by_cases e : p=w
  · subst p
    exact False.elim (v ⟨sep rfl,fun t => g.noTriangle t a b⟩)
  by_cases f : q=z
  · subst q
    exact False.elim (u ⟨e,fun t => g.noTriangle t b a⟩)
  have h : g.adj w p := Classical.byContradiction fun n => u ⟨e,n⟩
  have k : g.adj z q := Classical.byContradiction fun n => v ⟨f,n⟩
  exact g.noSquare d a (g.symm h) k (g.symm b)

-- If the exceptional column is matched into A in AB, it is matched in AC too.
theorem transfer (g : G) {p q c : Nat}
    (pq : g.adj p q) (cq : g.adj c q) (pc : p≠c) : trim g c p :=
  ⟨pc,fun e => g.noTriangle cq e pq⟩

-- At a middle other than the centre, one fan contributes at most one neighbour.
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

-- Index full direct matches. Use a list of eligible left indices at a fixed j.
structure Tracks (g : G) (h : Board g) where
  v : Nat
  z : Nat
  w : Nat
  vz : g.adj v z
  vw : g.adj v w
  zw : z≠w
  cz : h.cell z
  cw : h.cell w
  p : Nat → Nat
  q : Nat → Nat
  valid : Nat → Prop
  left : ∀ i, valid i → wing g v z (p i)
  right : ∀ i, valid i → wing g v w (q i)
  edge : ∀ i, valid i → g.adj (p i) (q i)
  cp : ∀ i, valid i → h.cell (p i)
  cq : ∀ i, valid i → h.cell (q i)
  lp : ∀ i j, valid i → valid j → p i=p j → i=j
  rq : ∀ i j, valid i → valid j → q i=q j → i=j

variable {g : G} {h : Board g}
def test (t : Tracks g h) (i j : Nat) :=
  i≠j ∧ ∃ x y k l, h.cell x ∧ h.cell y ∧
    g.adj x (t.p i) ∧ g.adj x (t.q j) ∧ g.adj y (t.p j) ∧ g.adj y (t.q i) ∧
    g.adj t.v k ∧ g.adj t.v l ∧ k≠t.z ∧ k≠t.w ∧ l≠t.z ∧ l≠t.w ∧
    wing g t.v k x ∧ wing g t.v l y ∧ k≠l

theorem manyTests (t : Tracks g h) (np : ¬pet g) (xs : List Nat)
    (nd : xs.Nodup) (ok : ∀ i ∈ xs, t.valid i) (j : Nat) (vj : t.valid j) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ xs ∧ (∀ i ∈ ys, test t i j) ∧
      xs.length≤ys.length+5 := by
  obtain ⟨a,na,sa,ha,la⟩ := prune xs nd (fun i => i≠j)
    (fun i _ k _ x y => by omega)
  obtain ⟨b,nb,sb,hb,lb⟩ := prune a na (fun i => h.row (t.p i) ≠ h.row (t.q j))
    (by
      intro i hi k hk x y
      have u := ok i (sa hi)
      have v := ok k (sa hk)
      exact t.lp i k u v (h.r t.cz (t.cp i u) (t.cp k v) (t.left i u).1 (t.left k v).1 (by omega)))
  obtain ⟨c,nc,sc,hc,lc⟩ := prune b nb (fun i => h.col (t.p i) ≠ h.col (t.q j))
    (by
      intro i hi k hk x y
      have u := ok i (sa (sb hi))
      have v := ok k (sa (sb hk))
      exact t.lp i k u v (h.c t.cz (t.cp i u) (t.cp k v) (t.left i u).1 (t.left k v).1 (by omega)))
  obtain ⟨d,nd',sd,hd,ld⟩ := prune c nc (fun i => h.row (t.p j) ≠ h.row (t.q i))
    (by
      intro i hi k hk x y
      have u := ok i (sa (sb (sc hi)))
      have v := ok k (sa (sb (sc hk)))
      exact t.rq i k u v (h.r t.cw (t.cq i u) (t.cq k v) (t.right i u).1 (t.right k v).1 (by omega)))
  obtain ⟨e,ne,se,he,le⟩ := prune d nd' (fun i => h.col (t.p j) ≠ h.col (t.q i))
    (by
      intro i hi k hk x y
      have u := ok i (sa (sb (sc (sd hi))))
      have v := ok k (sa (sb (sc (sd hk))))
      exact t.rq i k u v (h.c t.cw (t.cq i u) (t.cq k v) (t.right i u).1 (t.right k v).1 (by omega)))
  refine ⟨e,ne,fun _ m => sa (sb (sc (sd (se m)))),?_,by omega⟩
  intro i m
  have vi := ok i (sa (sb (sc (sd (se m)))))
  have ij := ha i (sb (sc (sd (se m))))
  have pr : t.p i ≠ t.p j := fun u => ij (t.lp i j vi vj u)
  have qs : t.q i ≠ t.q j := fun u => ij (t.rq i j vi vj u)
  have P := t.left i vi
  have Q := t.right i vi
  have R := t.left j vj
  have S := t.right j vj
  have A := t.edge i vi
  have B := t.edge j vj
  obtain ⟨x,cx,xp,xs'⟩ := h.route (t.cp i vi) (t.cq j vj) (hb i (sc (sd (se m))))
    (hc i (sd (se m))) (offDiag g t.vz t.vw t.zw P Q S A qs)
  obtain ⟨y,cy,yr,yq⟩ := h.route (t.cp j vj) (t.cq i vi) (hd i (se m))
    (he i m) (offDiag g t.vz t.vw t.zw R S Q B qs.symm)
  obtain ⟨k,l,u⟩ := differentBranches g np t.vz t.vw t.zw P Q R S pr qs A B xp xs' yr yq
  exact ⟨ij,x,y,k,l,cx,cy,xp,xs',yr,yq,u⟩

def tot {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem tableTests (t : Tracks g h) (np : ¬pet g) (xs js : List Nat)
    (nd : xs.Nodup) (ok : ∀ i ∈ xs, t.valid i) (vj : ∀ j ∈ js, t.valid j) :
    ∃ rows : List (Nat × List Nat), rows.map Prod.fst=js ∧
    (∀ r ∈ rows, r.2.Nodup ∧ r.2 ⊆ xs ∧ ∀ i ∈ r.2, test t i r.1) ∧
    js.length*(xs.length-5)≤tot rows (fun r => r.2.length) := by
  induction js with
  | nil => exact ⟨[],by simp [tot]⟩
  | cons j js ih =>
    obtain ⟨rs,hj,a,b⟩ := ih (fun _ u => vj _ (List.mem_cons_of_mem _ u))
    obtain ⟨ys,u,v,w,n⟩ := manyTests t np xs nd ok j (vj _ (by simp))
    refine ⟨(j,ys)::rs,by simp [hj],?_,?_⟩
    · intro r m
      rcases List.mem_cons.mp m with eq|z
      · subst r; exact ⟨u,v,w⟩
      · exact a r z
    · simp only [tot,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul] at b ⊢
      omega

-- In a cell of U reorder the three colours, putting mask colours first.
-- The fee counts distinct edges of a colour outside the mask paid here.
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

-- Canonical unordered edges. An outside-U hub points to U and a hub
-- in U points to A. The two orientations of a charged edge cannot coexist.
abbrev Arm := Nat × Nat
def key (p : Arm) : Arm := (min p.1 p.2, max p.1 p.2)
def eligible (A U : Nat → Prop) (p : Arm) :=
  U p.2 ∧ ¬A p.1 ∧ (U p.1 → A p.2)

theorem sameEdge {A U : Nat → Prop} {p q : Arm} (x : eligible A U p)
    (y : eligible A U q) (h : key p=key q) : p=q := by
  simp only [key,Prod.mk.injEq] at h
  have r : (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1) := by omega
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · exact Prod.ext a b
  · have u : U p.1 := a.symm ▸ y.1
    exact (y.2.1 (b ▸ x.2.2 u)).elim

theorem simpleKeys {A U : Nat → Prop} {xs : List Arm} (nd : xs.Nodup)
    (ok : ∀ p ∈ xs, eligible A U p) : (xs.map key).Nodup := by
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
  A : Nat → Prop
  U : Nat → Prop
  charged : List Arm
  outside : List Arm
  fees : EndCell → List Arm
  size : charged.length=inside+tot hubs bills
  external : outside.length=E
  tally : ∀ y ∈ ends, (fees y).length=fee y
  once : charged.Nodup
  rule : ∀ p ∈ charged, eligible A U p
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

-- Original dimensions are 19 by L. Trim, then delete at most cut columns.
-- The two direct counts refer respectively to before and after that deletion.
structure Product (L cut : Nat) where
  r : Nat
  s : Nat
  shared : Nat
  m : Nat
  afterCut : Nat
  n : Nat
  rows : r≤19 ∧ 18≤r
  cols : s≤L ∧ L≤s+1+cut
  sh : shared≤1
  trimSum : 19+L≤r+s+1+shared+cut
  small : m≤19 ∧ m≤L
  direct : afterCut≤r ∧ afterCut≤s ∧ afterCut≤m ∧ m≤afterCut+cut
  cover : r*s≤n+2*min r s+afterCut

theorem bigProduct (a : Product 19 0) :
    270+(18-a.m)+15*(1-a.shared)≤a.n := by
  have := a.rows
  have := a.cols
  have := a.sh
  have := a.trimSum
  have := a.small
  have := a.direct
  have h := a.cover
  have i : a.r=18 ∨ a.r=19 := by omega
  rcases i with u|u <;> rw [u] at h <;> omega

theorem smallProduct {c : Nat} (b : Product 17 c) (d : c≤1) :
    240+(16-b.afterCut)+14*(1-b.shared)≤b.n+16*c := by
  have := b.rows
  have := b.cols
  have := b.sh
  have := b.trimSum
  have := b.small
  have := b.direct
  have h := b.cover
  have i : b.r=18 ∨ b.r=19 := by omega
  rcases i with u|u <;> rw [u] at h <;> omega

-- More useful form when the exceptional column is deleted.
theorem cutProduct (b : Product 17 1) :
    225+(15-b.afterCut)+14*(1-b.shared)≤b.n := by
  have := b.rows
  have := b.cols
  have := b.sh
  have := b.trimSum
  have := b.small
  have := b.direct
  have h := b.cover
  have i : b.r=18 ∨ b.r=19 := by omega
  rcases i with u|u <;> rw [u] at h <;> omega

structure Anchor (T E m n i j c : Nat) where
  large : Product 19 0
  short : Product 17 c
  ids : large.m=m ∧ short.m=n ∧ large.shared=i ∧ short.shared=j
  bit : c≤1
  removed : Nat
  loss : removed≤c
  -- When all three pairs share and a full AB matching covers the column,
  -- it has been removed from AC or it was already absent from both products.
  linked : i=1 → j=1 → c=1 → 18≤m → 16≤n ∨ short.afterCut<n ∨
    (removed=0 ∧ short.s≥16)
  count : Nat
  total : count+removed=large.n+short.n
  charges : Bill count (i+j+c) T E

theorem anchor {T E m n i j c : Nat} (a : Anchor T E m n i j c) :
    506+(18-m)+(16-n)≤T+E+1 ∧ 506+(18-m)≤T+E ∧
    (18≤m → 506+(16-n)≤T+E) ∧
    (i=0 ∨ j=0 ∨ c=0 → 513+(18-m)+(16-n)≤T+E) := by
  have h := pay a.charges
  have p := bigProduct a.large
  have q := smallProduct a.short a.bit
  have := a.ids
  have := a.bit
  have := a.loss
  have := a.total
  have := a.large.sh
  have := a.short.sh
  have := a.short.direct
  have := a.short.rows
  by_cases k : c=0
  · omega
  have l : c=1 := by omega
  subst c
  have r := cutProduct a.short
  have v := a.linked
  omega

-- If all three shared endpoints are the same, the column was trimmed
-- before any further deletion and the route through C cannot occur.
theorem noCut {T E m n : Nat} (a : Anchor T E m n 1 1 1)
    (col : 16≤a.short.s) (row : a.removed=0) : 522≤T+E := by
  have h := pay a.charges
  have p := bigProduct a.large
  have := a.total
  have := a.short.rows
  have := a.short.direct
  have q := a.short.cover
  have f : a.short.r=18 ∨ a.short.r=19 := by omega
  rcases f with u|u <;> rw [u] at q <;> omega

-- A cycle z,v,w,q,y,r. In the application z,w,y are the three centres.
theorem hexagon (g : G) {z v w q y r : Nat} (a : g.adj z v) (b : g.adj v w)
    (c : g.adj w q) (d : g.adj q y) (e : g.adj y r) (f : g.adj r z)
    (zw : z≠w) (wy : w≠y) (zy : z≠y) (vq : v≠q) (vr : v≠r) (qr : q≠r) :
    [z,v,w,q,y,r].Nodup := by
  have := distinct g a
  have := distinct g b
  have := distinct g c
  have := distinct g d
  have := distinct g e
  have := distinct g f
  have zq : z≠q := by
    intro h
    subst q
    exact g.noTriangle (g.symm c) a b
  have vy : v≠y := by
    intro h
    subst y
    exact g.noTriangle b (g.symm d) (g.symm c)
  have wr : w≠r := by
    intro h
    subst r
    exact g.noTriangle (g.symm f) a b
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true, and_true]
  repeat' first | constructor | assumption | exact Ne.symm (by assumption)

-- Two opposite-pair tips p and s on the z,w sides, k at v,y.
-- A common neighbour of the three tips closes Petersen.
theorem tips (g : G) (np : ¬pet g) {v z w k p q r s x y : Nat}
    (a : g.adj v z) (b : g.adj v w) (c : g.adj v k) (d : z≠w) (e : k≠z) (f : k≠w)
    (P : wing g v z p) (Q : wing g v w q) (R : wing g v z r) (S : wing g v w s)
    (Y : wing g v k y) (pr : p≠r) (qs : q≠s)
    (pq : g.adj p q) (rs : g.adj r s) (yr : g.adj y r) (yq : g.adj y q)
    (xp : g.adj x p) (xs : g.adj x s) : ¬g.adj x k := by
  intro xk
  have X : wing g v k x := ⟨g.symm xk,fun h => away g a P (h ▸ xp)⟩
  exact np (reverse g a b c d e f P Q R S X Y pr qs pq rs xp xs yr yq)

-- The same T and E are used for both anchors. Never add their bills.
structure Triple (T E m n l i j c : Nat) where
  A : Anchor T E m n i j c
  B : Anchor T E m l i c j

def floorCost (m n : Nat) := 506+(18-m)+(16-n)-(if 18≤m ∨ 16≤n then 0 else 1)
theorem oneCost {T E m n i j c : Nat} (a : Anchor T E m n i j c) :
    floorCost m n≤T+E := by
  obtain ⟨u,v,w,_⟩ := anchor a
  unfold floorCost
  split <;> omega

theorem combined {T E m n l i j c : Nat} (t : Triple T E m n l i j c) :
    506≤T+E ∧ 2024≤4*T+4*E ∧ floorCost m (min n l)≤T+E ∧
    (T+E≤512 → i=1 ∧ j=1 ∧ c=1) ∧
    (0<m ∧ 0<n ∧ 0<l ∨ 529≤T+E ∨ (i=1 ∧ j=1 ∧ c=1)) := by
  have a := oneCost t.A
  have b := oneCost t.B
  have e : floorCost m (min n l)≤T+E := by
    rcases Nat.le_total n l with h|h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  have f := (anchor t.A).2.2.2
  have k := (anchor t.B).2.2.2
  have p := (anchor t.A).2.1
  have u := t.A.ids
  have v := t.A.large.sh
  have w := t.A.short.sh
  have x := t.A.bit
  omega

theorem adjacentCost {T E m n l i j c : Nat} (t : Triple T E m n l i j c)
    (adj : (m=0 ∧ i=0) ∨ (n=0 ∧ j=0) ∨ (l=0 ∧ c=0)) : 529≤T+E := by
  have f := (anchor t.A).2.2.2
  have k := (anchor t.B).2.2.2
  omega

def twice (m : Nat) := m*(m-5)
theorem monoTwice {i j : Nat} (u : i≤j) : twice i≤twice j :=
  Nat.mul_le_mul u (Nat.sub_le_sub_right u 5)

-- Exact lower envelope at selected costs, by kernel evaluation in two indices.
set_option maxHeartbeats 12000000 in
theorem frontier : ∀ a : Fin 20, ∀ b : Fin 18,
    let J := floorCost a.val b.val
    let R := twice a.val+2*twice b.val
    (J≤506 → 18≤a.val ∧ 16≤b.val ∧ 586≤R) ∧
    (J≤507 → 504≤R) ∧ (J≤512 → 304≤R) ∧ (J≤520 → 112≤R) ∧
    (J≤523 → 62≤R) ∧ (J≤528 → 6≤R) := by decide +kernel

theorem selected {T E m n l i j c : Nat} (t : Triple T E m n l i j c)
    (R : Nat) (tests : twice m+twice n+twice l≤2*R) :
    (T+E≤506 → 18≤m ∧ 16≤n ∧ 16≤l ∧ 293≤R) ∧
    (T+E≤507 → 252≤R) ∧ (T+E≤512 → 152≤R) ∧ (T+E≤520 → 56≤R) ∧
    (T+E≤523 → 31≤R) ∧ (T+E≤528 → 3≤R) := by
  have u := t.A.ids
  have v := t.A.large.small
  have w := t.A.short.small
  have L := (combined t).2.2.1
  have C := frontier ⟨m,by omega⟩ ⟨min n l,by omega⟩
  dsimp only at C
  have := monoTwice (Nat.min_le_left n l)
  have := monoTwice (Nat.min_le_right n l)
  omega

theorem rowBudget (a b x y D : Nat) (l : 18≤a) (r : 16≤b)
    (p : a≤x+2) (q : b≤y+2) (u : y*(x-5)≤D) : 154≤D ∧ (18≤b → 176≤D) := by
  have h := Nat.mul_le_mul_left y (show 11≤x-5 by omega)
  omega

theorem farPair (g : G) (z w u : Nat) :
    ¬g.adj z w ∨ ¬g.adj z u ∨ ¬g.adj w u := by
  by_cases a : g.adj z w
  · by_cases b : g.adj z u
    · exact Or.inr (Or.inr (fun h => g.noTriangle b a h))
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

theorem ordered {T E m n l i j c : Nat} (t : Triple T E m n l i j c)
    (x y z : Nat) (a : 176≤x ∨ (m=0 ∧ i=0)) (b : 154≤y ∨ (n=0 ∧ j=0))
    (d : 154≤z ∨ (l=0 ∧ c=0)) (far : 176≤x ∨ 154≤y ∨ 154≤z) :
    154≤x+y+z ∧ (T+E≤528 → 484≤x+y+z) := by
  have := adjacentCost t
  omega

theorem global (n T E D : Nat) (b : 160≤n) (cost : 506*n≤T+E)
    (dirs : 154*n≤D) : 80960≤T+E ∧ 323840≤4*T+4*E ∧ 24640≤D := by omega
end S899

#print axioms S899.loseOne
#print axioms S899.single
#print axioms S899.prune
#print axioms S899.trimmed
#print axioms S899.uniqueBridge
#print axioms S899.distinct
#print axioms S899.adjacentEmpty
#print axioms S899.sharedLoss
#print axioms S899.transfer
#print axioms S899.disjoint
#print axioms S899.incompatible
#print axioms S899.away
#print axioms S899.split
#print axioms S899.clean
#print axioms S899.mate
#print axioms S899.offDiag
#print axioms S899.third
#print axioms S899.reverse
#print axioms S899.differentBranches
#print axioms S899.manyTests
#print axioms S899.tableTests
#print axioms S899.endpoint
#print axioms S899.endSum
#print axioms S899.hub
#print axioms S899.hubSum
#print axioms S899.sameEdge
#print axioms S899.simpleKeys
#print axioms S899.fit
#print axioms S899.edgeBound
#print axioms S899.pay
#print axioms S899.bigProduct
#print axioms S899.smallProduct
#print axioms S899.cutProduct
#print axioms S899.anchor
#print axioms S899.noCut
#print axioms S899.hexagon
#print axioms S899.tips
#print axioms S899.oneCost
#print axioms S899.combined
#print axioms S899.adjacentCost
#print axioms S899.monoTwice
#print axioms S899.frontier
#print axioms S899.selected
#print axioms S899.rowBudget
#print axioms S899.farPair
#print axioms S899.ordered
#print axioms S899.global
