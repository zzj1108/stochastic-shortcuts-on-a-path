import Std

namespace S878
namespace Frame

abbrev Cell := Nat × Nat
abbrev T : Cell := (1,4)
abbrev U : Cell := (4,1)

-- E is host adjacency and K designates grid edges of the chosen colour.
-- Conditions "strip" and "sibling" are read on the two aligned axes.
structure Grid (E K : Cell → Cell → Prop) where
  incl : ∀ {u v}, K u v → E u v
  triangle : ∀ {u v w}, E u v → E v w → ¬E u w
  distinct : ∀ {u v s t}, u≠v → s≠t → E u s → E s v → E u t → ¬E t v
  row : ∀ {u i j k}, E u (i,j) → E u (i,k) → j=k
  cross : E T U
  reverse : ∀ {i j b d}, K (i,b) (j,d) → ∃ a, K (i,a) (j,b)
  sibling : E (1,1) (3,4)
  sealed : ¬K (1,1) (3,4)
  strip : ∀ {u}, K T u → u.1=0 → u=(0,3)
  strip2 : ∀ {u}, K T u → u.1=2 → u=(2,0)
  low : ∀ {u}, K T u → u.1≠1
  opposite : ∀ {u}, K T u → u.1≠4
  column : ∀ {i j s}, E (i,j) s → ∀ r, E (i,r) s → j=r

theorem external {E K} (g : Grid E K) (i j : Nat) (h : K T (i,j))
    (h₀ : (i,j)≠(0,3)) (h₂ : (i,j)≠(2,0)) : 5≤i := by
  have a : i≠0 := fun z => h₀ (g.strip h z)
  have b : i≠1 := g.low h
  have c : i≠2 := fun z => h₂ (g.strip2 h z)
  have d : i≠4 := g.opposite h
  by_cases e : i=3
  · subst i
    obtain ⟨k,hk⟩ := g.reverse h
    have eq := g.column g.sibling k (g.incl hk)
    subst k
    exact False.elim (g.sealed hk)
  omega

theorem split {E K} (g : Grid E K) (p q : Cell)
    (hp : E T p) (hq : E q U) : p≠q := by
  intro h
  subst q
  exact g.triangle hp hq g.cross

theorem externalCost (s : Nat) (shape : 6+6≤s ∨ 2*(4+2)≤s) : 12≤s := by omega

-- At the single external row with all six cells of degree two,
-- a six-cycle would contain 1,2 and 3,4 in this order.
theorem sixCycle (p : Fin 6 → Fin 6)
    (inj : ∀ x y, p x=p y → x=y)
    (long : ∀ i, p i≠i ∧ p (p i)≠i ∧ p (p (p i))≠i)
    (first : p 1=2) (third : p 3=4)
    (a : p 2≠3) (b : p 4≠1) (c : p (p 4)≠1) : False := by
  have a1 := long 1
  have a3 := long 3
  have a2 := long 2
  have a4 := long 4
  rw [first] at a1
  rw [third] at a3
  have dis : ∀ i j, i≠j → p i≠p j := fun i j h e => h (inj i j e)
  have b1 := dis 2 3 (by decide)
  have b2 := dis 4 1 (by decide)
  have b3 := dis (p 4) 1 b
  have b4 := dis (p 4) 3 a3.2.1
  rw [third] at b1 b4
  rw [first] at b2 b3
  have c1 := dis 2 4 (by decide)
  have c2 := dis 2 (p 4) (Ne.symm b2)
  have c3 := dis 4 (p 4) (Ne.symm a4.1)
  omega

theorem freshCosts (x y t : Nat) (a : 10≤x) (b : 10≤y)
    (outside : x+y≤t) (ledger : 10+2*14+2*10+t≤76) : False := by omega

-- A tight outer row has a directed pentagon with one additional
-- two-edge path at column 4. The two residual circuits are tabulated.
def tail (k : Nat) : List (Nat × Nat) :=
  if k=1 then [(5,4),(4,0),(0,1),(1,5)]
  else if k=2 then [(5,4),(4,0),(0,1),(1,2),(2,5)]
  else [(5,4),(4,0),(0,1),(1,2),(2,3),(3,5)]
def rest (k : Nat) : List (Nat × Nat) :=
  if k=1 then [(1,2),(2,3),(3,4),(4,5),(5,1)]
  else if k=2 then [(2,3),(3,4),(4,5),(5,2)]
  else [(3,4),(4,5),(5,3)]
def free (k : Nat) : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(5,4),(4,5),(k,5),(5,k)]

theorem circuits : ∀ z : Fin 3, let k := z.val+1
    (tail k ++ rest k).length=9 ∧
    (tail k ++ rest k).Nodup ∧
    ((tail k ++ rest k).all fun a => (free k).contains a)=true ∧
    (tail k).length=k+3 ∧ (rest k).length=6-k := by decide +kernel

-- Columns and rows use the same code 5 for independently labelled
-- external positions. Opposite tight readings of T share its unique
-- third neighbour so the two codes can be aligned.
def flip (i : Nat) := if i=5 then 5 else (5-i)%5
def anti (p : Cell) : Cell := (flip p.2,flip p.1)
def line (k : Nat) (p q : Cell) : Bool :=
  p.1==1 && ((q.1==2 && (tail k).contains (p.2,q.2)) ||
             (q.1==5 && (rest k).contains (p.2,q.2)))
def base (p q : Cell) : Bool :=
  [( (1,1),(3,4)), ((1,3),(4,0)), ((3,4),(4,0)),
   ((4,4),(1,2)), ((2,4),(0,1)), ((1,2),(0,1))].contains (p,q)
def forced (k h : Nat) (p q : Cell) : Bool :=
  base p q || line k p q || line h (anti p) (anti q)
def edge (k h : Nat) (p q : Cell) : Bool := forced k h p q || forced k h q p

-- A triple u,v,w,t stands for u-w-v and either u-v or u-t-v.
def witness (k h : Nat) : Cell × Cell × Cell × Cell :=
  if k=3 then
    if h=3 then ((1,3),(5,4),(2,5),(2,5))
    else ((1,3),(3,4),(2,5),(4,0))
  else if h=3 then ((1,2),(2,4),(5,3),(0,1))
  else if k=1 then ((1,1),(3,4),(2,5),(2,5))
  else if h=1 then ((4,4),(1,2),(5,3),(5,3))
  else ((1,2),(3,4),(2,5),(5,3))

def test (k h : Nat) :=
  let (u,v,w,t) := witness k h
  edge k h u w && edge k h w v &&
    ((w==t && edge k h u v) || (u != v && w != t && edge k h u t && edge k h t v))

theorem allNine : ∀ k h : Fin 3, test (k.val+1) (h.val+1)=true := by decide +kernel

theorem opposed {E K} (g : Grid E K) (k h : Fin 3)
    (contains : ∀ u v, edge (k.val+1) (h.val+1) u v=true → E u v) : False := by
  have x := allNine k h
  unfold test at x
  cases he : witness (k.val+1) (h.val+1) with
  | mk u z =>
    rcases z with ⟨v,w,t⟩
    rw [he] at x
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at x
    obtain ⟨⟨a,b⟩, ⟨_,c⟩|⟨⟨⟨uv,d⟩,e⟩,f⟩⟩ := x
    · exact g.triangle (contains _ _ a) (contains _ _ b) (contains _ _ c)
    · exact g.distinct uv d (contains _ _ a) (contains _ _ b) (contains _ _ e) (contains _ _ f)

theorem sameSign {E K} (g : Grid E K) (r c : Nat)
    (box : E (1,1) (2,c)) (ext : c≥5)
    (other : E (1,1) (2,2) ∨
      (E (1,1) (2,r) ∧ E T (5,c) ∧ E (5,r) U)) : False := by
  rcases other with h|⟨a,b,d⟩
  · have := g.row box h
    omega
  · have := g.row box a
    subst r
    exact split g _ _ b d rfl

end Frame

namespace Budget

-- Positive links cost at least three. Through a row with two links
-- the two sizes agree by arc balance.
structure Side (m : Nat) where
  a : Nat
  d : Nat
  s : Nat
  g : Nat
  z : Nat
  e : Nat
  step : 4≤a
  inner : 10≤d
  evenD : 2∣d
  outer : 14≤s
  evenS : 2∣s
  cost : d=a+m+z+e
  extra : z+e=0 ∨ 3≤z+e
  aligned : z+e=0 → a=m
  outside : 3≤g
  tight : s=14 → a+g=9

theorem small {m} (A : Side m) (hm : 4≤m) :
    (A.d=10 → A.a=5 ∧ m=5 ∧ A.z=0) ∧
    (A.d=12 → m=5 → A.a=4) ∧
    (A.d=12 → A.a=6 → m=6 ∧ A.z=0) ∧
    (A.d=12 → m=6 → A.a=6 ∧ A.z=0) := by
  have a := A.step
  have b := A.cost
  rcases A.extra with h|h
  · have := A.aligned h
    omega
  · omega

-- Direct witness for the four-link obstruction in the 14 external darts case.
theorem fourLink {E K} (g : Frame.Grid E K) (r : Nat)
    (a : E (1,2) (r,3)) (b : E (r,3) (4,4))
    (fixed : E (1,2) (4,4)) : False := g.triangle a b fixed

-- If the outer link has length six its arcs are
-- 4→0→1→2→3→X→4. The next map is a five-cycle
-- 4→0→1→Y→Z→4 with Y external. At most three shared arcs.
def shared (x y z : Nat) : Nat :=
  ([(4,0),(0,1),(1,2),(2,3),(3,x),(x,4)].filter
    (fun a => [(4,0),(0,1),(1,y),(y,z),(z,4)].contains a)).length

theorem intersection (x y z : Nat) (hx : 5≤x) (hy : 5≤y)
    (hz : z≠0 ∧ z≠1 ∧ z≠4) : shared x y z ≤ 3 := by
  by_cases e : x=z
  · subst z
    simp [shared,List.filter,beq_iff_eq,show x≠0 by omega,show x≠1 by omega,
      show x≠2 by omega,show x≠3 by omega,show x≠4 by omega,
      show y≠1 by omega,show y≠2 by omega,show y≠3 by omega,
      show 1≠y by omega,show 2≠y by omega,show 3≠y by omega,
      show 0≠x by omega,show 1≠x by omega,show 2≠x by omega,
      show 3≠x by omega,show 4≠x by omega]
  · simp [shared,List.filter,beq_iff_eq,e,hz.1,hz.2.1,hz.2.2,
      show x≠0 by omega,show x≠1 by omega,show x≠4 by omega,
      show y≠1 by omega,show y≠2 by omega,show y≠3 by omega,
      show 1≠y by omega,show 2≠y by omega,show 3≠y by omega,
      show 4≠z by omega,show 0≠x by omega,show 1≠x by omega]

theorem mismatch (i d : Nat) (small : i≤3) (floor : 2*(6+5)≤d+2*i) :
    16≤d := by omega

-- The row pair 1,4 cannot have a link, as there are at most
-- two external columns. 'res' counts external row darts.
structure Ledger (m res w : Nat) where
  A : Side m
  B : Side m
  middle : 4≤m
  xa : A.s=5+A.a+B.z+A.g
  xb : B.s=5+B.a+A.z+B.g
  spill : 12≤res
  even : 2∣res
  triples : res=12 → 3∣A.g ∧ 3∣B.g
  notBoth : A.d+B.d≥22
  paid : 10+A.s+B.s+A.d+B.d+res≤2*w

theorem loose {m res w} (L : Ledger m res w)
    (bound : w≤38) (left : L.A.s≥16) (right : L.B.s≥16) : False := by
  have a := L.A.inner
  have b := L.B.inner
  have n := L.notBoth
  have p := L.paid
  have t := L.spill
  have e := L.A.evenD
  have f := L.B.evenD
  have q := L.triples (by omega)
  have u := small L.A L.middle
  have v := small L.B L.middle
  have x := L.xa
  have y := L.xb
  rcases (show L.A.d=10 ∨ L.B.d=10 by omega) with h|h
  · obtain ⟨_,r,z⟩ := u.1 h
    have := v.2.1 (by omega) r
    omega
  · obtain ⟨_,r,z⟩ := v.1 h
    have := u.2.1 (by omega) r
    omega

-- With one tight row in each direction, their signs agree.
-- Name the common sign positive. The short exit k=1 is forbidden.
theorem lastCases {m res w} (L : Ledger m res w)
    (bound : w≤38) (left : L.A.s=14) (right : L.B.s≥16)
    (exitSize : L.A.a≥5) :
    (res=14 ∧ L.A.a=5 ∧ L.A.g=4 ∧ L.B.g=7) ∨
    (res=12 ∧ L.A.a=6 ∧ L.A.d=14 ∧ L.B.d=10) := by
  have a := L.A.inner
  have b := L.B.inner
  have n := L.notBoth
  have p := L.paid
  have t := L.spill
  have et := L.even
  have e := L.A.evenD
  have f := L.B.evenD
  have s := L.A.tight left
  have g := L.A.outside
  have u := small L.A L.middle
  have v := small L.B L.middle
  have y := L.xb
  by_cases j : res=12
  · have q := L.triples j
    have six : L.A.a=6 := by omega
    have no : L.A.d≠10 := by intro h; have := u.1 h; omega
    by_cases r : L.A.d=12
    · have h := u.2.2.1 r six
      have z : L.B.d≠10 := by intro h'; have := v.1 h'; omega
      have := v.2.2.2 (by omega) h.1
      omega
    · omega
  · rcases (show L.A.d=10 ∨ L.B.d=10 by omega) with h|h
    · obtain ⟨_,r,z⟩ := u.1 h
      have := v.2.1 (by omega) r
      omega
    · have r := v.1 h
      have := u.2.1 (by omega) r.2.1
      omega

-- The two geometry exclusions are specified on the normalized ledger.
theorem cutoff {m res w} (L : Ledger m res w)
    (orientation : w≤38 →
      (16≤L.A.s ∧ 16≤L.B.s) ∨ (L.A.s=14 ∧ 16≤L.B.s ∧ L.A.a≥5))
    (four : res=14 → L.A.a=5 → L.A.g=4 → L.B.g≠7)
    (six : res=12 → L.A.a=6 → L.B.d=10 → 16≤L.A.d) : 39≤w := by
  by_cases q : w≤38
  · rcases orientation q with ⟨a,b⟩|⟨a,b,c⟩
    · exact False.elim (loose L q a b)
    · rcases lastCases L q a b c with ⟨i,j,k,l⟩|⟨i,j,k,l⟩
      · exact False.elim (four i j k l)
      · have := six i j l
        omega
  · omega
end Budget

namespace Price

-- End marks are independent in each link graph and carry six labels.
theorem marks (w x : Nat) (limit : w≤23) (disjoint : 6*x≤w) :
    x≤3 := by omega

-- Three marks at 22 leave one length-four link. A positive number
-- of incident marked links is even, hence exactly two at that vertex.
theorem residual (m : Nat) (p : 1≤m) (q : m≤3) (h : 2∣(3*m+4)) :
    m=2 := by omega

-- At either end of the remaining link, two outgoing triangles use
-- six arcs. Four are cancelled by the length-four map.
theorem cancellation (pairs common alphabet : Nat)
    (balance : 2*pairs+4=6)
    (meet : pairs≥1 → 2≤common)
    (cover : alphabet+common≤6) : alphabet≤4 := by omega

theorem fourMarks (u v n m : Nat) (a : u≤3) (b : v≤3)
    (rows : u=3 → n≤4) (cols : v=3 → m≤4)
    (rowAvoid : u>0 → v+3≤n) (colAvoid : v>0 → u+3≤m) :
    u+v≤4 := by omega

theorem cheap (u v t : Nat) (a : u≤2) (b : v≤3) (c : t≤3) :
    2400≤6*(64*u+91*(5-u)) ∧ 2400≤6*(50*v+84*(6-v)) ∧
    2400≤6*(52*t+61*(7-t)) := by omega

theorem middle (w m : Nat)
    (cases : (w=22 ∧ m≤4) ∨ (w=23 ∧ m≤6)) :
    2400≤6*m*50+(2*w-6*m)*60 := by omega

theorem charged (w a b : Nat) (lo : w≥25) (ha : a≤8) (hb : b≤8) :
    2400+6*(a+b)≤100*w := by omega

theorem flat : 24*100=2400 ∧ 40*60=2400 ∧ 48*50=2400 ∧
    2400≤56*43 ∧ 2400≤60*40 ∧ 2400≤72*34 ∧ 2400≤78*31 := by decide

-- The two side edges of a pentagon with two twelves.
-- ordinary includes every remaining possibility, priced at most 50.
inductive Side where
  | fifteen | twentyOne | ordinary
  deriving DecidableEq, BEq
def pay : Side → Nat
  | .fifteen => 64
  | .twentyOne => 52
  | .ordinary => 50
def cap (a b : Side) : Nat :=
  if a == .fifteen && b == .fifteen then 31
  else if a == .twentyOne || b == .twentyOne then 43
  else if a == .fifteen || b == .fifteen then 44
  else 60

theorem double (a b : Side) (r : Nat) (lim : r≤cap a b) :
    200+pay a+pay b+r≤360 := by
  have : 200+pay a+pay b+cap a b≤360 := by
    cases a <;> cases b <;> decide
  omega

theorem useReceiver (w r : Nat) (heavy : 39≤w) (rule : 39≤w → r=31) :
    200+2*64+r=359 := by have := rule heavy; omega

theorem single (l s t : Nat) (few : l≤2)
    (none : l=0 → s=0 ∧ t≤4*61)
    (one : l=1 → (s≤64 ∧ t≤3*61) ∨ (s≤91 ∧ t≤52+50+61))
    (two : l=2 → s≤64+91 ∧ t≤2*50) :
    100+s+t≤360 := by omega

theorem noTwelve (l s t : Nat) (few : l≤3) (lights : s≤91*l)
    (heavy : (l≤1 → t≤(5-l)*61) ∧
      (l=2 → t≤2*50+61 ∨ t≤34+2*61) ∧ (l=3 → t≤50+34)) :
    s+t≤360 := by
  obtain ⟨a,b,c⟩ := heavy
  omega
end Price

namespace Global

-- All scores integral. General and hit-sensitive estimates
-- are proved simultaneously on the same records.
structure Record where
  f : Nat
  b : Nat
  l : Nat
  q : Nat
  hit : Nat
  split : f+b+l=55
  even : 2∣b
  long : l=0 ∨ 3≤l
  main : q≤360*b+300*l
  five : l=5 → q≤360*b+250*l
  miss : f=0 → l=3 → hit=0 → q≤360*b+182*l

theorem pentagon (x : Record) : x.q+180*x.f≤19620 ∧
    x.q≤19380+60*x.f+240*x.hit := by
  have a := x.split
  have b := x.even
  have c := x.long
  have d := x.main
  by_cases g : x.f=0
  · by_cases h : x.l=5
    · have z := x.five h
      omega
    by_cases t : x.l=3 ∧ x.hit=0
    · have z := x.miss g t.1 t.2
      omega
    · omega
  · omega

theorem sumPent (L : List Record) :
    (L.map Record.q).sum+180*(L.map Record.f).sum≤19620*L.length ∧
    (L.map Record.q).sum≤19380*L.length+60*(L.map Record.f).sum+
    240*(L.map Record.hit).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have p := pentagon h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem sumOpen (L : List Nat) (floor : ∀ q∈L, 2400≤q) :
    2400*L.length≤L.sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := floor h (by simp)
    have b := ih (fun q e => floor q (by simp [e]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem ledger (L : List Record) (E : List Nat) (I P M : Nat)
    (count : L.length=58094400) (openCost : ∀ q∈E, 2400≤q)
    (tot : E.sum=(L.map Record.q).sum) (inc : I=E.length+15*P)
    (fixed : (L.map Record.f).sum=12*P) (hits : (L.map Record.hit).sum=M) :
    2400*I≤1139812128000+33840*P ∧
    2400*I≤1125869472000+36720*P+240*M := by
  have h := sumPent L
  have l := sumOpen E openCost
  omega

theorem thresholds (I P M : Nat)
    (a : 2400*I≤1139812128000+33840*P)
    (b : 2400*I≤1125869472000+36720*P+240*M) :
    (474921721≤I → 0<P) ∧ (P=0 → I≤474921720) ∧
    (P=0 → M=0 → I≤469112280) ∧ (P=0 → 474000000≤I → 48877200≤M) := by omega
end Global

end S878

#print axioms S878.Frame.external
#print axioms S878.Frame.split
#print axioms S878.Frame.externalCost
#print axioms S878.Frame.sixCycle
#print axioms S878.Frame.freshCosts
#print axioms S878.Frame.circuits
#print axioms S878.Frame.allNine
#print axioms S878.Frame.opposed
#print axioms S878.Frame.sameSign
#print axioms S878.Budget.small
#print axioms S878.Budget.fourLink
#print axioms S878.Budget.intersection
#print axioms S878.Budget.mismatch
#print axioms S878.Budget.loose
#print axioms S878.Budget.lastCases
#print axioms S878.Budget.cutoff
#print axioms S878.Price.marks
#print axioms S878.Price.residual
#print axioms S878.Price.cancellation
#print axioms S878.Price.fourMarks
#print axioms S878.Price.cheap
#print axioms S878.Price.middle
#print axioms S878.Price.charged
#print axioms S878.Price.flat
#print axioms S878.Price.double
#print axioms S878.Price.useReceiver
#print axioms S878.Price.single
#print axioms S878.Price.noTwelve
#print axioms S878.Global.pentagon
#print axioms S878.Global.sumPent
#print axioms S878.Global.sumOpen
#print axioms S878.Global.ledger
#print axioms S878.Global.thresholds
