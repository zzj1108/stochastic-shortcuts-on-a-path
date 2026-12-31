import Std
set_option maxHeartbeats 550000

namespace S879
namespace Receiver

-- External neighbours at T,U lie in a rectangular block.
theorem distinctAxes (r s x y : Nat) (different : (r,x)≠(s,y)) :
    r≠s ∨ x≠y := by
  by_cases a : r=s
  · exact .inr (fun b => different (Prod.ext a b))
  · exact .inl a

-- Every external row has total at least six. At three rows all
-- three are sixes. An outer tight line cannot link to its opposite.
theorem threeRows (s t d u res a b m z y e f g h k : Nat)
    (total : 10+s+t+d+u+res=78)
    (outer : 14≤s ∧ 14≤t) (inner : 22≤d+u)
    (cost : 6*k≤res) (size : 3≤k)
    (tight : s=14 → t=14 → a+g=9 ∧ b+h=9 ∧ z=0 ∧ y=0)
    (triple : res=6*k → 3∣g ∧ 3∣h)
    (pos : 3≤g ∧ 3≤h ∧ 4≤a ∧ 4≤b ∧ 4≤m)
    (first : d=a+m+z+e) (second : u=b+m+y+f)
    (low : 10≤d ∧ 10≤u) (even : 2∣d ∧ 2∣u)
    (ten : (d=10 → a=5) ∧ (u=10 → b=5)) : False := by
  have r := tight (by omega) (by omega)
  have j := triple (by omega)
  rcases (show d=10 ∨ u=10 by omega) with v|v
  · have := ten.1 v; omega
  · have := ten.2 v; omega

-- The two frontiers of a link cycle containing 4,0,1.
-- The first and last remaining entries coincide exactly at length four.
structure Link where
  n : Nat
  front : Nat
  back : Nat
  lo : 4≤n
  short : n≤6 → (front=back ↔ n=4)

def Same (p q : Link) := p.front=q.front ∧ p.back=q.back

theorem frontiers (p q : Link) (hp : p.n≤6) (hq : q.n≤6)
    (agree : Same p q) : p.n=4 ↔ q.n=4 := by
  rw [← p.short hp, ← q.short hq, agree.1, agree.2]

-- A directed triangle cannot contain both 4→X and 1→2.
def arcs (i j k : Nat) := [(i,j),(j,k),(k,i)]

theorem noTriangle (i j k X : Nat) (out : X≥5)
    (a : (4,X) ∈ arcs i j k) (b : (1,2) ∈ arcs i j k) : False := by
  simp [arcs] at a b
  omega

-- At total fourteen, a pair of external rows has totals 6,8.
theorem sixEight (i j : Nat) (a : i=0 ∨ i=3) (b : j=0 ∨ j=4) :
    i+j≠6 := by omega

structure Half (q : Link) where
  p : Link
  s : Nat
  d : Nat
  z : Nat
  e : Nat
  g : Nat
  high : s≥14 ∧ 2∣s ∧ d≥10 ∧ 2∣d
  inner : d=p.n+q.n+z+e
  gap : (z=0 ∨ 3≤z) ∧ (e=0 ∨ 3≤e)
  balance : z+e=0 → p.n=q.n
  outer : 3≤g
  -- q is in the forward direction. Reflection reverses both maps.
  matchEnds : e=0 → Same p q
  triangle : p.n=4 → g=3 → ∃ i j k X, 5≤X ∧
    (4,X) ∈ arcs i j k ∧ (1,2) ∈ arcs i j k

theorem rules {q} (A : Half q) :
    (A.p.n=4 → 4≤A.g) ∧ (A.e=0 → A.p.n≤6 → q.n≤6 →
      (A.p.n=4 ↔ q.n=4)) ∧ (A.d=10 → A.p.n=5 ∧ q.n=5 ∧ A.z=0) := by
  have r := A.outer
  have s := A.inner
  have l := A.p.lo
  have t := q.lo
  have g := A.gap
  refine ⟨?_,fun e i j => frontiers _ _ i j (A.matchEnds e),?_⟩
  · intro b
    by_cases h : A.g=3
    · obtain ⟨i,j,k,x,u,v,w⟩ := A.triangle b h
      exact False.elim (noTriangle i j k x u v w)
    · omega
  · intro d
    have := A.balance (by omega)
    omega

-- External weight left over counts both ends of internal links.
structure Table (q : Link) where
  L : Half q
  R : Half q
  E : Nat
  total : 10+L.s+R.s+L.d+R.d+E=78
  inner : 22≤L.d+R.d
  edges : L.s=5+L.p.n+R.z+L.g ∧ R.s=5+R.p.n+L.z+R.g
  ext : 12≤E
  unused : E=L.g+R.g+L.e+R.e ∨ L.g+R.g+L.e+R.e+6≤E
  twelve : E=12 → (L.g=3 ∨ L.g=6) ∧ (R.g=3 ∨ R.g=6) ∧
    3∣L.e ∧ 3∣R.e
  ends : 5≤L.p.back ∧ 5≤R.p.front

theorem twelveInner {q} (A : Half q) (t : A.d=12) (k : 3∣A.e) :
    (q.n=4 ∧ A.p.n=4 ∧ A.z=4 ∧ A.e=0 ∧ A.g≥4) ∨
    (q.n=4 ∧ A.p.n=5 ∧ A.z=0 ∧ A.e=3) ∨
    (q.n=5 ∧ A.p.n=4 ∧ A.z=0 ∧ A.e=3) ∨
    (q.n=6 ∧ A.p.n=6 ∧ A.z=0 ∧ A.e=0) := by
  have p := A.p.lo
  have r := q.lo
  have i := A.inner
  have g := A.gap
  obtain ⟨a,b,_⟩ := rules A
  by_cases h : A.z+A.e=0
  · have eq := A.balance h; right; right; right; omega
  · by_cases h' : A.e=0
    · have eq := b h' (by omega) (by omega); left; omega
    · right; by_cases s : q.n=4
      · left; omega
      · right; left; omega

-- Separate the two inner totals before inspecting either
-- external link budget. This works in either orientation.
theorem oneTen {q} (L R : Half q) (E : Nat)
    (total : 10+L.s+R.s+L.d+R.d+E=78)
    (h : L.s=5+L.p.n+R.z+L.g ∧ R.s=5+R.p.n+L.z+R.g)
    (unused : E=L.g+R.g+L.e+R.e ∨ L.g+R.g+L.e+R.e+6≤E)
    (twelve : E=12 → (R.g=3 ∨ R.g=6) ∧ 3∣R.e)
    (a : L.d=10) (j : 22≤L.d+R.d) (ei : 12≤E)
    (left : L.s≥16) (right : R.s≥16) : False := by
  obtain ⟨n,m,z⟩ := (rules L).2.2 a
  have c := L.high
  have d := R.high
  have x := L.inner
  have y := R.inner
  have p := R.p.lo
  have b : R.d=12 := by
    by_cases t : R.d=12
    · exact t
    · have g := R.gap
      have r := twelve (by omega)
      have h1 := L.outer
      have eq : R.p.n=5 := by omega
      omega
  have r : R.p.n=4 := by
    have f := R.balance
    have g := R.gap
    omega
  have ep : E≠12 := by intro w; have := twelve w; omega
  have s : L.s=16 ∧ R.s=16 ∧ E=14 := by omega
  rcases R.gap.1 with l|l <;> omega

theorem loose {q} (A : Table q) (left : A.L.s≥16) (right : A.R.s≥16) :
    False := by
  have c := A.total
  have ei := A.ext
  have j := A.inner
  have i := A.L.high
  have k := A.R.high
  have h := A.edges
  have u := A.unused
  by_cases a : A.L.d=10
  · exact oneTen _ _ _ c h u (fun eq => ⟨(A.twelve eq).2.1,(A.twelve eq).2.2.2⟩)
      a j ei left right
  by_cases b : A.R.d=10
  · exact oneTen A.R A.L A.E (by omega) ⟨h.2,h.1⟩ (by omega)
      (fun eq => ⟨(A.twelve eq).1,(A.twelve eq).2.2.1⟩) b (by omega) ei right left
  have s : A.L.s=16 ∧ A.R.s=16 ∧ A.E=12 ∧ A.L.d=12 ∧ A.R.d=12 := by omega
  have t := A.twelve s.2.2.1
  have l := twelveInner A.L s.2.2.2.1 t.2.2.1
  have r := twelveInner A.R s.2.2.2.2 t.2.2.2
  clear i k c j a b ei left right
  have g := A.R.outer
  have p := A.R.p.lo
  have xl := t.1
  have xr := t.2.1
  clear t
  rcases l with l|l|l|l
  · have y : A.R.p.n=4 ∧ A.R.g=3 := by omega
    rcases r with r|r|r|r <;> omega
  · rcases r with r|r|r|r <;> omega
  · rcases r with r|r|r|r <;> omega
  · rcases r with r|r|r|r <;> omega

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

-- When a tight six-cycle propagates, either inner line can be
-- where it meets the reflected outer five-cycle.
def Cost (v : Nat) := ∃ x y z, 5≤x ∧ 5≤y ∧ (z≠0 ∧ z≠1 ∧ z≠4) ∧
   2*(6+5)≤v+2*shared x y z

theorem floorSixFive {d} (k : Cost d) : 16≤d := by
  obtain ⟨x,y,z,hx,hy,hz,g⟩ := k
  exact mismatch _ _ (intersection x y z hx hy hz) g

structure Tight {q : Link} (A : Table q) : Prop where
  sign : A.L.s=14 ∧ A.L.p.n≥5 ∧ A.R.s≥16 ∧ A.L.p.n+A.L.g=9
  two : A.E=14 → ∃ i j, (i=0 ∨ i=3) ∧ (j=0 ∨ j=4) ∧ A.R.g=i+j
  exit : A.L.p.n=6 → A.L.p.front=2
  left : A.L.p.n=6 → A.R.d=10 → Cost A.L.d
  right : A.L.p.n=6 → A.L.d=12 → A.R.p.n=5 → Cost A.R.d

theorem tightFive {q} (A : Table q) (B : Tight A) (five : A.L.p.n=5) : False := by
  have s := B.sign
  have t := A.total
  have k := A.inner
  have i := A.L.high
  have j := A.R.high
  have e := A.ext
  have h := A.edges
  have a : A.E≠12 := by intro p; have := (A.twelve p).1; omega
  have budget : 14≤A.E ∧ A.L.d+A.R.d≤24 := by omega
  have no : A.E=14 → A.R.g≠6 := by
    intro eq p
    obtain ⟨l,w,c,d,m⟩ := B.two eq
    exact sixEight l w c d (m.symm.trans p)
  have x := A.L.inner
  have y := A.R.inner
  have g := A.R.p.lo
  have n := q.lo
  have v := A.R.outer
  have yy : A.R.z=0 := by omega
  by_cases f : A.L.d=10
  · obtain ⟨_,w,z⟩ := (rules A.L).2.2 f
    have r := A.R.gap.2
    have bal := A.R.balance
    have u := A.unused
    by_cases d : A.R.d=12
    · have b : A.R.p.n=4 ∧ A.R.e=3 := by omega
      omega
    · have b : A.R.p.n=5 ∧ A.R.e=4 := by omega
      exact no (by omega) (by omega)
  by_cases f' : A.R.d=10
  · obtain ⟨b,w,_⟩ := (rules A.R).2.2 f'
    have z := A.L.gap
    have d : A.L.d=14 ∧ A.L.z=0 := by omega
    exact no (by omega) (by omega)
  have r : A.L.d=12 ∧ A.R.d=12 ∧ A.E=14 := by omega
  have m : q.n=4 := by
    have z := A.L.gap
    have l := A.L.balance
    omega
  have b : A.R.p.n=5 := by
    have left := A.L.gap
    have cap := A.unused
    have z := A.R.gap
    have l := A.R.balance
    omega
  have z := A.L.gap
  exact no r.2.2 (by
    by_cases p : A.L.e=0
    · have v := (rules A.L).2.1 p (by omega) (by omega)
      omega
    · omega)

theorem tightSix {q} (A : Table q) (B : Tight A) (six : A.L.p.n=6) : False := by
  have s := B.sign
  have t := A.total
  have i := A.L.high
  have j := A.R.high
  have e := A.ext
  have h := A.edges
  have x := A.L.inner
  have y := A.R.inner
  have g := A.R.p.lo
  have n := q.lo
  have v := A.R.outer
  have yy : A.R.z=0 := by omega
  have dl : 12≤A.L.d := by
    by_cases f : A.L.d=10
    · have u := (rules A.L).2.2 f; omega
    · omega
  by_cases u : A.R.d=10
  · have c := floorSixFive (B.left six u)
    obtain ⟨b,m,_⟩ := (rules A.R).2.2 u
    have tr := A.twelve (by omega)
    have z := A.L.gap
    omega
  by_cases f : A.L.d=12
  · have zq : q.n=6 ∧ A.L.e=0 := by
      have z := A.L.gap
      omega
    have a := (A.L.matchEnds zq.2).1
    have ex := B.exit six
    have b : A.R.e≠0 := by
      intro zero
      have w := (A.R.matchEnds zero).1
      have p := A.ends
      omega
    have r := A.R.gap.2
    have tr := A.twelve (by omega)
    have c := floorSixFive (B.right six f (by omega))
    omega
  · have tr := A.twelve (by omega)
    have m : q.n=5 := by
      have p := A.R.gap
      have l2 := A.R.balance
      have z := A.L.gap
      have l := A.L.balance
      omega
    have z : A.L.z=0 := by
      have k := A.L.gap
      have p := A.R.gap
      have l := A.R.balance
      omega
    have p := A.R.gap
    have l := A.R.balance
    omega

theorem forty (w : Nat) (previous : 39≤w)
    (readTable : w=39 → ∃ (q : Link) (A : Table q),
      (A.L.s≥16 ∧ A.R.s≥16) ∨ Tight A) : 40≤w := by
  by_cases k : w=39
  · obtain ⟨q,A,r⟩ := readTable k
    rcases r with h|h
    · exact False.elim (loose A h.1 h.2)
    · have s := h.sign
      have t := A.L.outer
      by_cases i : A.L.p.n=5
      · exact False.elim (tightFive A h i)
      · exact False.elim (tightSix A h (by omega))
  · omega
end Receiver

namespace Support

-- Each required meeting has one possible extra branch if degree ≤ 6.
-- idx 0,...,4 refers to (i mod 4, 2i mod 5). The fifth cell
-- differs from the first but lies on the same row.
theorem propagation {α : Type} (t : Nat → α) (meets : Nat → α → Prop)
    (walk : ∀ i, i<4 → meets i (t i) ∧ meets (i+1) (t i))
    (unique : ∀ i x y, meets i x → meets i y → x=y)
    (sameRow : ∀ x, meets 0 x → ¬meets 4 x) : False := by
  have eq (i : Nat) (h : i<3) : t i=t (i+1) :=
    unique (i+1) _ _ (walk i (by omega)).2 (walk (i+1) (by omega)).1
  have a := (walk 0 (by decide)).1
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)] at a
  exact sameRow _ a (walk 3 (by decide)).2

-- In the cyclic 4 by 5 table, the two other rows give u,v.
theorem internal {α : Type} (adj : α → α → Prop)
    (tri : ∀ {a b c}, adj a b → adj b c → ¬adj a c)
    (p q u v t : α) (pu : adj p u) (qv : adj q v)
    (uv : adj u v) (vu : adj v u) (pt : adj p t) (qt : adj q t) :
    t≠u ∧ t≠v := by
  constructor
  · intro e; subst t; exact tri qv vu qt
  · intro e; subst t; exact tri pu uv pt

-- Two linked complete four-row tables use the same four other
-- positions in the six-branch star. Each branch misses at most one.
theorem completePair {α : Type} (rel : α → α → Prop)
    (unique : ∀ a b c, b≠a → c≠a → ¬rel b a → ¬rel c a → b=c)
    (x y : α) (ne : x≠y) (members : α → Prop)
    (link : rel x y)
    (other : ∃ z, z≠x ∧ z≠y ∧ ¬members z ∧ ¬rel x z)
    (claw : rel x y → ∀ z, z≠x → rel y z → members z) : False := by
  obtain ⟨z,a,b,c,d⟩ := other
  exact ne (unique z x y (Ne.symm a) (Ne.symm b) d (fun h => c (claw link z a h)))

-- Each charge names a receiving edge. u and v count sources
-- of weights 15 and 18 at one end of that edge.
structure EndData (w : Nat) where
  u : Nat
  v : Nat
  cap : 10*u+12*v≤w
  fifteen : 0<u → 25≤w

theorem perEnd {w} (A : EndData w) (low : 24≤w) :
    2*(10*A.u+3*A.v)≤7*w-135 ∧ 12*A.v≤w := by
  have r := A.cap
  by_cases q : 0<A.u
  · have := A.fifteen q
    by_cases k : 27≤w
    · omega
    · have bound : A.u+A.v≤2 := by omega
      omega
  · omega

structure Receipt where
  w : Nat
  l : EndData w
  r : EndData w
  low : 24≤w

def bill : List Receipt → Nat × Nat × Nat
  | [] => (0,0,0)
  | r::rs =>
    (r.w+(bill rs).1,r.l.u+r.r.u+(bill rs).2.1,r.l.v+r.r.v+(bill rs).2.2)

theorem receivers (rs : List Receipt) :
    let a := bill rs
    135*rs.length+10*a.2.1+3*a.2.2≤7*a.1 ∧ 6*a.2.2≤a.1 ∧ 24*rs.length≤a.1 := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have h := perEnd r.l r.low
    have k := perEnd r.r r.low
    have l := r.low
    simp only [bill,List.length_cons] at *
    omega

structure Charges (E W : Nat) where
  rs : List Receipt
  L : Nat
  J : Nat
  R : Nat
  edges : E=L+J+rs.length+R
  count : (bill rs).2=(3*L,3*J)
  wt : 15*L+18*J+(bill rs).1+20*R≤W

theorem price {E W} (A : Charges E W) :
    135*E≤7*W ∧ (A.L=0 → 20*E+A.J≤W) := by
  have t := receivers A.rs
  have e := A.edges
  have w := A.wt
  have h := A.count
  dsimp only at t
  rw [h] at t
  simp only at t
  omega

-- With no fifteens, mark 5a distinct edges incident to fives.
-- j is the number of eighteens and g counts all receivers.
theorem tagged {E W} (A : Charges E W) (a : Nat) (no : A.L=0)
    (bonus : 18*A.J+(bill A.rs).1+20*A.R+5*a≤W+A.J+A.rs.length) :
    140*E+20*a≤7*W := by
  have t := receivers A.rs
  have e := A.edges
  have p := (price A).2 no
  have h := A.count
  dsimp only at t
  rw [h] at t
  simp only at t
  omega

-- A five needs five high neighbours. Each such five occupies
-- twenty ordered pairs of distinct high vertices, without overlap.
theorem excess (s a b E : Nat) (five : 0<a) (points : a+b≤s)
    (pairs : 20*a≤b*(b-1)) (degree : 6*s+b≤2*E+a) :
    3*s<E ∨ 42≤s := by
  by_cases h : 3*s<E
  · exact .inl h
  · have t : 21≤b := by
      apply Classical.byContradiction; intro h'
      have u := Nat.mul_le_mul_left b (show b-1≤19 by omega)
      omega
    omega

-- If there is a five on at most 39 points, maximum degree is
-- seven and a seven has at least four neighbours of degree five.
theorem expansion (a b : Nat) (five : 0<a)
    (pairs : 20*a≤b*(b-1)) (high : 4*b≤5*a) : 15≤a := by
  apply Classical.byContradiction; intro h
  have t := Nat.mul_le_mul_left b (show b-1≤16 by omega)
  by_cases e : b=17
  · subst b; omega
  have u := Nat.mul_le_mul_left b (show b-1≤15 by omega)
  omega

-- Use the deficit-one matching on 38 points. On its invariant
-- vectors the trace would be 6 - 9 instead of zero.
theorem trace38 (pos neg : Nat) (dim : pos+neg=18) (equal : pos=neg)
    (trace : 6=pos) : False := by omega

structure Small (E W : Nat) where
  s : Nat
  a : Nat
  b : Nat
  size : 39≤s
  points : a+b≤s
  pairs : 20*a≤b*(b-1)
  degree : 6*s+b≤2*E+a
  force : s≤39 → 4*b≤5*a
  avg : 35*s≤12*E
  reg : a=0 → s≤40 → 2*E=6*s ∧ 64*E≤3*W

theorem supportFloor {E W} (D : Small E W) : 117≤E := by
  have h := D.degree
  have v := D.avg
  have l := D.size
  by_cases z : D.a=0
  · omega
  · have := excess D.s D.a D.b E (by omega) D.points D.pairs h
    omega

theorem noFifteen {E W} (A : Charges E W) (D : Small E W)
    (no : A.L=0)
    (bonus : 18*A.J+(bill A.rs).1+20*A.R+5*D.a≤W+A.J+A.rs.length) :
    2400<W := by
  have m := (price A).2 no
  have t := tagged A D.a no bonus
  have l := D.size
  have v := D.avg
  have h := D.degree
  by_cases z : D.a=0
  · by_cases k : D.s≤40
    · have := D.reg z k; omega
    · omega
  · have p := excess D.s D.a D.b E (by omega) D.points D.pairs h
    by_cases k : D.s≤39
    · have := expansion D.a D.b (by omega) D.pairs (D.force k)
      omega
    · omega

def OpenData (E N : Nat) : Prop :=
  (154≤E ∧ 2400*E≤432*N) ∨
  ∃ (A : Charges E (3*N)) (D : Small E (3*N)),
    (0<A.L → 43≤D.s) ∧
    (A.L=0 → 18*A.J+(bill A.rs).1+20*A.R+5*D.a≤3*N+A.J+A.rs.length)

theorem gap {E N} (ten : 10∣N) (k : OpenData E N) : 117≤E ∧ 810≤N := by
  rcases k with t | ⟨a,d,h,k⟩
  · omega
  · have s := supportFloor d
    by_cases z : a.L=0
    · have := noFifteen a d z (k z); omega
    · have l := h (by omega)
      have u := d.avg
      have p := (price a).1
      omega
end Support

namespace Global

structure Component where
  E : Nat
  N : Nat
  closed : Nat
  kind : (closed=1 ∧ E=15 ∧ N=10) ∨
    (closed=0 ∧ 10∣N ∧ Support.OpenData E N)

def incidence (cs : List Component) := (cs.map (·.E)).sum
def mass (cs : List Component) := (cs.map (·.N)).sum
def copies (cs : List Component) := (cs.map (·.closed)).sum

theorem collection (cs : List Component) :
    117*cs.length≤incidence cs+102*copies cs ∧
    810*cs.length≤mass cs+800*copies cs := by
  induction cs with
  | nil => decide
  | cons a cs ih =>
    simp only [incidence,mass,copies,List.map_cons,List.sum_cons,List.length_cons] at *
    rcases a.kind with h|⟨z,t,k⟩
    · omega
    · have := Support.gap t k
      omega

theorem threshold (cs : List Component) (total : mass cs=2662660000)
    (many : 3287235≤cs.length) : 0<copies cs := by
  have := collection cs
  omega

-- Split at an edge of minimum multiplicity. Every other host
-- edge is covered by the incident family at least once.
structure Split where
  hit : List Component
  rest : List Component
  cover : 92624+hit.length≤incidence hit
  minimum : 92625*hit.length≤incidence hit+incidence rest

theorem lower (s : Split) (I c P : Nat)
    (hi : I=incidence s.hit+incidence s.rest)
    (hc : c=s.hit.length+s.rest.length)
    (hp : P=copies s.hit+copies s.rest) :
    92625*(92624+117*c)≤92741*I+92625*102*P := by
  have h := collection s.rest
  have u := s.cover
  have v := s.minimum
  omega

theorem full (s : Split) (small : incidence s.hit+incidence s.rest<185250)
    (bound : incidence s.hit≤92625*s.hit.length) :
    s.hit.length=1 ∧ incidence s.hit=92625 := by
  have u := s.cover
  have v := s.minimum
  omega

-- Positive semidefinite certificate on centred edge data.
-- U=||u||², R=||r||², H=<r,Ar>, p=(7-A)r, z=Mᵀp.
-- F is the ordered number of far pairs in the union.
structure Moments (E F : Nat) where
  U : Int
  R : Int
  H : Int
  uz : Int
  zz : Int
  qq : Int
  centered : U=92625*92625*(E:Int)-92625*((E*E:Nat):Int)
  identity : 92625*92625*(F:Int)-86240*92625*((E*E:Nat):Int) = -U+R-H
  cross : uz=7*R-H
  project : zz=735*uz
  second : qq=120*R+15*H
  square₁ : 0≤735*735*U-1470*uz+zz
  square₂ : 0≤qq

theorem certificate {E F} (a : Moments E F) :
    3675*(441*a.U-a.R+a.H)=
      3*(735*735*a.U-1470*a.uz+a.zz)+98*a.qq := by
  have h := a.cross
  have q := a.second
  have p := a.project
  omega

theorem capacity {E F} (a : Moments E F) {N : Nat} (pairs : 3*N≤F) :
    3*92625*N≤440*92625*E+85800*(E*E) := by
  have h := certificate a
  have q := a.square₁
  have r := a.square₂
  have t := a.centered
  have u := a.identity
  simp only [Int.natCast_mul] at t u
  omega

theorem nearMinimum (s : Split) (I E F : Nat) (a : Moments E F)
    (hi : I=incidence s.hit+incidence s.rest) (small : I<185250)
    (bound : incidence s.hit≤92625*s.hit.length)
    (outside : E≤incidence s.rest) (opposite : 3*mass s.rest≤F) :
    3*92625*mass s.rest≤440*92625*(I-92625)+85800*((I-92625)*(I-92625)) := by
  have h := full s (by omega) bound
  have k := capacity a opposite
  have g : E≤I-92625 := by omega
  have d := Nat.mul_le_mul g g
  omega

theorem example100k (s : Split) (I E F : Nat) (a : Moments E F)
    (hi : I=incidence s.hit+incidence s.rest) (small : I≤100000)
    (bound : incidence s.hit≤92625*s.hit.length)
    (outside : E≤incidence s.rest) (opposite : 3*mass s.rest≤F)
    (total : mass s.hit+mass s.rest=2662660000) (ten : 10∣mass s.hit) :
    s.hit.length=1 ∧ 2644784040≤mass s.hit := by
  have h := full s (by omega) bound
  have k := nearMinimum s I E F a hi (by omega) bound outside opposite
  have m : I-92625≤7375 := by omega
  have d := Nat.mul_le_mul m m
  omega

-- A witness chooses a missing internal edge in order, a support
-- neighbour of its first endpoint, and two far support edges.
-- At most four witnesses project to one unused unordered pair.
theorem leakage {E F} (a : Moments E F) (N missing witnesses unused : Nat)
    (account : 3*N+2*unused≤F)
    (many : 24*missing≤witnesses)
    (few : witnesses≤4*unused) :
    92625*(3*N+12*missing)≤440*92625*E+85800*(E*E) := by
  have u := capacity a (N:=N+4*missing) (by omega)
  omega

theorem openLeakage {E F} (a : Moments E F) (N missing witnesses unused : Nat)
    (account : 3*N+2*unused≤F)
    (many : 72*missing≤witnesses)
    (few : witnesses≤4*unused) :
    92625*(3*N+36*missing)≤440*92625*E+85800*(E*E) := by
  have u := capacity a (N:=N+12*missing) (by omega)
  omega
end Global

end S879

#print axioms S879.Receiver.distinctAxes
#print axioms S879.Receiver.threeRows
#print axioms S879.Receiver.frontiers
#print axioms S879.Receiver.noTriangle
#print axioms S879.Receiver.sixEight
#print axioms S879.Receiver.rules
#print axioms S879.Receiver.twelveInner
#print axioms S879.Receiver.oneTen
#print axioms S879.Receiver.loose
#print axioms S879.Receiver.intersection
#print axioms S879.Receiver.mismatch
#print axioms S879.Receiver.floorSixFive
#print axioms S879.Receiver.tightFive
#print axioms S879.Receiver.tightSix
#print axioms S879.Receiver.forty
#print axioms S879.Support.propagation
#print axioms S879.Support.internal
#print axioms S879.Support.completePair
#print axioms S879.Support.perEnd
#print axioms S879.Support.receivers
#print axioms S879.Support.price
#print axioms S879.Support.tagged
#print axioms S879.Support.excess
#print axioms S879.Support.expansion
#print axioms S879.Support.trace38
#print axioms S879.Support.supportFloor
#print axioms S879.Support.noFifteen
#print axioms S879.Support.gap
#print axioms S879.Global.collection
#print axioms S879.Global.threshold
#print axioms S879.Global.lower
#print axioms S879.Global.full
#print axioms S879.Global.certificate
#print axioms S879.Global.capacity
#print axioms S879.Global.nearMinimum
#print axioms S879.Global.example100k
#print axioms S879.Global.leakage
#print axioms S879.Global.openLeakage
