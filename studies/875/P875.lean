import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace S875

-- D consists of darts, X of row names, Y of column names, C of colours.
-- R advances the column pair within a row pair. S does the transpose.
structure Table (D X Y C : Type) where
  I : D → D
  R : D → D
  S : D → D
  i : D → X
  j : D → X
  a : D → Y
  b : D → Y
  k : D → C
  ii : ∀ d, I (I d) = d
  ir : ∀ d, R (I (R d)) = I d
  isr : ∀ d, S (I (S d)) = I d
  left : ∀ d, i (I d) = j d
  right : ∀ d, a (I d) = b d
  row : ∀ d, i (R d)=i d ∧ j (R d)=j d ∧ a (R d)=b d
  col : ∀ d, a (S d)=a d ∧ b (S d)=b d ∧ i (S d)=j d
  diff : ∀ d, a d≠b d
  uniq : ∀ d f, i d=i f → a d=a f → b d=b f → d=f
  ci : ∀ d, k (I d)=k d
  cr : ∀ d, k (R d)=k d
  cs : ∀ d, k (S d)=k d

namespace Table
variable {D X Y C : Type} (G : Table D X Y C)
def J (d : D) := G.S (G.I d)
def T (d : D) := G.R (G.J d)
def backR (d : D) := G.I (G.R (G.I d))
def backS (d : D) := G.I (G.S (G.I d))
def Pair (d : D) := G.T (G.T d)=d ∧ G.T d≠d
def Triple (d : D) := G.T (G.T (G.T d))=d ∧ G.T d≠d

theorem undoR (d : D) : G.R (G.backR d)=d := (G.ir _).trans (G.ii _)
theorem undoS (d : D) : G.S (G.backS d)=d := (G.isr _).trans (G.ii _)
theorem leftR (d : D) : G.backR (G.R d)=d := by unfold backR;rw [G.ir,G.ii]
theorem leftS (d : D) : G.backS (G.S d)=d := by unfold backS;rw [G.isr,G.ii]
theorem invol (d : D) : G.J (G.J d)=d := (G.isr _).trans (G.ii _)
theorem reverseStep (d : D) : G.T (G.J d)=G.R d := congrArg G.R (G.invol d)
theorem newCell (d : D) :
    G.i (G.J d)=G.i d ∧ G.a (G.J d)=G.b d ∧ G.b (G.J d)=G.a d := by
  unfold J
  rw [(G.col _).2.2,(G.col _).1,(G.col _).2.1, G.right,
    ← G.left (G.I d),← G.right (G.I d),G.ii]
  exact ⟨rfl,rfl,rfl⟩
theorem oldCell (d : D) :
    G.i (G.T d)=G.i d ∧ G.a (G.T d)=G.a d ∧ G.j (G.T d)=G.j (G.J d) := by
  exact ⟨(G.row _).1.trans (G.newCell d).1,
    (G.row _).2.2.trans (G.newCell d).2.2,(G.row _).2.1⟩
theorem oppositeArc (d : D) :
    G.j (G.J d)=G.j (G.T d) ∧ G.j (G.T (G.J d))=G.j d := by
  rw [G.reverseStep]
  exact ⟨(G.oldCell d).2.2.symm,(G.row d).2.1⟩
theorem sameColour (d : D) : G.k (G.J d)=G.k d ∧ G.k (G.T d)=G.k d := by
  unfold T J
  rw [G.cr,G.cs,G.ci]
  exact ⟨rfl,rfl⟩
theorem square (d : D) :
    G.T (G.T d)=G.R (G.S (G.backR (G.backS d))) := by
  unfold T J backR backS
  rw [G.ii]
theorem commute (d : D) :
    G.T (G.T d)=d ↔ G.backR (G.backS d)=G.backS (G.backR d) := by
  rw [G.square]
  constructor
  · intro h
    have t := congrArg (fun x => G.backS (G.backR x)) h
    simp only [G.leftR,G.leftS] at t
    exact t
  · intro h
    rw [h,G.undoS,G.undoR]
theorem defect (d : D) (t : G.Triple d) :
    G.backR (G.backS d)≠G.backS (G.backR d) := by
  intro h
  have u := t.1
  rw [(G.commute d).mpr h] at u
  exact t.2 u
theorem nextTriple (d : D) (t : G.Triple d) : G.Triple (G.T d) := by
  refine ⟨congrArg G.T t.1,?_⟩
  intro h
  have u := t.1
  rw [h,h] at u
  exact t.2 u
theorem otherTarget (d : D) (t : G.Triple d) : G.b d≠G.b (G.T d) := by
  intro h
  exact t.2 (G.uniq _ _ (G.oldCell d).1 (G.oldCell d).2.1 h.symm)
theorem fourColumns (d : D) (t : G.Triple d) :
    G.a d ≠ G.b d ∧ G.a d ≠ G.b (G.T d) ∧ G.a d ≠ G.b (G.T (G.T d)) ∧
    G.b d ≠ G.b (G.T d) ∧ G.b (G.T d) ≠ G.b (G.T (G.T d)) ∧
    G.b (G.T (G.T d)) ≠ G.b d := by
  have t' := G.nextTriple d t
  have e := G.otherTarget _ (G.nextTriple _ t')
  rw [t.1] at e
  have h := G.diff (G.T d)
  have f := G.diff (G.T (G.T d))
  rw [(G.oldCell d).2.1] at h
  rw [(G.oldCell _).2.1,(G.oldCell d).2.1] at f
  exact ⟨G.diff d,h,f,G.otherTarget _ t,G.otherTarget _ t',e⟩
theorem propagate (d : D) (u : ∀ v, G.Pair v ∨ G.Triple v) :
    (∃ v, G.k v=G.k d ∧ G.Pair v) ∨
    (G.Triple (G.J d) ∧ G.Triple (G.J (G.T d)) ∧ G.Triple (G.J (G.T (G.T d)))) := by
  by_cases h : ∃ v, G.k v=G.k d ∧ G.Pair v
  · exact .inl h
  have aux (x : D) (e : G.k x=G.k d) : G.Triple (G.J x) :=
    (u _).resolve_left fun t => h ⟨_,(G.sameColour _).1.trans e,t⟩
  exact .inr ⟨aux _ rfl,aux _ (G.sameColour _).2,
    aux _ ((G.sameColour _).2.trans (G.sameColour _).2)⟩
end Table

namespace Sparse

-- At most seven links. Counts of link vertices of degrees 2,3,4.
-- At degree two at least three cells have degree two. At degree
-- three, at least two do by the symmetric arc condition.
theorem cells22 (m r a b c p : Nat) (dim : 5≤m)
    (pop : a+b+c=m) (links : 2*a+3*b+4*c=2*r)
    (cost : 3*r≤22) (odd : b=2)
    (base : 3*a+2*b≤p)
    (hub : a=2 → b=2 → c=1 → 3*a+2*b+3≤p) : 13≤p := by omega
theorem cells23 (m r a b c p : Nat) (dim : 5≤m)
    (pop : a+b+c=m) (links : 2*a+3*b+4*c=2*r)
    (cost : 3*r≤23) (base : 3*a+2*b≤p) : 7≤p := by omega

-- A degree-three vertex uses 10 or more arcs, arranged in a symmetric
-- simple graph. With at most 7 incident symbols the bounds below
-- use only the maximum degree 3 and the impossibility of a full K4
-- realized by three directed four-cycles.
theorem atThree (p t : Nat) (size : 4≤p+t) (arcs : 10≤2*p+3*t)
    (even : 2∣(2*p+3*t)) (high : 2*p+3*t≤12)
    (full : p+t=4 → t≠4) :
    2≤p := by omega

-- Bounds specialized to the available budget at a vertex of link
-- degree three. Fourteen would need a sixth-link table of weight
-- at least 23 and the other odd vertex also consumes an even total.
theorem threeCap (r x w : Nat) (links : 6≤r)
    (low : x+3*(r-3)≤w) (bound : w≤23) (even : 2∣x)
    (other : r=6 → x=14 → 24≤w) : x≤12 := by omega
theorem noFour (a b c : Nat) (sa : 3≤a) (ab : a≤b) (bc : b≤c)
    (cap : a+b+c≤12) (even : 2∣(a+b+c))
    (four : c≤4) : (a=3 ∧ b=3 ∧ c=4) ∨ (a=4 ∧ b=4 ∧ c=4) := by omega

-- When every positive cell has degree three, a row of length four
-- needs four distinct neighbouring rows. If the longer side is at
-- least five, counting that side already gives twenty cells.
theorem pureMass (m p w : Nat) (dim : 5≤m)
    (cells : 4*m≤p) (sum : 3*p=2*w) : 30≤w ∧ 20≤p := by omega

theorem unmixed (p e n h : Nat)
    (degree : 114≤e) (weight : 30*e≤3*n) (flags : 5*(3*h)=6*n)
    (used : 20≤p) : 1140≤n ∧ 456≤h ∧ 20≤p := by omega

-- Every used row and every used column of the triple-only colour
-- needs at least four positions. At a fixed pentagon each of five
-- base edges then supplies at least 19 other pentagons. Only a
-- consecutive pair of bases may count a second time.
theorem neighbourCount (one two tot : Nat) (inc : 95≤one+2*two)
    (partition : tot=one+two) : 48≤tot := by omega
end Sparse

namespace Score
-- Units of one tenth of the point used in Study 874.
-- Edge budget per open component-edge incidence is 2400.
theorem charge (w d q : Nat) (cost : 1200≤q*w)
    (twice : d=2*w) : 2400≤d*q := by
  subst d
  rw [Nat.mul_assoc,Nat.mul_comm w q]
  omega
theorem price22 (p t : Nat) (labels : 2*p+t=44)
    (cells : 13≤p) : 2400≤2*p*58+t*50 := by omega
theorem price23 (p t : Nat) (labels : 2*p+t=46)
    (cells : 7≤p) : 2400≤2*p*58+t*50 := by omega
theorem fourByFour : 8*2*75+8*3*50=2400 := by decide
theorem constantRate (w q : Nat)
    (kind : (w=12 ∧ q=100) ∨ (w=15 ∧ q=80) ∨ (w=18 ∧ q=70) ∨
     (w=20 ∧ q=60) ∨ (w=21 ∧ q=58) ∨ (w=24 ∧ q=50) ∨
     (25≤w ∧ w<30 ∧ q=48) ∨ (w=30 ∧ q=40) ∨ (31≤w ∧ w≤32 ∧ q=39) ∨ (33≤w ∧ q=37)) :
    1200≤q*w := by
  rcases kind with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> omega

-- Simple-pentagon accounting. Each heavy score is at most 60
-- except for the K4 case, which cannot touch any light edge.
theorem branch75 (k light other score : Nat)
    (has : 0<k) (split : k+light+other=5)
    (isol : 3≤k+other)
    (near : light=2 → 1≤other ∧ k≤1)
    (cap : score≤75*k+100*light+60*other) :
    score≤408 := by omega

theorem fourLight (a b c heavy score : Nat)
    (lights : a+b+c=4) (few : a≤2)
    (high : b>0 → heavy≤48)
    (six : c>0 → heavy≤50)
    (cap : score≤100*a+80*b+70*c+heavy) : score≤408 := by omega
theorem twoHeavy (a b c u v score : Nat)
    (lights : a+b+c=3) (few : a≤3) (hu : u≤60) (hv : v≤60)
    (three : a=3 → (u≤50 ∧ v≤58) ∨ (u≤58 ∧ v≤50))
    (cap : score≤100*a+80*b+70*c+u+v) : score≤408 := by omega
theorem manyHeavy (a b c r score : Nat) (split : a+b+c+r=5)
    (many : 3≤r) (cap : score≤100*a+80*b+70*c+60*r) : score≤408 := by omega
end Score

namespace Radius

-- s is the number of selected darts (outgoing grid edges) on a line.
-- A line in the two-step projection carries four separate cells of
-- long-orbit degree at least three, in the absence of a nearby pair.
structure Line where
  s : Nat
  seen : Bool
  mass : seen=true → 12≤s

def hits (l : List Line) := (l.filter Line.seen).length
theorem lines (l : List Line) : 12*hits l ≤ (l.map Line.s).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have a := x.mass
    unfold hits at *
    cases h : x.seen
    · simp [List.filter,h]; omega
    · have y := a h
      simp [List.filter,h]; omega

-- At the original row take the four cells reached in zero or one
-- horizontal step. With both projections of size four each of the
-- three other row names must give a map on these four columns.
abbrev F := Fin 4
def valid (f : F → F) : Prop :=
  (∀ a b, f a=f b → a=b) ∧ (∀ a, f (f a)≠a)
theorem covers (a b c d : F) (h : a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d)
    (x : F) : x=a ∨ x=b ∨ x=c ∨ x=d := by
  revert x a b c d
  decide +kernel
theorem cycle (f : F → F) (hf : valid f) (x : F) : f (f (f (f x)))=x := by
  have neq (z : F) : f z≠z := by
    intro e
    exact hf.2 z ((congrArg f e).trans e)
  have adj (z : F) : f z≠f (f z) := (neq _).symm
  have a : f (f (f x))≠x := by
    intro e
    have last (y : F) : y=x ∨ y=f x ∨ y=f (f x) ∨ f y=y := by
      by_cases s : y=x
      · exact .inl s
      by_cases t : y=f x
      · exact .inr (.inl t)
      by_cases u : y=f (f x)
      · exact .inr (.inr (.inl u))
      rcases covers x (f x) (f (f x)) y
        ⟨(neq _).symm,(hf.2 _).symm,Ne.symm s,adj _,Ne.symm t,Ne.symm u⟩ (f y)
        with q|q|q|q
      · exact False.elim (u (hf.1 y _ (q.trans e.symm)))
      · exact False.elim (s (hf.1 y _ q))
      · exact False.elim (t (hf.1 y _ q))
      · exact .inr (.inr (.inr q))
    have all (z : F) : z=x ∨ z=f x ∨ z=f (f x) :=
      (last z).imp_right fun p => p.imp_right fun q => q.resolve_right (neq z)
    have bad : ∀ a b c : Fin 4, (∀ z, z=a ∨ z=b ∨ z=c) → False := by decide +kernel
    exact bad _ _ _ all
  rcases covers x (f x) (f (f x)) (f (f (f x)))
    ⟨(neq _).symm,(hf.2 _).symm,Ne.symm a,adj _,(hf.2 _).symm,adj _⟩
    (f (f (f (f x)))) with t|t|t|t
  · exact t
  · exact False.elim (a (hf.1 _ _ t))
  · exact False.elim (hf.2 _ t)
  · exact False.elim (neq _ t)

theorem disjoint (f g : F → F) (hf : valid f) (hg : valid g)
    (no : ∀ x, f x≠g x) (x : F) : g x≠f (f x) := by
  intro h
  have ne (z : F) : f z≠z := by
    intro e;exact hf.2 z ((congrArg f e).trans e)
  have top := cycle f hf x
  have a : f (f (f x))≠x := fun e => ne x ((congrArg f e.symm).trans top)
  have any (z : F) := covers x (f x) (f (f x)) (f (f (f x)))
    ⟨(ne _).symm,(hf.2 _).symm,Ne.symm a,(ne _).symm,(hf.2 _).symm,(ne _).symm⟩ z
  have at2 : g (f (f x))=f x := by
    rcases any (g (f (f x))) with e|e|e|e
    · exact False.elim (hg.2 x ((congrArg g h).trans e))
    · exact e
    · exact False.elim (hf.2 x (hg.1 _ _ (e.trans h.symm)))
    · exact False.elim (no _ e.symm)
  rcases any (g (f (f (f x)))) with e|e|e|e
  · exact no _ (top.trans e.symm)
  · exact ne _ (hg.1 _ _ (e.trans at2.symm))
  · exact a (hg.1 _ _ (e.trans h.symm))
  · exact hg.2 _ ((congrArg g e).trans e)

theorem impossible (f g h : F → F) (af : valid f) (ag : valid g) (ah : valid h)
    (fg : ∀ i, f i≠g i) (fh : ∀ i, f i≠h i) (gh : ∀ i, g i≠h i) : False := by
  have ne (p : F → F) (hp : valid p) (z : F) : p z≠z := by
    intro e; exact hp.2 z ((congrArg p e).trans e)
  rcases covers 0 (f 0) (g 0) (h 0)
    ⟨(ne f af _).symm,(ne g ag _).symm,(ne h ah _).symm,fg _,fh _,gh _⟩ (f (f 0))
    with e|e|e|e
  · exact af.2 0 e
  · exact ne f af _ e
  · exact disjoint f g af ag fg 0 e.symm
  · exact disjoint f h af ah fh 0 e.symm

def Box : Prop := ∃ f g h : F → F, valid f ∧ valid g ∧ valid h ∧
  (∀ i, f i≠g i) ∧ (∀ i, f i≠h i) ∧ (∀ i, g i≠h i)
theorem escape (rows cols : List Line) (w : Nat)
    (r : (rows.map Line.s).sum=2*w) (c : (cols.map Line.s).sum=2*w)
    (closed : hits rows≤4 → hits cols≤4 → Box) : 30≤w := by
  have a := lines rows
  have b := lines cols
  by_cases m : 30≤w
  · exact m
  obtain ⟨f,g,h,v,u,t,k,l,p⟩ := closed (by omega) (by omega)
  exact False.elim (impossible f g h v u t k l p)
end Radius

namespace Radius
-- Each of five bases saves 30 points on three labels unless reached.
structure Base where
  w : Nat
  q : Nat
  visit : Nat
  bit : visit=0 ∨ visit=1
  rate : q≤50
  heavy : 30≤w → q≤40
  absent : visit=0 → ∃ rows cols : List Line,
    (rows.map Line.s).sum=2*w ∧ (cols.map Line.s).sum=2*w ∧
    (hits rows≤4 → hits cols≤4 → Box)
theorem baseBound (e : Base) : e.q≤40+10*e.visit := by
  have a := e.rate
  rcases e.bit with v|v
  · obtain ⟨r,c,x,y,z⟩ := e.absent v
    have b := e.heavy (escape _ _ _ x y z)
    omega
  · omega
theorem fiveBases (L : List Base) (h : L.length=5) :
    3*(L.map Base.q).sum≤3*(200+10*(L.map Base.visit).sum) := by
  have bound (T : List Base) :
      (T.map Base.q).sum≤40*T.length+10*(T.map Base.visit).sum := by
    induction T with
    | nil => simp
    | cons a t ih =>
      have a1 := baseBound a
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have y := bound L
  omega
end Radius

namespace Swap
-- In the weight-thirty configuration the alternative rows are
-- a, b, c. Row c is blocked by a common column. The other two
-- candidates are the swapped cells. A second choice violates girth.
structure Neighbour (V : Type) where
  adj : V → V → Prop
  sym : ∀ {p q}, adj p q → adj q p
  triangle : ∀ {p q r}, adj p r → adj q r → ¬adj p q
  unique : ∀ {p q u v}, p≠q → adj p u → adj q u → adj p v → adj q v → u=v

theorem branches {V : Type} (G : Neighbour V) (p q u v r a : V)
    (diff : p≠q) (separate : u≠v)
    (pu : G.adj p u) (qv : G.adj q v)
    (same : G.adj q a ∧ G.adj r a)
    (cover : ∃ t, G.adj p t ∧ G.adj q t ∧ (t=u ∨ t=v ∨ t=r)) :
    (G.adj q u ↔ ¬G.adj p v) := by
  have no : G.adj q u → G.adj p v → False :=
    fun h k => separate (G.unique diff pu h k qv)
  constructor
  · exact no
  · intro n
    obtain ⟨t,f,g,e⟩ := cover
    rcases e with e|e|e
    · exact e ▸ g
    · exact False.elim (n (e ▸ f))
    · exact False.elim (G.triangle same.1 same.2 (e ▸ g))

-- Verify the five local odd tuples and their endpoints in the
-- actual row coordinates (three choices of auxiliary row).
abbrev Q := Nat × Nat × Nat × Nat × Nat
def odd (q : Q) : Bool :=
  let (i,j,a,b,c) := q
  let t := [i,j,a,b,c]
  t.all (· < 5) && t.eraseDups.length == 5 &&
    (t.map (fun x => ((t.dropWhile (· != x)).filter (· < x)).length)).sum%2 == 1
def rowCases (q : Q) : Bool :=
  let (i,j,a,b,c) := q
  odd q && i<2 && !odd (i,c,a,b,j) && !odd (j,c,b,a,i) &&
    !odd (j,a,b,i,c) && !odd (i,b,a,j,c)
def tests : List Q :=
  [(0,2,1,3,4),(0,3,4,2,1),(0,2,4,1,3),(1,3,2,4,0),(0,3,1,4,2)]
theorem rows : tests.all rowCases=true := by decide +kernel

def opp (z : Nat → Nat → Prop) (q : Q) :=
  let (i,j,a,b,_) := q
  z i a ↔ ¬z j b

theorem obstruction (z : Nat → Nat → Prop) (sym : ∀ a b, z a b ↔ z b a)
    (cover : ∀ u ∈ tests, opp z u) : False := by
  have a : z 0 1 ↔ ¬z 2 3 := cover (0,2,1,3,4) (by decide)
  have b : z 0 4 ↔ ¬z 3 2 := cover (0,3,4,2,1) (by decide)
  have c : z 0 4 ↔ ¬z 2 1 := cover (0,2,4,1,3) (by decide)
  have d : z 1 2 ↔ ¬z 3 4 := cover (1,3,2,4,0) (by decide)
  have e : z 0 1 ↔ ¬z 3 4 := cover (0,3,1,4,2) (by decide)
  rw [sym 3 2] at b
  rw [sym 2 1] at c
  have f := (b.trans a.symm).trans (e.trans d.symm)
  have h : ¬z 0 4 := fun k => (c.mp k) (f.mp k)
  exact h (c.mpr (fun t => h (f.mpr t)))

-- No three consecutive cheap, unvisited bases.
def free (a b c d e : Bool) : Bool :=
  !(a && b && c || b && c && d || c && d && e || d && e && a || e && a && b)
def price (x : Bool) : Nat := if x then 40 else 37
theorem cap : ∀ a b c d e : Bool, free a b c d e=true →
    price a+price b+price c+price d+price e≤194 := by decide +kernel
end Swap

namespace Gap
-- Five even line totals of at least 12. Four tight lines force
-- all ten links. Three tight lines force at least nine.
theorem lines32 (a b c d e w extra : Nat)
    (ord : 12≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e)
    (even : 2∣a ∧ 2∣b ∧ 2∣c ∧ 2∣d ∧ 2∣e)
    (sum : a+b+c+d+e+extra=2*w)
    (small : w≤32) (_positive : extra=0 ∨ 6≤extra)
    (exhaust : d=12 → w=30) :
    extra=0 ∧ (w=30 ∨ (w=32 ∧ a=12 ∧ b=12 ∧ c=12 ∧ d=14 ∧ e=14)) := by omega

-- A length-five cycle cannot contain all three sides on three
-- distinct positions. Normalize the first position to 0.
def side (i j : Nat) : Bool := (i+1)%5==j || (j+1)%5==i
theorem noTriangle : ∀ i j : Fin 5,
    ¬ (side 0 i.val=true ∧ side i.val j.val=true ∧ side j.val 0=true) := by decide +kernel

theorem deficit (w : Nat) (_bound : 30≤w)
    (profile : w≤32 → w=30 ∨ w=32)
    (tri : w=32 → ∃ i j : Fin 5,
      side 0 i.val=true ∧ side i.val j.val=true ∧ side j.val 0=true) :
    w=30 ∨ 33≤w := by
  by_cases e : w≤32
  · rcases profile e with h|h
    · exact .inl h
    · obtain ⟨i,j,edges⟩ := tri h
      exact False.elim (noTriangle i j edges)
  · omega
end Gap

namespace Ledger
structure Pent where
  f : Nat
  b : Nat
  l : Nat
  score : Nat
  partition : f+b+l=55
  paired : 2∣b
  long : l=0 ∨ 3≤l
  cap : score≤408*b+250*l

theorem per (x : Pent) : x.score ≤ 21966 + 66*x.f := by
  have a := x.partition
  have b := x.paired
  have c := x.long
  have d := x.cap
  omega

theorem total (L : List Pent) :
    (L.map Pent.score).sum ≤ 21966*L.length + 66*(L.map Pent.f).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := per h
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

structure Edge where
  cost : Nat
  floor : 2400≤cost

theorem lower (E : List Edge) : 2400*E.length ≤ (E.map Edge.cost).sum := by
  induction E with
  | nil => simp
  | cons h t ih =>
    have a := h.floor
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem incidence (L : List Pent) (E : List Edge) (I P : Nat)
    (h : L.length=58094400) (inc : I=E.length+15*P)
    (fixed : (L.map Pent.f).sum=12*P)
    (balance : (E.map Edge.cost).sum=(L.map Pent.score).sum) :
    1200*I ≤ 638050795200 + 18396*P ∧ (531708997≤I → 0<P) := by
  have a := total L
  have b := lower E
  omega

-- M counts pentagons whose triple belongs to a component that
-- contains a transposition, possibly on a different pentagon.
structure Special where
  score : Nat
  mixed : Nat
  bit : mixed=0 ∨ mixed=1
  pairCost : Nat
  tripleCost : Nat
  split : score=pairCost+tripleCost
  pairs : pairCost≤52*408
  triple : tripleCost≤3*250
  pure : mixed=0 → tripleCost≤3*200

theorem sharpen (x : Special) : x.score≤21816+150*x.mixed := by
  have a := x.split
  have b := x.pairs
  have c := x.triple
  rcases x.bit with p|p
  · have f := x.pure p; omega
  · omega

theorem reduced (L : List Special) :
    (L.map Special.score).sum ≤ 21816*L.length+150*(L.map Special.mixed).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := sharpen h
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem mixing (L : List Special) (E : List Edge) (I M : Nat)
    (h : L.length=58094400) (inc : I=E.length)
    (mixed : (L.map Special.mixed).sum=M)
    (balance : (E.map Edge.cost).sum=(L.map Special.score).sum) :
    16*I ≤ 8449249536 + M ∧
    (528078097≤I → 0<M) ∧ (530000000≤I → 30750464≤M) := by
  have a := reduced L
  have b := lower E
  omega
end Ledger

namespace Local
-- Count the five bases separately on extremal pentagons. J counts
-- those allowing a visit to a transposition in at most three switches.
structure Entry where
  f : Nat
  b : Nat
  l : Nat
  score : Nat
  visits : Nat
  excess : Nat
  split : f+b+l=55
  even : 2∣b
  sizes : l=0 ∨ 3≤l
  normal : score≤408*b+250*l
  extra : excess=0 ∨ (excess=1 ∧ f=0 ∧ 5≤l)
  special : f=0 → l=3 → score≤408*b+3*(200+10*visits)

theorem cost (x : Entry) :
    x.score+166*x.excess ≤ 21816+216*x.f+30*x.visits := by
  have a := x.split
  have b := x.even
  have c := x.sizes
  have d := x.normal
  have e := x.extra
  have h := x.special
  by_cases f : x.f=0
  · by_cases l : x.l=3
    · have o := h f l;omega
    · omega
  · omega

theorem sumCost (L : List Entry) :
    (L.map Entry.score).sum+166*(L.map Entry.excess).sum ≤
    21816*L.length+216*(L.map Entry.f).sum+30*(L.map Entry.visits).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := cost h
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem aggregate (L : List Entry) (E : List Ledger.Edge) (P I J D : Nat)
    (h : L.length=58094400) (inc : I=E.length+15*P)
    (f : (L.map Entry.f).sum=12*P) (v : (L.map Entry.visits).sum=J)
    (d : (L.map Entry.excess).sum=D)
    (balance : (E.map Ledger.Edge.cost).sum=(L.map Entry.score).sum) :
    1200*I+83*D≤633693715200+19296*P+15*J := by
  have a := sumCost L
  have b := Ledger.lower E
  omega

theorem thresholds (I J D M : Nat)
    (bound : 1200*I+83*D≤633693715200+15*J)
    (maxFive : J≤5*M) :
    16*I≤8449249536+M ∧ (528078097≤I → 0<M) ∧
    (530000000≤I → 153752320≤J ∧ 30750464≤M) := by omega
end Local

namespace Cross
structure Entry where
  f : Nat
  b : Nat
  l : Nat
  score : Nat
  hit : Nat
  split : f+b+l=55
  even : 2∣b
  sizes : l=0 ∨ 3≤l
  normal : score≤408*b+250*l
  avoid : f=0 → l=3 → hit=0 → score≤408*b+3*194

theorem cost (x : Entry) : x.score≤21798+234*x.f+168*x.hit := by
  have a := x.split
  have b := x.even
  have c := x.sizes
  have d := x.normal
  by_cases f : x.f=0
  · by_cases e : x.l=3 ∧ x.hit=0
    · have g := x.avoid f e.1 e.2; omega
    · omega
  · omega

theorem tally (L : List Entry) : (L.map Entry.score).sum≤
    21798*L.length+234*(L.map Entry.f).sum+168*(L.map Entry.hit).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have a := cost h
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem mainBound (L : List Entry) (E : List Ledger.Edge) (P I M : Nat)
    (h : L.length=58094400) (inc : I=E.length+15*P)
    (f : (L.map Entry.f).sum=12*P) (v : (L.map Entry.hit).sum=M)
    (balance : (E.map Ledger.Edge.cost).sum=(L.map Entry.score).sum) :
    2400*I≤1266341731200+38808*P+168*M ∧
    (P=0 → 527642389≤I → 0<M) ∧ (P=0 → 530000000≤I → 33680172≤M) := by
  have a := tally L
  have b := Ledger.lower E
  omega
end Cross

end S875

#print axioms S875.Table.undoR
#print axioms S875.Table.undoS
#print axioms S875.Table.leftR
#print axioms S875.Table.leftS
#print axioms S875.Table.invol
#print axioms S875.Table.reverseStep
#print axioms S875.Table.newCell
#print axioms S875.Table.oldCell
#print axioms S875.Table.oppositeArc
#print axioms S875.Table.sameColour
#print axioms S875.Table.square
#print axioms S875.Table.commute
#print axioms S875.Table.defect
#print axioms S875.Table.nextTriple
#print axioms S875.Table.otherTarget
#print axioms S875.Table.fourColumns
#print axioms S875.Table.propagate
#print axioms S875.Sparse.cells22
#print axioms S875.Sparse.cells23
#print axioms S875.Sparse.atThree
#print axioms S875.Sparse.threeCap
#print axioms S875.Sparse.noFour
#print axioms S875.Sparse.pureMass
#print axioms S875.Sparse.unmixed
#print axioms S875.Sparse.neighbourCount
#print axioms S875.Score.charge
#print axioms S875.Score.price22
#print axioms S875.Score.price23
#print axioms S875.Score.fourByFour
#print axioms S875.Score.constantRate
#print axioms S875.Score.branch75
#print axioms S875.Score.fourLight
#print axioms S875.Score.twoHeavy
#print axioms S875.Score.manyHeavy
#print axioms S875.Radius.lines
#print axioms S875.Radius.covers
#print axioms S875.Radius.cycle
#print axioms S875.Radius.disjoint
#print axioms S875.Radius.impossible
#print axioms S875.Radius.escape
#print axioms S875.Radius.baseBound
#print axioms S875.Radius.fiveBases
#print axioms S875.Swap.branches
#print axioms S875.Swap.rows
#print axioms S875.Swap.obstruction
#print axioms S875.Swap.cap
#print axioms S875.Gap.lines32
#print axioms S875.Gap.noTriangle
#print axioms S875.Gap.deficit
#print axioms S875.Ledger.per
#print axioms S875.Ledger.total
#print axioms S875.Ledger.lower
#print axioms S875.Ledger.incidence
#print axioms S875.Ledger.sharpen
#print axioms S875.Ledger.reduced
#print axioms S875.Ledger.mixing
#print axioms S875.Local.cost
#print axioms S875.Local.sumCost
#print axioms S875.Local.aggregate
#print axioms S875.Local.thresholds
#print axioms S875.Cross.cost
#print axioms S875.Cross.tally
#print axioms S875.Cross.mainBound
