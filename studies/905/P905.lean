import Std
set_option maxHeartbeats 3000000
namespace S905

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

-- On occupied cells the five adjacent projections return the same far point.
theorem close {F X : Type} (q : F → X) (a b c d e : X → X)
    (q1 q2 q3 q4 : F → X)
    (h1 : ∀ f, a (q f)=q1 f) (h2 : ∀ f, b (q1 f)=q2 f)
    (h3 : ∀ f, c (q2 f)=q3 f) (h4 : ∀ f, d (q3 f)=q4 f)
    (h5 : ∀ f, e (q4 f)=q f) (f : F) :
    e (d (c (b (a (q f)))))=q f := by rw [h1,h2,h3,h4,h5]

-- The five maps between holes go twice around the star in reverse.
theorem holes (a b c d e : Nat) :
    ((a+b)+(b+c)+(c+d)+(d+e)+(e+a))%2=0 := by omega

-- Splicing one new label into a cycle keeps its number of cycles.
theorem splice (r : Nat) (h : r≤55) :
    ((55-r)%2+1)%2=(56-r)%2 := by omega

def odd56 (r : Nat) := (56-r)%2
def odd55 (r : Nat) := (55-r)%2
def only (r : Nat) := if r=1 then 1 else 0

theorem removePoint (xs : List Nat) (small : ∀ r ∈ xs, r≤55) :
    total xs odd55 + total xs odd56=xs.length ∧
    total xs only≤total xs odd56 := by
  induction xs with
  | nil => simp [total]
  | cons r rs ih =>
    have h := splice r (small r (by simp))
    have d := ih (fun k hk => small k (by simp [hk]))
    have a : odd55 r+odd56 r=1 := by unfold odd55 odd56; omega
    have b : only r≤odd56 r := by unfold only odd56; split <;> omega
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Each step groups the 55 rows at one vertex of a pentagon.
-- odd is the number of odd 56-point rows. shortOdd counts odd maps on 55.
structure Step where
  odd : Nat
  singles : Nat
  direct : Nat
  shortOdd : Nat
  perm : Nat
  counts : List Nat
  size : counts.length=55
  small : ∀ r ∈ counts, r≤55
  o : total counts odd56=odd
  h : total counts odd55=shortOdd
  s : total counts only=singles
  factor : perm%2=(55*54/2+shortOdd+55*direct)%2

def bit (s : Step) := s.odd%2
theorem stepCounts (s : Step) : s.shortOdd+s.odd=55 ∧ s.singles≤s.odd := by
  have h := removePoint s.counts s.small
  rw [s.o,s.h,s.s,s.size] at h
  exact h

theorem stepSign (s : Step) :
    s.perm%2=(bit s+s.direct)%2 := by
  have := stepCounts s
  have := s.factor
  unfold bit
  omega

theorem stepSum (ss : List Step) :
    total ss Step.perm%2=(total ss bit+total ss Step.direct)%2 := by
  induction ss with
  | nil => rfl
  | cons s l ih =>
    have := stepSign s
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

structure Ring where
  ss : List Step
  size : ss.length=5
  -- The 2,970 ordinary cells are fixed. The other five transitions
  -- have signs obtained by taking pairs of star matchings.
  holeSign : ∃ a b c d e : Nat, total ss Step.perm%2=
    ((a+b)+(b+c)+(c+d)+(d+e)+(e+a))%2

def Ring.z (p : Ring) := total p.ss Step.direct%2
def Ring.k (p : Ring) := total p.ss bit
def Ring.load (p : Ring) := total p.ss Step.singles
def Ring.active (p : Ring) := if p.z=1 then p.k else 0
def Ring.full (p : Ring) := if p.z=1 ∧ p.load≥274 then 1 else 0
def pairs (k : Nat) := k*(k-1)

theorem joint (p : Ring) : p.k%2=p.z := by
  have := stepSum p.ss
  obtain ⟨a,b,c,d,e,h⟩ := p.holeSign
  rw [holes] at h
  unfold Ring.k Ring.z
  omega

theorem stepLoad (xs : List Step) :
    total xs bit≤xs.length ∧ total xs Step.singles≤54*xs.length+total xs bit := by
  induction xs with
  | nil => simp [total]
  | cons s l ih =>
    have := stepCounts s
    simp only [total,bit,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem ceiling (p : Ring) :
    p.k≤5 ∧ p.load≤270+p.k ∧ (p.z=1 → p.k=1 ∨ p.k=3 ∨ p.k=5) ∧
    (p.z=1 → 274≤p.load → p.k=5) := by
  have h := stepLoad p.ss
  rw [p.size] at h
  have := joint p
  unfold Ring.load Ring.k at *
  omega

theorem highLoad (p : Ring) (h : p.z=1) (n : 274≤p.load) :
    ∀ s ∈ p.ss, s.odd=55 := by
  have j := (ceiling p).2.2.2 h n
  have lim : ∀ l : List Step, total l bit=l.length → 55*l.length≤total l Step.singles+1 →
      ∀ s ∈ l, s.odd=55 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k g s hs
      have h1 := stepLoad l
      have h2 := stepCounts a
      change bit a+total l bit=l.length+1 at k
      change 55*(l.length+1)≤a.singles+total l Step.singles+1 at g
      have hb : bit a=a.odd%2 := rfl
      rcases List.mem_cons.mp hs with v|v
      · subst s; omega
      · exact ih (by omega) (by omega) s v
  apply lim
  · rw [p.size]; exact j
  · rw [p.size]; unfold Ring.load at n; omega

theorem twins (a b : Nat) (one : a≤1) (two : b≤1) (h : (1+a+b)%2=1) :
    a=b := by omega

theorem collision (k : Nat) (h : k≤5) :
    k+6*(if k%2=1 then k else 0)≤pairs k+15*(k%2) := by
  have t : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases t with e|e|e|e|e|e <;> subst k <;> decide

theorem corner (p : Ring) :
    p.k+6*p.active≤pairs p.k+15*p.z ∧ p.active≤5*p.z ∧
    5*p.full≤p.active ∧ p.z*p.load≤275*p.z := by
  have h := ceiling p
  have e := joint p
  have a := collision p.k h.1
  rw [e] at a
  have b : p.z≤1 := by unfold Ring.z; omega
  unfold Ring.active Ring.full at *
  by_cases z : p.z=1
  · simp only [z,if_true,Nat.one_mul,true_and] at *
    split <;> omega
  · have z0 : p.z=0 := by omega
    simp [z0] at *
    omega

theorem ringSum (ps : List Ring) :
    total ps Ring.k+6*total ps Ring.active≤total ps (fun p => pairs p.k)+15*total ps Ring.z ∧
    total ps Ring.active≤5*total ps Ring.z ∧ 5*total ps Ring.full≤total ps Ring.active ∧
    total ps (fun p => p.z*p.load)≤275*total ps Ring.z := by
  induction ps with
  | nil => simp [total]
  | cons p l ih =>
    have := corner p
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

-- Cauchy over signed integers, via the ordered-pair inequality.
def sq (xs : List Int) := (xs.map (fun x => x*x)).sum

theorem twice (a b : Int) : 2*(a*b)≤a*a+b*b := by
  have t : 0≤(a-b)*(a-b) := by
    by_cases h : 0≤a-b
    · exact Int.mul_nonneg h h
    · have l : 0≤ -(a-b) := by omega
      have p := Int.mul_nonneg l l
      rw [Int.neg_mul_neg] at p
      exact p
  simp only [Int.sub_mul,Int.mul_sub] at t
  rw [Int.mul_comm b a] at t
  omega

theorem oneRow (a : Int) (xs : List Int) :
    2*(a*xs.sum)≤(xs.length:Int)*(a*a)+sq xs := by
  induction xs with
  | nil => simp [sq]
  | cons b l ih =>
    have := twice a b
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.mul_add,Int.add_mul,Int.one_mul] at *
    omega

theorem cauchy (xs : List Int) : xs.sum*xs.sum≤(xs.length:Int)*sq xs := by
  induction xs with
  | nil => simp [sq]
  | cons b l ih =>
    have := oneRow b l
    simp only [sq,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.mul_add,Int.add_mul,Int.one_mul] at *
    rw [Int.mul_comm l.sum b]
    omega

-- All counts in a second sphere are taken with ordered edge endpoints.
structure Cell where
  flag : Nat
  r : Nat
  small : flag≤1

def diff (x : Cell) : Int := (x.r:Int)-7*x.flag
def inside (x : Cell) := x.flag*x.r

theorem cellSquare (x : Cell) :
    diff x*diff x+14*(inside x:Int)=((x.r*x.r:Nat):Int)+49*(x.flag:Int) := by
  have h := x.small
  unfold diff inside
  have d : x.flag=0 ∨ x.flag=1 := by omega
  rcases d with w|w <;> simp [w,Int.sub_mul,Int.mul_sub,Int.mul_comm (x.r:Int) 7] <;> omega

theorem cellSum (xs : List Cell) :
    (xs.map diff).sum+7*(total xs Cell.flag:Int)=(total xs Cell.r:Int) ∧
    sq (xs.map diff)+14*(total xs inside:Int)=
      (total xs (fun x => x.r*x.r):Int)+49*(total xs Cell.flag:Int) := by
  induction xs with
  | nil => simp [total,sq]
  | cons x l ih =>
    have := cellSquare x
    have step : diff x+7*(x.flag:Int)=(x.r:Int) := by unfold diff; omega
    simp only [total,sq,List.map_cons,List.sum_cons,Int.natCast_add] at *
    constructor <;> omega

def norm (ds : List Nat) := total ds (fun t => t*t)

theorem degrees (ds : List Nat) (n : ds.length=57) : ds.sum*ds.sum≤57*norm ds := by
  have eq : (ds.map (fun x : Nat => (x:Int))).sum=(ds.sum:Int) ∧
      sq (ds.map (fun x : Nat => (x:Int)))=(norm ds:Int) := by
    clear n
    induction ds with
    | nil => simp [norm,sq,total]
    | cons a l ih =>
      simp only [norm,total,sq,List.map_cons,List.sum_cons,Int.natCast_add,
        Int.natCast_mul] at *
      constructor <;> omega
  have c := cauchy (ds.map (fun x : Nat => (x:Int)))
  rw [List.length_map,n,eq.1,eq.2] at c
  have q : ((ds.sum*ds.sum:Nat):Int)≤57*(norm ds:Int) := by
    rw [Int.natCast_mul]; exact c
  omega

structure Layer where
  ds : List Nat
  xs : List Cell
  branches : ds.length=57
  size : xs.length=3192
  mass : total xs Cell.flag=ds.sum
  regular : total xs Cell.r=56*ds.sum
  common : total xs (fun x => x.r*x.r)+total xs inside+norm ds=
    56*ds.sum+ds.sum*ds.sum

def Layer.D (g : Layer) := norm g.ds
def Layer.w (g : Layer) := g.ds.sum
def Layer.a (g : Layer) := total g.xs inside

theorem sphere (g : Layer) : 8*g.a≤56*g.w+7*g.D := by
  have h := cauchy (g.xs.map diff)
  have z := cellSum g.xs
  rw [List.length_map,g.size] at h
  have m : (g.xs.map diff).sum=49*(g.ds.sum:Int) := by
    rw [g.mass,g.regular] at z; omega
  rw [m,Int.mul_assoc,← Int.mul_assoc (g.ds.sum:Int) 49,Int.mul_comm (g.ds.sum:Int) 49,Int.mul_assoc 49 (g.ds.sum:Int),← Int.natCast_mul] at h
  have d := degrees g.ds g.branches
  have a := g.mass
  have b := g.common
  unfold Layer.a Layer.D Layer.w
  omega

theorem allLayers (gs : List Layer) :
    8*total gs Layer.a≤56*total gs Layer.w+7*total gs Layer.D := by
  induction gs with
  | nil => simp [total]
  | cons g l ih =>
    have := sphere g
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

structure Edge where
  x : Nat
  y : Nat

def Edge.D (e : Edge) := e.x*e.x+e.y*e.y
def Edge.a (e : Edge) := 2*(e.x*e.y)

theorem edges (es : List Edge) : total es Edge.a≤total es Edge.D := by
  induction es with
  | nil => simp [total]
  | cons e l ih =>
    have h : e.a≤e.D := by
      have := twice e.x e.y
      rw [← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul] at this
      unfold Edge.a Edge.D
      omega
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

-- j counts marked sides, single indicates a spanning triple.
structure Tri where
  j : Nat
  single : Nat
  size : j≤3
  cap : single≤1
  odd : single=1 → j%2=1

def Tri.o (v : Tri) := v.j%2

theorem angle (j : Nat) (h : j≤3) : 3*(j%2)+pairs j≤3*j := by
  have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases t with e|e|e|e <;> subst j <;> decide

theorem triangles (vs : List Tri) :
    total vs Tri.single≤total vs Tri.o ∧
    3*total vs Tri.o+total vs (fun v => pairs v.j)≤3*total vs Tri.j := by
  induction vs with
  | nil => simp [total]
  | cons v l ih =>
    have h := angle v.j v.size
    have := v.cap
    have := v.odd
    simp only [total,Tri.o,List.map_cons,List.sum_cons] at *
    omega

-- Four triples on four branches. Edge marks occur twice in total.
theorem fourth (a b c d e f : Nat) (even : (a+b+c)%2=0) :
    (a+d+e)%2=0 ∨ (b+d+f)%2=0 ∨ (c+e+f)%2=0 := by omega

structure EvenFace where
  x : Nat
  y : Nat
  z : Nat
  -- Other even faces on the 54 possible fourth vertices.
  incidences : List Nat
  size : incidences.length=54
  covers : ∀ k ∈ incidences, k=1 ∨ k=3
  count : x+y+z=3+incidences.sum

def EvenFace.fee (f : EvenFace) := f.x+f.y+f.z

theorem faceFloor (f : EvenFace) : 57≤f.fee := by
  have g : ∀ xs : List Nat, (∀ k ∈ xs, k=1 ∨ k=3) → xs.length≤xs.sum := by
    intro xs h
    induction xs with
    | nil => simp
    | cons x l ih =>
      have := h x (by simp)
      have := ih (fun k hk => h k (by simp [hk]))
      rw [List.length_cons,List.sum_cons]
      omega
  have := g f.incidences f.covers
  have := f.size
  have := f.count
  unfold EvenFace.fee
  omega

theorem faces (fs : List EvenFace) : 57*fs.length≤total fs EvenFace.fee := by
  induction fs with
  | nil => simp [total]
  | cons f l ih =>
    have := faceFloor f
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

-- Each incidence chooses a base table and its other four corners.
structure Contact (m : Nat) where
  p : Ring
  l : Nat
  r : Nat
  u : Nat
  decompose : p.k+u=m+l+r+2

def Contact.z {m} (v : Contact m) := v.p.z

theorem propagateSum (m : Nat) (xs : List (Contact m)) :
    total xs Contact.z%2=(xs.length*m+total xs Contact.l+total xs Contact.r+
    total xs Contact.u)%2 := by
  induction xs with
  | nil => simp [total]
  | cons y l ih =>
    have h : y.p.k%2=y.z := joint y.p
    have := y.decompose
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

-- x counts even triple rows, z counts odd turns. far counts unmarked
-- occurrences two vertices away in all 56 pentagons through this table.
structure Table where
  x : Nat
  s : Nat
  z : Nat
  left : Nat
  right : Nat
  far : Nat
  rows : x+s≤55
  labels : z≤56
  turn : z%2=(55-x)%2
  l : left%2=0
  r : right%2=0
  -- Sum the five signs over 56 readings, using unmarked bits on the two
  -- far corners. Changing those two bits adds zero modulo two.
  views : List (Contact (z%2))
  length : views.length=56
  count : total views Contact.z=z
  adjL : total views Contact.l=left
  adjR : total views Contact.r=right
  opposite : total views Contact.u=far

def Table.u (t : Table) := t.x%2
def Table.m (t : Table) := t.z%2
def Table.joint (t : Table) := t.z*t.s
def Table.active (t : Table) := t.z*t.m

theorem shadow (t : Table) :
    t.m+t.u=1 ∧ t.far%2=t.m ∧ t.m≤t.z ∧ t.m≤t.active ∧ t.active≤55*t.m := by
  have := t.turn
  have p := propagateSum _ t.views
  rw [t.length,t.count,t.adjL,t.adjR,t.opposite] at p
  have := t.l
  have := t.r
  have := t.labels
  have := t.rows
  unfold Table.active Table.m Table.u
  by_cases h : t.z%2=1
  · rw [h,Nat.mul_one]; omega
  · have h0 : t.z%2=0 := by omega
    rw [h0,Nat.mul_zero]; omega

theorem squareCap (x : Nat) (lim : x≤55) : x*x+55*(x%2)≤56*x := by
  by_cases h : x=0
  · subst x; decide
  have e := Nat.mul_le_mul_right (x-1) lim
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at e
  have p : x≤x*x := by
    have a : 1≤x := by omega
    simpa using Nat.mul_le_mul_left x a
  omega

theorem loadCap (t : Table) : t.joint+55*t.x≤3025+54*t.u := by
  have h := t.rows
  have a := t.labels
  have g := (shadow t).1
  unfold Table.joint
  by_cases d : t.u=1
  · have k := Nat.mul_le_mul_right t.s a
    unfold Table.u at d
    unfold Table.u
    omega
  · have z : t.z≤55 := by unfold Table.m at g; omega
    have k := Nat.mul_le_mul_right t.s z
    omega

theorem tableSum (ts : List Table) :
    total ts Table.m+total ts Table.u=ts.length ∧
    total ts Table.far%2=total ts Table.m%2 ∧ total ts Table.m≤total ts Table.far ∧
    total ts Table.m≤total ts Table.active ∧ total ts Table.active≤55*total ts Table.m ∧
    total ts (fun t => t.x*t.x)+55*total ts Table.u≤56*total ts Table.x ∧
    total ts Table.joint+55*total ts Table.x≤3025*ts.length+54*total ts Table.u := by
  induction ts with
  | nil => simp [total]
  | cons t l ih =>
    have a := shadow t
    have b := loadCap t
    have h := t.rows
    have c := squareCap t.x (by omega)
    change t.x*t.x+55*t.u≤56*t.x at c
    have d : t.m≤t.far := by omega
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

-- These are alignment identities for the different readings of the graph.
structure Census where
  ps : List Ring
  ts : List Table
  vs : List Tri
  gs : List Layer
  es : List Edge
  fs : List EvenFace
  tables : ts.length=5187000
  triples : vs.length=95095000
  part : total vs Tri.o+fs.length=vs.length
  sides : total ts Table.x=3*fs.length
  double : total ts (fun t => t.x*t.x)=total fs EvenFace.fee
  distant : total ts Table.far=112*total ts Table.u
  overlap : total ps Ring.active=total ts Table.active
  shared : total ps (fun p => p.z*p.load)=total ts Table.joint
  appearances : total ps Ring.k=56*total ts Table.m
  co : total ps (fun p => pairs p.k)=total es Edge.a+total gs Layer.a
  mass : total gs Layer.w=2*total ts Table.m
  degree : total gs Layer.D=total es Edge.D
  angles : total vs (fun v => pairs v.j)+2*total ts Table.m=total es Edge.D
  marks : total vs Tri.j=55*total ts Table.m

def S (c : Census) := total c.vs Tri.single
def O (c : Census) := total c.vs Tri.o
def Z (c : Census) := total c.ps Ring.z
def B (c : Census) := total c.ts Table.m
def U (c : Census) := total c.ts Table.u
def D (c : Census) := total c.es Edge.D
def J (c : Census) := total c.ts Table.joint
def R (c : Census) := total c.ps Ring.full
def E (c : Census) := c.fs.length

theorem packed (c : Census) :
    8*total c.ps (fun p => pairs p.k)≤112*B c+15*D c := by
  have := c.co
  have := c.degree
  have := c.mass
  have := edges c.es
  have := allLayers c.gs
  unfold B D
  omega

theorem fiveTables (c : Census) :
    B c≤5*Z c ∧ 384*B c≤15*D c+120*Z c ∧
    R c≤11*B c ∧ J c≤275*Z c := by
  have := packed c
  have := ringSum c.ps
  have := tableSum c.ts
  have := c.overlap
  have := c.shared
  have := c.appearances
  unfold B D Z R J at *
  omega

theorem density (c : Census) :
    S c≤O c ∧ 3*O c+D c≤167*B c ∧ 3*O c≤715*Z c := by
  have h := triangles c.vs
  have a := c.angles
  have b := c.marks
  have j := fiveTables c
  unfold S O D B Z at *
  omega

theorem uncovered (c : Census) :
    45904≤U c ∧ 55*U c≤111*E c ∧ 22746≤E c ∧
    J c+165*E c≤15690675000+54*U c := by
  have a := tableSum c.ts
  have := c.tables
  have := c.distant
  have := c.sides
  have := c.double
  have := faces c.fs
  unfold U E J
  have ev : total c.ts Table.u%2=0 := by omega
  have floorU : 45904≤total c.ts Table.u := by omega
  omega

theorem absolute (c : Census) :
    S c≤95072254 ∧ O c≤95072254 ∧ R c≤56552056 ∧ J c≤15689400726 := by
  have h := uncovered c
  have a := fiveTables c
  have b := density c
  have e := (tableSum c.ts)
  have := c.distant
  have := c.tables
  have := c.triples
  have := c.part
  unfold U E J S O B R at *
  have even : total c.ts Table.u%2=0 := by omega
  by_cases f : c.fs.length=22746
  · have hi : total c.ts Table.u≤45904 := by omega
    omega
  · have hi : 22747≤c.fs.length := by omega
    by_cases g : c.fs.length=22747
    · have k : total c.ts Table.u≤45907 := by omega
      omega
    · have n : 22748≤c.fs.length := by omega
      omega

-- The two previous inequalities are hypotheses, not formulas about bare graphs.
structure Prior (c : Census) where
  H : Nat
  L : Nat
  P : Nat
  charge : 871416000+10*Z c≤L+300*P
  score : 129405276000≤36*H+63*L+144*S c+2700*P

theorem bounds {c : Census} (p : Prior c) :
    1040034996000≤12*p.H+1165*p.L+344100*p.P ∧
    12857207936≤4*p.H+7*p.L+300*p.P := by
  have := p.charge
  have := p.score
  have := density c
  have := absolute c
  omega

theorem test {c : Census} (p : Prior c)
    (h : 12*p.H+1165*p.L<1040034996000 ∨ 4*p.H+7*p.L<12857207936) :
    1≤p.P := by
  have := bounds p
  omega
end S905
#print axioms S905.close
#print axioms S905.holes
#print axioms S905.splice
#print axioms S905.removePoint
#print axioms S905.stepCounts
#print axioms S905.stepSign
#print axioms S905.stepSum
#print axioms S905.joint
#print axioms S905.stepLoad
#print axioms S905.ceiling
#print axioms S905.highLoad
#print axioms S905.twins
#print axioms S905.collision
#print axioms S905.corner
#print axioms S905.ringSum
#print axioms S905.twice
#print axioms S905.oneRow
#print axioms S905.cauchy
#print axioms S905.cellSquare
#print axioms S905.cellSum
#print axioms S905.degrees
#print axioms S905.sphere
#print axioms S905.allLayers
#print axioms S905.edges
#print axioms S905.angle
#print axioms S905.triangles
#print axioms S905.fourth
#print axioms S905.faceFloor
#print axioms S905.faces
#print axioms S905.propagateSum
#print axioms S905.shadow
#print axioms S905.squareCap
#print axioms S905.loadCap
#print axioms S905.tableSum
#print axioms S905.packed
#print axioms S905.fiveTables
#print axioms S905.density
#print axioms S905.uncovered
#print axioms S905.absolute
#print axioms S905.bounds
#print axioms S905.test
