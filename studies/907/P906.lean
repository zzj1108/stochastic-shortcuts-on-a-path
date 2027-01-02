import Bridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace S906
open S905

-- Square matrices over the binary field. Rectangular maps use zero padding.
-- The interface states ordinary algebra and dimension laws explicitly.
structure Laws (α : Type) [Add α] [Mul α] [Zero α] where
  rk : α → Nat
  assoc : ∀ a b c : α, a*b*c=a*(b*c)
  right : ∀ a b c : α, (a+b)*c=a*c+b*c
  left : ∀ a b c : α, a*(b+c)=a*b+a*c
  zeroR : ∀ x : α, x*0=0
  zeroL : ∀ x : α, 0*x=0
  plusR : ∀ x : α, x+0=x
  plusL : ∀ x : α, 0+x=x
  cancel : ∀ a b : α, a+(b+a)=b
  rL : ∀ x y : α, rk (x*y)≤rk x
  rR : ∀ x y : α, rk (x*y)≤rk y
  add : ∀ x y : α, rk (x+y)≤rk x+rk y
  z : rk 0=0
  disjoint : ∀ a b : α, a*a=a → b*b=b → a*b=0 → b*a=0 → rk (a+b)=rk a+rk b
  twice : ∀ a : α, a+a=0

variable {α : Type} [Add α] [Mul α] [Zero α]

structure Plane (l : Laws α) where
  A : α
  M : α
  C : α
  mm : M*M=M
  ma : M*A=0
  am : A*M=0
  size : l.rk M=1520
  signs : C=A*C+C*A

def Plane.U {l : Laws α} (b : Plane l) := b.M+b.C

theorem sandwich {l : Laws α} (b : Plane l) : b.M*b.U*b.M=b.M := by
  have z : b.M*b.C*b.M=0 := by
    rw [b.signs,l.left,← l.assoc b.M b.A,b.ma,l.zeroL,l.plusL,
      ← l.assoc b.M b.C,l.assoc,b.am,l.zeroR]
  unfold Plane.U
  rw [l.left,l.right,z,l.plusR,b.mm,b.mm]

theorem switched {l : Laws α} (b : Plane l) (D T : α) :
    b.M*(b.U+(b.A*D+T*b.A))*b.M=b.M := by
  rw [l.left,l.left,← l.assoc b.M b.A,b.ma,l.zeroL,l.plusL,
    l.right,sandwich,← l.assoc b.M T,l.assoc (b.M*T),b.am,l.zeroR,l.plusR]

theorem compress (l : Laws α) (x y z : α) : l.rk (x*y*z)≤l.rk y :=
  Nat.le_trans (l.rL _ _) (l.rR _ _)

-- F and G are the coefficient and synthesis maps. B is the coordinate
-- projection onto the paired slots. L and R extract the off-diagonal block.
structure Blocks (l : Laws α) (b : Plane l) where
  p : Nat
  F : α
  G : α
  B : α
  L : α
  R : α
  D : α
  T : α
  fact : G*F=b.M*(b.U+(b.A*D+T*b.A))*b.M
  fg : F*b.M=F
  gf : b.M*G=G
  unit : B*B=B
  row : B*F=F
  col : G*B=G
  slots : l.rk B=2*p
  corner : L*B*R=0

variable {l : Laws α} {b : Plane l}

def Blocks.minor (k : Blocks l b) := k.L*(k.F*k.G)*k.R

theorem remainder (l : Laws α) (B N : α) (e : B*B=B) (f : N*N=N)
    (a : B*N=N) (c : N*B=N) : l.rk B=l.rk N+l.rk (B+N) := by
  have u : N*(B+N)=0 := by rw [l.left,c,f,l.twice]
  have v : (B+N)*N=0 := by rw [l.right,a,f,l.twice]
  have w : (B+N)*(B+N)=B+N := by rw [l.right,u,l.plusR,l.left,e,a]
  have s := l.disjoint N (B+N) f w u v
  rwa [l.cancel] at s

theorem blockBound (k : Blocks l b) : 1520+l.rk k.minor≤2*k.p := by
  have base : k.G*k.F=b.M := k.fact.trans (switched b _ _)
  have n : k.F*k.G*(k.F*k.G)=k.F*k.G := by
    rw [← l.assoc,l.assoc k.F k.G k.F,base,k.fg]
  have u : k.B*(k.F*k.G)=k.F*k.G := by rw [← l.assoc,k.row]
  have v : k.F*k.G*k.B=k.F*k.G := by rw [l.assoc,k.col]
  have h := remainder l _ _ k.unit n u v
  rw [k.slots] at h
  have ge := compress l k.G (k.F*k.G) k.F
  rw [← l.assoc k.G k.F,base,k.gf,base,b.size] at ge
  have cut := compress l k.L (k.B+k.F*k.G) k.R
  rw [l.left,l.right,k.corner,l.plusL] at cut
  unfold Blocks.minor
  omega

-- On independent vertices the nonedge matrix is all-ones plus identity.
structure Slice (k : Blocks l b) where
  a : Nat
  X : α
  Y : α
  ones : α
  one : l.rk ones≤1
  diag : l.rk (X*k.minor*Y+ones)=a

theorem sliceBound {k : Blocks l b} (s : Slice k) : 1519+s.a≤2*k.p := by
  have h := l.add (s.X*k.minor*s.Y) s.ones
  rw [s.diag] at h
  have := compress l s.X k.minor s.Y
  have := blockBound k
  have := s.one
  omega

-- A complete host layer with a selected subset of x vertices.
structure Layer57 (x : Nat) where
  xs : List Cell
  size : xs.length=3250
  flags : total xs Cell.flag=x
  regular : total xs Cell.r=57*x
  walks : total xs (fun c => c.r*c.r)+total xs inside=56*x+x*x

def Layer57.arcs {x} (g : Layer57 x) := total g.xs inside

theorem upper {x} (g : Layer57 x) : 65*g.arcs≤455*x+x*x := by
  have h := cauchy (g.xs.map diff)
  have z := cellSum g.xs
  rw [List.length_map,g.size] at h
  rw [g.flags,g.regular] at z
  have m : (g.xs.map diff).sum=50*(x:Int) := by omega
  rw [m,Int.mul_assoc,← Int.mul_assoc (x:Int) 50,Int.mul_comm (x:Int) 50,
    Int.mul_assoc 50 (x:Int),← Int.natCast_mul] at h
  have := g.walks
  unfold Layer57.arcs
  omega

def pos (c : Cell) : Int := (c.r:Int)+8*c.flag

theorem plusSquare (c : Cell) :
    pos c*pos c=((c.r*c.r:Nat):Int)+16*(inside c:Int)+64*(c.flag:Int) := by
  have := c.small
  unfold pos inside
  have d : c.flag=0 ∨ c.flag=1 := by omega
  rcases d with w|w <;> simp [w,Int.add_mul,Int.mul_add,Int.mul_comm (c.r:Int) 8] <;> omega

theorem plusSum (xs : List Cell) :
    (xs.map pos).sum=(total xs Cell.r:Int)+8*(total xs Cell.flag:Int) ∧
    sq (xs.map pos)=(total xs (fun c => c.r*c.r):Int)+16*(total xs inside:Int)+
      64*(total xs Cell.flag:Int) := by
  induction xs with
  | nil => simp [total,sq]
  | cons c l ih =>
    have := plusSquare c
    have w : pos c=(c.r:Int)+8*(c.flag:Int) := rfl
    simp only [total,sq,List.map_cons,List.sum_cons,Int.natCast_add] at *
    constructor <;> omega

theorem lower {x} (g : Layer57 x) : x*x≤400*x+50*g.arcs := by
  have h := cauchy (g.xs.map pos)
  have z := plusSum g.xs
  rw [List.length_map,g.size] at h
  rw [g.flags,g.regular] at z
  have m : (g.xs.map pos).sum=65*(x:Int) := by omega
  rw [m,Int.mul_assoc,← Int.mul_assoc (x:Int) 65,Int.mul_comm (x:Int) 65,
    Int.mul_assoc 65 (x:Int),← Int.natCast_mul] at h
  have := g.walks
  unfold Layer57.arcs
  omega

-- Delete a minimum-degree vertex and its neighbours. The remaining
-- independent-set budget falls by one. Girth supplies the two-level count.
inductive Peel : Nat → Nat → Prop where
  | stop (a) : Peel a 0
  | next {a x d y} (g : Layer57 x) (size : x=y+1+d)
      (degree : d*x≤g.arcs) (tree : 1+d*d≤x) (rest : Peel a y) : Peel (a+1) x

def cap : Nat → Nat
  | 0 => 0
  | n+1 => let y := cap n
           min ((65*y+520)/64) (y+1+(y+9)/5)

theorem capacity {a x} (h : Peel a x) : x≤cap a := by
  induction h with
  | stop => omega
  | @next a x d y g sz deg tr _ ih =>
    have w := upper g
    have s : (65*d)*x≤(455+x)*x := by rw [Nat.mul_assoc,Nat.add_mul]; omega
    have t := Nat.le_of_mul_le_mul_right s (show 0<x by omega)
    have z := S905.twice (d:Int) 3
    rw [Int.mul_comm (d:Int) 3,← Int.natCast_mul] at z
    rw [cap]
    omega

theorem relax {a x} (h : Peel a x) {n} (w : a≤n) : Peel n x := by
  induction h generalizing n with
  | stop => exact .stop n
  | next g sz deg tr _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .next g sz deg tr (ih (by omega))

theorem pivotFloor {k : Blocks l b} (s : Slice k) (h : Peel s.a k.p) :
    793≤k.p := by
  have := blockBound k
  have := sliceBound s
  by_cases u : k.p≤792
  · have m := capacity (relax h (show s.a≤65 by omega))
    have t : cap 65=785 := by decide
    have n := capacity (relax h (show s.a≤51 by omega))
    have v : cap 51=536 := by decide
    omega
  · omega

-- Each row records a maximum degree in the current 57-vertex graph.
-- Delete its star but retain the isolated vertex.
structure Cut where
  d : Nat
  cross : Nat
  keep : Nat
  small : d≤28
  nonempty : 1≤d
  counted : cross≤keep
  maximum : cross+d≤d*d

theorem drop (s : Cut) (sparse : s.d+s.keep≤162) :
    55+2*s.cross+s.d*s.d≤56*s.d := by
  have := s.maximum
  have := s.nonempty
  have := s.small
  have := s.counted
  by_cases u : s.d≤3
  · by_cases w : s.d=1
    · have : s.d*s.d=1 := by rw [w]
      omega
    · have := Nat.mul_le_mul_left s.d u
      rw [Nat.mul_comm s.d 3] at this
      omega
  by_cases v : s.d≤15
  · have := Nat.mul_le_mul_left s.d v
    rw [Nat.mul_comm s.d 15] at this
    by_cases e : s.d=4
    · have : s.d*s.d=16 := by rw [e]
      omega
    · omega
  · have d := Nat.mul_le_mul_left s.d s.small
    rw [Nat.mul_comm s.d 28] at d
    omega

inductive Erase : Nat → Nat → Nat → Prop where
  | done : Erase 0 0 0
  | step {n u v} (s : Cut) (rest : Erase s.keep n v)
      (count : u+s.d*s.d+2*s.cross=v+56*s.d) :
      Erase (s.d+s.keep) (n+1) u

theorem starCost {q n u} (e : Erase q n u) (h : q≤162) : 55*n≤u := by
  induction e with
  | done => decide
  | step s _ count ih =>
    have := drop s h
    have := ih (by omega)
    omega

-- Neighbourhood switches at each vertex give link counts.
structure Local where
  q : Nat
  n : Nat
  even : Nat
  links : List Nat
  branches : links.length=57
  sum : links.sum=3*even
  minimal : ∀ x ∈ links, q≤x
  cover : n≤56
  sparse : q≤162 → Erase q n even

theorem linkCost {q} (xs : List Nat) (h : ∀ x ∈ xs, q≤x) :
    xs.length*q≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih (fun t ht => h t (by simp [ht]))
    rw [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem localBound (v : Local) : 55*v.n≤v.even := by
  by_cases h : v.q≤162
  · exact starCost (v.sparse h) h
  · have a := linkCost v.links v.minimal
    rw [v.branches,v.sum] at a
    have := v.cover
    omega

theorem stars (vs : List Local) : 55*total vs Local.n≤total vs Local.even := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have := localBound v
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

-- The second use of the matrix is on the actual, unswitched local rows.
-- The parity test for one private pair and for two crossing edges.
theorem privatePair (u a b : Nat) (bit : u≤1) (h : (u+a+b)%2=1)
    (none : a=0) (zero : b=0) : u=1 := by omega

theorem noDouble (u a b : Nat) (h : (u+a+b)%2=1)
    (apart : u=0) (first : a=1) (second : b=1) : False := by omega

-- Genuine adjacency reasoning for the obstruction between two private sets.
def Few {β : Type} (P : β → Prop) (s : Nat) : Prop :=
  (s=0 ∧ ∀ z, ¬P z) ∨ (s=1 ∧ ∃ i, P i ∧ ∀ j, P j → j=i)

structure Geometry (β : Type) where
  adj : β → β → Prop
  symm : ∀ {i j}, adj i j → adj j i
  girth3 : ∀ {v i j}, adj v i → adj v j → ¬adj i j
  girth4 : ∀ {v w i j}, v≠w → adj v i → adj w i → adj v j → adj w j → i=j
  live : β → Prop
  bit : β → β → Nat
  bound : ∀ i j, bit i j≤1
  support : ∀ {i j}, bit i j=1 → ∃ v, live v ∧ adj v i ∧ adj v j
  parity : ∀ {i j s t}, i≠j → ¬adj i j →
    Few (fun z => bit i z=1 ∧ adj j z) s →
    Few (fun z => bit j z=1 ∧ adj i z) t → (bit i j+s+t)%2=1

variable {β : Type} {g : Geometry β} {i j v w : β}

structure Own (g : Geometry β) (v i : β) : Prop where
  edge : g.adj v i
  only : ∀ {u}, g.live u → g.adj u i → u=v

theorem onRoot (h : Own g v i) (b : g.bit i j=1) : g.adj v j := by
  obtain ⟨u,live,a,c⟩ := g.support b
  rwa [← h.only live a]

theorem emptyPath (h : Own g v i) (k : Own g v j) :
    Few (fun z => g.bit i z=1 ∧ g.adj j z) 0 :=
  Or.inl ⟨rfl,fun _ p => g.girth3 k.edge (onRoot h p.1) p.2⟩

theorem sameRoot (h : Own g v i) (k : Own g v j) (ne : i≠j) :
    g.bit i j=1 := by
  have a := g.parity ne (g.girth3 h.edge k.edge) (emptyPath h k) (emptyPath k h)
  exact privatePair _ _ _ (g.bound i j) a rfl rfl

theorem onePath {a : β} (h : Own g v i) (k : Own g v a)
    (ne : i≠a) (e : g.adj j a) (sep : v≠j) :
    Few (fun z => g.bit i z=1 ∧ g.adj j z) 1 :=
  Or.inr ⟨rfl,a,⟨sameRoot h k ne,e⟩,fun _ p =>
    g.girth4 sep (onRoot h p.1) p.2 k.edge e⟩

theorem crossImpossible {a b : β} (hi : Own g v i) (ha : Own g v a)
    (hj : Own g w j) (hb : Own g w b) (vw : v≠w) (ia : i≠a) (jb : j≠b)
    (vj : v≠j) (wi : w≠i) (ij : i≠j) (ib : g.adj i b) (ja : g.adj j a) : False := by
  have no : ¬g.adj i j := fun e =>
    ia (g.girth4 vj hi.edge (g.symm e) ha.edge ja)
  have off : g.bit i j=0 := by
    have := g.bound i j
    by_cases t : g.bit i j=1
    · obtain ⟨u,x,y,z⟩ := g.support t
      exact False.elim (vw ((hi.only x y).symm.trans (hj.only x z)))
    · omega
  exact noDouble _ _ _ (g.parity ij no (onePath hi ha ia ja vj)
    (onePath hj hb jb ib wi)) off rfl rfl

theorem zeroSet (hi : ∀ u, g.live u → ¬ g.adj u i)
    (hj : ∀ u, g.live u → ¬ g.adj u j) (ne : i≠j) : g.adj i j := by
  have none : ∀ x, (∀ u, g.live u → ¬ g.adj u x) → ∀ y, g.bit x y≠1 := by
    intro x h y t
    obtain ⟨u,a,b,_⟩ := g.support t
    exact h u a b
  by_cases a : g.adj i j
  · exact a
  · have f := g.parity (s:=0) (t:=0) ne a
      (Or.inl ⟨rfl,fun z p => none i hi z p.1⟩)
      (Or.inl ⟨rfl,fun z p => none j hj z p.1⟩)
    exact False.elim (none i hi j (privatePair _ _ _ (g.bound i j) f rfl rfl))


def zeroBit (i : Nat) := if i=0 then 1 else 0
def oneBit (i : Nat) := if i=1 then 1 else 0

theorem chord (i : Nat) (d : i≤57) :
    i*i+114≤59*i+114*zeroBit i+56*oneBit i := by
  unfold zeroBit oneBit
  split
  · subst i; decide
  split
  · subst i; decide
  have e := Nat.mul_le_mul_right (i-2) d
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm i 2,Nat.sub_le_iff_le_add] at e
  omega

theorem chords (xs : List Nat) (h : ∀ i ∈ xs, i≤57) :
    norm xs+114*xs.length≤59*xs.sum+114*total xs zeroBit+56*total xs oneBit := by
  induction xs with
  | nil => simp [norm,total]
  | cons i l ih =>
    have := chord i (h i (by simp))
    have := ih (fun a ha => h a (by simp [ha]))
    simp only [norm,total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

structure Private where
  m : Nat
  x : Nat
  a : Nat
  hits : List Nat
  layer : Layer57 x
  size : hits.length=3250
  degree : ∀ i ∈ hits, i≤57
  sum : hits.sum=57*m
  pairs : norm hits+a=56*m+m*m
  exception : total hits zeroBit≤2
  outside : total hits oneBit≤x+m
  internal : a+56*total hits oneBit≤57*m+56*x
  unique : layer.arcs+m≤m*m

theorem activeFloor (w : Private) : 98≤w.m := by
  have ch := chords w.hits w.degree
  rw [w.size,w.sum] at ch
  have := w.pairs
  have := w.exception
  have := w.outside
  have := w.unique
  have := lower w.layer
  by_cases h : w.m≤97
  · have := Nat.mul_le_mul_right w.m h
    have t := S905.twice (w.m:Int) 97
    rw [Int.mul_comm (w.m:Int) 97,← Int.natCast_mul] at t
    -- The internal arc term is controlled by the private active vertices too.
    have := w.internal
    have z : 953≤w.x := by omega
    have := Nat.mul_le_mul_left w.x z
    rw [Nat.mul_comm w.x 953] at this
    omega
  · omega

-- Class sizes are stored minus one. Every cross pair is a failed table.
structure Classes (l : Laws α) where
  W : α
  extra : List Nat
  bad : Nat
  size : extra.length+extra.sum=57
  positive : 1≤extra.length
  triple : extra.length=1 ∨ 3≤extra.length
  pairs : 2*bad+norm extra+2*extra.sum+extra.length=3249
  rows : l.rk W+1≤extra.length

def Classes.live (g : Classes l) := if g.extra.length=1 then 0 else 1

theorem convex (xs : List Nat) : norm xs≤xs.sum*xs.sum := by
  induction xs with
  | nil => simp [norm,total]
  | cons i l ih =>
    simp only [norm,total,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add] at *
    omega

theorem classBound (g : Classes l) :
    55*l.rk g.W+112*g.live≤2*g.bad := by
  have := g.size
  have := g.pairs
  have := g.rows
  have z := convex g.extra
  unfold Classes.live
  rcases g.triple with h|h
  · rw [if_pos h]; omega
  · have n : g.extra.sum≤54 := by omega
    have := Nat.mul_le_mul_right g.extra.sum n
    rw [if_neg (by omega)]; omega

def blend (l : Laws α) : List (Classes l) → α
  | [] => 0
  | g::gs => g.W+blend l gs

theorem classSum (gs : List (Classes l)) :
    55*l.rk (blend l gs)+112*total gs Classes.live≤2*total gs Classes.bad := by
  induction gs with
  | nil => simp [blend,l.z,total]
  | cons g gs ih =>
    have h := l.add g.W (blend l gs)
    have := classBound g
    simp only [total,List.map_cons,List.sum_cons,blend] at *
    omega

theorem lost (w : Private) (gs : List (Classes l)) (u : blend l gs=b.U)
    (m : total gs Classes.live=w.m) : 47288≤total gs Classes.bad := by
  have t := classSum gs
  rw [u,m] at t
  have a := compress l b.M b.U b.M
  rw [sandwich,b.size] at a
  have := activeFloor w
  omega

def failed (t : Table) := if t.x=0 then 0 else 1
def goodUse (t : Table) := if t.x=0 then t.z else 0
def onRing (p : Ring) := if p.z=1 then total p.ss (fun s => (if s.odd=55 then 1 else 0)) else 0

theorem fullUse (p : Ring) : 5*p.full≤onRing p := by
  unfold Ring.full onRing
  split
  next h =>
    have u := highLoad p h.1 h.2
    rw [if_pos h.1]
    have e : ∀ ss : List Step, (∀ s ∈ ss, s.odd=55) →
        total ss (fun s => (if s.odd=55 then 1 else 0))=ss.length := by
      intro xs
      induction xs with
      | nil => simp [total]
      | cons v vs ih =>
        intro h
        have q := ih (fun a ha => h a (by simp [ha]))
        have r := h v (by simp)
        simp only [total,List.map_cons,List.sum_cons,List.length_cons,if_pos r] at *
        omega
    rw [e p.ss u,p.size]
    decide
  next => omega

theorem ringUse (ps : List Ring) : 5*total ps Ring.full≤total ps onRing := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have := fullUse p
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem tableUse (ts : List Table) :
    total ts goodUse+55*total ts failed≤55*ts.length ∧
    total ts Table.x%2=total ts Table.u%2 := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have a := t.turn
    have := t.labels
    have f : goodUse t+55*failed t≤55 := by
      unfold goodUse failed
      by_cases e : t.x=0
      · rw [e] at a
        rw [if_pos e,if_pos e]; omega
      · rw [if_neg e,if_neg e]; omega
    have tbit : t.u=t.x%2 := rfl
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

structure Data (l : Laws α) (c : Census) where
  plane : Plane l
  blocks : Blocks l plane
  slice : Slice blocks
  peel : Peel slice.a blocks.p
  roots : List Local
  parts : List (Classes l)
  privateData : Private
  places : roots.length=3250
  counts : parts.length=3250
  pivot : blocks.p≤total roots Local.n
  allEven : total roots Local.even=E c
  matrix : blend l parts=plane.U
  active : total parts Classes.live=privateData.m
  bad : total parts Classes.bad=total c.ts failed
  good : total c.ps onRing=total c.ts goodUse

variable {c : Census}

theorem evenCount (d : Data l c) : 43616≤E c ∧ E c%2=0 := by
  have h := stars d.roots
  rw [d.allEven] at h
  have := pivotFloor d.slice d.peel
  have := d.pivot
  have := tableUse c.ts
  have := tableSum c.ts
  have := c.sides
  have := c.tables
  have := c.distant
  unfold E at *
  omega

theorem largeLoad (d : Data l c) :
    47288≤total c.ts failed ∧ R c≤56536832 := by
  have z := lost d.privateData d.parts d.matrix d.active
  rw [d.bad] at z
  have := tableUse c.ts
  have := ringUse c.ps
  have := c.tables
  have := d.good
  unfold R
  omega

theorem totals (d : Data l c) :
    S c≤95051384 ∧ O c≤95051384 ∧ J c≤15688231656 := by
  have u := uncovered c
  have e := evenCount d
  have := density c
  have := c.triples
  have := c.part
  have := c.distant
  have := tableSum c.ts
  have := c.tables
  unfold O E U at *
  by_cases f : c.fs.length=43616
  · have : total c.ts Table.u≤88024 := by omega
    omega
  · have : 43618≤c.fs.length := by omega
    omega

theorem score {a : S904.Census} (m : Alignment a c) (d : Data l c) :
    12857541856≤4*S904.H a+7*S904.L a+300*a.P := by
  have h := (S904.main a).2
  rw [(link m).1] at h
  have := totals d
  omega

theorem trigger {a : S904.Census} (m : Alignment a c) (d : Data l c)
    (h : 4*S904.H a+7*S904.L a<12857541856) : 1≤a.P := by
  have := score m d
  omega

end S906

#print axioms S906.sandwich
#print axioms S906.switched
#print axioms S906.compress
#print axioms S906.remainder
#print axioms S906.blockBound
#print axioms S906.sliceBound
#print axioms S906.upper
#print axioms S906.plusSquare
#print axioms S906.plusSum
#print axioms S906.lower
#print axioms S906.capacity
#print axioms S906.relax
#print axioms S906.pivotFloor
#print axioms S906.drop
#print axioms S906.starCost
#print axioms S906.linkCost
#print axioms S906.localBound
#print axioms S906.stars
#print axioms S906.privatePair
#print axioms S906.noDouble
#print axioms S906.onRoot
#print axioms S906.emptyPath
#print axioms S906.sameRoot
#print axioms S906.onePath
#print axioms S906.crossImpossible
#print axioms S906.zeroSet
#print axioms S906.chord
#print axioms S906.chords
#print axioms S906.activeFloor
#print axioms S906.convex
#print axioms S906.classBound
#print axioms S906.classSum
#print axioms S906.lost
#print axioms S906.fullUse
#print axioms S906.ringUse
#print axioms S906.tableUse
#print axioms S906.evenCount
#print axioms S906.largeLoad
#print axioms S906.totals
#print axioms S906.score
#print axioms S906.trigger
