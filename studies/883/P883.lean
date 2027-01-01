import Std
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace S883
namespace Matches

-- g c is a matching via branch c, normalized using the direct match.
-- The map p b is the return on branch labels based at label b.
structure Table (I C : Type) where
  g : C → I → I
  p : I → C → C
  undo : ∀ (b : I) (c d : C), p b c=d ↔ g d (g c b)=b
  unique : ∀ (b : I) (c d : C), g c b=g d b → c=d
  one : ∀ (c : C) (u v : I), g c u=g c v → u=v

variable {I C : Type} (t : Table I C)
theorem fixed (b : I) (c : C) : t.p b c=c ↔ t.g c (t.g c b)=b :=
  t.undo b c c

-- c takes a to b to the next label. p a c reverses its first arc.
theorem change {a b : I} {c : C} (arc : t.g c a=b) :
    t.p b (t.p b c)=c ↔ t.p a c=t.p b c := by
  rw [t.undo, t.undo]
  constructor
  · intro h
    rw [arc]
    exact t.one c _ _ (h.trans arc.symm)
  · intro h
    rw [arc] at h
    exact (congrArg (t.g c) h).trans arc
end Matches

namespace Chart
structure Host (V : Type) where
  E : V → V → Prop
  rev : ∀ {a b}, E a b → E b a
  meet : ∀ {a b s t}, a≠b → E a s → E b s → E a t → E b t → s=t
variable {V : Type} (G : Host V)

theorem collapse {a b u v : V} (ne : a≠b)
    (i : G.E a u) (j : G.E b u) (k : G.E a v) (l : G.E b v) :
    u=v := G.meet ne i j k l

-- Equal fourth branches at i and i+4 identify the meetings.
-- In period four the remaining pair then has the same meeting.
theorem closeThree {a b c p u v w : V} (pb : p≠b) (ac : a≠c)
    (pu : G.E p u) (pv : G.E p v)
    (au : G.E a u) (bu : G.E b u) (bv : G.E b v)
    (cv : G.E c v) (aw : G.E a w) (cw : G.E c w) : u=w := by
  have h := G.meet pb pu bu pv bv
  subst v
  exact G.meet ac au cv aw cw

-- In period >=5, the first and fourth children at stride four
-- are distinct siblings, so three successive equalities of colour
-- (three equal entries) are impossible.
theorem stride {a b c d p r u v w : V}
    (pb : p≠b) (pc : p≠c) (ad : a≠d) (ru : r≠u)
    (ra : G.E a r) (rd : G.E d r)
    (au : G.E a u) (bu : G.E b u) (bv : G.E b v)
    (cv : G.E c v) (cw : G.E c w) (dw : G.E d w) :
    ¬ (G.E p u ∧ G.E p v ∧ G.E p w) := by
  rintro ⟨i,j,k⟩
  have h := G.meet pb i bu j bv
  have l := G.meet pc j cv k cw
  subst v
  subst w
  exact ru (G.meet ad ra rd au dw)

-- A root, three parents and six children in the standard order.
def Ten (x r s t a b c d e f : V) : Prop :=
  [x,r,s,t,a,b,c,d,e,f].Nodup ∧
  G.E x r ∧ G.E x s ∧ G.E x t ∧
  G.E r a ∧ G.E r d ∧ G.E s b ∧ G.E s e ∧ G.E t c ∧ G.E t f ∧
  G.E a b ∧ G.E b c ∧ G.E c d ∧ G.E d e ∧ G.E e f ∧ G.E f a

-- Period six: two equal-colour stride-four matches, nine apart.
theorem six {x r s t a b c d e f m n g h : V}
    (distinct : [x,r,s,t,a,b,c,d,e,f].Nodup)
    (xr : G.E x r) (xs : G.E x s) (xt : G.E x t)
    (ra : G.E r a) (rd : G.E r d) (sb : G.E s b) (se : G.E s e)
    (tc : G.E t c) (tf : G.E t f)
    (ab : G.E a b) (de : G.E d e) (fa : G.E f a) (cd : G.E c d)
    (sm : s≠m) (sn : s≠n)
    (mb : G.E m b) (mg : G.E m g) (sg : G.E s g) (cg : G.E c g)
    (ne : G.E n e) (nh : G.E n h) (sh : G.E s h) (fh : G.E f h) :
    Ten G x r s t a b c d e f := by
  have i := G.meet sm sb mb sg mg
  have j := G.meet sn se ne sh nh
  subst g
  subst h
  exact ⟨distinct,xr,xs,xt,ra,rd,sb,se,tc,tf,ab,G.rev cg,cd,de,G.rev fh,fa⟩
end Chart

namespace Four
variable {C : Type} [DecidableEq C]
structure Col (C : Type) where
  x : C
  y : C
  z : C
  pattern : (x=y ∧ y=z) ∨ (x≠y ∧ y≠z ∧ z≠x)

def mono (p : Col C) : Bool := decide (p.x=p.y)
def roll (p : Col C) : Col C :=
  ⟨p.y,p.z,p.x, by rcases p.pattern with h|h
                   · exact Or.inl ⟨h.2,(h.1.trans h.2).symm⟩
                   · exact Or.inr ⟨h.2.1,h.2.2,h.1⟩⟩
def hit (x y : C) : Nat := if x=y then 1 else 0
def agree (p q : Col C) := hit p.x q.x + hit p.y q.y + hit p.z q.z
def miss (p q : Col C) := 3 - agree p (roll (roll q))

theorem small (x y : C) : hit x y≤1 := by unfold hit; split <;> omega
theorem apart (x y z : C) (d : y≠z) : hit x y + hit x z≤1 := by
  unfold hit; split <;> split <;> simp_all

theorem diff (p q : Col C) (h : mono q=false) : agree p q≤miss p q := by
  rcases q.pattern with k|k
  · simp [mono,k.1] at h
  · have a := apart p.x q.z q.x k.2.2
    have b := apart p.y q.x q.y k.1
    have c := apart p.z q.y q.z k.2.1
    simp only [agree,miss,roll]
    omega

theorem mixed (p q : Col C) (h : mono p≠mono q) :
    agree p q≤1 ∧ 2≤miss p q := by
  rcases p.pattern with i|i <;> rcases q.pattern with j|j
  · simp [mono,i.1,j.1] at h
  · have a := apart p.z q.x q.y j.1
    have b := apart p.z q.y q.z j.2.1
    have c := apart p.z q.z q.x j.2.2
    simp only [miss,agree,roll,i.1,i.2]
    omega
  · have a := apart q.z p.x p.y i.1
    have b := apart q.z p.y p.z i.2.1
    have c := apart q.z p.z p.x i.2.2
    have flip : ∀ x y : C, hit x y=hit y x := by
      intros; simp [hit,eq_comm]
    rw [flip q.z p.x,flip q.z p.y] at a
    rw [flip q.z p.y,flip q.z p.z] at b
    rw [flip q.z p.z,flip q.z p.x] at c
    simp only [miss,agree,roll,j.1,j.2]
    omega
  · simp [mono,i.1,j.1] at h

def fee (x y : Bool) : Int := if x≠y then -3 else if x then 3 else 0

theorem cost (p q : Col C) :
    (agree p q:Int)≤2*(miss p q:Int)+fee (mono p) (mono q) := by
  by_cases h : mono p=mono q
  · rw [h]
    cases f : mono q
    · have k := diff p q f
      simp [fee]; omega
    · have a := small p.x q.x
      have b := small p.y q.y
      have c := small p.z q.z
      simp [fee,agree]; omega
  · have k := mixed p q h
    simp [fee,h]
    omega

theorem fees : ∀ a b c d : Bool, ¬(a=true ∧ b=true ∧ c=true ∧ d=true) →
    fee a b+fee b c+fee c d+fee d a≤0 := by decide

theorem turn (p : Col C) : mono (roll p)=mono p := by
  rcases p.pattern with i|i
  · simp [mono,roll,i.1,i.2]
  · simp [mono,roll,i.1,i.2.1]

theorem constantPair (p q : Col C) (a : mono p=true) (b : mono q=true) :
    (p.x=q.x ∧ miss p q=0 ∧ agree p q=3) ∨
    (p.x≠q.x ∧ miss p q=3 ∧ agree p q=0) := by
  rcases p.pattern with i|i <;> rcases q.pattern with j|j
  · by_cases k : p.z=q.z <;> simp [miss,agree,hit,roll,i.1,i.2,j.1,j.2,k]
  · simp [mono,j.1] at b
  · simp [mono,i.1] at a
  · simp [mono,i.1] at a

def uniform (a b c d : Col C) : Prop :=
  mono a=true ∧ mono b=true ∧ mono c=true ∧ mono d=true ∧
  a.x=b.x ∧ b.x=c.x ∧ c.x=d.x

def marks (a b c d : Col C) :=
  agree a b+agree b c+agree c d+agree d (roll a)
def changes (a b c d : Col C) :=
  miss a b+miss b c+miss c d+miss d (roll a)

theorem ring (a b c d : Col C) (notBlock : ¬ uniform a b c d) :
    marks a b c d ≤ 2*changes a b c d := by
  unfold marks changes
  by_cases h : mono a=true ∧ mono b=true ∧ mono c=true ∧ mono d=true
  · obtain ⟨i,j,k,l⟩ := h
    have z : (roll a).x=a.x := by
      simp [mono] at i
      exact i.symm
    have w := constantPair d (roll a) l ((turn a).trans i)
    rw [z] at w
    have n : ¬(a.x=b.x ∧ b.x=c.x ∧ c.x=d.x) :=
      fun u => notBlock ⟨i,j,k,l,u⟩
    rcases constantPair a b i j with x|x <;>
      rcases constantPair b c j k with y|y <;>
      rcases constantPair c d k l with v|v <;>
      rcases w with w|w <;> first | omega | (rcases x with ⟨x,_⟩; rcases y with ⟨y,_⟩; rcases v with ⟨v,_⟩; rcases w with ⟨w,_⟩; solve | exact False.elim (n ⟨x,y,v⟩) | exact False.elim (x (w.symm.trans (v.symm.trans y.symm))) | exact False.elim (y ((x.symm.trans w.symm).trans v.symm)) | exact False.elim (v ((y.symm.trans x.symm).trans w.symm)))
  · have i := cost a b
    have j := cost b c
    have k := cost c d
    have l := cost d (roll a)
    rw [turn] at l
    have z := fees _ _ _ _ h
    omega

theorem packing (a b c : Nat) (i : a+b≤1) (j : b+c≤1) (l : c+a≤1) :
    3*(2*(a+b+c))≤6 := by omega
theorem specialConflict (a b c : Nat) (r : a+b+c≤2)
    (centre : a=1) (left : b=1) (right : c=1) : False := by omega
end Four

namespace Six
-- h records equality with the colour four places ahead.
def bit {C : Type} [DecidableEq C] (x y : C) := if x=y then 1 else 0

theorem compare {C : Type} [DecidableEq C] (x y z : C) :
    bit x y ≤ bit x z + (1-bit y z) := by
  by_cases h : y=z
  · subst z; omega
  · simp [bit,h]; split <;> omega

theorem independent {C : Type} [DecidableEq C] (x y z : C) (h : ¬ (x=y ∧ y=z)) :
    bit x y + bit y z ≤ 1 := by
  unfold bit; split <;> split <;> simp_all

theorem nine (a b c d e f g h i : Nat)
    (s : a+b≤1 ∧ b+c≤1 ∧ c+d≤1 ∧ d+e≤1 ∧ e+f≤1 ∧
       f+g≤1 ∧ g+h≤1 ∧ h+i≤1 ∧ i+a≤1) :
    a+b+c+d+e+f+g+h+i≤4 := by omega

-- Reading around a strand, a single colour change cannot close.
inductive Trace {C : Type} [DecidableEq C] (a : C) : C → Nat → Prop where
  | start : Trace a a 0
  | step {b n} (path : Trace a b n) (c : C) : Trace a c (n+(1-bit b c))

theorem returns {C : Type} [DecidableEq C] {a b : C} {n} (path : Trace a b n) :
    (n=0 → a=b) ∧ (n=1 → a≠b) := by
  induction path with
  | start => simp
  | @step b n path c ih =>
    by_cases h : b=c
    · subst c; simpa [bit] using ih
    · simp [bit,h]; intro k
      exact fun e => h ((ih.1 k).symm.trans e)

theorem twoStrands {C : Type} [DecidableEq C] (u v w : C) (h : u≠v) :
    bit u v + bit v w + bit w u ≤ 1 := by
  simp only [bit,if_neg h]
  split <;> split <;> simp_all

structure Row where
  m : Nat
  a : Nat
  b : Nat
  c : Nat
  even : Nat
  odd : Nat
  e : even≤4
  o : odd≤4
  localSum : m≤even+odd+(a+b+c)
  returns : a≠1 ∧ b≠1 ∧ c≠1
  -- A pair of constant strands must have distinct colours under
  -- Petersen avoidance. Three constant strands are pairwise distinct.
  two : (a+b=0 ∨ b+c=0 ∨ c+a=0) → m≤6
  three : a+b+c=0 → m=0

def changes (r : Row) := r.a+r.b+r.c
theorem bound (r : Row) : r.m ≤ 3*changes r := by
  have u := r.e
  have v := r.o
  have k := r.localSum
  have f := r.returns
  have s := r.two
  have t := r.three
  unfold changes
  omega

theorem total (rs : List Row) :
    (rs.map Row.m).sum ≤ 3*(rs.map changes).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := bound r
    simp only [List.map_cons,List.sum_cons]
    omega
end Six

namespace Runs
-- Split a nonconstant cyclic word at every change, with a single
-- uncut piece when constant. Only periods >=5 are entered.
structure Piece where
  period : Nat
  size : Nat
  big : 5≤period
  pos : 0<size
  fits : size≤period

def loss (p : Piece) := if p.size=p.period then 0 else 1
def wins (r : Nat) (p : Piece) :=
  if p.size=p.period then p.size else p.size+1-r
def far (p : Piece) := if 6≤p.period then p.size else 0
def path5 (p : Piece) := if 6≤p.period then wins 5 p else 0
def sealed5 (p : Piece) := if p.period=5 ∧ p.size=5 then 5 else 0
def excess (p : Piece) := if p.size=p.period then p.size else p.size-4

theorem cost (p : Piece) (r : Nat) (hr : 1≤r) :
    wins r p ≤ p.size ∧ p.size ≤ wins r p+(r-1)*loss p := by
  unfold wins loss
  split <;> simp <;> omega

theorem ends (p : Piece) :
    path5 p ≤ far p ∧ far p ≤ path5 p+4*loss p ∧
    wins 5 p=path5 p+sealed5 p ∧
    excess p=wins 5 p := by
  have b := p.big
  have f := p.fits
  unfold path5 far sealed5 excess wins loss
  by_cases k : p.period=5
  · have ff : p.size≤5 := by omega
    rw [k]
    by_cases h : p.size=5 <;> simp [h] <;> omega
  · have a : 6≤p.period := by omega
    by_cases h : p.size=p.period <;> simp [a,k,h] <;> omega

def V (ps : List Piece) := (ps.map Piece.size).sum
def R (ps : List Piece) := (ps.map far).sum
def Y (ps : List Piece) := (ps.map path5).sum
def Z (ps : List Piece) := (ps.map sealed5).sum
def X (r : Nat) (ps : List Piece) := (ps.map (wins r)).sum
def L (ps : List Piece) := (ps.map loss).sum

theorem upper (ps : List Piece) (r : Nat) (hr : 1≤r) :
    X r ps ≤ V ps ∧ V ps ≤ X r ps+(r-1)*L ps := by
  induction ps with
  | nil => simp [X,V,L]
  | cons p ps ih =>
    have h := cost p r hr
    simp only [X,V,L,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem long (ps : List Piece) :
    Y ps≤R ps ∧ R ps≤Y ps+4*L ps ∧ X 5 ps=Y ps+Z ps := by
  induction ps with
  | nil => simp [X,Y,Z,R,L]
  | cons p ps ih =>
    have h := ends p
    simp only [X,Y,Z,R,L,List.map_cons,List.sum_cons] at *
    omega

-- Alternative count at any threshold via uncut or oversized sides.
structure Side where
  k : Nat
  breaks : Nat
  min : 5≤k
  gap : breaks≠1
def residual (r : Nat) (s : Side) :=
  if s.breaks=0 then s.k else s.k-2*r

theorem side (s : Side) (r : Nat) : s.k ≤ residual r s + r*s.breaks := by
  have h := s.gap
  unfold residual
  split
  · omega
  · have j : 2≤s.breaks := by omega
    have f := Nat.mul_le_mul_left r j
    omega

theorem sides (ss : List Side) (r : Nat) :
    (ss.map Side.k).sum ≤ (ss.map (residual r)).sum + r*(ss.map Side.breaks).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have h := side s r
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega
end Runs
namespace Ledger
open Runs

-- Each ordinary period-four row is encoded by three readings of
-- each residue class modulo four. The special rows are counted in S.
structure Quad where
  a : Four.Col Nat
  b : Four.Col Nat
  c : Four.Col Nat
  d : Four.Col Nat
  ordinary : ¬ Four.uniform a b c d

def m4 (q : Quad) := Four.marks q.a q.b q.c q.d
def l4 (q : Quad) := Four.changes q.a q.b q.c q.d
theorem quads (qs : List Quad) :
    (qs.map m4).sum ≤ 2*(qs.map l4).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h : m4 q ≤ 2*l4 q := Four.ring _ _ _ _ q.ordinary
    simp only [List.map_cons,List.sum_cons]
    omega

structure Triple where
  a : Nat
  b : Nat
  c : Nat
  ab : a+b≤1
  bc : b+c≤1
  ca : c+a≤1

def used (t : Triple) := 3*(t.a+t.b+t.c)
theorem pack (ts : List Triple) : (ts.map used).sum ≤ 3*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have k := Four.packing _ _ _ t.ab t.bc t.ca
    simp only [List.map_cons,List.sum_cons,List.length_cons,used] at *
    omega

structure Family where
  ts : List Triple
  qs : List Quad
  ps : List Piece
  N : Nat
  M : Nat
  W : Nat
  S : Nat
  L3 : Nat
  L4 : Nat
  allL : Nat
  A33 : Nat
  B : Nat
  b : Nat
  avv : Nat
  av3 : Nat
  av4 : Nat
  mass : M+W+V ps=6*N
  splitL : allL=L3+L4+L ps
  triples : M=9*ts.length
  special : S=(ts.map used).sum
  ordinary : b=S+(qs.map m4).sum
  breaks : L4=(qs.map l4).sum
  old33 : A33≤L3
  old44 : B≤L4
  ends3 : 2*M=2*A33+2*b+av3
  ends4 : 2*W=4*B+2*b+av4
  endsV : 2*V ps=2*avv+av3+av4
  runs : M≤2*N+A33

theorem middle (f : Family) :
    3*f.S≤f.M ∧ f.b≤f.S+2*f.L4 ∧
    6*f.N+f.avv=f.A33+2*f.B+2*f.b+2*V f.ps := by
  have a := pack f.ts
  have d := quads f.qs
  have e := f.mass
  have r := f.ends3
  have s := f.ends4
  have t := f.endsV
  have i := f.triples
  have j := f.special
  have k := f.ordinary
  have l := f.breaks
  omega

theorem lower (f : Family) :
    14*f.N+3*f.avv ≤ 6*V f.ps+5*f.L3+18*f.L4 := by
  have h := middle f
  have k := f.runs
  have a := f.old33
  have b := f.old44
  omega

theorem both (f : Family) :
    X 4 f.ps ≤ V f.ps ∧ V f.ps ≤ X 4 f.ps+3*L f.ps ∧
    Y f.ps ≤ R f.ps ∧ R f.ps ≤ Y f.ps+4*L f.ps ∧
    V f.ps ≤ Y f.ps+Z f.ps+4*L f.ps := by
  have a := upper f.ps 4 (by decide)
  have b := upper f.ps 5 (by decide)
  have c := long f.ps
  omega

theorem threshold (f : Family) (r : Nat) (hr : 4≤r) :
    7*f.N ≤ 3*X r f.ps + 3*(r-1)*f.allL := by
  have a := upper f.ps r (by omega)
  have b := lower f
  have c := f.splitL
  have d := Nat.mul_le_mul_right (f.L3+f.L4) (show 3≤r-1 by omega)
  rw [c,Nat.mul_assoc,Nat.mul_add]
  omega

theorem copies (f : Family) (P : Nat) (all : f.N+10*P=2662660000) :
    18638620000 ≤ 70*P + 3*X 4 f.ps + 9*f.allL ∧
    18638620000 ≤ 70*P + 3*X 8 f.ps + 21*f.allL ∧
    (3*X 4 f.ps+9*f.allL < 18638620000 ∨
     3*X 8 f.ps+21*f.allL < 18638620000 → 0<P) := by
  have h := threshold f 4 (by decide)
  have k := threshold f 8 (by decide)
  omega

theorem minimum (f : Family) (none : f.N=2662660000) (ext : f.allL=871416000) :
    3598625334≤V f.ps ∧ 3598625334≤X 4 f.ps ∧
    2727209334≤Y f.ps+Z f.ps ∧ 112961334≤X 8 f.ps := by
  have a := threshold f 4 (by decide)
  have b := threshold f 5 (by decide)
  have c := threshold f 8 (by decide)
  have d := both f
  have e := long f.ps
  omega

-- The lists below supply the stride and strand counts for period six.
structure SixFamily extends Family where
  six : List Six.Row
  n6 : Nat
  z6 : Nat
  ell : Nat
  others : Nat
  incidence : av3=2*(six.map Six.Row.m).sum+others
  sub : ell=(six.map Six.changes).sum
  rest : others≤2*(V ps-n6)
  enough : n6≤V ps
  budget : ell≤L ps
  uncut : n6≤z6+3*ell

theorem limitSix (s : SixFamily) :
    s.av3 ≤ 6*s.ell+2*(V s.ps-s.n6) ∧
    2*s.M + 3*s.n6 ≤ 3*V s.ps+3*s.L3+6*s.L4+9*s.ell := by
  have i := Six.total s.six
  have a := s.incidence
  have b := s.sub
  have c := s.rest
  have d := s.enough
  have e := middle s.toFamily
  have k := s.ends3
  have l := s.old33
  omega

theorem ifSix (s : SixFamily) (only : s.n6=V s.ps) :
    6*s.N ≤ 2*s.n6+8*s.allL ∧ 6*s.N ≤ 2*s.z6+9*s.allL := by
  have a := limitSix s
  have b := middle s.toFamily
  have c := s.old33
  have d := s.old44
  have e := s.budget
  have f := s.uncut
  have g := s.splitL
  omega

theorem sixNumbers (s : SixFamily) (only : s.n6=V s.ps)
    (np : s.N=2662660000) (ext : s.allL=871416000)
    (n z : Nat) (orbits : s.n6=18*n) (pairs : s.z6=12*z) :
    250128667≤n ∧ 338884000≤z ∧ 4502316006≤s.n6 := by
  have a := ifSix s only
  omega
end Ledger

end S883

#print axioms S883.Matches.fixed
#print axioms S883.Matches.change
#print axioms S883.Chart.collapse
#print axioms S883.Chart.closeThree
#print axioms S883.Chart.stride
#print axioms S883.Chart.six
#print axioms S883.Four.small
#print axioms S883.Four.apart
#print axioms S883.Four.diff
#print axioms S883.Four.mixed
#print axioms S883.Four.cost
#print axioms S883.Four.fees
#print axioms S883.Four.turn
#print axioms S883.Four.constantPair
#print axioms S883.Four.ring
#print axioms S883.Four.packing
#print axioms S883.Four.specialConflict
#print axioms S883.Six.compare
#print axioms S883.Six.independent
#print axioms S883.Six.nine
#print axioms S883.Six.returns
#print axioms S883.Six.twoStrands
#print axioms S883.Six.bound
#print axioms S883.Six.total
#print axioms S883.Runs.cost
#print axioms S883.Runs.ends
#print axioms S883.Runs.upper
#print axioms S883.Runs.long
#print axioms S883.Runs.side
#print axioms S883.Runs.sides
#print axioms S883.Ledger.quads
#print axioms S883.Ledger.pack
#print axioms S883.Ledger.middle
#print axioms S883.Ledger.lower
#print axioms S883.Ledger.both
#print axioms S883.Ledger.threshold
#print axioms S883.Ledger.copies
#print axioms S883.Ledger.minimum
#print axioms S883.Ledger.limitSix
#print axioms S883.Ledger.ifSix
#print axioms S883.Ledger.sixNumbers
