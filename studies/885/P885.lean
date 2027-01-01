import Std
set_option maxHeartbeats 2400000
namespace S885
namespace Track
variable {V : Type}
def walk (f : V → V) (x : V) : Nat → V
 | 0 => x
 | n+1 => f (walk f x n)

theorem follow (f : V → V) (r : Nat → V) (a : Nat)
    (arcs : ∀ j, j<a → f (r j)=r (j+1)) :
    ∀ n, n≤a → walk f (r 0) n=r n := by
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro e
    rw [walk, ih (by omega), arcs _ (by omega)]

-- The opposing permutation has the displayed period on the first row.
structure Chain (k : Nat) where
  a : Nat
  pos : 0<a
  r : Nat → Fin 56
  distinct : ∀ i j, i≤a → j≤a → r i=r j → i=j
  f : Fin k → Fin 56 → Fin 56
  along : ∀ i j, j<a → f i (r j)=r (j+1)
  period : Fin k → Nat
  positive : ∀ i, 0<period i
  returns : ∀ i, walk (f i) (r 0) (period i)=r 0
  openEnd : ¬ (∀ i, f i (r a)=r 0)

theorem longer {k : Nat} (c : Chain k) (i : Fin k) : c.a<c.period i := by
  apply Nat.lt_of_not_ge
  intro h
  have g := follow (c.f i) c.r c.a (c.along i) (c.period i) (by omega)
  have e := c.distinct _ 0 (by omega) (by omega) (g.symm.trans (c.returns i))
  have := c.positive i
  omega

theorem closes {k : Nat} (c : Chain k) (i : Fin k)
    (eq : c.period i=c.a+1) : c.f i (c.r c.a)=c.r 0 := by
  have p := c.returns i
  rw [eq,walk,follow _ _ _ (c.along i) _ (Nat.le_refl _)] at p
  exact p

theorem notAll {k : Nat} (c : Chain k) :
    ¬ (∀ i, c.period i ≤ c.a+1) := by
  intro h
  exact c.openEnd (fun i => closes c i (by have := h i; have := longer c i; omega))

-- Petersen is drawn as a hexagon with opposite pairs attached
-- to three parents, which in turn meet the centre.
def Petersen (E : V → V → Prop) :=
  ∃ w : Fin 10 → V, (∀ i j, w i=w j → i=j) ∧
  E (w 0) (w 1) ∧ E (w 1) (w 2) ∧ E (w 2) (w 3) ∧
  E (w 3) (w 4) ∧ E (w 4) (w 5) ∧ E (w 5) (w 0) ∧
  E (w 6) (w 0) ∧ E (w 6) (w 3) ∧ E (w 7) (w 1) ∧
  E (w 7) (w 4) ∧ E (w 8) (w 2) ∧ E (w 8) (w 5) ∧
  E (w 9) (w 6) ∧ E (w 9) (w 7) ∧ E (w 9) (w 8)

-- The six cells start in row zero at i+1. The two closing
-- edges from row two are precisely the opposite returns.
structure Frame (E : V → V → Prop) (x y : Bool) where
  w : Fin 10 → V
  inj : ∀ i j, w i=w j → i=j
  h : E (w 0) (w 1) ∧ E (w 1) (w 2) ∧ E (w 3) (w 4) ∧ E (w 4) (w 5)
  c : x=true → E (w 5) (w 0)
  d : y=true → E (w 2) (w 3)
  parents : E (w 6) (w 0) ∧ E (w 6) (w 3) ∧ E (w 7) (w 1) ∧
    E (w 7) (w 4) ∧ E (w 8) (w 2) ∧ E (w 8) (w 5) ∧
    E (w 9) (w 6) ∧ E (w 9) (w 7) ∧ E (w 9) (w 8)

def bit (x : Bool) := if x then 1 else 0
theorem opposite {E : V → V → Prop} {x y : Bool}
    (s : Frame E x y) (avoid : ¬ Petersen E) : bit x+bit y ≤ 1 := by
  cases x <;> cases y <;> try decide
  exact False.elim (avoid ⟨s.w,s.inj,s.h.1,s.h.2.1,s.d rfl,s.h.2.2.1,s.h.2.2.2,s.c rfl,s.parents⟩)

theorem threeBound {E : V → V → Prop} {a b c d e f : Bool}
    (s : Frame E a d) (t : Frame E b e) (u : Frame E c f)
    (avoid : ¬ Petersen E) : bit a+bit b+bit c+bit d+bit e+bit f ≤ 3 := by
  have := opposite s avoid
  have := opposite t avoid
  have := opposite u avoid
  omega

-- Five successive closing arcs on a six-order. A nonclosing sixth
-- arc forces the other horizontal cycle to have length at least seven.
theorem five (p : V → V) (w : Nat → V)
    (distinct : ∀ i j, i≤5 → j≤5 → w i=w j → i=j)
    (arcs : ∀ j, j<5 → p (w j)=w (j+1)) (miss : p (w 5)≠w 0)
    (n : Nat) (pos : 0<n) (ret : walk p (w 0) n=w 0) : 7≤n := by
  by_cases e : n≤5
  · have h := follow _ _ 5 arcs n e
    have := distinct _ 0 e (by decide) (h.symm.trans ret)
    omega
  by_cases e' : n=6
  · subst n
    change p (walk p (w 0) 5)=w 0 at ret
    rw [follow _ _ 5 arcs 5 (by decide)] at ret
    contradiction
  omega

-- Recovery from the closing arc on a vertical four-cycle.
theorem recover (p : V → V) (r s : Nat → V)
    (head : r 0=s 0)
    (a : ∀ j, j<3 → p (r j)=r (j+1))
    (b : ∀ j, j<3 → p (s j)=s (j+1)) :
    ∀ j, j≤3 → r j=s j := by
  intro j hj
  rw [← follow _ _ 3 a j hj,← follow _ _ 3 b j hj, head]

end Track

namespace Strip
-- The c's count the k column transitions by their opposing periods.
structure Path where
  a : Nat
  k : Nat
  c3 : Nat
  c4 : Nat
  mid : Nat
  high : Nat
  pos : 1≤a
  size : k=5 ∨ k=6
  counts : c3+c4+mid+high=k
  no3 : 3≤a → c3=0
  no4 : 4≤a → c4=0
  noMid : 6≤a → mid=0
  gap2 : a=2 → c3<k
  gap3 : a=3 → c4<k
  gap5 : a=5 → high>0
  opposite : a=2 → k=6 → c3≤3

def area (p : Path) := p.a*p.k
def toll (p : Path) := if p.a=3 ∧ p.k=6 ∧ p.c4=5 then 5 else 0
def far (p : Path) := p.a*p.high
def cost (p : Path) := p.a*(3*p.c3+2*p.c4+p.mid+p.high)

theorem short (p : Path) (s : p.a≤5) :
    cost p ≤ 30+toll p ∧ 5*area p ≤ 120+6*far p := by
  have a := p.pos
  have b := p.size
  have c := p.counts
  have d := p.no3
  have e := p.no4
  have f := p.gap2
  have g := p.gap3
  have h := p.gap5
  have i := p.opposite
  unfold cost area far toll
  have r : p.a=1 ∨ p.a=2 ∨ p.a=3 ∨ p.a=4 ∨ p.a=5 := by omega
  rcases r with r|r|r|r|r <;> rw [r] <;> split <;> omega

theorem long (p : Path) (s : 6≤p.a) : cost p=far p ∧ area p=far p := by
  have h := p.no3 (by omega)
  have i := p.no4 (by omega)
  have j := p.noMid s
  have k := p.counts
  unfold cost area far
  rw [h,i,j] at k ⊢
  simp at k ⊢
  rw [k]

theorem charges (p : Path) :
    cost p ≤ 30+toll p+far p ∧ 5*area p ≤ 120+6*far p := by
  by_cases e : p.a≤5
  · have := short p e; omega
  · have := long p (by omega); omega

theorem pool (ps : List Path) :
    (ps.map cost).sum ≤ 30*ps.length+(ps.map toll).sum+(ps.map far).sum ∧
    5*(ps.map area).sum ≤ 120*ps.length+6*(ps.map far).sum := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have := charges p
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    omega

-- Rectangles use each base and each undirected grid edge once.
structure Rings where
  r35 : Nat
  r45 : Nat
  r46 : Nat
  r55 : Nat
  r56 : Nat
  r66 : Nat

def weight (r : Rings) :=
  45*r.r35+40*r.r45+48*r.r46+50*r.r55+60*r.r56+72*r.r66
def space (r : Rings) :=
  15*r.r35+20*r.r45+24*r.r46+50*r.r55+60*r.r56+72*r.r66
def number (r : Rings) := r.r35+r.r45+r.r46+r.r55+r.r56+r.r66

theorem ceil (r : Rings) : space r≤weight r ∧ weight r≤72*number r := by
  unfold space weight number
  omega
end Strip

namespace Link
open Track Strip
def is3 (x : Nat) := decide (x=3)
def is4 (x : Nat) := decide (x=4)
def medium (x : Nat) := decide (x=5 ∨ x=6)
def high (x : Nat) := decide (7≤x)

theorem partition (xs : List Nat) (valid : ∀ x ∈ xs, 3≤x) :
    xs.countP is3+xs.countP is4+xs.countP medium+xs.countP high=xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have b := valid x (by simp)
    have q := ih (fun y hy => valid y (by simp [hy]))
    simp only [List.countP_cons,List.length_cons]
    have t : (if is3 x then 1 else 0) + (if is4 x then 1 else 0) +
        (if medium x then 1 else 0) + (if high x then 1 else 0) = 1 := by
      simp only [is3,is4,medium,high,decide_eq_true_eq]
      split <;> split <;> split <;> split <;> omega
    omega

structure Input (k : Nat) where
  c : Chain k
  shape : k=5 ∨ k=6
  base : ∀ i, 3≤c.period i
  exclude : c.a=2 → k=6 → ((List.ofFn c.period).countP is3)≤3

variable {k : Nat}
def periods (s : Input k) := List.ofFn s.c.period

theorem large (s : Input k) : ∀ x ∈ periods s, s.c.a<x := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact longer s.c i

theorem gap (s : Input k) (p : Nat → Bool)
    (test : ∀ x, p x=true → x≤s.c.a+1) : (periods s).countP p<k := by
  have len : (periods s).length=k := by simp [periods]
  have h : (periods s).countP p ≤ (periods s).length := List.countP_le_length
  apply Nat.lt_of_not_ge
  intro fail
  have eq : (periods s).countP p=(periods s).length := by omega
  exact notAll s.c (fun i => test _ (List.countP_eq_length.mp eq _
    (List.mem_ofFn.mpr ⟨i,rfl⟩)))

def toPath (s : Input k) : Path where
  a := s.c.a
  k := k
  c3 := (periods s).countP is3
  c4 := (periods s).countP is4
  mid := (periods s).countP medium
  high := (periods s).countP high
  pos := s.c.pos
  size := s.shape
  counts := by
    rw [partition]
    · simp [periods]
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact s.base i
  no3 := by
    intro h
    apply List.countP_eq_zero.mpr
    intro x hx
    have := large s x hx
    simp only [is3,decide_eq_true_eq];omega
  no4 := by
    intro h
    apply List.countP_eq_zero.mpr
    intro x hx
    have := large s x hx
    simp only [is4,decide_eq_true_eq];omega
  noMid := by
    intro h
    apply List.countP_eq_zero.mpr
    intro x hx
    have := large s x hx
    simp only [medium,decide_eq_true_eq];omega
  gap2 := by
    intro h
    apply gap
    simp only [is3,decide_eq_true_eq]
    omega
  gap3 := by
    intro h
    apply gap
    simp only [is4,decide_eq_true_eq]
    omega
  gap5 := by
    intro h
    apply Nat.pos_of_ne_zero
    intro z
    apply notAll s.c
    intro i
    have w := List.countP_eq_zero.mp z (s.c.period i)
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simp only [high,decide_eq_true_eq] at w
    omega
  opposite := s.exclude

theorem bound (s : Input k) :
    cost (toPath s) ≤ 30+toll (toPath s)+far (toPath s) ∧
    5*(s.c.a*k) ≤ 120+6*far (toPath s) := charges (toPath s)
end Link

namespace Global
open Strip

-- A3V and A4V count occurrences in states. Each grid edge
-- gives two occurrences. W is the number of period-four positions.
structure Core where
  N : Nat
  M : Nat
  W : Nat
  V : Nat
  L3 : Nat
  L4 : Nat
  L56 : Nat
  L7 : Nat
  a33 : Nat
  b : Nat
  B : Nat
  a3v : Nat
  a4v : Nat
  census : M+W+V=6*N
  at3 : 2*M=2*a33+2*b+a3v
  at4 : 2*W=4*B+2*b+a4v
  same3 : a33≤L3
  same4 : B≤L4
  cross : 3*b≤M+6*L4

def budget (c : Core) := c.V+c.a3v+c.a4v/2
def L (c : Core) := c.L3+c.L4+c.L56+c.L7

theorem coreBound (c : Core) : 6*c.N ≤ 2*c.L3+8*c.L4+budget c := by
  have := c.census
  have := c.at3
  have := c.at4
  have := c.same3
  have := c.same4
  have := c.cross
  unfold budget
  omega

-- h3,h4,hv classify the period-at-least-seven endpoint
-- incidences by the period at the opposite endpoint.
structure Census where
  c : Core
  ps : List Path
  r : Rings
  h3 : Nat
  h4 : Nat
  hv : Nat
  wide : Nat
  cuts : 2*ps.length≤c.L56
  paired : (ps.map far).sum+wide≤hv
  credit : (ps.map toll).sum≤h4
  split : budget c=(ps.map cost).sum+weight r+wide+3*h3+2*h4+hv
  positions : c.V=(ps.map area).sum+space r+wide+h3+h4+hv

def R (s : Census) := s.h3+s.h4+s.hv
theorem crossBound (s : Census) :
    6*s.c.N+ s.hv ≤ 2*s.c.L3+8*s.c.L4+15*s.c.L56+weight s.r+3*R s := by
  have := coreBound s.c
  have := pool s.ps
  have := s.cuts
  have := s.paired
  have := s.credit
  have := s.split
  unfold R
  omega

theorem positionBound (s : Census) :
    5*s.c.V ≤ 120*s.ps.length+5*space s.r+11*R s := by
  have := pool s.ps
  have := s.paired
  have := s.positions
  unfold R
  omega

theorem universalTest (s : Census) (size : s.c.N=2662660000) :
    15975960000 ≤ 15*L s.c+weight s.r+3*R s := by
  have := crossBound s
  unfold L
  omega

theorem minimal (s : Census) (size : s.c.N=2662660000)
    (l : L s.c=871416000) :
    2904720000+s.hv+13*s.c.L3+7*s.c.L4+15*s.c.L7≤weight s.r+3*R s ∧
    968240000 ≤ 24*number s.r+R s := by
  have := crossBound s
  have := ceil s.r
  unfold L at l
  omega

theorem floors (s : Census) (size : s.c.N=2662660000)
    (l : L s.c=871416000) (zero : R s=0) :
    40343334 ≤ number s.r ∧
    (s.r.r35=0 → s.r.r45=0 → s.r.r55=0 → s.r.r56=0 →
      121030000 ≤ 2*s.r.r46+3*s.r.r66) := by
  have m := minimal s size l
  unfold weight at m
  omega

-- Each open strip accounts globally for one nonconstant word.
-- The input inequality uses the four excluded starts at a turn.
structure Runs extends Census where
  X4 : Nat
  X8 : Nat
  loss4 : X4+4*ps.length≤c.V
  loss8 : X8+5*ps.length≤c.V
  sub : X8≤X4

theorem runCaps (s : Runs) :
    5*s.X4 ≤ 50*s.c.L56+5*space s.r+11*R s.toCensus ∧
    10*s.X8 ≤ 95*s.c.L56+10*space s.r+22*R s.toCensus := by
  have := positionBound s.toCensus
  have := s.loss4
  have := s.loss8
  have := s.cuts
  omega

theorem pure (s : Runs) (z : Nat) (allSix : 12*z=s.X8)
    (noHigh : R s.toCensus=0) (six : s.X8+6*s.ps.length=s.c.V)
    (few : s.X4≤s.X8+s.ps.length) :
    12*z≤9*s.c.L56+space s.r ∧ 2*s.X4≤19*s.c.L56+2*space s.r := by
  have := positionBound s.toCensus
  have := s.cuts
  omega

-- Record an individual change on a ring, with the two adjacent
-- colours different. Four step windows containing that transition
-- fail in three starting places. Two transitions kill at least four.
abbrev F := Fin 6
def mask (k i j : Nat) : Nat := if (i+k-j)%k<3 then 1 else 0
def spoiled (k i j : Nat) :=
  (List.range k).map (fun t => max (mask k i t) (mask k j t))
theorem twoTurns : ∀ i j : F, i≠j →
    4≤(spoiled 6 i.val j.val).sum ∧
    (i.val<5 → j.val<5 → 4≤(spoiled 5 i.val j.val).sum) := by decide

end Global

namespace Blocks
variable {U V : Type}
def count (xs : List U) (f : U → Nat) := (xs.map f).sum

theorem cons (u : U) (xs : List U) (f : U → Nat) :
    count (u::xs) f=f u+count xs f := by simp [count]

theorem plus (xs : List U) (f g : U → Nat) :
    count xs (fun x => f x+g x) = count xs f+count xs g := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => rw [cons,cons,cons,ih];omega

theorem times (xs : List U) (f : U → Nat) (n : Nat) :
    count xs (fun x => n*f x)=n*count xs f := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => rw [cons,cons,ih,Nat.mul_add]

theorem fold (xs : List U) (ys : List V) (f : U → V → Nat) :
    count xs (fun x => count ys (f x)) =
    count ys (fun y => count xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    suffices z : count ys (fun _ => 0)=0 by exact z.symm
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [cons,ih]
  | cons x xs ih =>
    rw [cons,ih]
    simp only [cons,plus]

theorem eqsum (xs : List U) (f g : U → Nat) (eq : ∀ x, f x=g x) :
    count xs f=count xs g := by rw [funext eq]

-- The square of each child load counts ordered pairs in the set.
theorem second (xs : List U) (ys : List V) (e : U → V → Nat) :
    count xs (fun x => count ys (e x) * count ys (e x)) =
    count ys (fun y => count ys (fun z => count xs (fun x => e x y * e x z))) := by
  let t := fun x y z => e x y * e x z
  calc
    _ = count xs (fun x => count ys (fun y => count ys (t x y))) := by
      apply eqsum
      intro x
      simp only [t,times]
      have sw := eqsum ys (fun y => e x y * count ys (e x))
        (fun y => count ys (e x) * e x y) (fun y => Nat.mul_comm _ _)
      rw [sw,times]
    _ = count ys (fun y => count xs (fun x => count ys (t x y))) :=
      fold xs ys (fun x y => count ys (t x y))
    _ = _ := by
      apply eqsum
      intro y
      exact fold xs ys (fun x z => t x y z)

theorem constant (xs : List U) (f g : U → Nat) (b : Nat)
    (e : ∀ x ∈ xs, f x+g x=b) :
    count xs f+count xs g=xs.length*b := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have q := e x (by simp)
    have r := ih (fun y hy => e y (by simp [hy]))
    rw [cons,cons,List.length_cons,Nat.succ_mul]
    omega

-- Per selected vertex the diagonal contributes 56. Other
-- selected children off its branch contribute one each, except
-- for the adjacent ones. The latter add its internal degree.
theorem moments (all chosen : List U) (e : U → U → Nat)
    (n : Nat) (localCount : ∀ y ∈ chosen,
      count chosen (fun z => count all (fun x => e x y * e x z)) +
      count chosen (e y)=n) :
    count all (fun x => count chosen (e x)*count chosen (e x))+
    count chosen (fun y => count chosen (e y))=chosen.length*n := by
  rw [second]
  exact constant chosen _ _ n localCount

def sq (xs : List Nat) := (xs.map (fun x => x*x)).sum

-- Integer tangent bound at t,t+1.
theorem tangent (x t : Nat) :
    (2*t+1)*x ≤ x*x+t*(t+1) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add, Nat.mul_one]
  by_cases h : x≤t
  · have p := Nat.mul_le_mul_left x h
    have q := Nat.mul_le_mul_right (t-x) h
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm t x] at q
    have r := Nat.mul_le_mul_left t h
    rw [Nat.mul_comm t x] at r
    rw [Nat.mul_assoc,Nat.mul_comm t x]
    omega
  · have z : t+1≤x := by omega
    have q := Nat.mul_le_mul_right (x-t) z
    have i := Nat.mul_le_mul_left t z
    have j := Nat.mul_le_mul_left x (Nat.le_of_lt z)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.add_mul, Nat.one_mul,
      Nat.one_mul,Nat.mul_comm t x] at q
    rw [Nat.mul_add,Nat.mul_one] at i
    rw [Nat.mul_assoc,Nat.mul_comm t x]
    omega

theorem lower (xs : List Nat) (t : Nat) :
    (2*t+1)*xs.sum ≤ sq xs+xs.length*(t*(t+1)) := by
  induction xs with
  | nil => simp [sq]
  | cons x xs ih =>
    have z := tangent x t
    rw [List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul xs.length (t*(t+1))]
    simp only [sq,List.map_cons,List.sum_cons] at *
    omega

structure Census (m k : Nat) where
  inside : List Nat
  other : List Nat
  unused : List Nat
  e : Nat
  n : inside.length=m*k
  o : other.length=m*(56-k)
  u : unused.length=(57-m)*56
  edges : inside.sum=2*e
  branch : inside.sum+other.sum=m*k*(m-1)
  remote : unused.sum=(57-m)*(m*k)
  moment : sq inside+sq other+sq unused+inside.sum=m*k*(56+m*k-k)

theorem four54 (s : Census 54 4) : s.e≤1089 := by
  have a := lower s.inside 10
  have b := lower s.other 3
  have c := lower s.unused 3
  have := s.edges
  have := s.branch
  have := s.remote
  have := s.moment
  rw [s.n] at a
  rw [s.o] at b
  rw [s.u] at c
  omega

theorem six54 (s : Census 54 6) : s.e≤1924 := by
  have a := lower s.inside 11
  have b := lower s.other 4
  have c := lower s.unused 5
  have := s.edges
  have := s.branch
  have := s.remote
  have := s.moment
  rw [s.n] at a
  rw [s.o] at b
  rw [s.u] at c
  omega

theorem four57 (s : Census 57 4) : s.e≤1170 := by
  have a := lower s.inside 10
  have b := lower s.other 3
  have := s.edges
  have := s.branch
  have := s.moment
  rw [s.n] at a
  rw [s.o] at b
  omega

theorem six57 (s : Census 57 6) : s.e≤2074 := by
  have a := lower s.inside 12
  have b := lower s.other 5
  have := s.edges
  have := s.branch
  have := s.moment
  rw [s.n] at a
  rw [s.o] at b
  omega

theorem blockSum {m k cap : Nat} (s : List (Census m k))
    (b : ∀ r : Census m k, r.e≤cap) :
    (s.map Census.e).sum≤s.length*cap := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have h := b x
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem torus (s : List (Census 54 6)) (t : List (Census 54 4))
    (a : s.length=8) (b : t.length=2)
    (leak : Nat)
    (e : (s.map Census.e).sum+(t.map Census.e).sum+leak=1431*56) :
    62566≤leak ∧ 88*(1269*56) < 100*leak := by
  have := blockSum s six54
  have := blockSum t four54
  omega

theorem full (s : List (Census 57 6)) (t : List (Census 57 4))
    (a : s.length=8) (b : t.length=2)
    (leak : Nat)
    (e : (s.map Census.e).sum+(t.map Census.e).sum+leak=1596*56) :
    70444≤leak := by
  have := blockSum s six57
  have := blockSum t four57
  omega

-- Each full inverse pair uses two of the five possible outgoing
-- labels at any fixed point of a six-block.
theorem aligned (s : Census 57 6) (m z : Nat)
    (p : 6*m≤s.e) (q : z≤2*m) : m≤345 ∧ z≤690 := by
  have := six57 s
  omega

theorem outside (z captured : Nat) (lo : 338884000≤z)
    (hi : captured≤3250*(8*690)) :
    320944000≤z-captured := by omega

theorem cover (z charts : Nat) (lo : 338884000≤z)
    (hi : z≤17940000*charts) : 19≤charts := by omega
end Blocks

end S885

#print axioms S885.Track.follow
#print axioms S885.Track.longer
#print axioms S885.Track.closes
#print axioms S885.Track.notAll
#print axioms S885.Track.opposite
#print axioms S885.Track.threeBound
#print axioms S885.Track.five
#print axioms S885.Track.recover
#print axioms S885.Strip.short
#print axioms S885.Strip.long
#print axioms S885.Strip.charges
#print axioms S885.Strip.pool
#print axioms S885.Strip.ceil
#print axioms S885.Link.partition
#print axioms S885.Link.large
#print axioms S885.Link.gap
#print axioms S885.Link.bound
#print axioms S885.Global.coreBound
#print axioms S885.Global.crossBound
#print axioms S885.Global.positionBound
#print axioms S885.Global.universalTest
#print axioms S885.Global.minimal
#print axioms S885.Global.floors
#print axioms S885.Global.runCaps
#print axioms S885.Global.pure
#print axioms S885.Global.twoTurns
#print axioms S885.Blocks.cons
#print axioms S885.Blocks.plus
#print axioms S885.Blocks.times
#print axioms S885.Blocks.fold
#print axioms S885.Blocks.eqsum
#print axioms S885.Blocks.second
#print axioms S885.Blocks.constant
#print axioms S885.Blocks.moments
#print axioms S885.Blocks.tangent
#print axioms S885.Blocks.lower
#print axioms S885.Blocks.four54
#print axioms S885.Blocks.six54
#print axioms S885.Blocks.four57
#print axioms S885.Blocks.six57
#print axioms S885.Blocks.blockSum
#print axioms S885.Blocks.torus
#print axioms S885.Blocks.full
#print axioms S885.Blocks.aligned
#print axioms S885.Blocks.outside
#print axioms S885.Blocks.cover
