import Std
set_option maxHeartbeats 1400000
namespace S886

-- Read a circular list after cutting just before a known start.
-- High letters are coalesced to none. Distinct low letters carry
-- distinct natural indices for the entire supported directed order.
namespace Circle
abbrev Letter := Option Nat
def flag (x : Letter) : Nat := if x=none then 1 else 0
def delta (x y : Nat) : Nat := if x=y then 0 else 1
def cost (x y : Letter) := if x=y then 0 else (1-flag x)+(1-flag y)
def touch (x y : Letter) := delta (flag x) (flag y)
def total (f : Letter → Letter → Nat) (x z : Letter) : List Letter → Nat
  | [] => f x z
  | y::ys => f x y + total f y z ys

theorem triangle (a b c : Nat) :
    delta a c ≤ delta a b+delta b c := by
  unfold delta
  split <;> split <;> split <;> omega

theorem lower (x z : Letter) (w : List Letter) :
    touch x z ≤ total touch x z w := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h : touch x z ≤ touch x y+touch y z := triangle _ _ _
    rw [total]
    have := ih y
    omega

theorem mixed (x z : Letter) (w : List Letter)
    (hit : ∃ u ∈ x::w, flag u ≠ flag z) :
    touch z x + total touch x z w ≥ 2 := by
  induction w generalizing x with
  | nil =>
    simp at hit
    simp [total,touch,delta,hit,Ne.symm hit]
  | cons y ys ih =>
    rw [total]
    by_cases q : flag x=flag z
    · have f : ∃ u ∈ y::ys, flag u ≠ flag z := by
        obtain ⟨u,hu,d⟩ := hit
        rcases List.mem_cons.mp hu with h|h
        · exact False.elim (d (h ▸ q))
        · exact ⟨u,h,d⟩
      have a := ih y f
      have t : touch z x+touch x y≥touch z y := triangle _ _ _
      omega
    · have l := lower x z (y::ys)
      rw [total] at l
      simp [touch,delta,q,Ne.symm q] at l ⊢
      omega

theorem touchCost (x z : Letter) (w : List Letter) :
    total touch x z w ≤ total cost x z w := by
  have step : ∀ a b, touch a b ≤ cost a b := by
    intro a b
    cases a <;> cases b <;> simp [touch,flag,delta,cost]
  induction w generalizing x with
  | nil => exact step _ _
  | cons y ys ih =>
    rw [total,total]
    exact Nat.add_le_add (step x y) (ih y)

-- Two distinct low orders in an all-low cycle force at least
-- four low ends, including the wrap.
theorem lowRoute (x z : Letter) (w : List Letter)
    (low : ∀ v ∈ x::w, flag v=0) (hz : flag z=0) :
    cost x z≤total cost x z w := by
  induction w generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have a := low x (by simp)
    have b := low y (by simp)
    have t := ih y (fun v hv => low v (List.mem_cons_of_mem x hv))
    have e : cost x z ≤ cost x y+cost y z := by
      unfold cost
      rw [a,b,hz]
      split <;> split <;> split <;> first | omega | simp_all
    rw [total]
    omega

theorem changed (x z : Letter) (w : List Letter)
    (low : ∀ v ∈ z::x::w, flag v=0) (ne : z≠x) :
    cost z x+total cost x z w≥4 := by
  have a := low z (by simp)
  have b := low x (by simp)
  have t := lowRoute x z w (fun v hv => low v (List.mem_cons_of_mem z hv)) a
  simp [cost,ne,Ne.symm ne,a,b] at t ⊢
  omega

-- Local period h in [3,6]. Low ends are counted individually.
-- p counts high opposite letters. t counts mixed boundaries.
structure Reading where
  h : Nat
  p : Nat
  b : Nat
  t : Nat
  small : 3≤h
  cap : h≤6
  pure : p=0 → 4≤b
  mixed : 0<p → p<h → 2≤t
  ends : t≤b

def value (r : Reading) := if r.h=3 then 6 else r.h
def atThree (r : Reading) := if r.h=3 then r.p else 0

theorem localCharge (r : Reading) :
    6*value r ≤ 9*r.b+8*r.p+4*atThree r+5*r.t := by
  have := r.small
  have := r.cap
  have := r.pure
  have := r.mixed
  have := r.ends
  unfold value atThree
  split <;> omega

theorem totalCharge (rs : List Reading) :
    6*(rs.map value).sum ≤ 9*(rs.map Reading.b).sum+8*(rs.map Reading.p).sum+
      4*(rs.map atThree).sum+5*(rs.map Reading.t).sum := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have := localCharge r
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega
end Circle

namespace Opposite
variable {V : Type}
def walk (f : V → V) (x : V) : Nat → V
  | 0 => x
  | i+1 => f (walk f x i)

theorem along (w : Nat → V) (f : V → V) (n : Nat)
    (e : ∀ i, i<n → f (w i)=w (i+1)) :
    ∀ i, i≤n → walk f (w 0) i=w i := by
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih =>
    intro h
    rw [walk,ih (by omega),e _ (by omega)]

-- The opposite order is read backwards if necessary. It cannot
-- reverse a whole short lap on distinct high-cycle points.
theorem truncate (w : Nat → V) (f : V → V) (n k : Nat)
    (e : ∀ i, i<n → f (w i)=w (i+1))
    (pos : 0<k) (lo : k≤6)
    (sep : ∀ i, 0<i → i≤6 → w i≠w 0)
    (lap : walk f (w 0) k=w 0) : n≤5 := by
  by_cases h : k≤n
  · exact False.elim (sep k pos lo ((along w f n e k h).symm.trans lap))
  omega

structure Run where
  n : Nat
  oppositeLength : Nat
  w : Nat → Fin 56
  f : Fin 56 → Fin 56
  e : ∀ i, i<n → f (w i)=w (i+1)
  pos : 0<oppositeLength
  sep : ∀ i, 0<i → i≤6 → w i≠w 0
  lap : walk f (w 0) oppositeLength=w 0

def pay (r : Run) := if r.oppositeLength≤6 then r.n else 0

theorem limit (r : Run) : pay r≤5 := by
  unfold pay
  split
  · exact truncate _ _ _ _ r.e r.pos (by assumption) r.sep r.lap
  · decide

theorem sumLimit (rs : List Run) : (rs.map pay).sum≤5*rs.length := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have := limit r
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

-- Common neighbours. Two meetings on the same branch must agree
-- if they also share a child. Three consecutive equal colours at
-- stride four then violate uniqueness at the original parent.
theorem stride (E : V → V → Prop)
    (unique : ∀ a b p q, a≠b → E a p → E b p → E a q → E b q → p=q)
    (d e f s t u v w z : V) (sw : s≠w) (sv : s≠v) (uz : u≠z) (td : t≠d)
    (sd : E s d) (se : E s e) (sf : E s f)
    (vd : E v d) (ve : E v e) (we : E w e) (wf : E w f)
    (ut : E u t) (zt : E z t) (ud : E u d) (zf : E z f) : False := by
  have de := unique s v d e sv sd vd se ve
  have ef := unique s w e f sw se we sf wf
  apply td
  exact unique u z t d uz ut zt ud (by rw [de,ef]; exact zf)

def eq (x y : Nat) : Nat := if x=y then 1 else 0
theorem shift (a b c : Nat) :
    eq a b ≤ eq a c + (1-eq b c) := by
  unfold eq
  split <;> split <;> split <;> omega

theorem disjoint (a b c : Nat) (h : ¬(a=b ∧ b=c)) :
    eq a b+eq b c ≤ 1 := by
  unfold eq
  split <;> split <;> omega

theorem half (m s R changes : Nat) (a : m≤s+changes) (b : 2*s≤R) :
    2*m≤R+2*changes := by omega
end Opposite

namespace Axis
-- Relabel the first cycle by 0,...,n-1. At n=6 choose the
-- origin at an edge of the second cycle crossing parity classes.
-- A disjoint edge crossing parity has step three.
theorem parityJump (p : Nat) (range : p<6) (odd : p%2=1)
    (avoid : p≠1 ∧ p≠5) : p=3 := by omega

theorem parityPath (p : Nat → Nat) (w : Nat → Nat)
    (arcs : ∀ i, i<5 → p (w i)=w (i+1))
    (zero : w 0%2=0) (hit : ∃ i, i≤5 ∧ w i%2=1) :
    ∃ a, a%2≠p a%2 := by
  by_cases z : ∃ a, a%2≠p a%2
  · exact z
  · have keep : ∀ a, a%2=p a%2 := by
      intro a
      by_cases q : a%2=p a%2
      · exact q
      · exact False.elim (z ⟨a,q⟩)
    have all : ∀ i, i≤5 → w i%2=0 := by
      intro i
      induction i with
      | zero => intro; exact zero
      | succ i ih =>
        intro e
        rw [← arcs i (by omega),← keep]
        exact ih (by omega)
    obtain ⟨i,l,b⟩ := hit
    have := all i l
    omega

-- u,v,w are images at -1,0,1. The two possible witnesses
-- use the transition -1 to 0 or the transition 0 to 1.
theorem five (u v w : Nat) (a : u=1 ∨ u=2) (b : v=2 ∨ v=3)
    (c : w=3 ∨ w=4) (d : u≠v) (e : v≠w) :
    u+1=v ∨ v+1=w := by omega

theorem six (u v w : Nat) (a : u=1 ∨ u=2 ∨ u=3) (b : v=3)
    (c : w=3 ∨ w=4 ∨ w=5) (d : u≠v) (e : v≠w)
    (noPair : ¬(u=1 ∧ w=5)) : u+1=v ∨ v+1=w := by omega

structure Chart where
  n : Nat
  p : Nat → Nat
  choices : (n=5 ∧ (p 4=1 ∨ p 4=2) ∧ (p 0=2 ∨ p 0=3) ∧ (p 1=3 ∨ p 1=4)) ∨
    (n=6 ∧ (p 5=1 ∨ p 5=2 ∨ p 5=3) ∧ p 0=3 ∧ (p 1=3 ∨ p 1=4 ∨ p 1=5))
  left : p (n-1)≠p 0
  right : p 0≠p 1
  noPair : ¬(p (n-1)=1 ∧ p 1=n-1)

def step (c : Chart) (i : Nat) := (i+1)%c.n
theorem meet (c : Chart) :
    ∃ i, i<c.n ∧ c.p i<c.n ∧ c.p i≠step c i ∧
      step c (c.p i)=c.p (step c i) := by
  have l := c.left
  have r := c.right
  have m := c.noPair
  unfold step
  rcases c.choices with ⟨n,a,b,d⟩|⟨n,a,b,d⟩
  · rw [n] at l m ⊢
    have q := five _ _ _ a b d l r
    rcases q with i|i
    · refine ⟨4,?_⟩
      change 4<5 ∧ c.p 4<5 ∧ c.p 4≠0 ∧ (c.p 4+1)%5=c.p 0
      omega
    · refine ⟨0,?_⟩
      change 0<5 ∧ c.p 0<5 ∧ c.p 0≠1 ∧ (c.p 0+1)%5=c.p 1
      omega
  · rw [n] at l m ⊢
    have q := six _ _ _ a b d l r m
    rcases q with i|i
    · refine ⟨5,?_⟩
      change 5<6 ∧ c.p 5<6 ∧ c.p 5≠0 ∧ (c.p 5+1)%6=c.p 0
      omega
    · refine ⟨0,?_⟩
      change 0<6 ∧ c.p 0<6 ∧ c.p 0≠1 ∧ (c.p 0+1)%6=c.p 1
      omega

-- Directed closures are only used on the chosen supports.
-- The undirected host prohibits two distinct length-two paths
-- with the same endpoints. The endpoint differs from the start
-- because the second permutation avoids first-cycle predecessors.
abbrev Cell := Nat × Nat
def first (r s : Chart) (x : Cell) : Cell := (step r x.1,step s x.2)
def second (r s : Chart) (x : Cell) : Cell := (r.p x.1,s.p x.2)
def inside (r s : Chart) (x : Cell) := x.1<r.n ∧ x.2<s.n

theorem rectangle (r s : Chart) (E : Cell → Cell → Prop)
    (f : ∀ x, inside r s x → E x (first r s x))
    (g : ∀ x, inside r s x → E x (second r s x))
    (back : ∀ i, i<r.n → r.p (step r i)≠i)
    (unique : ∀ x u v y, x≠y → E x u → E u y → E x v → E v y → u=v) : False := by
  obtain ⟨i,li,pi,di,qi⟩ := meet r
  obtain ⟨j,lj,pj,dj,qj⟩ := meet s
  let x := (i,j)
  have inx : inside r s x := ⟨li,lj⟩
  have inu : inside r s (second r s x) := ⟨pi,pj⟩
  have inv : inside r s (first r s x) :=
    ⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega)⟩
  have endeq : first r s (second r s x)=second r s (first r s x) := Prod.ext qi qj
  have d : x ≠ second r s (first r s x) := by
    intro q
    exact back i li (congrArg Prod.fst q.symm)
  have t := f _ inu
  rw [endeq] at t
  have v := unique _ _ _ _ d (g _ inx) t (f _ inx) (g _ inv)
  exact di (congrArg Prod.fst v)

theorem small (k n : Nat) (size : k≤4) (supply : 2*n+1≤k) : n≤1 := by omega
theorem copies (k n : Nat) (size : k≤6) (supply : 2*n+1≤k) : n≤2 := by omega
end Axis

namespace Rect
structure Table where
  a : Nat -- 3 by 4
  b : Nat -- 3 by 5
  c : Nat -- 4 by 5
  d : Nat -- 4 by 6
  e : Nat -- 5 by 5
  f : Nat -- 5 by 6
  g : Nat -- 6 by 6

def G (r : Table) := r.b+r.c+r.d+r.e+r.f+r.g
def area (r : Table) := 15*r.b+20*r.c+24*r.d+25*r.e+30*r.f+36*r.g
def D (r : Table) := 2*area r + 15*r.b
def S (r : Table) := 15*r.b+20*r.c+24*r.d+50*r.e+60*r.f+72*r.g
def complete (r : Table) := 24*r.a+2*area r
def three (r : Table) := 12*r.a+15*r.b

theorem weights (r : Table) :
    D r≤72*G r ∧ S r≤D r ∧ D r≤3*area r ∧ 15*G r≤area r := by
  unfold D G area S
  omega

theorem remove34 (r : Table) (M openThree : Nat)
    (split : M=openThree+three r) (special : 36*r.a≤M) :
    complete r ≤ D r+openThree := by
  unfold three at split
  unfold complete D
  omega

end Rect

namespace Global
open Circle Rect
def upperWeight (r : Reading) := if r.h≥5 then r.h else 0
def length3 (r : Reading) := if r.h=3 then 3 else 0
theorem medium (rs : List Reading) :
    6*(rs.map upperWeight).sum≤9*(rs.map Reading.b).sum+
      8*(rs.map Reading.p).sum+5*(rs.map Reading.t).sum := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    have v := localCharge r
    unfold value atThree at v
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    unfold upperWeight at *
    split <;> split at v <;> omega

theorem valueSplit (rs : List Reading) :
    (rs.map value).sum=(rs.map Reading.h).sum+(rs.map length3).sum := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons, value, length3] at *
    split <;> omega

-- An endpoint incidence is a base with one endpoint chosen and
-- one undirected grid edge. The same edge is read at both ends.
structure Inventory where
  rs : List Reading
  r : Table
  longRuns : List Opposite.Run
  N : Nat
  M : Nat
  R : Nat
  hh : Nat
  u3 : Nat
  u4 : Nat
  u5 : Nat
  u6 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  host : 6*N=R+complete r+(rs.map Reading.h).sum
  threes : M=(rs.map length3).sum+three r
  oneArm : 36*r.a≤M
  lowEnds : (rs.map Reading.b).sum ≤ 2*(3*u3+4*u4+5*u5+6*u6)
  u3cost : 2*u3≤l3
  u4cost : 2*u4≤l4
  u5cost : 2*u5≤l5
  u6cost : 2*u6≤l6
  turns : longRuns.length≤2*l7
  crossings : (rs.map Reading.t).sum ≤ (longRuns.map Opposite.pay).sum
  high : (rs.map Reading.p).sum+hh=R
  mark : 2*(rs.map atThree).sum≤R+2*l7

def L (s : Inventory) := s.l3+s.l4+s.l5+s.l6+s.l7
def excess (s : Inventory) := 27*s.l3+18*s.l4+9*s.l5+8*s.hh

theorem boundary (s : Inventory) : (s.rs.map Reading.t).sum ≤ 10*s.l7 := by
  have := Opposite.sumLimit s.longRuns
  have := s.turns
  have := s.crossings
  omega

theorem ends (s : Inventory) :
    (s.rs.map Reading.b).sum≤3*s.l3+4*s.l4+5*s.l5+6*s.l6 := by
  have := s.lowEnds
  have := s.u3cost
  have := s.u4cost
  have := s.u5cost
  have := s.u6cost
  omega

theorem mainBound (s : Inventory) :
    36*s.N+excess s ≤ 6*D s.r+16*s.R+54*L s := by
  have := totalCharge s.rs
  have := valueSplit s.rs
  have := remove34 s.r _ _ s.threes s.oneArm
  have := boundary s
  have := ends s
  have := s.host
  have := s.high
  have := s.mark
  unfold excess L
  omega

theorem tall (s : Inventory) (size : s.N=2662660000) (low : L s=871416000) :
    48799296000+excess s ≤ 6*D s.r+16*s.R ∧
    3049956000 ≤ s.R+27*G s.r ∧
    2711072000 ≤ s.R+24*G s.r := by
  have := mainBound s
  have := weights s.r
  omega

theorem zero (s : Inventory) (size : s.N=2662660000) (low : L s=871416000)
    (stop : s.R=0) :
    112961334≤G s.r ∧ 2711072000≤area s.r ∧ 1219*92625<G s.r := by
  have := tall s size low
  have := weights s.r
  omega

theorem onlySix (s : Inventory) (size : s.N=2662660000) (low : L s=871416000)
    (stop : s.R=0) (b : s.r.b=0) (c : s.r.c=0) (e : s.r.e=0) (f : s.r.f=0) :
    338884000≤2*s.r.d+3*s.r.g ∧ 4066608000≤area s.r := by
  have := tall s size low
  unfold D area at *
  omega

-- At each period-5/6 cut word at least four starts are lost
-- for X4, and all starts for X8 (Study 885).
theorem starts (s : Inventory) (x4 x8 : Nat)
    (four : x4+4*(s.u5+s.u6) ≤ S s.r+(s.rs.map upperWeight).sum+s.R)
    (eight : x8+5*s.u5+6*s.u6 ≤ S s.r+(s.rs.map upperWeight).sum+s.R) :
    6*x4+8*s.hh≤6*S s.r+27*s.l3+36*s.l4+33*s.l5+42*s.l6+50*s.l7+14*s.R ∧
    6*x8+8*s.hh≤6*S s.r+27*s.l3+36*s.l4+30*s.l5+36*s.l6+50*s.l7+14*s.R := by
  have := medium s.rs
  have := s.lowEnds
  have := s.high
  have := boundary s
  have := s.u3cost
  have := s.u4cost
  have := s.u5cost
  have := s.u6cost
  omega
end Global

namespace Sharing
open Rect
-- The G rectangles at a fixed cell use disjoint pairs of adjacent
-- rows and of adjacent columns. A 3 by 5 has no equal row-set mate
-- on its 3-side. Each other side admits at most one mate.
structure Cell where
  n : Nat
  j : Nat
  q : Nat
  same : Nat
  z : Nat
  sub : j≤n
  allPairs : 2*q+n=n*n
  split : q=z+same
  mates : 2*same+j≤2*n

def W (c : Cell) := 2*c.n+c.j

theorem tangent (n t : Nat) : (2*t+1)*n≤n*n+t*(t+1) := by
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  by_cases h : n≤t
  · have p := Nat.mul_le_mul_left n h
    have q := Nat.mul_le_mul_right (t-n) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm t n] at q
    have r := Nat.mul_le_mul_left t h
    rw [Nat.mul_comm t n] at r
    rw [Nat.mul_assoc,Nat.mul_comm t n]
    omega
  · have z : t+1≤n := by omega
    have q := Nat.mul_le_mul_right (n-t) z
    have i := Nat.mul_le_mul_left t z
    have j := Nat.mul_le_mul_left n (Nat.le_of_lt z)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.one_mul,
      Nat.one_mul,Nat.mul_comm t n] at q
    rw [Nat.mul_add,Nat.mul_one] at i
    rw [Nat.mul_assoc,Nat.mul_comm t n]
    omega

theorem gap (n : Nat) (neq : n≠9) : 18*n≤n*n+80 := by
  by_cases h : n≤8
  · have := tangent n 8
    omega
  · have := tangent n 9
    omega

theorem localBound (c : Cell) :
    8*W c≤3*c.z+120 ∧ 12*c.n≤c.z+91 ∧ 13*c.n≤c.q+91 := by
  have := c.sub
  have := c.allPairs
  have := c.split
  have := c.mates
  have := tangent c.n 13
  unfold W
  by_cases h : c.n=9
  · have z : c.n*c.n=81 := by rw [h]
    omega
  · have := gap c.n h
    omega

def Z (xs : List Cell) := (xs.map Cell.z).sum
def Q (xs : List Cell) := (xs.map Cell.q).sum
def count (xs : List Cell) := (xs.map Cell.n).sum

theorem sumBound (xs : List Cell) :
    8*(xs.map W).sum≤3*Z xs+120*xs.length ∧
    12*count xs≤Z xs+91*xs.length ∧ 13*count xs≤Q xs+91*xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have := localBound x
    simp only [Z,Q,count,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    omega

theorem joint (xs : List Cell) (r : Table) (R : Nat)
    (n : xs.length=290472000) (d : (xs.map W).sum=D r)
    (gate : 48799296000≤6*D r+16*R) :
    90627264000≤9*Z xs+64*R := by
  have := sumBound xs
  omega

theorem minimum (xs : List Cell) (r : Table)
    (n : xs.length=290472000) (d : (xs.map W).sum=D r)
    (gate : 48799296000≤6*D r) : 10069696000≤Z xs := by
  have := joint xs r 0 n d (by omega)
  omega

theorem both (xs : List Cell)
    (n : xs.length=290472000) (lo : 4066608000≤count xs) :
    26432952000≤Q xs ∧ 22366344000≤Z xs := by
  have := sumBound xs
  omega

theorem repeats (a b : Nat) (e : 4066608000≤a)
    (ordinary : 8*a≤110*290472000+b) : 580944000≤b := by omega
end Sharing

namespace Circle
-- Rotate a mixed word to a low first letter, and a nonconstant
-- all-low word to put a change across its cut.
structure Word where
  z : Letter
  x : Letter
  rest : List Letter
  lo : 3≤rest.length+2
  hi : rest.length+2≤6
  cut : (flag z=0 ∧ (flag x=1 ∨ z≠x)) ∨
    (∀ a ∈ z::x::rest, flag a=1)

def highCount (xs : List Letter) := (xs.map flag).sum
theorem noneHigh (xs : List Letter) (h : highCount xs=0) :
    ∀ a ∈ xs, flag a=0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [highCount,List.map_cons,List.sum_cons] at *
    intro a ha
    rcases List.mem_cons.mp ha with u|u
    · rw [u]; omega
    · exact ih (by omega) _ u

theorem fullHigh (xs : List Letter) (all : ∀ a ∈ xs, flag a=1) :
    highCount xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have q := ih (fun a ha => all a (by simp [ha]))
    have v := all x (by simp)
    simp only [highCount,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem someHigh (xs : List Letter) (h : 0<highCount xs) :
    ∃ a ∈ xs, flag a≠0 := by
  by_cases f : ∃ a ∈ xs, flag a≠0
  · exact f
  · have q : ∀ a ∈ xs, flag a=0 := by
      intro a ha
      by_cases e : flag a=0
      · exact e
      · exact False.elim (f ⟨a,ha,e⟩)
    have r : highCount xs=0 := by
      clear h f
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have i := ih (fun a ha => q a (by simp [ha]))
        have e := q x (by simp)
        simp only [highCount,List.map_cons,List.sum_cons] at *
        omega
    omega

def read (w : Word) : Reading where
  h := w.rest.length+2
  p := highCount (w.z::w.x::w.rest)
  b := cost w.z w.x+total cost w.x w.z w.rest
  t := touch w.z w.x+total touch w.x w.z w.rest
  small := w.lo
  cap := w.hi
  ends := by
    have s : touch w.z w.x≤cost w.z w.x := touchCost w.z w.x []
    exact Nat.add_le_add s (touchCost _ _ _)
  pure := by
    intro z
    have u := noneHigh _ z
    have a := u w.z (by simp)
    have b := u w.x (by simp)
    rcases w.cut with ⟨_,e|e⟩|e
    · omega
    · exact changed _ _ _ u e
    · have := e w.z (by simp)
      omega
  mixed := by
    intro a b
    rcases w.cut with ⟨z,_⟩|e
    · obtain ⟨i,hi,p⟩ := someHigh _ a
      rcases List.mem_cons.mp hi with h|h
      · rw [h] at p; contradiction
      · exact mixed _ _ _ ⟨i,h,by rw [z];exact p⟩
    · have h := fullHigh _ e
      simp only [List.length_cons] at h
      omega

theorem wordBound (w : Word) :
    6*value (read w) ≤ 9*(read w).b+8*(read w).p+
    4*atThree (read w)+5*(read w).t := localCharge _
end Circle

namespace Sharing
-- The count at a cell is bounded using the 26 transpositions.
def heavy (t : Nat) (x : Cell) : Nat := if t≤x.n then 1 else 0

theorem crowded (xs : List Cell) (upper : ∀ x ∈ xs, x.n≤26) :
    count xs ≤ 26*xs.length ∧
    (xs.map W).sum ≤ 27*xs.length + 51*(xs.map (heavy 10)).sum ∧
    count xs ≤ 13*xs.length + 13*(xs.map (heavy 14)).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := ih (fun y hy => upper y (by simp [hy]))
    have v := upper x (by simp)
    have w := x.sub
    simp only [count,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    have u : W x ≤ 27+51*heavy 10 x := by unfold W heavy;split <;> omega
    have t : x.n ≤ 13+13*heavy 14 x := by unfold heavy;split <;> omega
    omega

theorem many (xs : List Cell) (n : xs.length=290472000) (up : ∀ x ∈ xs, x.n≤26) :
    count xs≤7552272000 ∧
    (8133216000≤(xs.map W).sum → 5695530≤(xs.map (heavy 10)).sum) ∧
    (4066608000≤count xs → 22344000≤(xs.map (heavy 14)).sum) := by
  have := crowded xs up
  omega

theorem caps (r : Rect.Table) (hi : Rect.area r≤7552272000) :
    Rect.G r≤503484800 ∧
    (r.b=0 → r.c=0 → r.e=0 → r.f=0 → Rect.G r≤314678000) := by
  unfold Rect.area Rect.G at *
  omega
end Sharing

namespace Intersection
-- Two distinct supports along one axis meet in at most five
-- labels. A five-element intersection is a path of five vertices
-- in the order of length six, after removing the missing label.
theorem productBound (a b : Nat) (h : a≤5) (g : b≤5)
    (no : ¬(a=5 ∧ b=5)) : a*b≤20 := by
  by_cases e : a≤4
  · exact Nat.mul_le_mul e g
  · have d : b≤4 := by omega
    exact Nat.mul_le_mul h d

theorem sizes (a b c d : Nat) (p : a=5 ∨ a=6) (q : b=5 ∨ b=6)
    (r : c=5 ∨ c=6) (s : d=5 ∨ d=6) (x : a=6 ∨ c=6) (y : b=6 ∨ d=6) :
    (a=6 ∧ b=6) ∨ (c=6 ∧ d=6) ∨ (a=5 ∧ b=6 ∧ c=6 ∧ d=5) ∨
    (a=6 ∧ b=5 ∧ c=5 ∧ d=6) := by omega

-- Coordinates start at the first common label of the other path.
abbrev sep6 (a b : Nat) := (b+6-a)%6=2 ∨ (b+6-a)%6=3 ∨ (b+6-a)%6=4
abbrev opp (a b : Nat) := (b+6-a)%6=3

theorem diam : ∀ a b c : Fin 6,
    a.val≠0 → b.val≠0 → c.val≠0 → a≠b → a≠c → b≠c →
    sep6 0 a.val → sep6 a.val b.val → sep6 b.val c.val →
    opp 0 a.val ∨ opp a.val b.val ∨ opp b.val c.val := by
  unfold sep6 opp
  decide

-- On five labels, the other path must follow one of the two
-- directed step-two orders. Its arrows at 0 and 1 commute locally.
abbrev sep5 (a b : Nat) := (b+5-a)%5=2 ∨ (b+5-a)%5=3
theorem path5 : ∀ a b c d : Fin 5,
    b.val≠0 →
    a≠c → b≠d →
    sep5 0 a.val → sep5 a.val b.val → sep5 b.val c.val → sep5 c.val d.val →
    (a=2 ∧ b=4 ∧ c=1 ∧ d=3) ∨ (a=3 ∧ b=1 ∧ c=4 ∧ d=2) := by
  unfold sep5
  decide

theorem crossed {V : Type} (E : V → V → Prop)
    (unique : ∀ x u v y, x≠y → E x u → E u y → E x v → E v y → u=v)
    (x u v y : V) (d : x≠y) (h : u≠v) (a : E x u) (b : E u y)
    (c : E x v) (f : E v y) : False := h (unique x u v y d a b c f)

-- Two opposite steps give a chord skipping three steps of the
-- diagonal six-cycle, another prohibited quadrangle.
theorem chord {V : Type} (E : V → V → Prop)
    (unique : ∀ x u v y, x≠y → E x u → E u y → E x v → E v y → u=v)
    (x a b c : V) (ne : x≠b) (diff : a≠c)
    (step1 : E x a) (step2 : E a b) (back : E c b) (jump : E x c) :
    False := crossed E unique x a c b ne diff step1 step2 jump back

theorem occurrences (pairs : List Nat) (h : ∀ i ∈ pairs, i≤20) :
    pairs.sum≤20*pairs.length := by
  induction pairs with
  | nil => decide
  | cons x xs ih =>
    have k := ih (fun i hi => h i (by simp [hi]))
    have a := h x (by simp)
    rw [List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem distinctPairs (occ : List Nat) (R Z : Nat)
    (sum : occ.sum=Z) (hi : ∀ i ∈ occ, i≤20)
    (joint : 90627264000≤9*Z+64*R) :
    22656816000≤45*occ.length+16*R ∧
    (R=0 → 503484800≤occ.length) ∧
    (22366344000≤Z → 1118317200≤occ.length) := by
  have := occurrences occ hi
  omega

theorem refinePoint (c : Sharing.Cell) :
    14*c.n+Sharing.W c≤2*c.z+90 := by
  have := Sharing.tangent c.n 9
  have := c.allPairs
  have := c.split
  have := c.mates
  unfold Sharing.W
  omega

theorem refineSum (cs : List Sharing.Cell) :
    14*Sharing.count cs+(cs.map Sharing.W).sum≤2*Sharing.Z cs+90*cs.length := by
  induction cs with
  | nil => decide
  | cons x cs ih =>
    have := refinePoint x
    simp only [Sharing.count,Sharing.Z,List.map_cons,List.sum_cons,
      List.length_cons,Nat.mul_add] at *
    omega

theorem partners (A G Z pairs : Nat)
    (a : 2711072000≤A) (cap : 15*G≤A)
    (contact : 14*A+8133216000≤2*Z+90*290472000)
    (limit : Z≤20*pairs) :
    5*G<2*pairs := by omega

theorem partnersSix (A G Z pairs : Nat)
    (a : 4066608000≤A) (cap : 24*G≤A)
    (contact : 12*A≤Z+91*290472000) (limit : Z≤20*pairs) :
    13*G<2*pairs := by omega
end Intersection

namespace Weighted
open Sharing Rect

-- Each distinguished (3 by 5) rectangle has at most one mate
-- at the cell that agrees in some support. Count its ends, and
-- also the pairs with two distinguished ends.
structure Marks extends Cell where
  tagged : Nat
  double : Nat
  endBudget : j*n ≤ tagged+2*j
  pairBudget : j*j ≤ 2*double+2*j

def cost (c : Marks) := 3*c.z+c.tagged+10*c.double
def demand (c : Marks) := W c.toCell

theorem localCost (c : Marks) : 19*demand c ≤ cost c+312 := by
  have := c.allPairs
  have := c.split
  have := c.mates
  have := c.endBudget
  have := c.pairBudget
  have tm := tangent c.n 13
  have tj := tangent c.j 1
  have tj' := tangent c.j 2
  have both := tangent (c.n+c.j) 15
  rw [Nat.add_mul c.n c.j,Nat.mul_add c.n,Nat.mul_add c.j,
      Nat.mul_comm c.n c.j] at both
  unfold demand W cost
  omega

theorem lower (xs : List Marks) :
    19*(xs.map demand).sum ≤ (xs.map cost).sum+312*xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have := localCost a
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

-- No three vertices can be independent on a five-cycle.
theorem fiveIndependent : ∀ a b c d e : Fin 2,
    a.val+b.val≤1 → b.val+c.val≤1 → c.val+d.val≤1 →
    d.val+e.val≤1 → e.val+a.val≤1 →
    a.val+b.val+c.val+d.val+e.val≤2 := by decide

theorem bothTagged (a b : Nat)
    (orientation : (a≤1 ∧ b≤4) ∨ (a≤2 ∧ b≤2) ∨ (a≤4 ∧ b≤1)) :
    a*b≤4 := by
  rcases orientation with s|s|s
  · exact Nat.mul_le_mul s.1 s.2
  · exact Nat.mul_le_mul s.1 s.2
  · exact Nat.mul_le_mul s.1 s.2

structure Pair where
  cells : Nat
  tags : Nat
  bounds : (tags=0 ∧ cells≤20) ∨ (tags=1 ∧ cells≤15) ∨ (tags=2 ∧ cells≤4)

def payment (p : Pair) := (3+p.tags+(if p.tags=2 then 10 else 0))*p.cells

theorem pairCost (p : Pair) : payment p≤60 := by
  unfold payment
  rcases p.bounds with s|s|s
  all_goals rw [s.1]; simp; omega

theorem upper (ps : List Pair) : (ps.map payment).sum≤60*ps.length := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have := pairCost p
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem threshold (xs : List Marks) (ps : List Pair) (r : Table) (R : Nat)
    (cells : xs.length=290472000) (degree : (xs.map demand).sum=D r)
    (grouped : (xs.map cost).sum=(ps.map payment).sum)
    (gate : 48799296000≤6*D r+16*R) :
    47927880000≤45*ps.length+38*R ∧
    (R=0 → 1065064000≤ps.length ∧ 10*G r < 2*ps.length) := by
  have lo := lower xs
  have hi := upper ps
  have small : 40*G r≤D r := by
    unfold D G area
    omega
  omega

theorem consequence (s : Global.Inventory) (xs : List Marks) (ps : List Pair)
    (size : s.N=2662660000) (low : Global.L s=871416000)
    (cells : xs.length=290472000) (degree : (xs.map demand).sum=D s.r)
    (grouped : (xs.map cost).sum=(ps.map payment).sum) :
    2711072000≤s.R+24*G s.r ∧ 47927880000≤45*ps.length+38*s.R ∧
    (s.R=0 → 112961334≤G s.r ∧ 1065064000≤ps.length ∧ 10*G s.r<2*ps.length) := by
  have a := Global.tall s size low
  have b := threshold xs ps s.r s.R cells degree grouped (by omega)
  refine ⟨a.2.2,b.1,fun h => ?_⟩
  exact ⟨(Global.zero s size low h).1,b.2 h⟩
end Weighted

end S886

#print axioms S886.Circle.triangle
#print axioms S886.Circle.lower
#print axioms S886.Circle.mixed
#print axioms S886.Circle.touchCost
#print axioms S886.Circle.lowRoute
#print axioms S886.Circle.changed
#print axioms S886.Circle.localCharge
#print axioms S886.Circle.totalCharge
#print axioms S886.Opposite.along
#print axioms S886.Opposite.truncate
#print axioms S886.Opposite.limit
#print axioms S886.Opposite.sumLimit
#print axioms S886.Opposite.stride
#print axioms S886.Opposite.shift
#print axioms S886.Opposite.disjoint
#print axioms S886.Opposite.half
#print axioms S886.Axis.parityJump
#print axioms S886.Axis.parityPath
#print axioms S886.Axis.five
#print axioms S886.Axis.six
#print axioms S886.Axis.meet
#print axioms S886.Axis.rectangle
#print axioms S886.Axis.small
#print axioms S886.Axis.copies
#print axioms S886.Rect.weights
#print axioms S886.Rect.remove34
#print axioms S886.Global.medium
#print axioms S886.Global.valueSplit
#print axioms S886.Global.boundary
#print axioms S886.Global.ends
#print axioms S886.Global.mainBound
#print axioms S886.Global.tall
#print axioms S886.Global.zero
#print axioms S886.Global.onlySix
#print axioms S886.Global.starts
#print axioms S886.Sharing.tangent
#print axioms S886.Sharing.gap
#print axioms S886.Sharing.localBound
#print axioms S886.Sharing.sumBound
#print axioms S886.Sharing.joint
#print axioms S886.Sharing.minimum
#print axioms S886.Sharing.both
#print axioms S886.Sharing.repeats
#print axioms S886.Circle.noneHigh
#print axioms S886.Circle.fullHigh
#print axioms S886.Circle.someHigh
#print axioms S886.Circle.wordBound
#print axioms S886.Sharing.crowded
#print axioms S886.Sharing.many
#print axioms S886.Sharing.caps
#print axioms S886.Intersection.productBound
#print axioms S886.Intersection.sizes
#print axioms S886.Intersection.diam
#print axioms S886.Intersection.path5
#print axioms S886.Intersection.crossed
#print axioms S886.Intersection.chord
#print axioms S886.Intersection.occurrences
#print axioms S886.Intersection.distinctPairs
#print axioms S886.Intersection.refinePoint
#print axioms S886.Intersection.refineSum
#print axioms S886.Intersection.partners
#print axioms S886.Intersection.partnersSix
#print axioms S886.Weighted.localCost
#print axioms S886.Weighted.lower
#print axioms S886.Weighted.fiveIndependent
#print axioms S886.Weighted.bothTagged
#print axioms S886.Weighted.pairCost
#print axioms S886.Weighted.upper
#print axioms S886.Weighted.threshold
#print axioms S886.Weighted.consequence
