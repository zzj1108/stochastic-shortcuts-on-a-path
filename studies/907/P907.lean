import Rank
import P903
set_option maxHeartbeats 5000000
namespace S907
open S905 S906 R907

-- Track stars with more than one assigned edge separately.
def mult (s : Cut) := if s.d=1 then 0 else 1

theorem interval (x a b : Nat) (u : a≤x) (v : x≤b) :
    x*x+a*b≤a*x+b*x := by
  have h := Nat.mul_le_mul_right (x-a) v
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm x a,Nat.mul_comm b a] at h
  have m := Nat.mul_le_mul_right b u
  rw [Nat.mul_comm x b] at m
  omega

theorem stepCost (s : Cut) (sparse : s.d+s.keep≤306) :
    55+49*mult s+s.d*s.d+2*s.cross≤56*s.d ∧
    (mult s=0 → 55+s.d*s.d+2*s.cross=56*s.d) := by
  have h := s.maximum
  have := s.nonempty
  have := s.small
  have := s.counted
  unfold mult
  split
  next w =>
    have m : s.d*s.d=1 := by rw [w]
    omega
  next w =>
    by_cases u : s.d≤17
    · have := interval s.d 2 17 (by omega) u
      omega
    · have := interval s.d 18 28 (by omega) s.small
      omega

theorem better (s : Cut) (sparse : s.d+s.keep≤306)
    (m : mult s=1) (tie : s.d=2 → s.cross≤1) :
    106+s.d*s.d+2*s.cross≤56*s.d := by
  have := s.maximum
  have := s.small
  have := s.nonempty
  have := s.counted
  have h : 2≤s.d := by unfold mult at m; split at m <;> omega
  by_cases eq : s.d=2
  · have : s.d*s.d=4 := by rw [eq]
    omega
  · by_cases u : s.d≤17
    · have := interval s.d 3 17 (by omega) u
      omega
    · have := interval s.d 18 28 (by omega) s.small
      omega

inductive Erase907 : Nat → Nat → Nat → Nat → Prop where
  | done : Erase907 0 0 0 0
  | step {n r u v} (s : Cut) (rest : Erase907 s.keep n r v)
      -- Among maximum degrees take minimum cross count. If the rest is
      -- a matching, a centre of degree two has at most one crossing edge.
      (tie : r=0 → s.d=2 → s.cross≤1)
      (count : u+s.d*s.d+2*s.cross=v+56*s.d) :
      Erase907 (s.d+s.keep) (n+1) (r+mult s) u

theorem sparseCost {q n r u} (z : Erase907 q n r u) (h : q≤306) :
    55*n+49*r≤u ∧ (r=0 → u=55*n) ∧ (r=1 → 55*n+51≤u) := by
  induction z with
  | done => decide
  | step s _ tie count ih =>
    have a : mult s≤1 := by unfold mult; split <;> decide
    have k := fun w e => better s h e (tie w)
    have := stepCost s h
    have := ih (by omega)
    omega

structure Root where
  q : Nat
  n : Nat
  r : Nat
  ev : Nat
  links : List Nat
  size : links.length=57
  count : links.sum=3*ev
  minimal : ∀ x ∈ links, q≤x
  sparse : q≤306 → Erase907 q n r ev
  dense : 307≤q → n=56 ∧ r=56

theorem weight (z : Root) :
    55*z.n+49*z.r≤z.ev ∧ (z.r=0 → z.ev=55*z.n) ∧
    (z.r=1 → 55*z.n+51≤z.ev) := by
  by_cases h : z.q≤306
  · exact sparseCost (z.sparse h) h
  · have := z.dense (by omega)
    have w := linkCost z.links z.minimal
    rw [z.size,z.count] at w
    omega

theorem allCosts (vs : List Root) :
    55*total vs Root.n+49*total vs Root.r≤total vs Root.ev ∧
    (total vs Root.r=0 → total vs Root.ev=55*total vs Root.n) ∧
    (total vs Root.r=1 → 55*total vs Root.n+51≤total vs Root.ev) := by
  induction vs with
  | nil => simp [total]
  | cons v l ih =>
    have := weight v
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

variable {α : Type} [Add α] [Mul α] [Zero α] {l : Laws α} {b : Plane l}

structure Enlarged (b : Plane l) where
  k : Blocks l b
  size : k.p=827
  z : Test 0 827
  ones : α
  one : l.rk ones≤1
  minor : z.rank=l.rk (k.minor+ones)

theorem universal (p : Nat) (h : p≤827 → Nonempty (Enlarged b)) : 828≤p := by
  by_cases t : p≤827
  · obtain ⟨w⟩ := h t
    exact False.elim (coverImpossible w.k w.size w.z w.ones w.one w.minor)
  · omega

-- Before regrouping there are n stars, of which r are reserved.
-- Pair off intersecting single edges. Every remaining single edge
-- contributes two distinct slots, so s+2(n+r)=4k.p.
structure Routing (k : Blocks l b) (n r : Nat) where
  p : Nat
  distinct : p≤k.p
  enlarge : p≤827 → Nonempty (Enlarged b)
  reduce : k.p≤n
  s : Nat
  count : s+2*(n+r)=4*k.p
  pick : ∀ x, x≤s → Nonempty (Paired k x)

theorem routed {k : Blocks l b} {n r : Nat} (w : Routing k n r)
    (thin : 55*n+49*r≤46636) : 847≤k.p := by
  have := w.distinct
  have := universal w.p w.enlarge
  have := w.reduce
  have := w.count
  obtain ⟨p⟩ := w.pick 1612 (by omega)
  have := pairBound p
  have := small p.z
  obtain ⟨q⟩ := w.pick 1680 (by omega)
  have := pairBound q
  have := middle q.z
  obtain ⟨u⟩ := w.pick 1688 (by omega)
  have := pairBound u
  have := large u.z
  omega

structure Record (l : Laws α) (c : Census) where
  plane : Plane l
  k : Blocks l plane
  vs : List Root
  size : vs.length=3250
  assigned : Routing k (total vs Root.n) (total vs Root.r)
  same : total vs Root.ev=E c

variable {c : Census}

theorem parity (c : Census) : E c%2=0 := by
  have := tableUse c.ts
  have := tableSum c.ts
  have := c.sides
  have := c.tables
  have := c.distant
  unfold E at *
  omega

theorem floorE (d : Record l c) :
    46636≤E c ∧ (E c=46636 → d.k.p=847 ∧ total d.vs Root.n=847 ∧
      total d.vs Root.r=1 ∧ d.assigned.s=1692) := by
  have h := allCosts d.vs
  rw [d.same] at h
  have := parity c
  by_cases q : E c≤46636
  · have := routed d.assigned (by omega)
    have := d.assigned.reduce
    have := d.assigned.count
    omega
  · omega

theorem totals (d : Record l c) :
    S c≤95048364 ∧ O c≤95048364 ∧ J c≤15688062432 := by
  have := uncovered c
  have := floorE d
  have := parity c
  have := density c
  have := c.triples
  have := c.part
  have := c.distant
  have := tableSum c.ts
  have := c.tables
  unfold O E U at *
  by_cases f : c.fs.length=46636
  · have : total c.ts Table.u≤94118 := by omega
    omega
  · have : 46638≤c.fs.length := by omega
    omega

structure Earlier (a : S904.Census) where
  ts : List S903.Table
  separated : ∀ t ∈ ts, S903.Isolated t
  n : ts.length=5187000
  h : S903.tot ts S903.score=3*S904.H a
  l : S903.tot ts S903.changes=S904.L a
  p : S903.tot ts S903.closed=30*a.P

theorem line {a : S904.Census} (m : Alignment a c) (d : Record l c)
    (w : Earlier a) : 13275681724≤4*S904.H a+7*S904.L a+180*a.P := by
  have h := (S904.main a).1
  rw [(link m).1] at h
  have := totals d
  have := (S903.main w.ts w.separated _ _ _ w.n w.h w.l w.p).1
  omega

theorem trigger {a : S904.Census} (m : Alignment a c) (d : Record l c)
    (w : Earlier a) (h : 4*S904.H a+7*S904.L a<13275681724) : 1≤a.P := by
  have := line m d w
  omega


-- Equality data of a non-singleton star.
theorem rigid (s : Cut) (sparse : s.d+s.keep≤306) (h : 2≤s.d)
    (atCost : 104+s.d*s.d+2*s.cross=56*s.d) : s.d=2 ∧ s.cross=2 := by
  have := s.maximum
  have := s.small
  have := s.counted
  by_cases eq : s.d=2
  · have : s.d*s.d=4 := by rw [eq]
    omega
  · by_cases u : s.d≤17
    · have := interval s.d 3 17 (by omega) u
      omega
    · have := interval s.d 18 28 (by omega) s.small
      omega

-- Positions outside one longest cycle, counted only in even triples.
def ev (u : S904.Triple) := if (u.f+u.laps.length)%2=0 then 1 else 0
def biggest (u : S904.Triple) := match u.laps with
  | [] => 2
  | a::_ => a.k
def tail (u : S904.Triple) := if ev u=1 then 56-biggest u else 0

theorem off (u : S904.Triple) : 3*ev u≤tail u+u.f := by
  have s := u.size
  unfold S904.rest at s
  by_cases h : ev u=1
  · unfold tail
    rw [h,if_pos rfl]
    have e : (u.f+u.laps.length)%2=0 := by unfold ev at h; split at h <;> omega
    cases t : u.laps with
    | nil => simp [biggest,t]; omega
    | cons a l =>
      rw [t] at e s
      simp only [biggest,t]
      cases l with
      | nil =>
        simp only [S904.total,List.map_cons,List.sum_cons,List.length_cons,
          List.length_nil,List.map_nil,List.sum_nil] at e s
        omega
      | cons b l =>
        have := b.size
        simp only [S904.total,List.map_cons,List.sum_cons] at s
        omega
  · have w : ev u≤1 := by unfold ev; split <;> decide
    have q : ev u=0 := by omega
    omega

theorem offSum (xs : List S904.Triple) :
    3*S904.total xs ev≤S904.total xs tail+S904.total xs S904.Triple.f := by
  induction xs with
  | nil => simp [S904.total]
  | cons a l ih =>
    have := off a
    simp only [S904.total,List.map_cons,List.sum_cons] at *
    omega

theorem splitTest (d : Record l c) (a : S904.Census)
    (eq : S904.total a.us ev=E c) :
    139908≤S904.total a.us tail+10*a.P ∧
    (S904.total a.us tail<139908 → 1≤a.P) := by
  have h := offSum a.us
  rw [a.roots,eq] at h
  have := floorE d
  omega

end S907

#print axioms S907.interval
#print axioms S907.stepCost
#print axioms S907.better
#print axioms S907.sparseCost
#print axioms S907.weight
#print axioms S907.allCosts
#print axioms S907.universal
#print axioms S907.routed
#print axioms S907.parity
#print axioms S907.floorE
#print axioms S907.totals
#print axioms S907.line
#print axioms S907.trigger
#print axioms S907.rigid
#print axioms S907.off
#print axioms S907.offSum
#print axioms S907.splitTest
