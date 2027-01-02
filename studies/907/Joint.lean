import Bounds
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
namespace Joint907
open S905 S906 R907 S907
theorem valid (q : Nat) (h : q≤360) : row q=true :=
  List.all_eq_true.mp scan q (List.mem_range.mpr (by omega))

theorem step (d k z : Nat) (h : d+k≤360) (a : 2≤d) (b : d≤28)
    (x : z≤k) (y : z+d≤d*d) :
    102+2*z+d*d+pot (d+k) ≤ 56*d+pot k ∧
    51+12*d+fee (d+k)+2*z+d*d+alt (d+k) ≤ 56*d+alt k+(if k≤28 then 0 else fee k) := by
  have p := valid _ h
  unfold row at p
  simp only [Bool.and_eq_true] at p
  have r := List.all_eq_true.mp p.2 (d-2)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel a] at r
  have u : test (d+k) d=true := by simpa [show ¬d+k<d by omega] using r
  unfold test at u
  simp only [Nat.add_sub_cancel_left,decide_eq_true_eq] at u
  have v := Nat.mul_sub d d 1
  rw [Nat.mul_one] at v
  omega

inductive Plan : Nat → Nat → Nat → Nat → Prop where
  | done : Plan 0 0 0 0
  | single {q} (h : q≤28) : Plan q q 0 (55*q)
  | more {n r u v} (s : Cut) (a : 2≤s.d)
      (rest : Plan s.keep n r v)
      (count : u+s.d*s.d+2*s.cross=v+56*s.d) :
      Plan (s.d+s.keep) (n+1) (r+1) u

theorem lastOnly {q n r u} (w : Plan q n r u) (h : r=0) : q≤28 ∧ n=q := by
  cases w <;> omega

theorem cost {q n r u} (w : Plan q n r u) (h : q≤360) :
    55*n+47*r+pot q≤u ∧
    43*n+12*q+8*r+alt q+(if r=0 then 0 else fee q)≤u := by
  induction w with
  | done => decide +kernel
  | single a =>
    have v := valid _ h
    unfold row at v
    simp only [Bool.and_eq_true] at v
    have z := (of_decide_eq_true v.1) a
    simp [z.1,z.2]
    <;> omega
  | more s a rest count ih =>
    have j := step _ _ _ h a s.small s.counted s.maximum
    have l := lastOnly rest
    have i := ih (by omega)
    split at i <;> split at j <;> split <;> omega

-- Coordinates on the two colours. A and B are signed closed-neighbour counts.
structure Pair where
  A : Int
  B : Int

def products (ps : List Pair) := (ps.map (fun p => p.A*p.B)).sum
def squares (ps : List Pair) := (ps.map (fun p => p.A*p.A+p.B*p.B)).sum

theorem paired (ps : List Pair) : 2*products ps≤squares ps := by
  induction ps with
  | nil => simp [products,squares]
  | cons p l ih =>
    have := twice p.A p.B
    simp only [products,squares,List.map_cons,List.sum_cons] at *
    omega

theorem entry (a b p : Nat) (h : (p+a+b)%2=1) (e : a=b) : 1≤p := by omega

-- The graph supplies coverage and the closed-neighbour walk identity.
structure Colours (q k : Nat) where
  ps : List Pair
  size : ps.length=k
  sub : k≤q
  gap : Int
  walk : Int
  energy : Int
  unique : squares ps≤energy
  moment : energy=57*3250+gap*gap+walk
  sign : walk≤57*3250
  nonneg : 0≤gap
  bound : gap≤3250
  eigen : 65*walk≤455*3250+gap*gap
  spare : 4*(58*gap-116*(k:Int))-4*3250≤energy-squares ps
  wanted : Int
  demand : 3250*3250+gap*gap≤2*wanted+59*3250+walk
  cover : wanted ≤ 3364*(k:Int)+products ps+6728*((q:Int)-k)

theorem colourFloor {q k} (w : Colours q k) : 1459+k≤2*q := by
  have := paired w.ps
  have := w.unique
  have := w.moment
  have := w.sign
  have := w.demand
  have := w.cover
  omega

theorem stronger {q k} (w : Colours q k) (h : k≤914) : 1491+k≤2*q := by
  have := paired w.ps
  have := w.unique
  have := w.moment
  have := w.eigen
  have := w.demand
  have := w.cover
  have := w.spare
  by_cases a : w.gap≤1900
  · have : w.gap*w.gap ≤ 1900*1900 :=
      Int.mul_le_mul a a w.nonneg (by decide)
    omega
  · have v := Int.mul_nonneg (show 0≤w.gap-1900 by omega)
      (show 0≤3250-w.gap by have := w.bound; omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm w.gap 3250] at v
    omega

structure Batch where
  q : Nat
  n : Nat
  r : Nat
  u : Nat
  steps : r≤56
  centres : n≤56
  notMore : n≤q
  links : List Nat
  size : links.length=57
  count : links.sum=3*u
  minimal : ∀ x ∈ links, q≤x
  low : q≤360 → Plan q n r u
  mid : 361≤q → q≤391 → n=53 ∧ r=53
  high : 392≤q → n=56 ∧ r=56

def dense (t : Batch) := if t.q≤360 then 0 else 1

theorem charges (t : Batch) :
    55*t.n+47*t.r+1453*dense t≤t.u ∧ 53*dense t≤t.r ∧
    (dense t=0 → 43*t.n+12*t.q+8*t.r+(if t.r=0 then 0 else fee t.q)≤t.u) ∧
    (t.r=0 → t.n=t.q) := by
  have w := linkCost t.links t.minimal
  rw [t.size,t.count] at w
  unfold dense
  split
  next h =>
    have z := cost (t.low h) h
    have l := lastOnly (t.low h)
    omega
  next h =>
    have := t.mid (by omega)
    have := t.high
    omega

def active (t : Batch) := if t.r=0 then 0 else 1

def tiny (t : Batch) := if t.q≤358 then active t else 0
theorem fees (t : Batch) :
    t.r≤56*active t ∧ t.n+303*active t≤t.q+303*tiny t ∧
    (dense t=0 → 43*t.n+12*t.q+8*t.r+8*active t+21*tiny t≤t.u) := by
  have x := charges t
  have := t.steps
  have := t.centres
  have := t.notMore
  by_cases a : t.r=0 <;> by_cases b : t.q≤358 <;>
    simp [tiny,active,fee,a,b] at x ⊢ <;> omega

theorem sumCosts (ts : List Batch) :
    55*total ts Batch.n+47*total ts Batch.r+1453*total ts dense≤total ts Batch.u ∧
    53*total ts dense≤total ts Batch.r ∧
    (total ts dense=0 → 43*total ts Batch.n+12*total ts Batch.q+8*total ts Batch.r+
      8*total ts active+21*total ts tiny≤total ts Batch.u) ∧
    total ts Batch.r≤56*total ts active ∧
    total ts Batch.n+303*total ts active≤total ts Batch.q+303*total ts tiny := by
  induction ts with
  | nil => simp [total]
  | cons t l ih =>
    have x := (charges t).1
    have y := (charges t).2.1
    have z := fees t
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

variable {α : Type} [Add α] [Mul α] [Zero α] {l : Laws α} {b : Plane l}

theorem ladder {k : Blocks l b} {n r} (w : Routing k n r)
    (x : Nat) (h : x≤w.s) (a : Nat)
    (ok : 4*37950*x+115*(4*2907*x+2601*x) >
      4000000*a+115*(4*(56*x+x*x)+2601*3250)) : 1520+a≤2*k.p := by
  obtain ⟨p⟩ := w.pick x h
  have := pairBound p
  have := withMates _ p.z
  omega

theorem boot {k : Blocks l b} {n r} (w : Routing k n r)
    (h : 55*n+47*r≤50300) : 840≤k.p := by
  have := w.distinct
  have := universal w.p w.enlarge
  have := w.count
  have := w.reduce
  have := ladder w 1454 (by omega) 154 (by decide)
  have := ladder w 1494 (by omega) 158 (by decide)
  have := ladder w 1500 (by omega) 159 (by decide)
  omega

theorem joint {k : Blocks l b} {n r d q u a f t0 : Nat} (w : Routing k n r)
    (co : Colours q a) (len : w.s=2*a)
    (h : 55*n+47*r+1453*d≤u)
    (j : 53*d≤r)
    (extra : d=0 → 43*n+12*q+8*r+8*f+21*t0≤u)
    (same : r≤56*f) (big : n+303*f≤q+303*t0) :
    50300≤u := by
  by_cases low : u<50300
  · have := boot w (by omega)
    have := w.count
    have := w.reduce
    have p := fun h => ladder w 1522 h 161 (by decide)
    have t := fun h => ladder w 1544 h 163 (by decide)
    have z := fun h => ladder w 1568 h 165 (by decide)
    have j2 := fun h => ladder w 1594 h 167 (by decide)
    have g := stronger co (by omega)
    by_cases y : d=0
    · have v := extra y
      have m1 : 1500≤w.s := by omega
      by_cases m2 : k.p=840
      · have pr : 80≤n-840+r := by omega
        have fr : 2≤f := by omega
        have sm : 1≤t0 := by omega
        omega
      · by_cases m3 : k.p=841
        · have pr : 70≤n-841+r := by omega
          omega
        · have pr : k.p=842 → 59≤n-842+r := by omega
          have pr2 : k.p=843 → 47≤n-843+r := by omega
          omega
    · by_cases m2 : k.p≤841
      · have pr : n+r≥2*k.p-771 := by omega
        omega
      · omega
  · omega

structure Ledger (l : Laws α) (c : Census) where
  plane : Plane l
  k : Blocks l plane
  ts : List Batch
  size : ts.length=3250
  held : Routing k (total ts Batch.n) (total ts Batch.r)
  pairs : Nat
  length : held.s=2*pairs
  co : Colours (total ts Batch.q) pairs
  count : total ts Batch.u=E c

variable {c : Census}
theorem finalFloor (v : Ledger l c) : 50300≤E c := by
  obtain ⟨h,j,u,g,f⟩ := sumCosts v.ts
  rw [← v.count]
  exact joint v.held v.co v.length h j u g f

theorem updated (v : Ledger l c) :
    S c≤95044700 ∧ O c≤95044700 ∧ J c≤15687857256 := by
  have := uncovered c
  have := finalFloor v
  have := parity c
  have := density c
  have := c.triples
  have := c.part
  have := c.distant
  have := tableSum c.ts
  have := c.tables
  unfold O E U at *
  by_cases f : c.fs.length=50300
  · have : total c.ts Table.u≤101514 := by omega
    omega
  · have : 50302≤c.fs.length := by omega
    omega

theorem tracks {a : S904.Census} (m : Alignment a c) (v : Ledger l c)
    (w : Earlier a) : 13275714700≤4*S904.H a+7*S904.L a+180*a.P := by
  have h := (S904.main a).1
  rw [(link m).1] at h
  have := updated v
  have := (S903.main w.ts w.separated _ _ _ w.n w.h w.l w.p).1
  omega

theorem longest (v : Ledger l c) (a : S904.Census)
    (eq : S904.total a.us ev=E c) :
    150900≤S904.total a.us tail+10*a.P ∧
    (S904.total a.us tail<150900 → 1≤a.P) := by
  have h := offSum a.us
  rw [a.roots,eq] at h
  have := finalFloor v
  omega

end Joint907

#print axioms Joint907.valid
#print axioms Joint907.step
#print axioms Joint907.lastOnly
#print axioms Joint907.cost
#print axioms Joint907.paired
#print axioms Joint907.entry
#print axioms Joint907.colourFloor
#print axioms Joint907.stronger
#print axioms Joint907.charges
#print axioms Joint907.fees
#print axioms Joint907.sumCosts
#print axioms Joint907.ladder
#print axioms Joint907.boot
#print axioms Joint907.joint
#print axioms Joint907.finalFloor
#print axioms Joint907.updated
#print axioms Joint907.tracks
#print axioms Joint907.longest
