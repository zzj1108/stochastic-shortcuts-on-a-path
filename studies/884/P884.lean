import Std
set_option maxHeartbeats 1200000
namespace S884
namespace Phase

-- Indices increase in the directed order induced by the oriented face.
-- A side shift is measured using the same origin every time this order
-- on this support occurs at its parent.
variable {V : Type}
def carries (a b : Nat → V) (f : V → V) (s : Nat) :=
  ∀ i, f (a i)=b (i+s)

theorem lap {a b c : Nat → V} {f g h : V → V} {u v w : Nat}
    (ab : carries a b f u) (bc : carries b c g v) (ca : carries c a h w)
    (step : ∀ i, h (g (f (a i)))=a (i+1)) :
    a (u+v+w)=a 1 := by
  have q := step 0
  rw [ab,bc,ca,Nat.zero_add] at q
  exact q

theorem cancel {a b : Nat → V} {f g : V → V} {u v : Nat}
    (ab : carries a b f u) (ba : carries b a g v)
    (rev : ∀ x, g (f x)=x) : a (u+v)=a 0 := by
  have q := rev (a 0)
  rw [ab,ba,Nat.zero_add] at q
  exact q

theorem winding {V : Type} {a : Nat → V} {k s t : Nat}
    (word : ∀ i j, a i=a j → i%k=j%k)
    (e : a s=a t) (lt : t<k) : s=t+k*(s/k) := by
  have z := Nat.mod_add_div s k
  rw [word _ _ e,Nat.mod_eq_of_lt lt] at z
  exact z.symm

structure Face (k : Nat) where
  u : Nat
  v : Nat
  w : Nat
  laps : Nat
  sum : u+v+w=1+k*laps
structure Seam (k : Nat) where
  u : Nat
  v : Nat
  laps : Nat
  sum : u+v=k*laps

variable {k : Nat}
def sides (fs : List (Face k)) := fs.flatMap (fun f => [f.u,f.v,f.w])
def pairs (ps : List (Seam k)) := ps.flatMap (fun p => [p.u,p.v])

theorem faceSum (fs : List (Face k)) :
    (sides fs).sum=fs.length+k*(fs.map Face.laps).sum := by
  induction fs with
  | nil => simp [sides]
  | cons f fs ih =>
    have h := f.sum
    simp only [sides,List.flatMap_cons,List.cons_append,List.nil_append,
      List.sum_cons,List.length_cons,List.map_cons,Nat.mul_add] at *
    omega

theorem seamSum (ps : List (Seam k)) :
    (pairs ps).sum=k*(ps.map Seam.laps).sum := by
  induction ps with
  | nil => simp [pairs]
  | cons p ps ih =>
    have h := p.sum
    simp only [pairs,List.flatMap_cons,List.cons_append,List.nil_append,
      List.sum_cons,List.map_cons,Nat.mul_add] at *
    omega

structure Book (k : Nat) where
  n : Nat
  u : Nat
  faces : List (Face k)
  seams : List (Seam k)
  free : List Nat
  oriented : faces.length=2*n
  ends : free.length=2*u
  arrange : (sides faces).Perm (pairs seams ++ free)

theorem rearrange {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih kh => exact ih.trans kh

theorem joined (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem balance (b : Book k) :
    2*b.n + k*(b.faces.map Face.laps).sum =
    k*(b.seams.map Seam.laps).sum + b.free.sum := by
  have t := rearrange b.arrange
  rw [faceSum, joined, seamSum, b.oriented] at t
  exact t

theorem closed (b : Book k) (z : b.u=0) : k ∣ 2*b.n := by
  have nil : b.free=[] := List.length_eq_zero_iff.mp (by rw [b.ends,z])
  have h := balance b
  rw [nil,List.sum_nil,Nat.add_zero] at h
  refine ⟨(b.seams.map Seam.laps).sum-(b.faces.map Face.laps).sum,?_⟩
  rw [Nat.mul_sub]
  omega

theorem triple (b : Book 6) (z : b.u=0) : 3 ∣ b.n := by
  obtain ⟨q,i⟩ := closed b z
  exact ⟨q,by omega⟩
end Phase

namespace Boundary
-- A supported edge AB has a second supported edge through each
-- endpoint. These two edges are distinct from one another and AB.
theorem neighbours {V : Type} (a b c d : V)
    (ab : a≠b) (bc : b≠c) (ad : a≠d) :
    ¬ ((a=b ∧ c=d) ∨ (a=d ∧ c=b)) ∧
    ¬ ((a=a ∧ b=c) ∨ (a=c ∧ b=a)) ∧
    ¬ ((a=b ∧ b=d) ∨ (a=d ∧ b=b)) := by
  simp [ab,bc,ad,Ne.symm ab]

-- If AC and BD are the two other edges, the endpoint C of AC
-- still needs a continuation, forcing C=D.
theorem triangle {V : Type} {a b c d : V} (ac : a≠c) (bc : b≠c)
    (other : c=a ∨ c=b ∨ c=d) : c=d :=
  other.resolve_left (Ne.symm ac) |>.resolve_left (Ne.symm bc)

-- Opposite transfers on identical cyclic supports are inverse laps.
theorem matched {V : Type} (g h : V → V) (w : Nat → V)
    (f : ∀ i, g (w i)=w (i+1)) (r : ∀ i, h (w (i+1))=w i) :
    ∀ i, h (g (w i))=w i := by
  intro i
  rw [f,r]

-- A branch pair with at least one unpaired incidence cannot
-- be the only one at either endpoint. At the oriented cycle in
-- question an incoming and outgoing residual edge cannot retrace.
theorem residual (allIn allOut paired : Nat) (balanced : allIn=allOut)
    (existsOut : paired<allOut) : paired<allIn := by omega

theorem twice {V : Type} (h : V → V) (a b : V) (ha : h a=a ∨ h a=b)
    (hb : h b=a ∨ h b=b) (inj : ∀ u v, h u=h v → u=v) : h (h a)=a := by
  rcases ha with p|p
  · rw [p,p]
  · rw [p]
    rcases hb with q|q
    · exact q
    · exact q.trans (inj _ _ (p.trans q.symm)).symm
end Boundary

namespace Overlap
abbrev Idx := Fin 6
def rot (i d : Idx) : Idx := ⟨(i.val+d.val)%6, by omega⟩
def inc (i : Idx) : Idx := rot i 1

theorem commute : ∀ i d : Idx, inc (rot i d)=rot (inc i) d := by decide
def reach (j i d : Idx) : Bool := rot j d==i || rot (rot j d) d==i
theorem propagation : ∀ d : Idx, d≠0 →
    ∀ i : Idx, i.val<4 ∨ reach 0 i d=true ∨ reach 1 i d=true ∨
      reach 2 i d=true ∨ reach 3 i d=true := by decide

theorem extend (P : Idx → Prop) (d : Idx) (nz : d≠0)
    (first : ∀ i : Idx, i.val<4 → P i)
    (shift : ∀ i, P i → P (rot i d)) : ∀ i, P i := by
  intro i
  have go : ∀ j : Idx, j.val<4 → reach j i d=true → P i := by
    intro j l e
    simp only [reach,Bool.or_eq_true,beq_iff_eq] at e
    rcases e with e|e
    · rw [← e]; exact shift _ (first _ l)
    · rw [← e]; exact shift _ (shift _ (first _ l))
  rcases propagation d nz i with h|h|h|h|h
  · exact first i h
  · exact go 0 (by decide) h
  · exact go 1 (by decide) h
  · exact go 2 (by decide) h
  · exact go 3 (by decide) h

-- The two orders at A can be compared after identifying B with A.
-- The reverse of the second is represented by a permutation fixing
-- its complement. The common two-lap map preserves both orders.
theorem four {V : Type} (w : Idx → V) (p g : V → V) (d : Idx)
    (fixed : ∀ x, g x≠x)
    (turn : ∀ i, g (w i)=w (rot i d))
    (comm : ∀ x, p (g x)=g (p x))
    (overlap : ∀ i : Idx, i.val<4 → p (w i)=w (inc i)) :
    ∀ i, p (w i)=w (inc i) := by
  have nz : d≠0 := by
    intro h
    subst d
    exact fixed (w 0) (turn 0)
  apply extend _ d nz overlap
  intro i hi
  rw [← turn,comm,hi,turn,commute]
-- h is the lap around the three supporting branch pairs, not a
-- matching at just one edge. Orders are extended by the identity.
abbrev Child := Fin 56
def sends (h p q : Child → Child) := ∀ i, h (p i)=q (h i)

-- Track only the single-lap alternatives. If both orders have the
-- same image, injectivity identifies their values.
theorem square {h p q : Child → Child}
    (inj : ∀ a b, h a=h b → a=b)
    (a : sends h p p ∨ sends h p q)
    (b : sends h q p ∨ sends h q q) :
    ∀ i, h (h (p i))=p (h (h i)) := by
  intro i
  rcases a with f|f
  · rw [f i, f (h i)]
  · rcases b with g|g
    · rw [f i, g (h i)]
    · have eq : ∀ j, p j=q j := fun j => inj _ _ ((f j).trans (g j).symm)
      rw [f i, g (h i), eq (h (h i))]

structure Chart where
  h : Child → Child
  u : Child → Child
  v : Child → Child
  inj : ∀ a b, h a=h b → a=b
  noTwo : ∀ i, h (h i)≠i
  keepU : sends h u u ∨ sends h u v
  keepV : sends h v u ∨ sends h v v
  w : Idx → Child
  next : ∀ i, u (w i)=w (inc i)
  moves : u (w 0)≠w 0
  support : ∀ x, u x≠x → ∃ i, x=w i
  reverse : Child → Child
  inverse : ∀ i, v (reverse i)=i
  unique : ∀ i j, v i=v j → i=j
  notMate : ¬ (∀ i, reverse (w i)=w (inc i))

theorem commutes (s : Chart) : ∀ i, s.reverse (s.h (s.h i))=s.h (s.h (s.reverse i)) := by
  have q := square s.inj s.keepV.symm s.keepU.symm
  intro i
  apply s.unique
  rw [s.inverse, ← q, s.inverse]

theorem covers : ∀ i : Idx, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide

theorem rotation (s : Chart) : ∃ d : Idx, ∀ i, s.h (s.h (s.w i))=s.w (rot i d) := by
  have q := square s.inj s.keepU s.keepV
  have moved : s.u (s.h (s.h (s.w 0))) ≠ s.h (s.h (s.w 0)) := by
    rw [← q]
    intro e
    exact s.moves (s.inj _ _ (s.inj _ _ e))
  obtain ⟨d,hd⟩ := s.support _ moved
  let P := fun i : Idx => s.h (s.h (s.w i))=s.w (rot i d)
  have nxt : ∀ i, P i → P (inc i) := by
    intro i hi
    unfold P at *
    rw [← s.next, q, hi, s.next, commute]
  have z : P 0 := by
    unfold P rot
    simpa [Nat.mod_eq_of_lt d.isLt] using hd
  have one : P 1 := nxt 0 z
  have two : P 2 := nxt 1 one
  have three : P 3 := nxt 2 two
  have four' : P 4 := nxt 3 three
  have five : P 5 := nxt 4 four'
  refine ⟨d, ?_⟩
  intro i
  rcases covers i with e|e|e|e|e|e <;> rw [e]
  · exact z
  · exact one
  · exact two
  · exact three
  · exact four'
  · exact five

theorem noFour (s : Chart)
    (record : ∀ i : Idx, i.val<4 → s.reverse (s.w i)=s.w (inc i)) : False := by
  obtain ⟨d,turn⟩ := rotation s
  exact s.notMate (four s.w s.reverse (fun x => s.h (s.h x)) d
    s.noTwo turn (commutes s) record)

end Overlap

namespace Windows
-- A centre meets two consecutive short/long tests on a side.
-- Eligible records need three (or seven) consecutive short tests.
def os (x : Bool) : Nat := if x then 1 else 0
def cut (x y : Bool) : Nat := os (x != y)
def score (x y z high : Bool) : Nat := os (x && y && z && high)
theorem localCost : ∀ x y z high : Bool,
    2*score x y z high + cut x y ≤ os x+os y := by decide

-- Both ends of each edge are counted in the six cyclic comparisons.
def perimeter (a b c d e f : Bool) :=
  cut a b+cut b c+cut c d+cut d e+cut e f+cut f a
def mixed (a b c d e f : Bool) :=
  os (!(a==b && b==c && c==d && d==e && e==f))

theorem crossing : ∀ a b c d e f : Bool,
    2*mixed a b c d e f ≤ perimeter a b c d e f := by decide

structure Core where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def change (c : Core) := perimeter c.a c.b c.c c.d c.e c.f
def varies (c : Core) := mixed c.a c.b c.c c.d c.e c.f
def Y (cs : List Core) := (cs.map varies).sum
def D (cs : List Core) := (cs.map change).sum
theorem stateSum (cs : List Core) : 2*Y cs ≤ D cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have h : 2*varies c ≤ change c := crossing _ _ _ _ _ _
    simp only [Y,D,List.map_cons,List.sum_cons] at *
    omega

structure Slot where
  x : Bool
  y : Bool
  z : Bool
  high : Bool
  eight : Nat
  sub : eight ≤ score x y z high
def points (s : Slot) := score s.x s.y s.z s.high
def edge (s : Slot) := os s.x + os s.y
def border (s : Slot) := cut s.x s.y
def X4 (ss : List Slot) := (ss.map points).sum
def X8 (ss : List Slot) := (ss.map Slot.eight).sum

theorem slotSum (ss : List Slot) :
    X8 ss ≤ X4 ss ∧ 2*X4 ss+(ss.map border).sum ≤ (ss.map edge).sum := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have h : 2*points s + border s ≤ edge s := localCost _ _ _ _
    have j : s.eight≤points s := s.sub
    simp only [X4,X8,List.map_cons,List.sum_cons] at *
    omega

structure Pentagon where
  fix : Nat
  two : Nat
  long : Nat
  part : fix+two+long=55
  paired : two%2=0
  gap : long=0 ∨ 3≤long

def F (ps : List Pentagon) := (ps.map Pentagon.fix).sum
def B (ps : List Pentagon) := (ps.map Pentagon.two).sum
def W (ps : List Pentagon) := (ps.map Pentagon.long).sum
theorem pentSum (ps : List Pentagon) :
    F ps + B ps + W ps=55*ps.length ∧
    B ps ≤ 54*ps.length ∧ B ps ≤ 52*ps.length+2*F ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have a := p.part
    have b := p.paired
    have c := p.gap
    simp only [F,B,W,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

structure Census where
  states : List Core
  slots : List Slot
  ps : List Pentagon
  P : Nat
  count : ps.length=58094400
  copies : F ps=12*P
  ends : (slots.map edge).sum = 10*B ps
  same : (slots.map border).sum = D states

theorem cap (t : Census) :
    X8 t.slots ≤ X4 t.slots ∧
    X4 t.slots+Y t.states ≤ 5*B t.ps ∧
    X4 t.slots+Y t.states ≤ 15685488000 ∧
    X4 t.slots+Y t.states ≤ 15104544000+120*t.P ∧
    X4 t.slots+Y t.states+60*t.P+5*W t.ps≤15975960000 := by
  have a := slotSum t.slots
  have b := stateSum t.states
  have c := pentSum t.ps
  have d := t.count
  have e := t.copies
  have f := t.ends
  have g := t.same
  omega

theorem sharpConditions (t : Census) :
    (X4 t.slots=15685488000 → t.P=4841200 ∧ Y t.states=0 ∧ W t.ps=0) ∧
    (t.P=0 → X4 t.slots+Y t.states ≤ 15104544000) := by
  have h := cap t
  omega
end Windows

namespace Six
-- Nine length-six orbits force a transposition in the two remaining slots.
theorem localMax (cycles rest : Nat) (h : 6*cycles+rest=56) :
    cycles≤8 ∨ rest=2 := by omega

theorem nineCase (cycles rest : Nat) (h : 6*cycles+rest=56)
    (np : rest≠2) : cycles≤8 := by omega

theorem nineForces (f c r : Nat) (h : 6*f+2*c+r=56)
    (rest : r=0 ∨ 3≤r) : f≤8+c ∧ f≤9 := by omega

-- If a nonconstant reverse word has two four-step starts, then
-- five consecutive arcs are reversed by one table. When both
-- periods are six this forces the sixth reversal as well.
def run (a b c d : Nat) := a=b ∧ b=c ∧ c=d
theorem union {a b c d e f : Nat} (h : run a b c d)
    (h' : run b c d e ∨ run c d e f ∨ run d e f a ∨
      run e f a b ∨ run f a b c) :
    (a=b ∧ b=c ∧ c=d ∧ d=e) ∨ (f=a ∧ a=b ∧ b=c ∧ c=d) := by
  unfold run at *
  omega

theorem last {V : Type} (p : V → V) (a b c d e f : V)
    (ab : p b=a) (bc : p c=b) (cd : p d=c)
    (de : p e=d) (ef : p f=e)
    (lap : p (p (p (p (p (p f)))))=f) : p a=f := by
  rw [ef,de,cd,bc,ab] at lap
  exact lap

-- Each support entry is a nonempty branch pair and its free-side count.
structure Frontier where
  counts : List Nat
  positive : ∀ n ∈ counts, 0<n
  support : counts=[] ∨ 3≤counts.length

def twice (f : Frontier) := ∀ n ∈ f.counts, 2≤n

theorem least (cs : List Nat) (k : Nat) (h : ∀ n ∈ cs, k≤n) :
    k*cs.length≤cs.sum := by
  induction cs with
  | nil => simp
  | cons n cs ih =>
    have a := h n (by simp)
    have b := ih (fun m e => h m (List.mem_cons_of_mem n e))
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem exactList {cs : List Nat} {k : Nat} (h : ∀ n ∈ cs, k≤n)
    (v : cs.sum=k*cs.length) : ∀ n ∈ cs, n=k := by
  induction cs with
  | nil => simp
  | cons n cs ih =>
    have a := h n (by simp)
    have f : ∀ m ∈ cs, k≤m := fun m e => h m (List.mem_cons_of_mem n e)
    have b := least _ _ f
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at v
    intro m e
    rcases List.mem_cons.mp e with eq|em
    · omega
    · exact ih f (by omega) m em

theorem edgeParity (q z : Nat) (split : 8*55=2*z+q) (positive : 0<q) :
    2≤q := by omega

structure Root where
  b : Phase.Book 6
  front : Frontier
  amount : front.counts.sum=b.u
  bound : b.n≤234080
  sealed : Nat
  paired : 3*b.n=2*sealed+b.u
  even : b.n=234080 → twice front

theorem basic (r : Root) :
    (r.b.u=0 → 3 ∣ r.b.n) ∧
    (0<r.b.u → 3≤r.b.u) ∧ (r.b.n=234080 → 6≤r.b.u) := by
  have h := Phase.triple r.b
  have k := r.amount
  have l := least _ 1 r.front.positive
  have z := r.front.support
  refine ⟨h,?_,?_⟩
  · intro e
    rcases z with z|z
    · rw [z,List.sum_nil] at k; omega
    · omega
  · intro e
    have w := least _ 2 (r.even e)
    rcases z with z|z
    · rw [z,List.sum_nil] at k
      have i := h k.symm
      omega
    · omega

theorem pairCap (r : Root) : r.sealed≤351117 := by
  have h := basic r
  have k := r.paired
  have l := r.bound
  omega

theorem minimalSupport (r : Root) (d : r.b.n=234080) (u : r.b.u=6) :
    r.front.counts.length=3 ∧ ∀ n ∈ r.front.counts, n=2 := by
  have z := r.front.support
  have a := r.amount
  have c := r.even d
  have t := least _ 2 c
  rcases z with z|z
  · rw [z,List.sum_nil] at a; omega
  · exact ⟨by omega,exactList c (by omega)⟩

theorem singleSupport (r : Root) (u : r.b.u=3) :
    r.front.counts.length=3 ∧ ∀ n ∈ r.front.counts, n=1 := by
  have z := r.front.support
  have a := r.amount
  have t := least _ 1 r.front.positive
  rcases z with z|z
  · rw [z,List.sum_nil] at a; omega
  · exact ⟨by omega,exactList r.front.positive (by omega)⟩

structure Measured extends Root where
  shortRuns : Nat
  -- Only four-step starts on unpaired sides with both periods six.
  few : shortRuns≤b.u
  matched : shortRuns%2=0
  singles : (∀ n ∈ front.counts, n=1) → shortRuns=0
  triangle : (front.counts.length=3 ∧ ∀ n ∈ front.counts, n=2) → 0<shortRuns →
    ∃ s : Overlap.Chart, ∀ i : Overlap.Idx, i.val<4 → s.reverse (s.w i)=s.w (Overlap.inc i)

def four (r : Measured) := 12*r.sealed+r.shortRuns

theorem fourCap (r : Measured) : four r ≤ 4213404 := by
  have k := r.paired
  have n := r.bound
  have h := basic r.toRoot
  have f := r.few
  have a : r.b.u=3 → r.shortRuns=0 :=
    fun u => r.singles (singleSupport r.toRoot u).2
  have c : r.b.n=234080 → r.b.u=6 → r.shortRuns=0 :=
    by
      intro d u
      by_cases h : 0<r.shortRuns
      · obtain ⟨s,t⟩ := r.triangle (minimalSupport r.toRoot d u) h
        exact False.elim (Overlap.noFour s t)
      · omega
  unfold four
  omega

theorem totals (rs : List Measured) :
    (rs.map (fun r => r.sealed)).sum ≤ 351117*rs.length ∧
    (rs.map four).sum ≤ 4213404*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have a := pairCap r.toRoot
    have b := fourCap r
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem global (rs : List Measured) (size : rs.length=3250) :
    (rs.map (fun r => r.sealed)).sum ≤ 1141130250 ∧
    (rs.map four).sum ≤ 13693563000 := by
  have h := totals rs
  omega
end Six

namespace General
-- One fixed unordered branch pair at a centre, arbitrary P.
structure PairTable where
  orbits : Nat
  cap : orbits ≤ 55*9
  paired : Nat
  cut : Nat
  split : orbits=2*paired+cut
  extra : Nat
  few : extra≤cut
  ev : extra%2=0

def weight (t : PairTable) := 12*t.paired+t.extra

theorem localBound (t : PairTable) :
    t.paired ≤ 247 ∧ weight t≤2964 := by
  have a := t.cap
  have b := t.split
  have c := t.few
  have d := t.ev
  unfold weight
  omega

theorem total (ts : List PairTable) :
    (ts.map PairTable.paired).sum ≤ 247*ts.length ∧
    (ts.map weight).sum ≤ 2964*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := localBound t
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem universal (ts : List PairTable) (n : ts.length=5187000) :
    (ts.map PairTable.paired).sum ≤ 1281189000 ∧
    (ts.map weight).sum ≤ 15374268000 := by
  have h := total ts
  omega

-- At four steps, exchanging the two orders swaps the two mixed types.
-- At eight steps a full lap of a six-cycle forces a six-cycle mate.
theorem other (x4 x8 t z both a b c : Nat)
    (q : x4=both+2*a+b) (h : a+b≤t)
    (r : x8=12*z+c) (l : c≤t) :
    x4≤both+2*t ∧ x8≤12*z+t := by omega

theorem pressure (x4 x8 t : Nat)
    (a : x4≤13693563000+2*t) (b : x8≤13693563000+t)
    (h : x8=15104544000) : 1410981000≤t ∧ x4≤13693563000+2*t := by omega

-- Eliminate the period-six paired count against the previous necessary bound.
theorem survivingInterval (z : Nat) (old : 24*z+9*871416000≥6*2662660000)
    (cap : z≤1141130250) :
    338884000≤z ∧ z≤1141130250 := by omega
end General

namespace Signs
-- In a pure centre with periods 3,4,6, a negative lap has
-- at least one missing six. A deficit of exactly one forces this sign.
structure Triple where
  a : Nat
  b : Nat
  c : Nat
  size : 3*a+4*b+6*c=56

def neg (t : Triple) := (t.b+t.c)%2
def loss (t : Triple) := 8-t.c

theorem types (t : Triple) :
    (t.c=8 → t.a=0 ∧ t.b=2 ∧ neg t=0) ∧
    (t.c=7 → t.a=2 ∧ t.b=2 ∧ neg t=1) ∧
    neg t ≤ loss t ∧ (loss t=2 → neg t=0 → t.a=4 ∧ t.b=2) := by
  unfold neg loss
  have h := t.size
  omega

theorem tetra : ∀ a b c d e f : Bool,
    (a ^^ b ^^ c) → (a ^^ d ^^ e) ∨ (b ^^ d ^^ f) ∨ (c ^^ e ^^ f) := by decide

def miss (ts : List Triple) := (ts.map loss).sum
def oddCount (ts : List Triple) := (ts.map neg).sum
theorem charges (ts : List Triple) :
    oddCount ts ≤ miss ts ∧ (miss ts=1 → oddCount ts=1) ∧
    miss ts + (ts.map Triple.c).sum=8*ts.length := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    have q := types t
    have r := t.size
    simp only [miss,oddCount,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    unfold loss at *
    omega

-- The 54 outside branches give 54 distinct additional negative triples.
theorem spread (os : List Nat) (n : os.length=54)
    (one : ∀ a ∈ os, 1≤a) : 55≤1+os.sum := by
  have a := Six.least os 1 one
  omega

structure Pure where
  r : Six.Measured
  ts : List Triple
  n : ts.length=29260
  counts : (ts.map Triple.c).sum=r.b.n
  blocks : oddCount ts>0 → ∃ os : List Nat, os.length=54 ∧
    (∀ a ∈ os, 1≤a) ∧ 1+os.sum≤oddCount ts

theorem dichotomy (p : Pure) :
    p.r.b.n≠234079 ∧
    (oddCount p.ts>0 → p.r.b.n≤234025 ∧ p.r.sealed≤351036 ∧
      Six.four p.r ≤ 4212432) := by
  have ch := charges p.ts
  rw [p.counts,p.n] at ch
  have h : oddCount p.ts>0 → 55≤oddCount p.ts := by
    intro i
    obtain ⟨os,n,o,k⟩ := p.blocks i
    have l := spread os n o
    omega
  have b := Six.basic p.r.toRoot
  have a := p.r.paired
  have e := p.r.few
  have z : p.r.b.u=3 → p.r.shortRuns=0 :=
    fun u => p.r.singles (Six.singleSupport p.r.toRoot u).2
  unfold Six.four
  constructor
  · intro k
    have w := h (by omega)
    omega
  · intro k
    have w := h k
    omega
end Signs

end S884

#print axioms S884.Phase.lap
#print axioms S884.Phase.cancel
#print axioms S884.Phase.winding
#print axioms S884.Phase.faceSum
#print axioms S884.Phase.seamSum
#print axioms S884.Phase.rearrange
#print axioms S884.Phase.joined
#print axioms S884.Phase.balance
#print axioms S884.Phase.closed
#print axioms S884.Phase.triple
#print axioms S884.Boundary.neighbours
#print axioms S884.Boundary.triangle
#print axioms S884.Boundary.matched
#print axioms S884.Boundary.residual
#print axioms S884.Boundary.twice
#print axioms S884.Overlap.commute
#print axioms S884.Overlap.propagation
#print axioms S884.Overlap.extend
#print axioms S884.Overlap.four
#print axioms S884.Overlap.square
#print axioms S884.Overlap.commutes
#print axioms S884.Overlap.covers
#print axioms S884.Overlap.rotation
#print axioms S884.Overlap.noFour
#print axioms S884.Windows.localCost
#print axioms S884.Windows.crossing
#print axioms S884.Windows.stateSum
#print axioms S884.Windows.slotSum
#print axioms S884.Windows.pentSum
#print axioms S884.Windows.cap
#print axioms S884.Windows.sharpConditions
#print axioms S884.Six.localMax
#print axioms S884.Six.nineCase
#print axioms S884.Six.nineForces
#print axioms S884.Six.union
#print axioms S884.Six.last
#print axioms S884.Six.least
#print axioms S884.Six.exactList
#print axioms S884.Six.edgeParity
#print axioms S884.Six.basic
#print axioms S884.Six.pairCap
#print axioms S884.Six.minimalSupport
#print axioms S884.Six.singleSupport
#print axioms S884.Six.fourCap
#print axioms S884.Six.totals
#print axioms S884.Six.global
#print axioms S884.General.localBound
#print axioms S884.General.total
#print axioms S884.General.universal
#print axioms S884.General.other
#print axioms S884.General.pressure
#print axioms S884.General.survivingInterval
#print axioms S884.Signs.types
#print axioms S884.Signs.tetra
#print axioms S884.Signs.charges
#print axioms S884.Signs.spread
#print axioms S884.Signs.dichotomy
