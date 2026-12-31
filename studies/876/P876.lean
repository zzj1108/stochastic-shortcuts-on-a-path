import Std

namespace S876

namespace Gap

-- Four high cells, the first reached in at most one switch.
-- Under avoidance its three neighbours exhaust the other high
-- cells. Two distinct neighbours of a low cell cannot both be
-- the sole other low cell. Indices 4 and 5 are the low cells.
theorem nearLow (u v : Nat) (r : Nat → Prop)
    (small : u<6 ∧ v<6) (sep : u≠v) (loop : u≠4 ∧ v≠4)
    (high : ∀ i, i<4 → r i) : r u ∨ r v := by
  by_cases h : u<4
  · exact Or.inl (high u h)
  · exact Or.inr (high v (by omega))

theorem fourHigh (a b c : Nat) (near : Nat → Prop)
    (bounds : 0<a ∧ a<4 ∧ 0<b ∧ b<4 ∧ 0<c ∧ c<4)
    (sep : a≠b ∧ a≠c ∧ b≠c) (cover : near 0 ∧ near a ∧ near b ∧ near c) :
    ∀ i, i<4 → near i := by
  intro i hi
  have h : i=0 ∨ i=a ∨ i=b ∨ i=c := by omega
  rcases h with e|e|e|e <;> subst i
  · exact cover.1
  · exact cover.2.1
  · exact cover.2.2.1
  · exact cover.2.2.2

-- r i means the unique triple is accessible by time two.
theorem visit (a b c u v : Nat) (r : Nat → Prop)
    (bounds : 0<a ∧ a<4 ∧ 0<b ∧ b<4 ∧ 0<c ∧ c<4)
    (sep : a≠b ∧ a≠c ∧ b≠c) (cover : r 0 ∧ r a ∧ r b ∧ r c)
    (small : u<6 ∧ v<6) (diff : u≠v) (loop : u≠4 ∧ v≠4)
    (avoid : ¬ r u ∧ ¬ r v) : False := by
  exact (nearLow u v r small diff loop (fourHigh a b c r bounds sep cover)).elim
    avoid.1 avoid.2

theorem profile (s k : Nat) (rich : 4≤k ∧ 2*k+4≤s)
    (simple : k=4 → s≤12) (even : 2∣s)
    (noLow : k=5 ∨ k=6 → s≠2*k+4) :
    s=12 ∨ (16≤s ∧ (s=16 → k≤5)) := by omega

-- Three tight rows in five force identical residuals.
theorem three (d e t : Nat) (sum : d=9+t ∧ e=9+t)
    (bound : 2*t+4≤d) (even : 2∣d) (loose : 12<d) (one : 16≤e) :
    False := by omega

theorem two (c d e u v t : Nat)
    (sum : c=6+u+v ∧ d=6+u+t ∧ e=6+v+t)
    (budget : c+d+e≤46) (ord : 14≤c ∧ 16≤d ∧ d≤e)
    (near : d=16 → e=16 → t≤5) : False := by
  have ht := near (by omega) (by omega)
  omega

-- At least four of the five distinguished lines are near.
-- Each near line excludes 14. Sort the five totals.
theorem five (a b c d e w : Nat)
    (ord : 12≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e)
    (even : 2∣a ∧ 2∣b ∧ 2∣c ∧ 2∣d ∧ 2∣e)
    (sum : a+b+c+d+e=2*w) (small : w≤35)
    (near : (c=14 → 16≤d) ∧ (d=14 → 16≤e))
    (tight : d=12 → w=30)
    (tri : c=12 → 12<d → ∃ t, (d=9+t ∧ e=9+t) ∧ 2*t+4≤d)
    (pair : b=12 → 12<c → ∃ u v t, (c=6+u+v ∧ d=6+u+t ∧ e=6+v+t) ∧
      (d=16 → e=16 → t≤5)) : w=30 := by
  by_cases h : d=12
  · exact tight h
  have hd : 14≤d := by clear tri pair; omega
  have he : 16≤e := by clear tri pair; omega
  by_cases hc : c=12
  · obtain ⟨t,f,g⟩ := tri hc (by omega)
    exact False.elim (three d e t f g even.2.2.2.1 (by exact Nat.lt_of_lt_of_le (by decide : 12<14) hd) he)
  · have hp : 14≤c ∧ 16≤d ∧ d≤e := by clear tri pair; omega
    have hb : b=12 := by clear tri pair; omega
    have hh : c+d+e≤46 := by clear tri pair; omega
    obtain ⟨u,v,t,f,g⟩ := pair hb (Nat.lt_of_lt_of_le (by decide : 12<14) hp.1)
    exact False.elim (two c d e u v t f hh hp g)

theorem more (a b c d e r w : Nat)
    (ord : 12≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e)
    (even : 2∣a ∧ 2∣b ∧ 2∣c ∧ 2∣d ∧ 2∣e ∧ 2∣r)
    (sum : a+b+c+d+e+r=2*w) (small : w≤35) (extra : 6≤r)
    (near : d=14 → 16≤e) :
    a=12 ∧ b=12 ∧ c=12 ∧ d=12 ∧ r≤10 ∧ (e=12 ∨ e=14 ∨ e=16) := by omega

-- Extra line has at most r/2 cells. Its links to the four
-- tight lines have weights 0 or 3. t is the fifth link.
theorem sixth (r e m n t : Nat)
    (b : 6≤r ∧ 2∣r ∧ 12≤e ∧ 2∣e ∧ e+r≤22)
    (links : r=3*m+t ∧ e=3*n+t)
    (last : (t=0 ∨ 3≤t) ∧ 2*t≤r) : r=6 ∧ e=12 := by
  have h : r=6 ∨ r=8 ∨ r=10 := by clear links; omega
  rcases h with h|h|h <;> subst r
  · have z : t=0 ∨ t=3 := by omega
    rcases z with z|z <;> subst t <;> omega
  · have z : t=0 ∨ t=3 ∨ t=4 := by omega
    rcases z with z|z|z <;> subst t <;> omega
  · have z : e=12 := by omega
    subst e
    omega

theorem column (h l : Nat) (bound : h≤5 ∧ l≤1 ∧ 2∣h)
    (positive : 2≤h+l) (simple : 0<h → 4≤h+l) : h=4 := by omega

theorem columns (n near low : Nat)
    (count : 4*n=20) (reach : 4≤near) (threeLow : low=3)
    (noOverlap : near+low≤n) : False := by omega

theorem gap (w r : Nat) (budget : 60+r≤2*w) (extra : r=0 ∨ 6≤r)
    (fiveOnly : r=0 → w≤35 → w=30)
    (sixOnly : 6≤r → r≤10 → w≤35 → False) :
    w=30 ∨ 36≤w := by
  by_cases h : w≤35
  · rcases extra with g|g
    · exact .inl (fiveOnly g h)
    · exact False.elim (sixOnly g (by omega) h)
  · omega
end Gap

namespace Adjacent

abbrev Q := Nat × Nat × Nat × Nat × Nat
def valid (q : Q) : Bool :=
  let (i,j,a,b,c) := q
  let t := [i,j,a,b,c]
  t.all (· < 5) && t.eraseDups.length == 5
def odd (q : Q) : Bool :=
  let (i,j,a,b,c) := q
  let t := [i,j,a,b,c]
  (t.map (fun x => ((t.dropWhile (· != x)).filter (· < x)).length)).sum%2 == 1
def prescribed (q : Q) := valid q && !odd q
def test (q : Q) :=
  let (i,j,a,b,c) := q
  valid q && odd q && prescribed (i,j,a,c,b) && prescribed (i,j,c,b,a) &&
    prescribed (i,c,a,b,j) && prescribed (i,b,a,j,c)

structure Grid (V : Type) where
  cell : Nat → Nat → V
  adj : V → V → Prop
  sym : ∀ {p q}, adj p q → adj q p
  separate : cell 1 2 ≠ cell 3 4 ∧ cell 2 1 ≠ cell 4 3
  unique : ∀ {p q u v}, p≠q → adj p u → adj q u → adj p v → adj q v → u=v
  rows : ∀ {i b z a t}, adj (cell i b) (cell z a) → adj (cell i b) t →
    (∃ l, t=cell z l) → t=cell z a
  columns : ∀ {b c j}, c≠j → c<56 → j<56 → ¬adj (cell j b) (cell c b)
  rule : ∀ i j a b c, prescribed (i,j,a,b,c)=true → adj (cell i a) (cell j b)

variable {V : Type} (G : Grid V)

-- The central coordinates use the first five indices of the
-- 56 by 56 grid. Cells may be extended periodically to Nat.
-- In the new column none denotes y and some r denotes row r.
-- Every prescribed old match activates both incident branches.
def rebased (i j a b c : Nat) :=
  ∃ (t : V) (z l : Nat) (onRow : Option Nat → Bool),
    G.adj (G.cell i a) t ∧ G.adj (G.cell j b) t ∧ t=G.cell z l ∧
    (z=a ∨ z=b ∨ z=c) ∧
    ([none,some j,some b,some c,some a].map onRow).count true=4 ∧
    (∀ r u v, prescribed (i,r,a,u,v)=true →
      onRow none=true ∧ onRow (some r)=true) ∧ onRow (some z)=true

theorem occupied (i j a b c : Nat) (f : Option Nat → Bool)
    (data : test (i,j,a,b,c)=true)
    (n : ([none,some j,some b,some c,some a].map f).count true=4)
    (h : ∀ r u v, prescribed (i,r,a,u,v)=true →
      f none=true ∧ f (some r)=true) : f (some a)=false := by
  simp only [test,Bool.and_eq_true] at data
  have uj := h j c b data.1.1.1.2
  have ub := h b j c data.2
  have uc := h c b j data.1.2
  simp [uj.1,uj.2,ub.2,uc.2] at n
  cases eq : f (some a)
  · rfl
  · simp [eq] at n

theorem forced (i j a b c : Nat) (diff : c≠j ∧ c<56 ∧ j<56)
    (data : test (i,j,a,b,c)=true) (witness : rebased G i j a b c) :
    G.adj (G.cell j b) (G.cell b j) := by
  obtain ⟨t,z,l,f,pt,qt,te,r,n,h,has⟩ := witness
  have no := occupied i j a b c f data n h
  simp only [test,Bool.and_eq_true] at data
  rcases r with e|e|e
  · rw [e,no] at has
    contradiction
  · subst z
    rwa [G.rows (G.rule i b a j c data.2) pt ⟨l,te⟩] at qt
  · subst z
    rw [G.rows (G.rule i c a b j data.1.2) pt ⟨l,te⟩] at qt
    exact False.elim (G.columns diff.1 diff.2.1 diff.2.2 qt)

theorem tests : test (0,1,3,2,4)=true ∧ test (0,3,1,4,2)=true ∧
    prescribed (1,4,2,3,0)=true ∧ prescribed (3,2,4,1,0)=true := by decide +kernel

theorem incompatible (u : rebased G 0 1 3 2 4) (v : rebased G 0 3 1 4 2) : False := by
  obtain ⟨a,b,c,d⟩ := tests
  have p := forced G 0 1 3 2 4 (by decide) a u
  have q := forced G 0 3 1 4 2 (by decide) b v
  have pq : G.cell 1 2 ≠ G.cell 3 4 := G.separate.1
  have dup := G.unique pq p (G.rule 3 2 4 1 0 d) (G.rule 1 4 2 3 0 c) q
  exact G.separate.2 dup

theorem localMix (a b : Nat) (hit : Prop) (small : a≤35 ∧ b≤35)
    (gap : ¬hit → (a=30 ∨ 36≤a) ∧ (b=30 ∨ 36≤b))
    (meet : ¬hit → a=30 → b=30 → ∃ G : Grid V, rebased G 0 1 3 2 4 ∧ rebased G 0 3 1 4 2) :
    hit := by
  apply Classical.byContradiction
  intro h
  have d := gap h
  obtain ⟨G,u,v⟩ := meet h (by omega) (by omega)
  exact incompatible G u v

def independent (a b c d e : Bool) : Bool :=
  !(a && b || b && c || c && d || d && e || e && a)
def score (x : Bool) : Nat := if x then 40 else 34
theorem miss : ∀ a b c d e : Bool, independent a b c d e=true →
    score a+score b+score c+score d+score e≤182 := by decide +kernel
end Adjacent

namespace Score

-- Orient a twelve towards its long end. In cyclic edge order
-- a forward arrow forbids offsets -1,+2 and a backward arrow
-- forbids +1,-2. Test every pattern of marked positions.
def allowed (a b c d e : Bool) :=
  !a || (!e && !c) || (!b && !d)
theorem twelves : ∀ a b c d e : Bool,
    allowed a b c d e=true → allowed b c d e a=true →
    allowed c d e a b=true → allowed d e a b c=true →
    allowed e a b c d=true → [a,b,c,d,e].count true ≤ 2 := by decide +kernel

def bit (b : Bool) : Nat := if b then 1 else 0

-- At one end, a marked dart and its reversal cannot both
-- come from long light sources.
structure Slot where
  left : Bool
  right : Bool
  exclusive : left=true → right=false
def Slot.marks (x : Slot) := bit x.left + bit x.right

theorem atMostOne (x : Slot) : x.marks≤1 := by
  obtain ⟨a,b,h⟩ := x
  cases a <;> cases b <;> simp_all [Slot.marks,bit]
  exact Bool.noConfusion (h rfl)

theorem capacity (L : List Slot) : (L.map Slot.marks).sum≤L.length := by
  induction L with
  | nil => simp
  | cons h t ih =>
    have h1 := atMostOne h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem smallEnd (L : List Slot) (u v : Nat)
    (marks : (L.map Slot.marks).sum=10*u+12*v) (size : L.length≤29) :
    u+v≤2 ∧ 120*u+24*v≤240 := by
  have z := capacity L
  have sub : u+v≤2 := by omega
  omega

def high (d : Nat) : Nat := if 3≤d then d else 0
theorem concentration (L : List Nat) (good : ∀ d∈L, 2≤d) :
    (L.map high).sum + 6*L.length ≤ 3*L.sum := by
  induction L with
  | nil => simp
  | cons d t ih =>
    have a := good d (by simp)
    have b := ih (fun x h => good x (by simp [h]))
    simp only [List.sum_cons,List.map_cons,List.length_cons,high]
    split <;> omega

theorem markedSmall (w cost discount : Nat) (D : List Nat)
    (good : ∀ d∈D, 2≤d) (many : 25≤D.length)
    (size : D.sum=2*w) 
    (price : cost+discount+8*(D.map high).sum=116*w) (cap : discount≤480) :
    2420≤cost := by
  have z := concentration D good
  omega

theorem withoutFive (w cost marks : Nat) (lo : 25≤w)
    (cap : marks≤2*w) (price : 100*w≤cost+2*marks) : 2400≤cost := by omega

theorem perMark (a b q : Nat) (bound : a+b≤2)
    (price : (q+12*a+2*b=58) ∨ (a+b=0 ∧ q=50)) :
    50≤q+8*(a+b) := by omega

theorem largeMiddle (w cost marks : Nat) (lo : 30≤w)
    (cap : marks≤2*w) (price : 100*w≤cost+8*marks) : 2520≤cost := by omega

theorem floorOther (w q : Nat)
    (menu : (w=12 ∧ q=100) ∨ (w=15 ∧ q=80) ∨ (w=18 ∧ q=70) ∨
      (w=20 ∧ q=60) ∨ (w=21 ∧ q=58) ∨ (w=24 ∧ q=50) ∨
      (w=30 ∧ q=40) ∨ (36≤w ∧ q=34)) : 2400≤2*w*q := by
  rcases menu with h|h|h|h|h|h|h|h <;> rw [h.2] <;> omega

theorem splitPrice (w p : Nat)
    (menu : (w=22 ∧ 13≤p) ∨ (w=23 ∧ 7≤p)) :
    2400≤100*w+16*p ∧ 2400≤8*2*75+8*3*50 := by omega

-- A heavy between four light edges receives both non-four
-- long ends. The three clauses cover 25..35, 24 and >=36.
theorem twoSources (a b q : Nat) (num : a+b=2)
    (price : q+12*a+2*b=58 ∨ (a=0 ∧ q=50) ∨ q≤34) :
    200+80*a+70*b+q≤394 := by omega

-- Counts of twelves, fifteens, eighteens, heavies and
-- exceptional 75-point positions respectively.
theorem fivePrices (t a b h k heavy : Nat)
    (len : t+a+b+h=5) (floorH : 1≤h) (cap : t≤2)
    (ceiling : heavy≤75*k+60*(h-k)) (le : k≤h)
    (special : 0<k → (h=5 ∨ (h=4 ∧ k≤2 ∧ heavy≤266) ∨
      (h=3 ∧ k=1 ∧ heavy≤191)))
    (sources : a+b≤2*h)
    (single : h=2 → a=1 → heavy≤106)
    (one : h=1 → heavy+12*a+2*b=58 ∨ (a=0 ∧ heavy=50) ∨ heavy≤34) :
    100*t+80*a+70*b+heavy≤394 := by
  by_cases hh : h=1
  · have z := twoSources a b heavy (by omega) (one hh)
    omega
  by_cases hk : 0<k
  · have z := special hk
    omega
  · by_cases pair : h=2
    · by_cases marked : a=1
      · have s := single pair marked
        omega
      · omega
    · omega

end Score

namespace Triple

-- m <= n. A line has even size at least four. In n=6
-- write r and s for the counts of sixes among rows and columns.
theorem shapes (m n A r s : Nat)
    (dims : 4≤m ∧ m≤n ∧ 4*n≤A)
    (size : A=24 ∨ A=26)
    (small : n≤5 → A≤4*m)
    (six : n=6 → A=4*m+2*r ∧ A=4*n+2*s ∧ (0<s → 6≤m)) :
    n=6 ∧ ((m=4 ∧ r=4 ∧ s=0) ∨ (m=5 ∧ r=2 ∧ s=0) ∨
      (m=6 ∧ r=s ∧ s≤1)) := by
  have hn : n=6 := by
    by_cases h : n≤5
    · have e := small h; omega
    · omega
  have b := six hn
  omega

-- In six columns a tight row misses two positions. With
-- four or six cells in each column only two more tight rows
-- can share a missing position. With five rows none can.
theorem partners (m r u v : Nat)
    (shape : (m=5 ∧ r=2) ∨ (m=6 ∧ r≤1))
    (slots : u≤m-5 ∧ v≤m-5)
    (demand : 4≤r+u+v) : False := by omega

-- Direction bits for 012, 013, 023, 123 relative to increasing
-- cyclic order. Each undirected pair must occur in both directions.
def balanced (a b c d : Bool) : Bool :=
  (a != b) && (a == c) && (b != c) && (a != d) && (b == d) && (c != d)
theorem orientation : ∀ a b c d : Bool, balanced a b c d=true →
    b=(!a) ∧ c=a ∧ d=(!a) := by decide +kernel

theorem opposite (a b c d e f g h : Bool)
    (left : balanced a b c d=true) (right : balanced e f g h=true)
    (shared : a≠e ∨ b≠f ∨ c≠g ∨ d≠h) : a≠e := by
  have l := orientation a b c d left
  have r := orientation e f g h right
  intro m
  simp [l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2,m] at shared

theorem tooFew (red blue : Nat) (size : red+blue=6)
    (degrees : 4≤red ∧ 4≤blue) : False := by omega

theorem jump (w A : Nat) (deg : 2*w=3*A)
    (gap : w=30 ∨ 36≤w) (exclude : A=24 ∨ A=26 ∨ A=28 → False) :
    w=30 ∨ 45≤w := by
  by_cases h : A=24 ∨ A=26 ∨ A=28
  · exact False.elim (exclude h)
  · omega

theorem scale (w : Nat) (bound : w=30 ∨ 45≤w) :
    180≤2*w*(if w=30 then 3 else 2) := by split <;> omega

theorem separated (E H N T : Nat) (support : 114≤E) (relation : 15*H=6*N)
    (ten : 10∣N) (sparse : T≤2*H) (charge : 60*E≤10*H+T) :
    1430≤N ∧ 572≤H := by omega
end Triple

namespace Seven
-- With four tight rows and two full rows, the last link costs six.
theorem fullLink (v : Nat) (total : 4*3+v=18) : v=6 := by omega

-- The four tight symbols have both neighbours in the tight set.
-- On the remaining two symbols a permutation then fixes or swaps.
theorem trapped (p : Fin 6 → Fin 6)
    (onto : ∀ i : Fin 6, i.val<4 → ∃ j : Fin 6, j.val<4 ∧ p j=i)
    (inj : ∀ i j, p i=p j → i=j)
    (legal : ∀ i, p i≠i ∧ p (p i)≠i) : False := by
  have out : ∀ i : Fin 6, 4≤i.val → 4≤(p i).val := by
    intro i hi
    by_cases h : (p i).val<4
    · obtain ⟨j,a,b⟩ := onto (p i) h
      have := inj j i b
      omega
    · omega
  have right : p 4=5 := by
    have a := out 4 (by decide)
    have b := (legal 4).1
    omega
  have left : p 5=4 := by
    have a := out 5 (by decide)
    have b := (legal 5).1
    omega
  exact (legal 4).2 (by rw [right,left])

-- Every triple of a tight line needs a different partner.
theorem fiveSet (specialCross : Nat)
    (lower : 3*2≤specialCross) (upper : specialCross≤4*1) : False := by omega

theorem oddRemainder (r : Nat) (small : r≤7) (odd : r%2=1) (size : 5≤r) :
    r=5 ∨ r=7 := by omega

theorem sevenShape (m n : Nat) (dims : 4≤m ∧ m≤n ∧ 4*n≤28)
    (small : n≤5 → 28≤4*m) (six : n=6 → 28≤6*m ∧ (m=5 → 28≤4*n)) :
    (m=6 ∧ n=6) ∨ n=7 := by omega
end Seven

namespace Ledger
structure Pent where
  f : Nat
  b : Nat
  l : Nat
  score : Nat
  partition : f+b+l=55
  paired : 2∣b
  long : l=0 ∨ 3≤l
  cap : score≤394*b+250*l

theorem per (x : Pent) : x.score ≤ 21238 + 38*x.f := by
  have a := x.partition
  have b := x.paired
  have c := x.long
  have d := x.cap
  omega

theorem total (L : List Pent) :
    (L.map Pent.score).sum ≤ 21238*L.length + 38*(L.map Pent.f).sum := by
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
    2400*I ≤ 1233808867200 + 36456*P ∧ (514087029≤I → 0<P) := by
  have a := total L
  have b := lower E
  omega

end Ledger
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
  normal : score≤394*b+250*l
  avoid : f=0 → l=3 → hit=0 → score≤394*b+3*182

theorem cost (x : Entry) : x.score≤21034+242*x.f+204*x.hit := by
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
    21034*L.length+242*(L.map Entry.f).sum+204*(L.map Entry.hit).sum := by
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
    2400*I≤1221957609600+38904*P+204*M ∧
    (P=0 → 509149005≤I → 0<M) ∧ (P=0 → 512000000≤I → 33541130≤M) := by
  have a := tally L
  have b := Ledger.lower E
  omega
end Cross

end S876

#print axioms S876.Gap.nearLow
#print axioms S876.Gap.fourHigh
#print axioms S876.Gap.visit
#print axioms S876.Gap.profile
#print axioms S876.Gap.three
#print axioms S876.Gap.two
#print axioms S876.Gap.five
#print axioms S876.Gap.more
#print axioms S876.Gap.sixth
#print axioms S876.Gap.column
#print axioms S876.Gap.columns
#print axioms S876.Gap.gap
#print axioms S876.Adjacent.occupied
#print axioms S876.Adjacent.forced
#print axioms S876.Adjacent.tests
#print axioms S876.Adjacent.incompatible
#print axioms S876.Adjacent.localMix
#print axioms S876.Adjacent.miss
#print axioms S876.Score.twelves
#print axioms S876.Score.atMostOne
#print axioms S876.Score.capacity
#print axioms S876.Score.smallEnd
#print axioms S876.Score.concentration
#print axioms S876.Score.markedSmall
#print axioms S876.Score.withoutFive
#print axioms S876.Score.perMark
#print axioms S876.Score.largeMiddle
#print axioms S876.Score.floorOther
#print axioms S876.Score.splitPrice
#print axioms S876.Score.twoSources
#print axioms S876.Score.fivePrices
#print axioms S876.Triple.shapes
#print axioms S876.Triple.partners
#print axioms S876.Triple.orientation
#print axioms S876.Triple.opposite
#print axioms S876.Triple.tooFew
#print axioms S876.Triple.jump
#print axioms S876.Triple.scale
#print axioms S876.Triple.separated
#print axioms S876.Seven.fullLink
#print axioms S876.Seven.trapped
#print axioms S876.Seven.fiveSet
#print axioms S876.Seven.oddRemainder
#print axioms S876.Seven.sevenShape
#print axioms S876.Ledger.per
#print axioms S876.Ledger.total
#print axioms S876.Ledger.lower
#print axioms S876.Ledger.incidence
#print axioms S876.Cross.cost
#print axioms S876.Cross.tally
#print axioms S876.Cross.mainBound
