import Std
set_option maxHeartbeats 3000000
namespace S903
-- Row c sends label a to next c a. owner a b names the unique row using a -> b.
abbrev Label := Fin 56
abbrev Name := Fin 55
structure Arcs where
  next : Name → Label → Label
  owner : Label → Label → Name
  noLoop : ∀ c a, next c a ≠ a
  unique : ∀ c a, owner a (next c a) = c
  cover : ∀ a b, a ≠ b → next (owner a b) a = b
  perm : ∀ c a b, next c a = next c b → a=b

namespace Arcs
variable (g : Arcs)
def turn (a : Label) (c : Name) := g.owner (g.next c a) a

theorem backward (a : Label) (c : Name) :
    g.next (g.turn a c) (g.next c a) = a :=
  g.cover _ _ (g.noLoop c a)

theorem uniqueTurn (a : Label) {c d : Name}
    (eq : g.turn a c = g.turn a d) : c=d := by
  have x := g.backward a d
  rw [← eq] at x
  have y := g.perm _ _ _ ((g.backward a c).trans x.symm)
  exact (g.unique c a).symm.trans ((congrArg (g.owner a) y).trans (g.unique d a))

theorem fixed (a : Label) (c : Name) :
    g.turn a c = c ↔ g.next c (g.next c a) = a := by
  constructor
  · intro h
    have t := g.backward a c
    rwa [h] at t
  · intro h
    unfold turn
    exact (congrArg (g.owner (g.next c a)) h.symm).trans (g.unique c _)

theorem opposite (a : Label) (c : Name) :
    g.turn (g.next c a) (g.turn a c) = c := by
  unfold turn
  have t := g.backward a c
  unfold turn at t
  rw [t,g.unique]

theorem two (a : Label) (c d : Name) (x : g.turn a c = d)
    (y : g.turn a d = c) : g.turn (g.next c a) d = c ∧ g.turn (g.next d a) c = d := by
  have t := g.opposite a c
  have u := g.opposite a d
  rw [x] at t
  rw [y] at u
  exact ⟨t,u⟩

-- A shared reverse run, read in opposite directions at the two rows.
inductive Path (c d : Name) : Label → Label → Nat → Prop
  | nil (a) : Path c d a a 0
  | cons {a b n} (atA : g.turn a c = d)
      (tail : Path c d (g.next c a) b n) : Path c d a b (n+1)

theorem snoc {c d : Name} {a b : Label} {n : Nat}
    (p : g.Path c d a b n) (x : g.turn b c = d) :
    g.Path c d a (g.next c b) (n+1) := by
  induction p with
  | nil => exact .cons x (.nil _)
  | cons z _ ih => exact .cons z (ih x)

theorem reversePath {c d : Name} {a b : Label} {n : Nat}
    (p : g.Path c d a b n) : g.Path d c b a n := by
  induction p with
  | nil => exact .nil _
  | @cons a b n z _ ih =>
    have t := g.opposite a c
    have u := g.backward a c
    rw [z] at t u
    have v := g.snoc ih t
    rwa [u] at v

theorem tri {p : Label} {c d f : Name}
    (u : g.turn p f = c) (v : g.turn p c = d)
    (cycle : g.turn p (g.turn p (g.turn p c)) = c) : g.turn p d = f := by
  rw [v] at cycle
  exact g.uniqueTurn _ (cycle.trans u.symm)

-- On a spanning three-run row C the runs along p,q,r use D,E,F in turn.
-- At r the triangular turn sends F to E. The other labels are interiors
-- of one of the three arcs or endpoints p and q.
structure Fan (c d e f : Name) (p q r : Label) : Prop where
  cd : c≠d
  ce : c≠e
  cf : c≠f
  de : d≠e
  ef : e≠f
  df : d≠f
  left : g.turn p d = f
  right : g.turn q e = d
  top : g.turn r f = e
  coverRow : ∀ s, g.turn s d = c ∨ g.turn s c = e ∨
    g.turn s f = c ∨ s=p ∨ s=q ∨ s=r
  back : g.turn q d = c

theorem noThird {c d e f : Name} {p q r : Label}
    (a : g.Fan c d e f p q r) (s : Label)
    (u : g.turn s f = d) (v : g.turn s d = e) : False := by
  rcases a.coverRow s with h|h|h|h|h|h
  · exact a.ce (h.symm.trans v)
  · exact a.cd (g.uniqueTurn s (h.trans v.symm))
  · exact a.cd (h.symm.trans u)
  · subst s; exact a.ef (v.symm.trans a.left)
  · subst s; exact a.ce (a.back.symm.trans v)
  · subst s; exact a.de (u.symm.trans a.top)

theorem neighbourFour {c d e f : Name} {p q r : Label}
    (a : g.Fan c d e f p q r) (rest : List Name)
    (start : rest.head? = some f) (last : rest.getLast? = some e)
    (link : ∀ x y tail, rest = x::y::tail → ∃ s, g.turn s x = d ∧ g.turn s d = y) :
    4 ≤ 1+rest.length := by
  cases rest with
  | nil => simp at start
  | cons x l =>
    simp at start
    subst x
    cases l with
    | nil => simp at last; exact False.elim (a.ef last.symm)
    | cons y t =>
      cases t with
      | nil =>
        simp at last
        subst y
        obtain ⟨s,u,v⟩ := link f e [] rfl
        exact False.elim (g.noThird a s u v)
      | cons => simp; omega

-- A full two-run row has no unused label at which a D,F path can turn.
theorem digon {c d f : Name} {p q : Label} (cd : c≠d) (cf : c≠f)
    (coverRow : ∀ s, s=p ∨ s=q ∨ (g.turn s d = c ∧ g.turn s c = d) ∨ g.turn s f = c)
    (left : g.turn p d = f) :
    g.next d p = q := by
  have x := g.opposite p d
  rw [left] at x
  rcases coverRow (g.next d p) with t|t|t|t
  · exact False.elim (g.noLoop _ _ t)
  · exact t
  · exact False.elim (cf (g.uniqueTurn _ (t.2.trans x.symm)))
  · exact False.elim (cd (t.symm.trans x))

theorem notShort {c d f : Name} {p q : Label} (cd : c≠d) (df : d≠f)
    (arc : g.next d p = q) : g.next c p ≠ q ∧ g.next f p ≠ q := by
  have u := g.unique d p
  rw [arc] at u
  constructor
  · intro h; have t := g.unique c p; rw [h] at t; exact cd (t.symm.trans u)
  · intro h; have t := g.unique f p; rw [h] at t; exact df (u.symm.trans t)
end Arcs

theorem capacity {α : Type} {l : List α} (d : l.Nodup)
    [DecidableEq α] (s : List α) (cover : ∀ x ∈ l, x ∈ s) :
    l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp d
    have m := cover x (by simp)
    have z := ih hl (s.erase x) (by
      intro y t
      have ne : y≠x := by intro he; subst y; exact hx t
      exact (List.mem_erase_of_ne ne).mpr (cover y (by simp [t])))
    have h := List.length_erase_of_mem m
    have u : 0<s.length := by cases s <;> simp_all
    simp; omega

-- Three lists omit the common start and include the terminal labels.
theorem arms (p : Label) (x y z : List Label)
    (a : (p::(x++y)).Nodup) (b : (p::(y++z)).Nodup)
    (c : (p::(x++z)).Nodup) : x.length+y.length+z.length≤55 := by
  simp only [List.nodup_cons,List.mem_append,not_or] at a b c
  have m := List.pairwise_append.mp a.2
  have n := List.pairwise_append.mp b.2
  have k := List.pairwise_append.mp c.2
  have d : (p::(x++y++z)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [a.1.1,a.1.2,b.1.2],?_⟩
    refine List.pairwise_append.mpr ⟨a.2,n.2.1,?_⟩
    intro u hu
    rcases List.mem_append.mp hu with t|t
    · exact k.2.2 u t
    · exact n.2.2 u t
  have h := capacity d (List.finRange 56) (by intro i _; exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩)
  simp only [List.length_cons,List.length_append,List.length_finRange] at h
  omega

namespace First
-- A K corner has weight 2. Zero-weight neighbours sharing a long arm
-- must have sum at least 38. A pair of 18s costs four units.
structure Corner (x y : Nat) (w : Int) : Prop where
  cap : w≤2
  positive : 0<w → w=2 ∧ 18≤x ∧ x≤19 ∧ 18≤y ∧ y≤19 ∧ 37≤x+y
  zero : w=0 → x=18 ∨ x=19 ∨ y=18 ∨ y=19 → 38≤x+y
  pair : x=18 → y=18 → w≤-4

theorem triangle (x y z : Nat) (u v w : Int)
    (a : Corner x y u) (b : Corner y z v) (c : Corner z x w)
    (limit : -4<u → -4<v → -4<w → 0<u ∨ 0<v ∨ 0<w → x+y+z≤55) :
    u+v+w≤0 := by
  have := a.cap
  have := b.cap
  have := c.cap
  by_cases sm : u≤-4 ∨ v≤-4 ∨ w≤-4
  · omega
  by_cases pos : 0<u ∨ 0<v ∨ 0<w
  · have := limit (by omega) (by omega) (by omega) pos
    have := a.positive
    have := b.positive
    have := c.positive
    have := a.zero
    have := b.zero
    have := c.zero
    have := a.pair
    have := b.pair
    have := c.pair
    omega
  · omega

def w20 (x y : Nat) : Int :=
  if x=18 ∧ y=18 then -4 else if x+y=38 then 0 else -1

theorem green (x y z : Nat) (a : x≤19) (b : y≤19) (c : z≤19) (t : x+y+z=56) :
    Corner x y 2 := by constructor <;> omega

theorem amber (x y z : Nat) (a : x≤20) (b : y≤20) (c : z≤20)
    (t : x+y+z=56) (_hit : x=20 ∨ y=20 ∨ z=20) :
    Corner x y (w20 x y) ∧ -4 ≤ w20 x y+w20 y z+w20 z x := by
  unfold w20
  constructor
  · split <;> try split
    all_goals constructor <;> omega
  · repeat (first | omega | split)

theorem short (x y : Nat) (a : x≤17) (b : y≤17) :
    Corner x y 0 := by constructor <;> omega
theorem neutral (x y : Nat) (a : x=14 ∨ x=21) (b : y=14 ∨ y=21) :
    Corner x y 0 := by constructor <;> omega
theorem other (x y : Nat) : Corner x y (-4) := by constructor <;> omega
end First

namespace Second
theorem partialLengths (x y : Nat) (a : 2≤x) (b : 2≤y) (c : x+y=56) :
    x+1<56 ∧ y+1<56 := by omega

theorem triangle (u v w : Int)
    (a : 0<u → u≤2 ∧ v≤-1 ∧ w≤-1)
    (b : 0<v → v≤2 ∧ u≤-1 ∧ w≤-1)
    (c : 0<w → w≤2 ∧ u≤-1 ∧ v≤-1) : u+v+w≤0 := by omega

theorem redistribute (t b : Nat) (q : t+b=3) (dirty : 0<b) :
    6≤6*b := by omega
end Second

structure Track where
  k : Nat
  q : Nat
  h : Nat
  large : 3≤k
  noOne : q=0 ∨ 2≤q
  bound : ∀ j : Nat, 1≤j → q≤j → k≤j*h

def tot {α} (xs : List α) (f : α → Nat) := (xs.map f).sum
def K (xs : List Track) := tot xs Track.k
def Q (xs : List Track) := tot xs Track.q
def H (xs : List Track) := tot xs Track.h

theorem runLengths (xs : List Nat) (h : Nat) (bound : ∀ x ∈ xs, x≤h) :
    xs.sum≤xs.length*h := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have := bound x (by simp)
    have := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]; omega

theorem trackBound (xs : List Nat) (q h j : Nat) (pos : 1≤j) (le : q≤j)
    (form : (xs.length=1 ∧ q=0) ∨ xs.length=q)
    (bound : ∀ x ∈ xs, x≤h) : xs.sum≤j*h :=
  Nat.le_trans (runLengths xs h bound) (Nat.mul_le_mul_right h (by omega))

theorem aggregate (xs : List Track) (j : Nat) (pos : 1≤j) (le : Q xs≤j) :
    K xs ≤ j*H xs := by
  induction xs with
  | nil => simp [K,H,tot]
  | cons x l ih =>
    change x.q+Q l≤j at le
    have := x.bound j pos (by omega)
    have := ih (by omega)
    change x.k+K l≤j*(x.h+H l)
    rw [Nat.mul_add]; omega

theorem many (xs : List Track) : 3*xs.length≤K xs ∧ (Q xs=0 ∨ 2≤Q xs) := by
  induction xs with
  | nil => simp [K,Q,tot]
  | cons x l ih =>
    have := x.large
    have := x.noOne
    change 3*(l.length+1)≤x.k+K l ∧ (x.q+Q l=0 ∨ 2≤x.q+Q l)
    omega

theorem separated (xs : List Track) (n : 2≤xs.length) (full : K xs=56) :
    (Q xs=2 → 30≤H xs) ∧ (Q xs=3 → 21≤H xs) ∧ (Q xs=4 → 17≤H xs) := by
  cases xs with
  | nil => simp at n
  | cons x l =>
    have := x.noOne
    have := x.large
    have := many l
    have := x.bound 1 (by decide)
    have := x.bound 2 (by decide)
    have := x.bound 3 (by decide)
    have := x.bound 4 (by decide)
    have := aggregate l 1 (by decide)
    have := aggregate l 2 (by decide)
    have := aggregate l 3 (by decide)
    have := aggregate l 4 (by decide)
    change 2≤l.length+1 at n
    change x.k+K l=56 at full
    change (x.q+Q l=2 → 30≤x.h+H l) ∧ (x.q+Q l=3 → 21≤x.h+H l) ∧
      (x.q+Q l=4 → 17≤x.h+H l)
    omega

-- w and v are signed corner totals. The three favourable cases are
-- supplied by the two transfer rules, independently of the counts of labels.
structure Row where
  xs : List Track
  f : Nat
  size : K xs+2*f=56
  w : Int
  v : Int
  has14 : Prop
  isolate : Q xs=3 → has14 → 22≤H xs ∨ (f=1 ∧ 20≤H xs) ∨
    (H xs=21 ∧ 0≤w) ∨ 2≤f
  normalW : -4*(Q xs : Int)≤w
  normalV : -(Q xs : Int)≤v
  thirdV : Q xs=3 → 0≤v
  wholeTwo : f=0 → xs.length=1 → Q xs=2 → 4≤v
  wholeThree : f=0 → xs.length=1 → Q xs=3 →
    6≤v ∧ (H xs≤19 → 6≤w) ∧ (H xs≤20 → -4≤w)
  wholeFour : f=0 → xs.length=1 → Q xs=4 → H xs≤17 → 0≤w

theorem rowLines (r : Row) :
    398 ≤ 11*(H r.xs : Int)+61*Q r.xs+29*r.f+r.w ∧
    138 ≤ 3*(H r.xs : Int)+25*Q r.xs+9*r.f+r.v := by
  have := r.size
  have := r.normalW
  have := r.normalV
  have := r.thirdV
  have := (many r.xs).2
  have := aggregate r.xs 1 (by decide)
  have := aggregate r.xs 2 (by decide)
  have := aggregate r.xs 3 (by decide)
  have := aggregate r.xs 4 (by decide)
  have := aggregate r.xs 5 (by decide)
  have := aggregate r.xs 6 (by decide)
  have := aggregate r.xs 7 (by decide)
  by_cases dirty : 0<r.f
  · omega
  have clean : r.f=0 := by omega
  by_cases one : r.xs.length=1
  · have := r.wholeTwo clean one
    have := r.wholeThree clean one
    have := r.wholeFour clean one
    omega
  have two : 2≤r.xs.length := by
    have : r.xs.length≠0 := by
      intro h
      have t := r.size
      rw [List.length_eq_zero_iff.mp h] at t
      simp [K,tot,clean] at t
    omega
  have := separated r.xs two (by omega)
  omega

def signed {α} (xs : List α) (f : α → Int) := (xs.map f).sum
def hh (r : Row) := H r.xs
def qq (r : Row) := Q r.xs

theorem combined (xs : List Row) :
    398*(xs.length : Int) ≤ 11*(tot xs hh : Int)+61*tot xs qq+
      29*tot xs Row.f+signed xs Row.w ∧
    138*(xs.length : Int) ≤ 3*(tot xs hh : Int)+25*tot xs qq+
      9*tot xs Row.f+signed xs Row.v := by
  induction xs with
  | nil => simp [tot,signed]
  | cons x l ih =>
    have a := rowLines x
    simp only [tot,hh,qq,signed,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- A slot is one of the 56 labels, with its permutation of the 55 rows.
structure Slot where
  fixed : Nat
  pairs : Nat
  threes : Nat
  other : Nat
  size : fixed+2*pairs+3*threes+other=55
  long : other=0 ∨ 4≤other

def moves (s : Slot) := 3*s.threes+s.other

theorem oddBudget (s : Slot) : 15+2*s.other ≤ 5*moves s+15*s.fixed := by
  have := s.size
  have := s.long
  unfold moves
  omega

theorem slots (ys : List Slot) :
    15*ys.length+2*tot ys Slot.other ≤ 5*tot ys moves+15*tot ys Slot.fixed := by
  induction ys with
  | nil => simp [tot]
  | cons y l ih =>
    have := oddBudget y
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

structure Bill where
  w : Int
  v : Int
  other : Nat
  wCap : w≤2*(other : Int)
  vCap : v≤6*(other : Int)

def triangleBill (x y z : Nat) (u v w a b c : Int)
    (hu : First.Corner x y u) (hv : First.Corner y z v) (hw : First.Corner z x w)
    (limit : -4<u → -4<v → -4<w → 0<u ∨ 0<v ∨ 0<w → x+y+z≤55)
    (ha : 0<a → a≤2 ∧ b≤-1 ∧ c≤-1)
    (hb : 0<b → b≤2 ∧ a≤-1 ∧ c≤-1)
    (hc : 0<c → c≤2 ∧ a≤-1 ∧ b≤-1) : Bill :=
  ⟨u+v+w,a+b+c,0,by have := First.triangle x y z u v w hu hv hw limit; omega,
    by have := Second.triangle a b c ha hb hc; omega⟩

theorem billSum (bs : List Bill) :
    signed bs Bill.w ≤ 2*(tot bs Bill.other : Int) ∧
    signed bs Bill.v ≤ 6*(tot bs Bill.other : Int) := by
  induction bs with
  | nil => simp [signed,tot]
  | cons b l ih =>
    have := b.wCap
    have := b.vCap
    simp only [signed,tot,List.map_cons,List.sum_cons] at *
    omega

structure Table where
  rows : List Row
  labels : List Slot
  bills : List Bill
  names : rows.length=55
  population : labels.length=56
  transpositions : tot labels Slot.fixed = 2*tot rows Row.f
  turns : tot labels moves = tot rows qq
  others : tot bills Bill.other=tot labels Slot.other
  alignW : signed rows Row.w=signed bills Bill.w
  alignV : signed rows Row.v=signed bills Bill.v

def score (t : Table) := tot t.rows hh
def changes (t : Table) := tot t.rows qq
def closed (t : Table) := tot t.rows Row.f

theorem tableLines (t : Table) :
    22730 ≤ 11*score t+66*changes t+59*closed t ∧
    2067 ≤ score t+6*changes t+6*closed t ∧
    10110 ≤ 3*score t+40*changes t+99*closed t := by
  have a := combined t.rows
  have b := slots t.labels
  have c := billSum t.bills
  rw [t.names,t.alignW,t.alignV] at a
  rw [t.population,t.transpositions,t.turns] at b
  rw [t.others] at c
  unfold score changes closed
  omega

-- If the possible 14 lies in a changing run, c is the number of
-- labels on constant sides. Otherwise a constant side itself costs 14.
theorem exc14 (h f c x y : Nat) (one : f≤1)
    (size : 14+x+y+c+2*f=56) (_mass : c=0 ∨ 3≤c)
    (a : x+c≤h) (b : y+c≤h) :
    22≤h ∨ (f=1 ∧ 20≤h) ∨ (h=21 ∧ c=0 ∧ f=0 ∧ x=21 ∧ y=21) := by omega

theorem constant14 (h f : Nat) (one : f≤1) (size : 56+28 ≤ 3*h+2*f) :
    22≤h := by omega

theorem fourteenFour (x y z t : Nat) (a : x≤14) (b : y≤14) (c : z≤14)
    (d : t≤14) (sz : x+y+z+t=56) : x=14 ∧ y=14 ∧ z=14 ∧ t=14 := by omega

def tight (r : Row) :=
  (qq r=3 ∧ ¬r.has14) ∨ (qq r=4 ∧ r.f=0 ∧ r.xs.length=1 ∧ hh r=14)

def cost (r : Row) : Int := 11*(hh r : Int)+61*qq r+36*r.f+r.w

theorem classify (r : Row) (small : cost r ≤405) : tight r := by
  have l := (rowLines r).1
  unfold cost hh qq at small
  unfold tight hh qq
  have := r.size
  have := r.normalW
  have := r.isolate
  have := (many r.xs).2
  have := aggregate r.xs 1 (by decide)
  have := aggregate r.xs 2 (by decide)
  have := aggregate r.xs 3 (by decide)
  have := aggregate r.xs 4 (by decide)
  have := aggregate r.xs 5 (by decide)
  have := aggregate r.xs 6 (by decide)
  have := aggregate r.xs 7 (by decide)
  by_cases tr : Q r.xs=3
  · left
    refine ⟨tr,?_⟩
    intro hi
    have := r.isolate tr hi
    omega
  right
  by_cases dirty : 0<r.f
  · omega
  have clean : r.f=0 := by omega
  by_cases one : r.xs.length=1
  · have := r.wholeFour clean one
    omega
  have two : 2≤r.xs.length := by
    have : r.xs.length≠0 := by
      intro h
      have t := r.size
      rw [List.length_eq_zero_iff.mp h] at t
      simp [K,tot,clean] at t
    omega
  have := separated r.xs two (by omega)
  omega

theorem smallRows (rs : List Row) (s : signed rs cost≤398*(rs.length : Int)+7) :
    ∀ r ∈ rs, tight r := by
  induction rs with
  | nil => simp
  | cons r l ih =>
    have a : 398 ≤ cost r := by
      have := (rowLines r).1
      unfold cost hh qq; omega
    have minCost (xs : List Row) : 398*(xs.length : Int)≤signed xs cost := by
      induction xs with
      | nil => simp [signed]
      | cons y ys ind =>
        have : 398≤cost y := by have := (rowLines y).1; unfold cost hh qq; omega
        change 398*((ys.length+1 : Nat) : Int) ≤ cost y+signed ys cost
        omega
    have := minCost l
    change cost r+signed l cost ≤ 398*((l.length+1 : Nat) : Int)+7 at s
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · subst t; exact classify r (by omega)
    · exact ih (by omega) t h

theorem billCost (rs : List Row) :
    signed rs cost=11*(tot rs hh : Int)+61*tot rs qq+36*tot rs Row.f+signed rs Row.w := by
  induction rs with
  | nil => simp [signed,tot]
  | cons r l ih =>
    simp only [signed,tot,List.map_cons,List.sum_cons] at *
    simp only [cost] at *
    omega

def four (r : Row) : Nat := if qq r=4 then 1 else 0

theorem tightCount (rs : List Row) (a : ∀ r ∈ rs, tight r) :
    tot rs qq=3*rs.length+tot rs four ∧ 19*rs.length≤tot rs hh+5*tot rs four+6*tot rs Row.f := by
  induction rs with
  | nil => simp [tot]
  | cons r l ih =>
    have b := ih (fun t h => a t (by simp [h]))
    have v := a r (by simp)
    unfold tight at v
    have left : qq r=3 → 19≤hh r+6*r.f := by
      unfold qq hh
      have := r.size
      have := aggregate r.xs 3 (by decide)
      omega
    change qq r+tot l qq=3*(l.length+1)+(four r+tot l four) ∧
      19*(l.length+1)≤hh r+tot l hh+5*(four r+tot l four)+6*(r.f+tot l Row.f)
    unfold four at *
    split <;> omega

theorem parity (ys : List Slot) :
    tot ys moves + tot ys Slot.fixed + 2*tot ys Slot.pairs = 55*ys.length := by
  induction ys with
  | nil => simp [tot]
  | cons y l ih =>
    have := y.size
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,moves] at *
    omega

structure Block where
  n : Nat
  pairs : Nat
  m : Nat
  partition : 2*pairs+m=n
  cycles : m=0 ∨ 3≤m

theorem oddBlock (ys : List Block) (n k : Nat) (odd : n=2*k+1)
    (size : ∀ y ∈ ys, y.n=n) : 3*ys.length≤tot ys Block.m := by
  induction ys with
  | nil => simp [tot]
  | cons y l ih =>
    have := ih (fun b h => size b (by simp [h]))
    have := size y (by simp)
    have := y.partition
    have := y.cycles
    change 3*(l.length+1)≤y.m+tot l Block.m
    omega

-- The block data are the restrictions of the label permutations to
-- four-run rows when every row meets the tight classification.
structure Isolated (t : Table) : Prop where
  restriction : (∀ r ∈ t.rows, tight r) → ∃ ys : List Block,
    ys.length=56 ∧ (∀ y ∈ ys, y.n=tot t.rows four) ∧ tot ys Block.m=4*tot t.rows four

theorem improve (t : Table) (i : Isolated t) :
    2068 ≤ score t+6*changes t+6*closed t := by
  by_cases h : score t+6*changes t+6*closed t ≤2067
  · unfold score changes closed at h
    have b := slots t.labels
    have c := (billSum t.bills).1
    rw [t.population,t.transpositions,t.turns] at b
    rw [t.others,← t.alignW] at c
    have m := t.names
    have e := billCost t.rows
    have all := smallRows t.rows (by omega)
    have a := tightCount t.rows all
    have p := parity t.labels
    rw [t.population,t.transpositions,t.turns] at p
    have odd : ∃ k, tot t.rows four=2*k+1 := by
      exact ⟨tot t.rows four/2,by omega⟩
    obtain ⟨k,ok⟩ := odd
    obtain ⟨ys,y1,y2,y3⟩ := i.restriction all
    have := oddBlock ys _ k ok y2
    omega
  · omega

theorem allTables (ts : List Table) (iso : ∀ t ∈ ts, Isolated t) :
    22730*ts.length ≤ 11*tot ts score+66*tot ts changes+59*tot ts closed ∧
    2068*ts.length ≤ tot ts score+6*tot ts changes+6*tot ts closed ∧
    10110*ts.length ≤ 3*tot ts score+40*tot ts changes+99*tot ts closed := by
  induction ts with
  | nil => simp [tot]
  | cons t l ih =>
    have := tableLines t
    have := improve t (iso t (by simp))
    have ih := ih (fun t h => iso t (by simp [h]))
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Local and global incidence data. Each rooted triple enters three tables.
theorem rooted (ts : List Table) (iso : ∀ t ∈ ts, Isolated t) (h l f : Nat) (n : ts.length=1596)
    (hs : tot ts score=3*h) (ls : tot ts changes=l) (fs : tot ts closed=3*f) :
    1100176 ≤ h+2*l+6*f ∧ 16135560 ≤ 9*h+40*l+297*f := by
  have := allTables ts iso
  omega

theorem main (ts : List Table) (iso : ∀ t ∈ ts, Isolated t) (h l p : Nat) (n : ts.length=5187000)
    (hs : tot ts score=3*h) (ls : tot ts changes=l) (fs : tot ts closed=30*p) :
    3575572000 ≤ h+2*l+60*p ∧ 52440570000 ≤ 9*h+40*l+2970*p ∧
    117900510000 ≤ 33*h+66*l+1770*p := by
  have := allTables ts iso
  omega

theorem threshold (ts : List Table) (iso : ∀ t ∈ ts, Isolated t) (h l p : Nat) (n : ts.length=5187000)
    (hs : tot ts score=3*h) (ls : tot ts changes=l) (fs : tot ts closed=30*p)
    (test : h+2*l<3575572000 ∨ 9*h+40*l<52440570000) : 1≤p := by
  have := main ts iso h l p n hs ls fs
  omega

theorem edgeCase (ts : List Table) (iso : ∀ t ∈ ts, Isolated t) (h l : Nat) (n : ts.length=5187000)
    (hs : tot ts score=3*h) (ls : tot ts changes=l) (fs : tot ts closed=0)
    (small : l=871416000) : 1953770000≤h ∧ 1784328000+169442000≤h := by
  have := main ts iso h l 0 n hs ls fs
  omega

namespace Joint
-- q counts all changes on a side. A recipient of an 18-run
-- has h at least 18 even when its three sides belong to several laps.
theorem distinctNames (x y : Nat) (a : 18≤x) (b : 18≤y) :
    19 < x+y := by omega

theorem sideLoad (d : Nat) (cap : 18*d≤56) : d≤3 := by omega

theorem sideWide (xs : List Track) (size : K xs=56) (n : Q xs≤3) :
    19≤H xs ∧ (Q xs≤2 → 28≤H xs) := by
  have := aggregate xs 3 (by decide) n
  have := aggregate xs 2 (by decide)
  omega

theorem recipient (a b c h d : Nat)
    (load : 18≤h) (dpos : 1≤d) (dmax : d≤3)
    (count : 3*d≤a+b+c)
    (qual : (a≤2 ∨ b≤2 ∨ c≤2) → 28≤h)
    (low : (a≤3 ∨ b≤3 ∨ c≤3) → 19≤h)
    (small : 2≤a ∧ 2≤b ∧ 2≤c ∨ 56≤h)
    (arms : (3≤a ∧ 3≤b ∧ 3≤c → 9+d≤a+b+c) ∧
      (d=1 → 8≤a+b+c ∨ 56≤h) ∧ (d=2 → 10≤a+b+c ∨ 56≤h)) :
    39≤h+2*(a+b+c) ∧ 111+5*d≤3*(h+2*(a+b+c)) := by omega

theorem pressure (n r s bad d messages excess : Nat)
    (disjoint : r+s≤n) (sent : 9*r≤messages+3*bad)
    (capacity : messages≤3*d) (limited : d≤3*s)
    (weighted : 5*d≤3*excess) (others : n≤excess+r) :
    3*r≤3*s+bad ∧ 15*r≤3*excess+5*bad ∧ 15*n≤18*excess+5*bad ∧ 6*r≤3*n+bad := by omega

theorem extremal (r s bad excess : Nat) (clean : bad=0)
    (disjoint : r+s≤95095000) (a : 3*r≤3*s+bad)
    (b : 15*95095000≤18*excess+5*bad) :
    r≤47547500 ∧ 79245834≤excess := by omega
end Joint
end S903

#print axioms S903.Arcs.backward
#print axioms S903.Arcs.uniqueTurn
#print axioms S903.Arcs.fixed
#print axioms S903.Arcs.opposite
#print axioms S903.Arcs.two
#print axioms S903.Arcs.snoc
#print axioms S903.Arcs.reversePath
#print axioms S903.Arcs.tri
#print axioms S903.Arcs.noThird
#print axioms S903.Arcs.neighbourFour
#print axioms S903.Arcs.digon
#print axioms S903.Arcs.notShort
#print axioms S903.capacity
#print axioms S903.arms
#print axioms S903.First.triangle
#print axioms S903.First.green
#print axioms S903.First.amber
#print axioms S903.First.short
#print axioms S903.First.neutral
#print axioms S903.First.other
#print axioms S903.Second.partialLengths
#print axioms S903.Second.triangle
#print axioms S903.Second.redistribute
#print axioms S903.runLengths
#print axioms S903.trackBound
#print axioms S903.aggregate
#print axioms S903.many
#print axioms S903.separated
#print axioms S903.rowLines
#print axioms S903.combined
#print axioms S903.oddBudget
#print axioms S903.slots
#print axioms S903.billSum
#print axioms S903.tableLines
#print axioms S903.exc14
#print axioms S903.constant14
#print axioms S903.fourteenFour
#print axioms S903.classify
#print axioms S903.smallRows
#print axioms S903.billCost
#print axioms S903.tightCount
#print axioms S903.parity
#print axioms S903.oddBlock
#print axioms S903.improve
#print axioms S903.allTables
#print axioms S903.rooted
#print axioms S903.main
#print axioms S903.threshold
#print axioms S903.edgeCase
#print axioms S903.Joint.distinctNames
#print axioms S903.Joint.sideLoad
#print axioms S903.Joint.sideWide
#print axioms S903.Joint.recipient
#print axioms S903.Joint.pressure
#print axioms S903.Joint.extremal
