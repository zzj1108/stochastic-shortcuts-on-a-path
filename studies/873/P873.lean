import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace S873

namespace Small
-- Arcs on at most five symbols. The first and second masks record
-- the positive arcs and their transposes respectively.
abbrev Dig := Nat × Nat
def rev (a : Dig) : Dig := (a.2,a.1)
def mask (i j : Nat) := 1 <<< (5*i+j)
def arc (i j : Nat) : Dig := (mask i j, mask j i)
def unionD (a b : Dig) : Dig := (a.1 ||| b.1, a.2 ||| b.2)
def edges (w : List Nat) : Dig :=
  (w.zip (w.drop 1 ++ w.take 1)).foldr (fun t a => unionD (arc t.1 t.2) a) (0,0)
def pos (a : Dig) : Dig :=
  let t := a.1 &&& a.2
  (a.1 ^^^ t, a.2 ^^^ t)
def miss (a b : Dig) : Dig := rev (pos (unionD a b))
def disj (a b : Dig) := a.1 &&& b.1 == 0
def chars5 := [0,1,2,3,4]
def words (L : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => L.flatMap fun v => (words (L.erase v) k).map (v :: ·)
def pool : List Dig :=
  [(0,0)] ++ [3,4,5].flatMap fun k =>
    ((words chars5 k).filter fun w => (w.drop 1).all (w[0]! < ·)).map edges

def step (a : Dig) (i j : Nat) : Bool := (a.1 &&& mask i j) != 0
def path (a b : Dig) (i j : Nat) : Bool :=
  chars5.any fun k => step a i k && step b k j
def tri (a b c : Dig) : Bool := chars5.any fun i =>
  chars5.any fun j => step c i j && path a b i j
def quad (a b c d : Dig) : Bool := chars5.any fun i =>
  chars5.any fun j => path a b i j && path c d i j

-- Given the three maps a,b,c from row 0, try d from row 1 to row 2.
-- The two missing directed maps are forced by balance.
def survives (a b c d : Dig) : Bool :=
  let e := miss (rev a) d
  let f := miss (rev b) (rev d)
  disj d (rev a) && disj d b && disj e c && disj f c && disj e f &&
  pool.contains e && pool.contains f &&
  !(tri a d b || tri a e c || tri b f c || tri d f e) &&
  !(quad a d c (rev f) || quad a e b f || quad b (rev d) c (rev e))

def a3 := edges [0,1,2]
def a4 := edges [0,1,2,3]
def b3 := edges [1,0,3]
def b4 := edges [1,0,3,4]
def b4' := edges [1,0,4,2]
def c4 := edges [0,2,1,3]
def c5 := edges [0,2,1,4,3]
def c4' := edges [0,3,2,4]
def anchors := [(a3,b3,c4),(a3,b4,c5),(a4,b4',c4')]
def swap34 (u : Nat) := if u=3 then 4 else if u=4 then 3 else u
def cardD (a : Dig) : Nat := (chars5.map fun i => (chars5.filter (step a i)).length).sum
def forms (w : List Nat) :=
  let a := edges w
  ([1,2,3].flatMap fun k =>
    (words [2,3,4] k).filterMap fun v =>
      let z := [1,0]++v
      let b := edges z
      let c := miss a b
      if w.length ≤ z.length && disj a b && z.length ≤ cardD c &&
         pool.contains c then some (a,b,c) else none)
def normal (T : Dig × Dig × Dig) : Bool :=
  let z := T.1
  let v := T.2.1
  let v' := if z==a3 then
    if v == edges [1,0,4] then b3 else if v == edges [1,0,4,3] then b4 else v
    else if z==a4 && v==b4 then b4' else v
  anchors.contains (z,v',miss z v')
theorem anchorsChecked :
    (forms [0,1,2] ++ forms [0,1,2,3]).all normal = true := by decide +kernel

theorem poolSize : pool.length = 75 := by decide +kernel
theorem first : pool.filter (survives a3 b3 c4) = [a4] := by decide +kernel
theorem second : pool.filter (survives a3 b4 c5) = [] := by decide +kernel
theorem third : pool.filter (survives a4 b4' c4') = [] := by decide +kernel
theorem unique {a b c d : Dig} (star : (a,b,c) ∈ anchors)
    (cycle : d ∈ pool) (ok : survives a b c d = true) :
    a=a3 ∧ b=b3 ∧ c=c4 ∧ d=a4 := by
  have h := List.mem_filter.mpr ⟨cycle,ok⟩
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at star
  rcases star with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [first] at h
    exact ⟨rfl,rfl,rfl,by simpa using h⟩
  · rw [second] at h;contradiction
  · rw [third] at h;contradiction
end Small


-- Incidence geometry. The type of rows and the type of columns are independent.
structure Plane (V R C : Type) where
  A : V → V → Prop
  sym : ∀ {x y}, A x y → A y x
  tri : ∀ {x y z}, A x y → A x z → ¬ A y z
  uniq : ∀ {x y u v}, x≠y → A x u → A y u → A x v → A y v → u=v
  row : R → V
  col : C → V
  p : R → C → V
  pr : ∀ r c, A (p r c) (row r)
  pc : ∀ r c, A (p r c) (col c)
  diff : ∀ r c s, p r c ≠ row s
  inj : ∀ {r c s d}, p r c = p s d → r=s ∧ c=d

namespace Plane
variable {R C V : Type} (G : Plane V R C)
def joint (x y : V) (s : R) := ∃ t, G.A x t ∧ G.A y t ∧ G.A t (G.row s)
theorem exchange {x y : V} {s : R} (w : G.joint x y s) : G.joint y x s := by
  obtain ⟨t,a,b,d⟩ := w
  exact ⟨t,b,a,d⟩
theorem forced {x y : V} {s : R} {d : C}
    (w : G.joint x y s) (n : x≠G.row s) (a : G.A x (G.p s d)) : G.A y (G.p s d) := by
  obtain ⟨t,h,k,l⟩ := w
  have e := G.uniq n h (G.sym l) a (G.sym (G.pr s d))
  exact e ▸ k

theorem columnBlock {r u s : R} {c d : C}
    (a : G.A (G.p r c) (G.p s d)) : ¬G.joint (G.p r c) (G.p u d) s := by
  intro w
  exact G.tri (G.sym (G.pc u d)) (G.sym (G.pc s d)) (G.forced w (G.diff _ _ _) a)

theorem viaThird {r u s v z : R} {c d : C}
    (a : G.A (G.p r c) (G.p s d)) (b : G.A (G.p u d) (G.p v c))
    (w : G.joint (G.p r c) (G.p u d) z) : z ≠ s ∧ z ≠ v := by
  constructor
  · rintro rfl; exact G.columnBlock a w
  · rintro rfl; exact G.columnBlock b (G.exchange w)

theorem pathBlock {i j k l : R} {a b c d : C}
    (h : G.A (G.p i a) (G.p j b)) (f : G.A (G.p j b) (G.p k c))
    (g : G.A (G.p k c) (G.p l d)) :
    ¬G.joint (G.p i a) (G.p l d) j ∧ ¬G.joint (G.p i a) (G.p l d) k := by
  constructor
  · intro w
    exact G.tri (G.sym f) g (G.sym (G.forced w (G.diff _ _ _) h))
  · intro w
    exact G.tri h (G.forced (G.exchange w) (G.diff _ _ _) (G.sym g)) f

-- For the surviving four-row table, a maps 2 to 0 to 1.
-- Its second-step replacement must be in row 2 or row 3.
theorem blockedTable (P : Plane V (Fin 4) (Fin 5))
    {a b c d : Small.Dig} (star : (a,b,c) ∈ Small.anchors)
    (pool : d ∈ Small.pool) (surv : Small.survives a b c d = true)
    (edge03 : ∀ i j : Fin 5, Small.step c i.val j.val = true →
      P.A (P.p 0 i) (P.p 3 j))
    (edge12 : ∀ i j : Fin 5, Small.step d i.val j.val = true →
      P.A (P.p 1 i) (P.p 2 j))
    (alt : ∀ i j k : Fin 5, Small.step a i.val j.val = true →
      Small.step a j.val k.val = true →
      ∃ r : Fin 4, r≠0 ∧ r≠1 ∧ P.joint (P.p 0 i) (P.p 1 k) r) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Small.unique star pool surv
  obtain ⟨r,n,m,w⟩ := alt 2 0 1 (by decide) (by decide)
  obtain ⟨h,k⟩ := P.viaThird (edge03 2 1 (by decide)) (edge12 1 2 (by decide)) w
  omega

theorem fiveByThree (P : Plane V (Fin 5) (Fin 3))
    (i : Fin 5) (j : Fin 3)
    (a : P.A (P.p i j) (P.p (i+4) (j+2)))
    (b : P.A (P.p (i+1) (j+2)) (P.p (i+2) j))
    {r : Fin 5} (n : r≠i) (m : r≠i+1)
    (w : P.joint (P.p i j) (P.p (i+1) (j+2)) r) : r=i+3 := by
  have k := P.viaThird a b w
  exact (by decide +kernel : ∀ i r : Fin 5, r≠i → r≠i+1 →
    r≠i+4 ∧ r≠i+2 → r=i+3) i r n m k

theorem centresDistinct (P : Plane V (Fin 5) (Fin 3))
    (t : Fin 5 → Fin 3 → V)
    (adj : ∀ i j, P.A (t i j) (P.p i j))
    (outside : ∀ i j s, t i j≠P.row s)
    (parent : ∀ i j, P.A (t i j) (P.row (i+3)))
    (i j k l) (h : t i j=t k l)
    (sameParent : ∀ v w u, (∃ r s, t r s=u) → P.A u (P.row v) → P.A u (P.row w) → v=w) :
    i=k ∧ j=l := by
  have a := parent i j
  rw [h] at a
  have p := sameParent _ _ _ ⟨k,l,rfl⟩ a (parent k l)
  have e := (by decide +kernel : ∀ x y : Fin 5, x+3=y+3 → x=y) i k p
  subst k
  have b := adj i j
  rw [h] at b
  exact P.inj (P.uniq (outside i l i) b (P.sym (P.pr i j)) (adj i l) (P.sym (P.pr i l)))
end Plane


namespace Ledger
-- Entries are multiplicities at occupied cells. Empty rows are omitted.
abbrev Row := List Nat
def oddCount : Row → Nat
  | [] => 0
  | d::r => d%2 + oddCount r
def hot (r : Row) : Prop := r=[3,3,3,3]
def Good (r : Row) : Prop :=
  3≤r.length ∧ (∀ d ∈ r, 2≤d ∧ d<r.length) ∧ 2 ∣ r.sum
theorem oddBound (r : Row) (a : ∀ d ∈ r, 2≤d) :
    3*oddCount r ≤ r.sum ∧ 2*oddCount r+r.length ≤ r.sum ∧
    (2*oddCount r+r.length=r.sum → ∀ d ∈ r, d=3) := by
  induction r with
  | nil => simp [oddCount]
  | cons x r ih =>
    have b := a x (by simp)
    have c := ih (fun d h => a d (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.sum_cons,oddCount]
    refine ⟨by omega, by omega, ?_⟩
    intro e d m
    rcases List.mem_cons.mp m with rfl|v
    · omega
    · exact c.2.2 (by omega) d v
theorem tinyHelper (r : Row) (b : ∀ d ∈ r, 2≤d ∧ d<3) :
    oddCount r=0 ∧ r.sum=2*r.length := by
  induction r with
  | nil => simp [oddCount]
  | cons x r ih =>
    have a := b x (by simp)
    have f := ih (fun d h => b d (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.sum_cons,oddCount]
    omega
theorem gap (r : Row) (g : Good r) :
    3*oddCount r≤r.sum ∧ 2*oddCount r+4≤r.sum ∧
    (2*oddCount r+6≤r.sum ∨ hot r) := by
  obtain ⟨a,b,c⟩ := g
  have k := oddBound r (fun d h => (b d h).1)
  by_cases d : r.length=3
  · rw [d] at b
    have h := tinyHelper r b
    exact ⟨k.1,by omega,.inl (by omega)⟩
  refine ⟨k.1,by omega,?_⟩
  by_cases e : 2*oddCount r+6≤r.sum
  · exact .inl e
  have l : r.length=4 := by omega
  have u := k.2.2 (by omega)
  right
  match r with
  | [x,y,z,w] =>
    have hx := u x (by simp)
    have hy := u y (by simp)
    have hz := u z (by simp)
    have hw := u w (by simp)
    simp [hot,hx,hy,hz,hw]
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l

def mass (r : List Row) := (r.map List.sum).sum
def odds (r : List Row) := (r.map oddCount).sum
def hotN (r : List Row) := (r.filter (· == [3,3,3,3])).length

theorem rowSum (r : List Row) (g : ∀ z ∈ r, Good z) :
    3*odds r≤mass r ∧ 2*odds r+6*r.length ≤ mass r+2*hotN r ∧ hotN r≤r.length := by
  induction r with
  | nil => simp [odds,mass,hotN]
  | cons x r ih =>
    have hx := gap x (g x (by simp))
    have v := ih (fun z h => g z (List.mem_cons_of_mem _ h))
    by_cases h : hot x
    · unfold hot at h
      subst x
      simp only [odds,mass,hotN,List.filter_cons,List.map_cons,List.sum_cons,
        List.length_cons,beq_self_eq_true,if_true,List.sum_nil] at v hx ⊢
      omega
    · have hx6 := hx.2.2.resolve_right h
      have k : (x==[3,3,3,3])=false := by simpa using (show x≠[3,3,3,3] from h)
      simp only [odds,mass,hotN,List.filter_cons,List.map_cons,List.sum_cons,
        List.length_cons,k,Bool.false_eq_true,if_false] at v ⊢
      omega

-- The hypotheses small and fourOfFive are the two projections of the
-- disjoint-triangle argument in the text. For the short side use a transpose.
structure Block where
  rows : List Row
  w : Nat
  total : mass rows=2*w
  good : ∀ z ∈ rows, Good z
  lower : 12≤w
  tiny : rows.length≤3 → odds rows=0
  small : rows.length=4 → hotN rows=0
  fourOfFive : rows.length=5 → 4≤hotN rows → w=30

theorem tax (p : Block) : 120 + 9 * odds p.rows ≤ 10*p.w := by
  have m := rowSum p.rows p.good
  have a := p.lower
  have b := p.total
  have c := p.tiny
  have d := p.small
  have e := p.fourOfFive
  omega

theorem budget (B : List Block) :
    120*B.length + 9*(B.map (fun p => odds p.rows)).sum ≤ 10*(B.map Block.w).sum := by
  induction B with
  | nil => simp
  | cons h t ih =>
    have a := tax h
    simp only [List.length_cons,List.sum_cons,List.map_cons]
    omega

theorem parity (L : List Nat) (p : Nat) (balance : L.sum+p=55) :
    1 ≤ oddCount L + p := by
  have h : L.sum%2=oddCount L%2 := by
    clear balance
    induction L with
    | nil => rfl
    | cons x r ih =>
      simp only [List.sum_cons,oddCount]
      omega
  omega
theorem countAtEdge (B : List Block) (p : Nat)
    (s : (B.map Block.w).sum+2*p=86240)
    (o : 3136 ≤ (B.map (fun z => odds z.rows)).sum+4*p) :
    120*(B.length+p) ≤ 834176+136*p := by
  have k := budget B
  omega
theorem crowded (B : List Block) (p : Nat)
    (s : (B.map Block.w).sum+2*p=86240)
    (o : 3136 ≤ (B.map (fun z => odds z.rows)).sum+4*p)
    (many : 6952 ≤ B.length+p) : 1≤p := by
  have k := countAtEdge B p s o
  omega
end Ledger


-- One and the same list of unoriented grid edges, grouped in three ways.
-- A row orbit and a column orbit each contribute as many edges as steps.
namespace Incidence
variable {E : Type}
def orbitMass (s : List (List E)) := (s.map List.length).sum
theorem flattenLength (s : List (List E)) :
    s.flatten.length=orbitMass s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [orbitMass] at ih ⊢
theorem endpointBalance (rowTracks colTracks : List (List E))
    (same : List.Perm rowTracks.flatten colTracks.flatten) :
    orbitMass rowTracks = orbitMass colTracks := by
  rw [←flattenLength,←flattenLength]
  exact same.length_eq
theorem partition (rows : List (List E)) (whole : List E)
    (same : List.Perm rows.flatten whole) : orbitMass rows=whole.length := by
  rw [←flattenLength]
  exact same.length_eq

open Ledger
theorem glue (x y : Row) :
    oddCount (x++y)=oddCount x+oddCount y := by
  induction x with
  | nil => simp [oddCount]
  | cons t x ih => simp [oddCount,ih,Nat.add_assoc]

theorem reorder (x y : Row) (h : List.Perm x y) :
    oddCount x=oddCount y ∧ x.sum=y.sum := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons z _ ih => simp [oddCount,ih.1,ih.2]
  | swap z t _ => simp only [oddCount,List.sum_cons];omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

theorem joinS (x y : Row) : (x++y).sum=x.sum+y.sum := by
  induction x with
  | nil => simp
  | cons t x ih => simp [ih,Nat.add_assoc]
theorem oneBlock (r : List Row) :
    oddCount r.flatten = odds r ∧ r.flatten.sum=mass r := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x r h => simp [glue,joinS,odds,mass] at h ⊢ <;> omega

def entries (B : List Block) := B.flatMap fun p => p.rows.flatten
theorem totals (B : List Block) :
    oddCount (entries B)=(B.map (fun z => odds z.rows)).sum ∧
    (entries B).sum=2*(B.map Block.w).sum := by
  induction B with
  | nil => exact ⟨rfl,rfl⟩
  | cons x r ih =>
    have e : entries (x::r)=x.rows.flatten ++ entries r := by simp [entries]
    rw [e,glue,(oneBlock x.rows).1,ih.1,joinS,(oneBlock x.rows).2,x.total,ih.2]
    simp [Nat.mul_add]

-- Group the very same positive multiplicities by pentagon instead of
-- component. Pair (l,t) records open multiplicities and fixed labels.
abbrev Col := Row × Nat
def fixed (C : List Col) := (C.map Prod.snd).sum
def readCols (C : List Col) := C.flatMap Prod.fst
theorem colTotals (C : List Col) (h : ∀ c ∈ C, c.1.sum + c.2 = 55) :
    C.length≤oddCount (readCols C)+fixed C ∧
    (readCols C).sum+fixed C=55*C.length := by
  induction C with
  | nil => simp [readCols,oddCount,fixed]
  | cons c t ih =>
    have a := h c (by simp)
    have b := parity c.1 c.2 a
    have g := ih (fun r p => h r (List.mem_cons_of_mem _ p))
    have e : readCols (c::t)=c.1++readCols t := by simp [readCols]
    have l : fixed (c::t)=c.2+fixed t := by simp [fixed]
    rw [e,l,glue,joinS,List.length_cons]
    omega

theorem edgeCapacity (B : List Block) (C : List Col) (p : Nat)
    (num : C.length=3136) (labels : ∀ c ∈ C, c.1.sum+c.2=55)
    (copies : fixed C=4*p) (allocate : List.Perm (entries B) (readCols C)) :
    120*(B.length+p)≤834176+136*p ∧ (6952≤B.length+p → 0<p) := by
  have a := totals B
  have b := reorder _ _ allocate
  have c := colTotals C labels
  have d := countAtEdge B p (by omega) (by omega)
  exact ⟨d,by omega⟩
end Incidence


-- m,n count branches seen with the opposite endpoint. rowLen = 3 when
-- a triangle is the smaller cyclic factor.
theorem perimeter (m n w : Nat) (a : 3≤m) (b : m≤n) (c : 3*n≤w)
    (cyclic : n≤5 → m≤4 → w=m*n ∨ 20≤w)
    (short : n=m → m≤4 → 20≤w)
    (five : n=5 → m=5 → 18≤w) :
    (w=12 ∧ m=3 ∧ n=4) ∨ (w=15 ∧ m=3 ∧ n=5) ∨ 18≤w := by
  by_cases z : 18≤w
  · exact .inr (.inr z)
  have u : n≤5 := by omega
  have v : m≤4 := by omega
  have t := (cyclic u v).resolve_right (by omega)
  rcases (show m=3 ∨ m=4 by omega) with rfl|rfl <;> omega

theorem charge (L H R M N : Nat)
    (heavy : 20*H≤M) (other : 18*R≤N) (load : 30*L≤2*M) :
    120*(L+H+R)≤7*(15*L+M+N) := by omega
theorem recipients (d q : Nat) (high : 7≤d) (cap : q+1≤d) :
    q+8 ≤ 2*d := by omega

-- The shell has 20 noncentral vertices of degree at least seven.
-- Of the 24 new centres, l have degree four. They send two incidences
-- apiece to the supplementary vertices. z is the total excess there.
theorem shellCase (s l z e w n : Nat)
    (size : 53≤s) (extra : 2*l≤2*z)
    (degree : 4*s+60+24+z ≤ 2*e + l)
    (floorW : 12*e ≤ w) (scale : w=3*n) (ten : 10 ∣ n) : 600≤n := by omega

-- a,b count vertices of degree 5 and of higher degree. In the first
-- branch a degree 5--6 edge has forced 40 support vertices.
theorem spread (a b e : Nat)
    (hi : 5*a+6*b ≤ 2*e) (ind : 5*a≤e)
    (size : 36≤a+b)
    (flow : a+b<40 → 5*a ≤ 7*(2*e-5*a-6*b)) :
    105≤e := by omega

theorem ordinaryCase (e w n : Nat)
    (edges : 105≤e) (bound : 120*e≤7*w) (scale : w=3*n) :
    600≤n := by omega
theorem threshold (components copies : Nat) (s : copies≤components)
    (bound : 600*(components-copies)+10*copies ≤ 2662660000) :
    600*components ≤ 2662660000+590*copies := by omega
theorem positive (components copies : Nat) (s : copies≤components)
    (bound : 600*(components-copies)+10*copies ≤ 2662660000)
    (many : 4437767 ≤ components) : 1≤copies := by omega

-- Aggregate the excess over the local capacity with no cancellation.
def excess (n : Nat) := 120*n-834176
theorem totalExcess (t : List (Nat × Nat))
    (h : ∀ z ∈ t, 120*z.1≤834176+136*z.2) :
    (t.map (fun z => excess z.1)).sum ≤ 136*(t.map Prod.snd).sum := by
  induction t with
  | nil => simp
  | cons u t ih =>
    have a := h u (by simp)
    have b := ih (fun x p => h x (List.mem_cons_of_mem _ p))
    simp only [List.map_cons,List.sum_cons,excess] at b ⊢
    omega
theorem copyLower (t : List (Nat × Nat)) (p : Nat)
    (h : ∀ z ∈ t, 120*z.1≤834176+136*z.2)
    (cnt : (t.map Prod.snd).sum=15*p) :
    (t.map (fun z => excess z.1)).sum ≤ 2040*p := by
  have v := totalExcess t h
  omega

end S873

#print axioms S873.Small.anchorsChecked
#print axioms S873.Small.poolSize
#print axioms S873.Small.first
#print axioms S873.Small.second
#print axioms S873.Small.third
#print axioms S873.Small.unique
#print axioms S873.Plane.exchange
#print axioms S873.Plane.forced
#print axioms S873.Plane.columnBlock
#print axioms S873.Plane.viaThird
#print axioms S873.Plane.pathBlock
#print axioms S873.Plane.blockedTable
#print axioms S873.Plane.fiveByThree
#print axioms S873.Plane.centresDistinct
#print axioms S873.Ledger.oddBound
#print axioms S873.Ledger.tinyHelper
#print axioms S873.Ledger.gap
#print axioms S873.Ledger.rowSum
#print axioms S873.Ledger.tax
#print axioms S873.Ledger.budget
#print axioms S873.Ledger.parity
#print axioms S873.Ledger.countAtEdge
#print axioms S873.Ledger.crowded
#print axioms S873.Incidence.flattenLength
#print axioms S873.Incidence.endpointBalance
#print axioms S873.Incidence.partition
#print axioms S873.Incidence.glue
#print axioms S873.Incidence.reorder
#print axioms S873.Incidence.joinS
#print axioms S873.Incidence.oneBlock
#print axioms S873.Incidence.totals
#print axioms S873.Incidence.colTotals
#print axioms S873.Incidence.edgeCapacity
#print axioms S873.perimeter
#print axioms S873.charge
#print axioms S873.recipients
#print axioms S873.shellCase
#print axioms S873.spread
#print axioms S873.ordinaryCase
#print axioms S873.threshold
#print axioms S873.positive
#print axioms S873.totalExcess
#print axioms S873.copyLower
