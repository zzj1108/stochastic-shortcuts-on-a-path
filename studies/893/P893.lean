import Std
set_option maxHeartbeats 160000000
set_option maxRecDepth 50000
namespace S893

abbrev Kind := Fin 6
abbrev Cut := Fin 2
structure Limit where
  r : Nat
  rate : Nat
  gain : Nat
structure Price where
  w : Nat
  cross : Nat
  p : Nat
  r : Nat
  q : Nat
  s : Nat
  x : Nat
  y : Nat
  z : Nat
  T : Nat

def param (t : Cut) : Limit := match t.val with
  | 0 => ⟨3, 917780, 110897⟩
  | _ => ⟨8, 714964, 251684⟩

def entry (t : Cut) (i : Kind) (peel : Bool) : Price := match t.val with
  | 0 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨0, 299265, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 207003, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨0, 253246, 0, 18059, 0, 61501, 167807, 0, 0, 0⟩
    | 3 => ⟨0, 240393, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨0, 280423, 29773, 32280, 0, 60236, 143655, 0, 0, 0⟩
    | 5 => ⟨0, 302392, 87054, 87054, 0, 0, 23332, 0, 0, 0⟩
    | 6 => ⟨423347, 173849, 0, 174983, 0, 123150, 0, 0, 0, 1986920⟩
    | 7 => ⟨156616, 0, 25740, 40615, 0, 218037, 685780, 0, 0, 1531120⟩
    | 8 => ⟨171994, 0, 95765, 85998, 0, 0, 279706, 223021, 0, 1814358⟩
    | 9 => ⟨184419, 0, 149633, 149633, 0, 0, 0, 0, 0, 1832540⟩
    | 10 => ⟨176937, 36985, 159653, 119740, 16946, 0, 59305, 0, 0, 2036272⟩
    | _ => ⟨226163, 149934, 152782, 152782, 0, 0, 127445, 127445, 127445, 2713965⟩
  | _ => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨0, 212467, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 147289, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨0, 176176, 225680, 30693, 0, 0, 19329, 0, 0, 0⟩
    | 3 => ⟨0, 226939, 18484, 18484, 0, 0, 398731, 0, 0, 0⟩
    | 4 => ⟨0, 207551, 13984, 22955, 0, 46852, 154493, 0, 0, 0⟩
    | 5 => ⟨0, 226939, 73088, 73088, 0, 0, 34141, 0, 0, 0⟩
    | 6 => ⟨284808, 122147, 0, 114354, 0, 105909, 0, 0, 0, 1363646⟩
    | 7 => ⟨115461, 0, 19844, 38277, 0, 135915, 387314, 0, 0, 1134397⟩
    | 8 => ⟨115937, 475, 56660, 56660, 0, 2619, 158080, 12703, 0, 1364492⟩
    | 9 => ⟨117622, 2160, 107315, 107315, 0, 0, 0, 0, 0, 1180469⟩
    | 10 => ⟨136788, 22976, 117723, 88292, 0, 0, 35480, 0, 0, 1595871⟩
    | _ => ⟨168137, 109278, 112035, 112035, 0, 0, 77895, 77895, 77895, 2017647⟩


def a (i : Kind) : Nat := if i.val=0 then 3 else if i.val≤2 then 4 else if i.val≤4 then 5 else 6
def b (i : Kind) : Nat := if i.val=0 ∨ i.val=1 ∨ i.val=3 then 5 else 6
def area (i : Kind) := a i * b i
def density (i : Kind) := if i.val=0 then 3 else 2

structure Marg where
  a : Nat
  b : Nat
  c : Nat
def margins (n h : Nat) : List Marg := match n, h with
  | 3, 1 => [⟨0, 0, 0⟩]
  | 3, 2 => [⟨1, 0, 0⟩]
  | 3, 3 => [⟨3, 0, 0⟩]
  | 4, 1 => [⟨0, 0, 0⟩]
  | 4, 2 => [⟨0, 1, 0⟩, ⟨1, 0, 0⟩]
  | 4, 3 => [⟨2, 1, 0⟩]
  | 4, 4 => [⟨4, 2, 0⟩]
  | 5, 1 => [⟨0, 0, 0⟩]
  | 5, 2 => [⟨0, 1, 0⟩, ⟨1, 0, 0⟩]
  | 5, 3 => [⟨1, 2, 0⟩, ⟨2, 1, 0⟩]
  | 5, 4 => [⟨3, 3, 0⟩]
  | 5, 5 => [⟨5, 5, 0⟩]
  | 6, 1 => [⟨0, 0, 0⟩]
  | 6, 2 => [⟨0, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩]
  | 6, 3 => [⟨0, 3, 0⟩, ⟨1, 1, 1⟩, ⟨2, 1, 0⟩]
  | 6, 4 => [⟨2, 2, 2⟩, ⟨2, 3, 1⟩, ⟨3, 2, 1⟩]
  | 6, 5 => [⟨4, 4, 2⟩]
  | 6, 6 => [⟨6, 6, 3⟩]
  | _, _ => []


-- A step contributes at target distances two and three.
structure Side where
  e : Nat
  f : Nat
  g : Nat
  j : Nat

def side (n x y z w : Nat) : Side :=
  if n=3 then ⟨x,y,x,y⟩ else if n=4 then ⟨x,y,2*z,2*w⟩ else ⟨x,y,z,w⟩

structure Axis where
  h : Nat
  same : Bool
  fst : Side
  snd : Side

-- Distance contingency matrix. Its top left entry vanishes.
def axes (n m h : Nat) : List Axis :=
    (margins n h).flatMap fun u => (margins m h).flatMap fun v =>
    (List.range (u.a+1)).flatMap fun x => (List.range (v.a+1)).flatMap fun y =>
    (List.range (u.b+1)).filterMap fun z =>
      if y+z ≤ u.b && x+z ≤ v.b && v.a-y+(v.b-x-z) ≤ u.c then
        some ⟨h,n==h && m==h,side n x (u.a-x) z (u.b-y-z),
          side m y (v.a-y) z (v.b-x-z)⟩
      else none

structure Tag where
  i : Kind
  peel : Bool

def price (t : Cut) (u : Tag) := entry t u.i u.peel
def first (i : Kind) (f : Bool) := if f then b i else a i
def second (i : Kind) (f : Bool) := if f then a i else b i
def bill (p : Price) (h k : Nat) (r c : Bool) (u v : Side) :=
  2*(p.p*k*(u.e+u.f)+p.r*h*(v.e+v.f)) +
  h*k*((if r then p.q else 0)+(if c then p.s else 0)) +
  p.x*(u.e*v.e+u.g*v.g) + p.y*(u.e*v.f+u.g*v.j) + p.z*(u.f*v.e+u.j*v.g)

def charge (t : Cut) (u v : Tag) (f : Bool) (r c : Axis) :=
  bill (price t u) r.h c.h r.same c.same r.snd c.snd +
  (if f then bill (price t v) c.h r.h c.same r.same c.fst r.fst
   else bill (price t v) r.h c.h r.same c.same r.fst c.fst)
def value (t : Cut) (u v : Tag) (r c : Axis) :=
  ((if u.peel==v.peel then (price t u).w else (price t u).cross)+(if u.peel==v.peel then (price t v).w else (price t v).cross))*r.h*c.h
def pay (p q : Nat) (u v : Bool) :=
  if u then (if v then min p q else p) else if v then q else p+q
def credit (t : Cut) (u v : Tag) (r c : Axis) :=
  if r.same || c.same then 0 else pay (price t u).T (price t v).T u.peel v.peel


def inside (n h : Nat) := 2*h-n
def ok (n m h : Nat) : Bool :=
  h≤n && h≤m && 2*(inside n h+inside m h)≤h*(h-1)
def small (n h : Nat) : Side := ⟨inside n h,0,0,0⟩
def baseAxis (n m h : Nat) : Axis := ⟨h,n==h && m==h,small n h,small m h⟩
def passes (t : Cut) (u v : Tag) (f : Bool) (r c : Axis) :=
  decide (value t u v r c ≤ charge t u v f r c + credit t u v r c)
def lite (p : Price) : Price := {p with x:=0,y:=0,z:=0}
def plain (t : Cut) (u v : Tag) (f : Bool) (r c : Axis) :=
  bill (lite (price t u)) r.h c.h r.same c.same r.snd c.snd +
  (if f then bill (lite (price t v)) c.h r.h c.same r.same c.fst r.fst
   else bill (lite (price t v)) r.h c.h r.same c.same r.fst c.fst)
def basic (t : Cut) (u v : Tag) (f : Bool) (r c : Axis) :=
  decide (value t u v r c ≤ plain t u v f r c + credit t u v r c)
def verify (t : Cut) (i j : Kind) (f s w : Bool) (h k : Nat) : Bool :=
  let u : Tag := ⟨i,s⟩
  let v : Tag := ⟨j,w⟩
  let n := first j f
  let m := second j f
  !(ok (a i) n h && ok (b i) m k) ||
    basic t u v f (baseAxis (a i) n h) (baseAxis (b i) m k) ||
    (axes (a i) n h).all fun r => (axes (b i) m k).all fun c => passes t u v f r c

def testPair (t : Cut) (i j : Kind) :=
  i.val > j.val || ([false,true].all fun f =>
   ([false,true].all fun s => ([false,true].all fun w =>
     ([1,2,3,4,5,6].all fun h => [1,2,3,4,5,6].all fun k =>
       verify t i j f s w h k))))
theorem table0 : ∀ i j : Kind, testPair 0 i j = true := by decide +kernel
theorem table1 : ∀ i j : Kind, testPair 1 i j = true := by decide +kernel
theorem pairTable (t : Cut) (i j : Kind) (ord : i.val ≤ j.val) (f s w : Bool)
    (x y : Kind) : verify t i j f s w (x.val+1) (y.val+1) = true := by
  have z : testPair t i j = true := by
    have d : t=0 ∨ t=1 :=
      (by decide : ∀ v : Cut, v=0 ∨ v=1) t
    rcases d with rfl|rfl
    · exact table0 i j
    · exact table1 i j
  simp only [testPair,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at z
  have B : ∀ e : Bool, e ∈ [false,true] := by decide
  have M : ∀ k : Kind, k.val + 1 ∈ [1,2,3,4,5,6] := by decide
  exact (z.resolve_left (by omega)) f (B _) s (B _) w (B _) _ (M x) _ (M y)

-- Paths in the three priced distance classes. Twice the capacity per cell.
def mult (n d : Nat) := if 2*d>n then 0 else if 2*d=n then 1 else 2
def room (i : Kind) (u v : Nat) :=
  mult (a i) u * mult (b i) v - (if a i ≥ 4 ∧ u=2 ∧ v=2 then 2 else 0)
def allowance (t : Cut) (u : Tag) :=
  let p := price t u
  1800*((a u.i-3)*p.p + (b u.i-3)*p.r + p.q+p.s) +
  900*(room u.i 2 2*p.x + room u.i 2 3*p.y + room u.i 3 2*p.z)
def lim (_ : Cut) (u : Tag) := if u.peel then 18 else 0
def unit (t : Cut) (u : Tag) := 1800*(price t u).T / area u.i
def budget (t : Cut) (u : Tag) := lim t u * unit t u
def ask (t : Cut) (m n : Nat) (u : Tag) := (m-1)*(price t u).w+n*(price t u).cross
def left (t : Cut) (u : Tag) :=
  1800*(param t).rate*density u.i + allowance t u + budget t u
def factor (i : Kind) := if i.val=0 then 0 else if i.val≤2 then 1 else 2
def axisLoss (i : Kind) := a i+b i-6
def quota (t : Cut) (m : Nat) (i : Kind) :=
  if t.val=0 && 6≤m then 2000000 - (1000000*factor i + (m-4))/(m-3)
  else 1000000*(2*m-2-(if t.val=0 then axisLoss i else factor i)) / max 3 (m-1)

theorem unitOK : ∀ t : Cut, ∀ i : Kind, ∀ s : Bool,
    unit t ⟨i,s⟩ * area i=1800*(price t ⟨i,s⟩).T ∧
    (price t ⟨i,false⟩).T=0 ∧ area i*density i≤72 ∧ density i≤3 := by decide

def testCell (t : Cut) (m n : Nat) (i j : Kind) :=
  let u : Tag := ⟨i,false⟩
  let v : Tag := ⟨j,true⟩
  m*left t u + n*left t v + 1800*((param t).gain+2000000*min m (param t).r) ≤
    1800*(28*(param t).rate + m*(ask t m n u+quota t m i)+n*ask t n m v)
instance (t : Cut) (m n : Nat) (i j : Kind) : Decidable (testCell t m n i j) := by
  unfold testCell
  dsimp only
  infer_instance

theorem cellTable : ∀ t : Cut, ∀ m n : Fin 27, m.val+n.val≤26 → ∀ i j : Kind,
    testCell t m.val n.val i j := by decide +kernel

namespace Geometry
-- Use the same ordering of the two distinct endpoints for all routes.
structure Grid (V R : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  noTriangle : ∀ {x y z}, adj x y → adj x z → adj z y → False
  noSquare : ∀ {x y z w}, x ≠ y → adj x z → adj z y → adj x w → adj w y → z = w
  owns : R → V → V → Prop
  edge : ∀ {i x y}, owns i x y → adj x y
  unique : ∀ {i j x y}, owns i x y → owns j x y → i=j

variable {V R : Type}
-- Two owners at one middle exclude a direct edge and any one-owner return.
theorem mixed (g : Grid V R) {z p q : V} {i j : R}
    (u : g.owns i z p) (v : g.owns j z q) (ne : i≠j) :
    p≠q ∧ ¬g.adj p q ∧ (∀ w, g.adj w p → g.adj w q → w=z) ∧
    (∀ w k, g.owns k w p → g.owns k w q → False) := by
  have diff : p≠q := by intro e; subst q; exact ne (g.unique u v)
  have mid : ∀ w, g.adj w p → g.adj w q → w=z := fun _ a b =>
    g.noSquare diff (g.symm a) b (g.symm (g.edge u)) (g.edge v)
  refine ⟨diff,fun a => g.noTriangle a (g.symm (g.edge u)) (g.edge v),mid,?_⟩
  intro w k x y
  have := mid w (g.edge x) (g.edge y)
  subst w
  exact ne ((g.unique u x).trans (g.unique y v))

theorem threeFree (j k l : Nat) (range : 2≤j ∧ j≤4 ∧ 2≤k ∧ k≤4 ∧ 2≤l ∧ l≤4)
    (different : j≠k ∧ j≠l ∧ k≠l)
    (blocked : j≠2 ∧ k≠3 ∧ l≠4) : k=j+1 ∨ l=k+1 := by omega

-- The transport matrix is reconstructed from its first two rows.
theorem matrix (n m h : Nat) (u v : Marg) (U : u ∈ margins n h) (W : v ∈ margins m h)
    (x A y z B C D E : Nat) (u1 : x+A=u.a) (u2 : y+z+B=u.b) (u3 : C+D+E=u.c)
    (v1 : y+C=v.a) (v2 : x+z+D=v.b) :
    (⟨h,n==h && m==h,side n x A z B,side m y C z D⟩ : Axis) ∈ axes n m h := by
  simp only [axes,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨u,U,v,W,x,by omega,y,by omega,z,by omega,?_⟩
  have eq1 : u.a-x=A := by omega
  have eq2 : u.b-y-z=B := by omega
  have eq3 : v.a-y=C := by omega
  have eq4 : v.b-x-z=D := by omega
  simp [eq1,eq2,eq3,eq4,show y+z≤u.b by omega,show x+z≤v.b by omega,show C+D≤u.c by omega]
end Geometry
set_option grind.warning false
namespace Bip
abbrev Edge := Nat × Nat
def fits (m g : List Edge) := m ⊆ g ∧ (m.map Prod.fst).Nodup ∧ (m.map Prod.snd).Nodup
def hit (l r : List Nat) (e : Edge) : Prop := e.1 ∈ l ∨ e.2 ∈ r
def covers (l r : List Nat) (g : List Edge) := ∀ e ∈ g, hit l r e

-- Split two covers by union on one side and intersection on the other.
def small (x y : List Nat) := x.filter (fun a => decide (a ∈ y))
def large (x y : List Nat) := y ++ x.filter (fun a => decide (a ∉ y))
theorem size (x y : List Nat) : (small x y).length + (large x y).length=x.length+y.length := by
  induction x with
  | nil => simp [small,large]
  | cons a x ih =>
    by_cases h : a ∈ y <;> simp [small,large,h] at * <;> omega

theorem join (l r a b : List Nat) (p : Edge) (x : hit l r p) (y : hit a b p) :
    hit (small l a) (large r b) p ∧ hit (large l a) (small r b) p := by
  simp [hit,small,large] at *
  grind

theorem combine {g : List Edge} {e f : Edge} {l r a b : List Nat}
    (u : covers l r (g.erase e)) (v : covers a b (g.erase f))
    (he : e ∈ g) (hf : f ∈ g) (ne : e ≠ f)
    (x : ¬hit l r e) (y : ¬hit a b f) (touch : e.1=f.1 ∨ e.2=f.2) :
    ∃ s t, covers s t g ∧ s.length+t.length≤max (l.length+r.length) (a.length+b.length) := by
  have h1 := u f ((List.mem_erase_of_ne (Ne.symm ne)).mpr hf)
  have h2 := v e ((List.mem_erase_of_ne ne).mpr he)
  have both : ∀ p ∈ g, p ≠ e → p ≠ f →
      hit (small l a) (large r b) p ∧ hit (large l a) (small r b) p := by
    intro p hp pe pf
    exact join _ _ _ _ _ (u _ ((List.mem_erase_of_ne pe).mpr hp)) (v _ ((List.mem_erase_of_ne pf).mpr hp))
  have := size l a
  have := size r b
  have alt : (∃ s t, covers s t g ∧ s.length+t.length≤max (l.length+r.length) (a.length+b.length)) :=
    by
      rcases touch with h|h
      · by_cases z : (small l a).length+(large r b).length≤max (l.length+r.length) (a.length+b.length)
        · refine ⟨_,_,?_,z⟩
          intro p hp
          by_cases pe : p=e
          · subst p; simp [hit,large,small] at *; grind
          by_cases pf : p=f
          · subst p; simp [hit,large,small] at *; grind
          exact (both _ hp pe pf).1
        · refine ⟨e.1::large l a,small r b,?_,by simp only [List.length_cons]; omega⟩
          intro p hp
          by_cases pe : p=e
          · subst p; exact Or.inl (by simp)
          by_cases pf : p=f
          · subst p; exact Or.inl (by simp [h])
          have C := (both _ hp pe pf).2
          simp only [hit,List.mem_cons] at C ⊢
          grind
      · by_cases z : (large l a).length+(small r b).length≤max (l.length+r.length) (a.length+b.length)
        · refine ⟨_,_,?_,z⟩
          intro p hp
          by_cases pe : p=e
          · subst p; simp [hit,large,small] at *; grind
          by_cases pf : p=f
          · subst p; simp [hit,large,small] at *; grind
          exact (both _ hp pe pf).2
        · refine ⟨small l a,e.2::large r b,?_,by simp only [List.length_cons]; omega⟩
          intro p hp
          by_cases pe : p=e
          · subst p; exact Or.inr (by simp)
          by_cases pf : p=f
          · subst p; exact Or.inr (by simp [h])
          have C := (both _ hp pe pf).1
          simp only [hit,List.mem_cons] at C ⊢
          grind
  exact alt

theorem dual (g : List Edge) :
    ∃ m l r, fits m g ∧ covers l r g ∧ l.length+r.length≤m.length := by
  induction g using (measure List.length).wf.induction with
  | h g ih =>
    cases g with
    | nil => exact ⟨[],[],[],by simp [fits],by simp [covers],by simp⟩
    | cons e es =>
      have he : e ∈ e::es := by simp
      obtain ⟨m,l,r,hm,hl,hlm⟩ := ih es (by show es.length < (e::es).length; simp)
      have M : fits m (e::es) := ⟨fun _ h => List.mem_cons_of_mem e (hm.1 h),hm.2⟩
      by_cases E : hit l r e
      · exact ⟨m,l,r,M,by
          intro p hp
          rcases List.mem_cons.mp hp with rfl|h
          · exact E
          · exact hl p h,hlm⟩
      by_cases A : ∃ f ∈ m, e.1=f.1 ∨ e.2=f.2
      · obtain ⟨f,hf,rel⟩ := A
        have fg := M.1 hf
        have ne : e≠f := by intro k; subst f; exact E (hl e (hm.1 hf))
        obtain ⟨n,a,b,hn,hb,hbn⟩ := ih ((e::es).erase f) (by
          show ((e::es).erase f).length < (e::es).length
          rw [List.length_erase_of_mem fg]
          simp)
        have N : fits n (e::es) := ⟨fun _ h => List.mem_of_mem_erase (hn.1 h),hn.2⟩
        by_cases B : hit a b f
        · exact ⟨n,a,b,N,by
            intro p hp
            by_cases eq : p=f
            · rw [eq]; exact B
            exact hb _ ((List.mem_erase_of_ne eq).mpr hp),hbn⟩
        have U : covers l r ((e::es).erase e) := by simpa using hl
        obtain ⟨s,t,C,L⟩ := combine U hb he fg ne E B rel
        by_cases o : n.length ≤ m.length
        · exact ⟨m,s,t,M,C,by omega⟩
        · exact ⟨n,s,t,N,C,by omega⟩
      · have X : e.1 ∉ m.map Prod.fst := by
          intro k
          obtain ⟨f,hf,h⟩ := List.mem_map.mp k
          exact A ⟨f,hf,Or.inl h.symm⟩
        have Y : e.2 ∉ m.map Prod.snd := by
          intro k
          obtain ⟨f,hf,h⟩ := List.mem_map.mp k
          exact A ⟨f,hf,Or.inr h.symm⟩
        refine ⟨e::m,e.1::l,r,?_,?_,by simp only [List.length_cons]; omega⟩
        · exact ⟨List.cons_subset_cons _ hm.1,List.nodup_cons.mpr ⟨X,hm.2.1⟩,
            List.nodup_cons.mpr ⟨Y,hm.2.2⟩⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl|h
          · exact Or.inl (by simp)
          have := hl p h
          simp only [hit,List.mem_cons] at *
          grind
end Bip

namespace Sum
def tot {α : Type} (xs : List α) (v : α → Nat) := (xs.map v).sum

structure Pair where
  i : Kind
  j : Kind
  ord : i.val ≤ j.val
  f : Bool
  s : Bool
  w : Bool
  x : Kind
  y : Kind
  r : Axis
  c : Axis
  row : r ∈ axes (a i) (first j f) (x.val+1)
  col : c ∈ axes (b i) (second j f) (y.val+1)
  legal : (ok (a i) (first j f) (x.val+1) && ok (b i) (second j f) (y.val+1)) = true
  rowMin : r.h=x.val+1 ∧ r.same=(baseAxis (a i) (first j f) (x.val+1)).same ∧
    inside (a i) (x.val+1) ≤ r.fst.e+r.fst.f ∧ inside (first j f) (x.val+1) ≤ r.snd.e+r.snd.f
  colMin : c.h=y.val+1 ∧ c.same=(baseAxis (b i) (second j f) (y.val+1)).same ∧
    inside (b i) (y.val+1) ≤ c.fst.e+c.fst.f ∧ inside (second j f) (y.val+1) ≤ c.snd.e+c.snd.f

def one (p : Pair) : Tag := ⟨p.i,p.s⟩
def two (p : Pair) : Tag := ⟨p.j,p.w⟩
def req (t : Cut) (p : Pair) := value t (one p) (two p) p.r p.c
def cost (t : Cut) (p : Pair) := charge t (one p) (two p) p.f p.r p.c
def gain (t : Cut) (p : Pair) := credit t (one p) (two p) p.r p.c
theorem billMono (p : Price) (h k : Nat) (r c : Bool) (u v : Side) (n m : Nat)
    (hu : inside n h ≤ u.e+u.f) (hv : inside m k ≤ v.e+v.f) :
    bill (lite p) h k r c (small n h) (small m k) ≤ bill p h k r c u v := by
  have := Nat.mul_le_mul_left (p.p*k) hu
  have := Nat.mul_le_mul_left (p.r*h) hv
  simp only [bill,lite,small,Nat.add_zero,Nat.mul_zero,Nat.zero_mul]
  omega

theorem pair (t : Cut) (p : Pair) : req t p ≤ cost t p + gain t p := by
  have z := pairTable t p.i p.j p.ord p.f p.s p.w p.x p.y
  simp only [verify,p.legal,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.all_eq_true,
    basic,passes,decide_eq_true_eq] at z
  rcases z with z | z
  · obtain ⟨r1,r2,r3,r4⟩ := p.rowMin
    obtain ⟨c1,c2,c3,c4⟩ := p.colMin
    simp only [req,cost,gain,one,two,value,charge,plain,credit,r1,c1,r2,c2,baseAxis] at *
    refine Nat.le_trans z (Nat.add_le_add (Nat.add_le_add (billMono _ _ _ _ _ _ _ _ _ r4 c4) ?_) (Nat.le_refl _))
    split
    · exact billMono _ _ _ _ _ _ _ _ _ c3 r3
    · exact billMono _ _ _ _ _ _ _ _ _ r3 c3
  · exact z _ p.row _ p.col

theorem pairs (t : Cut) (vs : List Pair) :
    tot vs (req t) ≤ tot vs (cost t) + tot vs (gain t) := by
  induction vs with
  | nil => simp [tot]
  | cons p vs ih =>
    have := pair t p
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

-- Replace each colour by its most costly type for these two multiplicities.
theorem worst (xs : List Kind) (p q : Kind → Nat) :
    ∃ i, tot xs p + xs.length*q i ≤ tot xs q + xs.length*p i := by
  induction xs with
  | nil => exact ⟨0,by simp [tot]⟩
  | cons x xs ih =>
    obtain ⟨i,h⟩ := ih
    by_cases e : p x+q i≤q x+p i
    · refine ⟨i,?_⟩
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega
    · have z := Nat.mul_le_mul_left xs.length (show q x+p i≤p x+q i by omega)
      refine ⟨x,?_⟩
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add] at *
      omega

structure Cell where
  xs : List Kind
  ys : List Kind
  size : xs.length+ys.length ≤ 26

def line (c : Cell) (w : Tag → Nat) :=
  tot c.xs (fun i => w ⟨i,false⟩) + tot c.ys (fun i => w ⟨i,true⟩)
def vol (c : Cell) := line c (fun u => density u.i)
def cap (t : Cut) (c : Cell) := line c (allowance t)
def cash (t : Cut) (c : Cell) := line c (budget t)
def load (t : Cut) (c : Cell) :=
  tot c.xs (fun i => ask t c.xs.length c.ys.length ⟨i,false⟩) +
  tot c.ys (fun i => ask t c.ys.length c.xs.length ⟨i,true⟩)
def floorSum (t : Cut) (c : Cell) := tot c.xs (quota t c.xs.length)
def reserve (t : Cut) (c : Cell) := 2000000*min c.xs.length (param t).r

theorem regroup (xs : List Kind) (p q : Kind → Nat) (n : Nat) :
    tot xs (fun i => n*(p i+q i)) = n*(tot xs p+tot xs q) := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega
theorem expand (t : Cut) (xs : List Kind) (w : Bool) :
    tot xs (fun i => left t ⟨i,w⟩) = 1800*(param t).rate*tot xs (fun i => density i) +
      tot xs (fun i => allowance t ⟨i,w⟩)+tot xs (fun i => budget t ⟨i,w⟩) := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    simp only [left,tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega
theorem zero (xs : List Kind) : tot xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs h => simp [tot] at h ⊢; exact h

theorem cell (t : Cut) (c : Cell) :
    1800*((param t).rate*vol c + (param t).gain + reserve t c) + cap t c + cash t c ≤
    1800*(28*(param t).rate + load t c + floorSum t c) := by
  obtain ⟨i,h⟩ := worst c.xs (fun i => left t ⟨i,false⟩)
    (fun i => 1800*(ask t c.xs.length c.ys.length ⟨i,false⟩+quota t c.xs.length i))
  obtain ⟨j,k⟩ := worst c.ys (fun i => left t ⟨i,true⟩)
    (fun i => 1800*(ask t c.ys.length c.xs.length ⟨i,true⟩+0))
  have S := c.size
  have z : testCell t c.xs.length c.ys.length i j :=
    cellTable t ⟨_,by omega⟩ ⟨_,by omega⟩ S i j
  rw [expand,regroup] at h
  rw [expand,regroup] at k
  rw [zero] at k
  simp only [testCell,vol,cap,cash,line,reserve,load,floorSum,Nat.add_zero,Nat.mul_add,
    Nat.mul_left_comm c.xs.length 1800,Nat.mul_left_comm c.ys.length 1800,Nat.mul_assoc] at *
  omega

theorem cells (t : Cut) (cs : List Cell) :
    1800*((param t).rate*tot cs vol + cs.length*(param t).gain + tot cs (reserve t)) +
      tot cs (cap t) + tot cs (cash t) ≤
    1800*(cs.length*(28*(param t).rate) + tot cs (load t) + tot cs (floorSum t)) := by
  induction cs with
  | nil => simp [tot]
  | cons c cs ih =>
    have := cell t c
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
    omega
-- A fringe endpoint pays when it is removed first. Core to core prices vanish.
def debit (p q : Nat) (u v earlier : Bool) :=
  if u then (if v then (if earlier then p else q) else p) else if v then q else p+q
theorem funding (p q : Nat) (u v earlier : Bool) : pay p q u v ≤ debit p q u v earlier := by
  cases u <;> cases v <;> cases earlier <;> simp [pay,debit] <;> omega
def send (t : Cut) (early : Pair → Bool) (p : Pair) :=
  if p.r.same || p.c.same then 0 else
    debit (price t (one p)).T (price t (two p)).T p.s p.w (early p)
theorem funded (t : Cut) (early : Pair → Bool) (ps : List Pair) :
    tot ps (gain t) ≤ tot ps (send t early) := by
  induction ps with
  | nil => simp [tot]
  | cons p ps ih =>
    have h : gain t p ≤ send t early p := by
      unfold gain credit send
      split
      · exact Nat.le_refl _
      · exact funding _ _ p.s p.w _
    exact Nat.add_le_add h ih

structure Vertex where
  tag : Tag
  paid : Nat
def spent (t : Cut) (v : Vertex) := v.paid*(price t v.tag).T
def full (t : Cut) (v : Vertex) := lim t v.tag*(price t v.tag).T
theorem capped (t : Cut) (rs : List Vertex) (h : ∀ v ∈ rs, v.paid ≤ lim t v.tag) :
    tot rs (spent t) ≤ tot rs (full t) := by
  induction rs with
  | nil => simp [tot]
  | cons r rs ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h _ (by simp))) (ih (by
      intro v hv
      exact h _ (by simp [hv])))

-- Pair is a profile. To allow identical profiles with different payment
-- directions, supply a Boolean for each occurrence via two separate lists.
structure Data (t : Cut) where
  cs : List Cell
  ps : List Pair
  qs : List Pair
  rs : List Vertex
  meet : tot cs (load t) = tot (ps++qs) (req t)
  space : 1800*tot (ps++qs) (cost t) ≤ tot cs (cap t)
  edges : tot ps (send t (fun _ => true)) + tot qs (send t (fun _ => false)) = tot rs (spent t)
  areas : tot cs (cash t) = 1800*tot rs (full t)

theorem master (t : Cut) (d : Data t) (small : ∀ v ∈ d.rs, v.paid≤lim t v.tag) :
    (param t).rate*tot d.cs vol + d.cs.length*(param t).gain + tot d.cs (reserve t) ≤
      d.cs.length*(28*(param t).rate) + tot d.cs (floorSum t) := by
  have := capped t _ small
  have h := cells t d.cs
  rw [d.meet,d.areas] at h
  have k := pairs t (d.ps++d.qs)
  have a := d.space
  have b := d.edges
  have c := funded t (fun _ => true) d.ps
  have f := funded t (fun _ => false) d.qs
  have r : tot (d.ps++d.qs) (gain t)=tot d.ps (gain t)+tot d.qs (gain t) := by
    generalize d.ps = xs
    induction xs with
    | nil => simp [tot]
    | cons x xs ih => simp only [tot,List.cons_append,List.map_cons,List.sum_cons,Nat.add_assoc] at *; omega
  omega
end Sum

namespace Flow
open Bip Sum
abbrev W : Nat := 26771144400
abbrev Link := Edge × Nat
def mass (p : Link) := p.2
def load (g : List Link) (which : Edge → Nat) (x : Nat) :=
  tot g (fun e => if which e.1=x then mass e else 0)

theorem charge (g : List Link) (l r : List Nat) (h : covers l r (g.map Prod.fst)) :
    tot g mass ≤ tot l (load g Prod.fst)+tot r (load g Prod.snd) := by
  induction g with
  | nil => simp [tot]
  | cons e g ih =>
    have k := ih (by intro p hp; exact h _ (by simp [hp]))
    have f (s : List Nat) (j : Edge → Nat) :
        tot s (load g j) + (if j e.1 ∈ s then mass e else 0) ≤ tot s (load (e::g) j) := by
      clear h k
      induction s with
      | nil => simp [tot]
      | cons a s sub =>
        by_cases a1 : j e.1=a <;> by_cases a2 : j e.1 ∈ s <;>
          simp only [tot,load,List.map_cons,List.sum_cons,List.mem_cons] at * <;>
          grind
    have b := f l Prod.fst
    have c := f r Prod.snd
    have x := h e.1 (by simp)
    change mass e+tot g mass ≤ _
    rcases x with x|x
    · rw [if_pos x] at b
      omega
    · rw [if_pos x] at c
      omega

theorem sumLimit (xs : List Nat) (f : Nat → Nat) (h : ∀ x, f x ≤ 2*W) :
    tot xs f ≤ 2*W*xs.length := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    have := h x
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem round (g : List Link) (l : ∀ x, load g Prod.fst x ≤ 2*W)
    (r : ∀ x, load g Prod.snd x ≤ 2*W) :
    ∃ m, fits m (g.map Prod.fst) ∧ tot g mass ≤ 2*W*m.length := by
  obtain ⟨m,x,y,hm,hc,h⟩ := dual (g.map Prod.fst)
  have := charge g x y hc
  have := sumLimit x _ l
  have := sumLimit y _ r
  exact ⟨m,hm,by unfold W at *; omega⟩

-- Weights in units of W. For the larger partner tables each sender
-- has a potentially different denominator (its number of partners here).
def wide (t : Cut) (m : Nat) := t.val==0 && 6≤m
def count (t : Cut) (m : Nat) (i : Kind) := 2*m-2-(if t.val=0 then axisLoss i else factor i)
def wt (t : Cut) (m : Nat) (i : Kind) :=
  if wide t m then 2*W - factor i * (W/(m-3))
  else count t m i * (W/max 3 (m-1))

theorem units : ∀ n : Fin 27, 3≤n.val → n.val≤25 →
    n.val*(W/n.val)=W ∧ 6*(W/n.val)≤2*W := by decide +kernel
theorem marks : ∀ t : Cut, ∀ m : Fin 27, ∀ i : Kind,
    W*quota t m.val i ≤ 1000000*wt t m.val i ∧
    (wide t m.val=true → wt t m.val i + factor i * (W/(m.val-3))=2*W) := by decide +kernel
theorem largeRow (m n : Fin 27) (h : 6≤m.val) (lo : m.val-3≤n.val) (hi : n.val≤m.val-1) :
    2*n.val*(W/n.val)=2*W ∧ W/n.val≤W/(m.val-3) ∧ 6*(W/n.val)≤2*W := by
  have l : m.val<27 := m.isLt
  have z := units n (by omega) (by omega)
  exact ⟨by rw [Nat.mul_assoc,z.1],Nat.div_le_div_left lo (by omega),z.2⟩

-- The outgoing weights use endpoint cells. Incoming links use middle cells.
-- For small tables good is the number of eligible directed records.
-- For a large partner table the weights on invalid internal steps are lost.
structure Ends (t : Cut) (c : Cell) where
  amount : Nat
  good : Nat
  removed : Nat
  simple : wide t c.xs.length=false →
    tot c.xs (count t c.xs.length) ≤ good ∧
    amount=good*(W/max 3 (c.xs.length-1))
  rich : wide t c.xs.length=true →
    amount+removed=2*W*c.xs.length ∧
    removed ≤ tot c.xs factor * (W/(c.xs.length-3))

theorem lower (t : Cut) (c : Cell) (e : Ends t c) :
    W*floorSum t c ≤ 1000000*e.amount := by
  let m := c.xs.length
  have L : m<27 := by unfold m; have := c.size; omega
  have pt (i : Kind) := marks t ⟨m,L⟩ i
  have step (xs : List Kind) : W*tot xs (quota t m) ≤ 1000000*tot xs (wt t m) := by
    induction xs with
    | nil => simp [tot]
    | cons i xs ih =>
      have v : W*quota t m i ≤ 1000000*wt t m i := (pt i).1
      simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
      unfold W at *
      omega
  apply Nat.le_trans (step c.xs)
  apply Nat.mul_le_mul_left
  cases h : wide t m with
  | false =>
    have small (xs : List Kind) : tot xs (wt t m)=tot xs (count t m)*(W/max 3 (m-1)) := by
      induction xs with
      | nil => simp [tot]
      | cons i xs ih =>
        simp only [tot,List.map_cons,List.sum_cons,Nat.add_mul] at *
        rw [ih]
        simp [wt,h]
    rw [small,e.simple h |>.2]
    exact Nat.mul_le_mul_right _ (e.simple h).1
  | true =>
    have big (xs : List Kind) : tot xs (wt t m)+tot xs factor*(W/(m-3)) = 2*W*xs.length := by
      induction xs with
      | nil => simp [tot]
      | cons i xs ih =>
        have z : wt t m i+factor i*(W/(m-3))=2*W := (pt i).2 h
        simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
        unfold W at *
        omega
    obtain ⟨x,y⟩ := e.rich h
    have := big c.xs
    unfold m W at *
    omega

-- Each row is fed by at most two grid edges, each column by at most six.
structure Site (t : Cut) where
  cell : Cell
  out : Ends t cell
  links : List Link
  row : ∀ x, load links Prod.fst x ≤ 2*W
  col : ∀ x, load links Prod.snd x ≤ 2*W
  rows : ∀ m, fits m (links.map Prod.fst) → m.length≤cell.xs.length

def incoming {t : Cut} (s : Site t) := tot s.links mass
def outgoing {t : Cut} (s : Site t) := s.out.amount
def plus (t : Cut) (n : Nat) := n-(param t).r
def paths (n : Nat) := n*(n-1)/2
def flag (t : Cut) (n : Nat) := if (param t).r<n then 1 else 0
def mult (t : Cut) := if t.val=0 then 5 else 15

theorem bounds : ∀ t : Cut, ∀ n : Fin 27,
    mult t * plus t n.val ≤ paths n.val ∧
    plus t n.val ≤ (26-(param t).r)*flag t n.val := by decide +kernel
theorem localFlow (t : Cut) (s : Site t) :
    ∃ m, fits m (s.links.map Prod.fst) ∧
      1000000*incoming s ≤ W*(reserve t s.cell + 2000000*plus t m.length) := by
  obtain ⟨m,h,k⟩ := round s.links s.row s.col
  refine ⟨m,h,?_⟩
  have := s.rows m h
  unfold incoming reserve plus
  unfold W at *
  omega

inductive Chosen (t : Cut) : List (Site t) → List (List Edge) → Prop
  | nil : Chosen t [] []
  | add {s : Site t} {ss m ms} : fits m (s.links.map Prod.fst) → Chosen t ss ms →
      Chosen t (s::ss) (m::ms)
def surplus (t : Cut) (ms : List (List Edge)) := tot ms (fun m => plus t m.length)
def busy (t : Cut) (ms : List (List Edge)) := tot ms (fun m => flag t m.length)
def pairsUsed (ms : List (List Edge)) := tot ms (fun m => paths m.length)

theorem top (t : Cut) (ss : List (Site t)) :
    ∃ ms, Chosen t ss ms ∧ 1000000*tot ss incoming ≤
      W*(tot (ss.map Site.cell) (reserve t)+2000000*surplus t ms) := by
  induction ss with
  | nil => exact ⟨[],.nil,by simp [tot,surplus]⟩
  | cons s ss ih =>
    obtain ⟨ms,h,k⟩ := ih
    obtain ⟨m,a,b⟩ := localFlow t s
    refine ⟨m::ms,.add a h,?_⟩
    simp only [surplus,tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    unfold W at *
    omega
theorem bottom (t : Cut) (ss : List (Site t)) :
    W*tot (ss.map Site.cell) (floorSum t) ≤ 1000000*tot ss outgoing := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have := lower t s.cell s.out
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add,outgoing] at *
    unfold W at *
    omega
theorem countAll {t : Cut} {ss : List (Site t)} {ms : List (List Edge)} (h : Chosen t ss ms) :
    mult t*surplus t ms ≤ pairsUsed ms ∧ surplus t ms ≤ (26-(param t).r)*busy t ms := by
  induction h with
  | nil => simp [surplus,pairsUsed,busy,tot]
  | @add s ss m ms hm _ ih =>
    have := s.rows _ hm
    have := s.cell.size
    have z : mult t * plus t m.length ≤ paths m.length ∧
        plus t m.length ≤ (26-(param t).r)*flag t m.length := bounds t ⟨m.length,by omega⟩
    simp only [surplus,pairsUsed,busy,tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

structure Ledger (t : Cut) where
  table : Data t
  bound : ∀ v ∈ table.rs, v.paid≤lim t v.tag
  sites : List (Site t)
  align : sites.map Site.cell=table.cs
  transfer : tot sites outgoing = tot sites incoming

def D {t : Cut} (g : Ledger t) := tot g.table.cs vol
def C {t : Cut} (g : Ledger t) := g.table.cs.length
theorem main (t : Cut) (g : Ledger t) :
    ∃ ms, Chosen t g.sites ms ∧ (param t).rate * D g + C g * (param t).gain ≤
      C g * (28*(param t).rate) + 2000000*surplus t ms := by
  obtain ⟨ms,h,z⟩ := top t g.sites
  refine ⟨ms,h,?_⟩
  have q := bottom t g.sites
  rw [g.align,g.transfer] at q
  rw [g.align] at z
  have := master t g.table g.bound
  unfold W at *
  unfold D C
  omega

theorem partnerCase (g : Ledger 0) :
    ∃ ms, Chosen 0 g.sites ms ∧
    (917780*D g + C g*110897 ≤ C g*(28*917780) + 2000000*surplus 0 ms) ∧
    (C g=3136 → 87638≤D g → 5≤busy 0 ms ∧ 480≤pairsUsed ms) ∧
    (C g=3136 → 87808≤D g → 8≤busy 0 ms ∧ 870≤pairsUsed ms) ∧
    (C g=290472000 → 8133216000≤D g → 700272≤busy 0 ms ∧ 80531185≤pairsUsed ms) := by
  obtain ⟨ms,h,z⟩ := main 0 g
  refine ⟨ms,h,z,?_⟩
  have k : 5*surplus 0 ms≤pairsUsed ms ∧ surplus 0 ms≤23*busy 0 ms := countAll h
  change 917780*D g+C g*110897 ≤ C g*(28*917780)+2000000*surplus 0 ms at z
  omega

theorem externalCase (g : Ledger 1) :
    ∃ ms, Chosen 1 g.sites ms ∧
    (714964*D g + C g*251684 ≤ C g*(28*714964) + 2000000*surplus 1 ms) ∧
    (C g=3136 → 87638≤D g → 19≤busy 1 ms ∧ 5010≤pairsUsed ms) ∧
    (C g=3136 → 87808≤D g → 22≤busy 1 ms ∧ 5925≤pairsUsed ms) ∧
    (C g=290472000 → 8133216000≤D g → 2030755≤busy 1 ms ∧ 548303670≤pairsUsed ms) := by
  obtain ⟨ms,h,z⟩ := main 1 g
  refine ⟨ms,h,z,?_⟩
  have k : 15*surplus 1 ms≤pairsUsed ms ∧ surplus 1 ms≤18*busy 1 ms := countAll h
  change 714964*D g+C g*251684 ≤ C g*(28*714964)+2000000*surplus 1 ms at z
  omega

theorem deletion (D' x : Nat) (h : 87808≤D'+72*x) :
    (917780*D'+3136*110897 ≤ 3136*(28*917780) → 6≤x) ∧
    (714964*D'+3136*251684 ≤ 3136*(28*714964) → 16≤x) := by omega

theorem spread (d x y z : Nat) (big : 8133216000≤d)
    (p : d≤92625*87429+(244608-87429)*x)
    (e : d≤92625*86704+(244608-86704)*y)
    (joint : d≤92625*87637+(244608-87637)*z) :
    224≤x ∧ 648≤y ∧ 101≤z := by omega
end Flow
namespace Blocks
-- Counts of marked neighbours in the four parity blocks of one receiver.
def busy (a : Nat) := if a≥2 then 1 else 0
def killed (a b c d : Nat) := busy a+busy b+busy c+busy d
theorem five (a b c d : Nat) (h : 5≤a+b+c+d) : 1≤killed a b c d := by
  unfold killed busy
  split <;> split <;> split <;> split <;> omega
theorem six (a b c d : Nat) (n : a+b+c+d=6)
    (u : a+b≤3) (v : c+d≤3) (w : a+c≤3) (x : b+d≤3) : 2≤killed a b c d := by
  unfold killed busy
  split <;> split <;> split <;> split <;> omega
theorem block (senders mixed : Nat) (room : 9+9*senders+mixed ≤ 18)
    (hit : 1≤mixed) : senders=0 := by omega
end Blocks
namespace Stars
open Sum
variable {V : Type}

-- Partner graph at a fixed base. The core predicate is fixed before deletions.
structure Base (V : Type) where
  edge : V → V → Prop
  core : Nat → V → Prop
  mass : Nat
  nested : ∀ v, core 24 v → core 19 v

def fresh (g : Base V) (k : Nat) (X : List V) (u : V) :=
  g.core k u ∧ u ∉ X

structure Star (g : Base V) (k n : Nat) (X : List V) where
  center : V
  leaves : List V
  count : leaves.length=n
  distinct : (center::leaves).Nodup
  unused : ∀ x ∈ center::leaves, fresh g k X x
  adjacent : ∀ x ∈ leaves, g.edge center x

def Star.add {g : Base V} {k n : Nat} {X : List V} (s : Star g k n X) :=
  (s.center::s.leaves)++X

theorem size {g : Base V} {k n : Nat} {X : List V} (s : Star g k n X) :
    s.add.length = n+1+X.length := by simp [Star.add,s.count]; omega

-- Interface to Study 892, cuts 0, 2 and 5, trimming excess leaves.
def Pick (g : Base V) :=
  ∀ (n : Nat) (X : List V),
    ((n≤54 ∧ 86932+72*X.length<g.mass) ∨
     (n≤44 ∧ 80077+72*X.length<g.mass) ∨
     (n≤39 ∧ 76604+72*X.length<g.mass)) → Nonempty (Star g 19 n X)

def Four (g : Base V) (X : List V) (i j : Nat) : Prop :=
  ∃ s : Star g 19 i X, ∃ t : Star g 19 j s.add,
    ∃ u : Star g 19 44 t.add, Nonempty (Star g 19 39 u.add)

theorem avoid (g : Base V) (p : Pick g) (d : 87638≤g.mass)
    (X : List V) (i j : Nat)
    (z : (X.length≤8 ∧ i=51 ∧ j=44) ∨ (X.length≤18 ∧ i=43 ∧ j=42)) :
    Four g X i j := by
  obtain ⟨s⟩ := p i X (by omega)
  have := size s
  obtain ⟨t⟩ := p j s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 44 t.add (by omega)
  have := size u
  exact ⟨s,t,u,p 39 u.add (by omega)⟩

theorem afterCenters (g : Flow.Ledger 1) (c : Flow.C g=3136)
    (loss : 87638≤Flow.D g+72*4) :
    ∃ ms, Flow.Chosen 1 g.sites ms ∧ 13≤Flow.busy 1 ms ∧ 3465≤Flow.pairsUsed ms := by
  obtain ⟨ms,h,z,_⟩ := Flow.externalCase g
  have k : 15*Flow.surplus 1 ms≤Flow.pairsUsed ms ∧ Flow.surplus 1 ms≤18*Flow.busy 1 ms :=
    Flow.countAll h
  exact ⟨ms,h,by omega⟩
end Stars

end S893

#print axioms S893.table0
#print axioms S893.table1
#print axioms S893.pairTable
#print axioms S893.unitOK
#print axioms S893.cellTable
#print axioms S893.Geometry.mixed
#print axioms S893.Geometry.threeFree
#print axioms S893.Geometry.matrix
#print axioms S893.Bip.size
#print axioms S893.Bip.join
#print axioms S893.Bip.combine
#print axioms S893.Bip.dual
#print axioms S893.Sum.billMono
#print axioms S893.Sum.pair
#print axioms S893.Sum.pairs
#print axioms S893.Sum.worst
#print axioms S893.Sum.regroup
#print axioms S893.Sum.expand
#print axioms S893.Sum.zero
#print axioms S893.Sum.cell
#print axioms S893.Sum.cells
#print axioms S893.Sum.funding
#print axioms S893.Sum.funded
#print axioms S893.Sum.capped
#print axioms S893.Sum.master
#print axioms S893.Flow.charge
#print axioms S893.Flow.sumLimit
#print axioms S893.Flow.round
#print axioms S893.Flow.units
#print axioms S893.Flow.marks
#print axioms S893.Flow.largeRow
#print axioms S893.Flow.lower
#print axioms S893.Flow.bounds
#print axioms S893.Flow.localFlow
#print axioms S893.Flow.top
#print axioms S893.Flow.bottom
#print axioms S893.Flow.countAll
#print axioms S893.Flow.main
#print axioms S893.Flow.partnerCase
#print axioms S893.Flow.externalCase
#print axioms S893.Flow.deletion
#print axioms S893.Flow.spread
#print axioms S893.Blocks.five
#print axioms S893.Blocks.six
#print axioms S893.Blocks.block
#print axioms S893.Stars.size
#print axioms S893.Stars.avoid
#print axioms S893.Stars.afterCenters
