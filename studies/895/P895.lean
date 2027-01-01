import Std
set_option maxHeartbeats 160000000
set_option maxRecDepth 50000
namespace S895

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
  | 0 => ⟨9, 679199, 39971⟩
  | _ => ⟨9, 654896, 22271⟩

def entry (t : Cut) (i : Kind) (peel : Bool) : Price := match t.val with
  | 0 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨0, 312732, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 237570, 0, 250000, 0, 77902, 0, 0, 0, 0⟩
    | 2 => ⟨0, 245827, 4844, 28162, 0, 45011, 202912, 0, 0, 0⟩
    | 3 => ⟨0, 277077, 36094, 36094, 0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨0, 289102, 112233, 84175, 0, 0, 0, 0, 0, 0⟩
    | 5 => ⟨0, 309419, 113200, 113200, 0, 0, 0, 0, 0, 0⟩
    | 6 => ⟨298582, 119706, 0, 144253, 0, 143936, 0, 0, 0, 1442764⟩
    | 7 => ⟨134059, 0, 13330, 31176, 0, 250382, 267863, 0, 0, 1409389⟩
    | 8 => ⟨160078, 15586, 80040, 80040, 0, 0, 169604, 71725, 0, 1950038⟩
    | 9 => ⟨147556, 4110, 85449, 85449, 145947, 145947, 0, 0, 0, 1463375⟩
    | 10 => ⟨218287, 79948, 156179, 156179, 80324, 0, 81485, 0, 0, 2336211⟩
    | _ => ⟨194684, 79948, 137522, 137522, 0, 0, 129790, 47206, 47206, 2336211⟩
  | _ => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨0, 80664, 0, 0, 0, 47418, 0, 0, 0, 0⟩
    | 1 => ⟨0, 0, 0, 0, 0, 0, 111729, 0, 0, 0⟩
    | 2 => ⟨0, 27916, 55849, 55849, 0, 19332, 144815, 0, 0, 0⟩
    | 3 => ⟨0, 48791, 89944, 76724, 220023, 137231, 0, 0, 0, 0⟩
    | 4 => ⟨0, 50148, 125147, 93861, 0, 0, 0, 0, 0, 0⟩
    | 5 => ⟨0, 57352, 116955, 116955, 0, 0, 585, 0, 0, 0⟩
    | 6 => ⟨265535, 356850, 0, 195049, 0, 0, 0, 0, 0, 1315674⟩
    | 7 => ⟨124988, 224950, 25235, 129099, 0, 0, 182172, 0, 0, 1278989⟩
    | 8 => ⟨170115, 273226, 85058, 85058, 0, 0, 149218, 86698, 0, 1983477⟩
    | 9 => ⟨127168, 227130, 67856, 67856, 124668, 124668, 0, 0, 0, 1299395⟩
    | 10 => ⟨194758, 304338, 131375, 131375, 74837, 0, 57433, 0, 0, 2205398⟩
    | _ => ⟨185452, 313551, 131439, 131439, 0, 0, 123051, 25289, 25289, 2225427⟩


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
theorem table0 : ∀ t : Cut, ∀ i j : Kind, testPair t i j = true := by decide +kernel
theorem pairTable (t : Cut) (i j : Kind) (ord : i.val ≤ j.val) (f s w : Bool)
    (x y : Kind) : verify t i j f s w (x.val+1) (y.val+1) = true := by
  have z := table0 t i j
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
def lim (t : Cut) (u : Tag) := if u.peel then 17+t.val else 0
def unit (t : Cut) (u : Tag) := 1800*(price t u).T / area u.i
def budget (t : Cut) (u : Tag) := lim t u * unit t u
def ask (t : Cut) (m n : Nat) (u : Tag) := (m-1)*(price t u).w+n*(price t u).cross
def left (t : Cut) (u : Tag) :=
  1800*(param t).rate*density u.i + allowance t u + budget t u
def quota (t : Cut) (m : Nat) (i : Kind) : Nat :=
  match t.val,m with
  | 0, 0 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | 0, 1 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | 0, 2 => [0, 500000, 101335, 72188, 168350, 226400][i.val]?.getD 0
  | 0, 3 => [666666, 1000000, 384341, 144376, 392816, 452800][i.val]?.getD 0
  | 0, 4 => [1333333, 1500000, 884341, 544376, 792816, 786133][i.val]?.getD 0
  | 0, 5 => [1500000, 2000000, 1384341, 944376, 1192816, 1119466][i.val]?.getD 0
  | 0, 6 => [1600000, 2000000, 1534341, 1344376, 1592816, 1452800][i.val]?.getD 0
  | 0, 7 => [1666666, 2000000, 1634341, 1477709, 1726149, 1786133][i.val]?.getD 0
  | 0, 8 => [2000000, 2000000, 1866339, 1811042, 2000000, 2000000][i.val]?.getD 0
  | 0, 9 => [2000000, 2000000, 1866339, 1811042, 2000000, 2000000][i.val]?.getD 0
  | 0, 10 => [2000000, 2000000, 1890148, 1858661, 2000000, 2000000][i.val]?.getD 0
  | 0, 11 => [2000000, 2000000, 1908006, 1894376, 2000000, 2000000][i.val]?.getD 0
  | 0, 12 => [2000000, 2000000, 1921894, 1922153, 2000000, 2000000][i.val]?.getD 0
  | 0, 13 => [2000000, 2000000, 1933006, 1944376, 2000000, 2000000][i.val]?.getD 0
  | 0, 14 => [2000000, 2000000, 1942096, 1962557, 2000000, 2000000][i.val]?.getD 0
  | 0, 15 => [2000000, 2000000, 1949672, 1977709, 2000000, 2000000][i.val]?.getD 0
  | 0, 16 => [2000000, 2000000, 1956082, 1990529, 2000000, 2000000][i.val]?.getD 0
  | 0, 17 => [2000000, 2000000, 1961577, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 18 => [2000000, 2000000, 1966339, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 19 => [2000000, 2000000, 1970506, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 20 => [2000000, 2000000, 1974182, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 21 => [2000000, 2000000, 1977450, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 22 => [2000000, 2000000, 1980374, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 23 => [2000000, 2000000, 1983006, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 24 => [2000000, 2000000, 1985386, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 25 => [2000000, 2000000, 1987551, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 0, 26 => [2000000, 2000000, 1989527, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 0 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | 1, 1 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | 1, 2 => [47418, 0, 131030, 290679, 187722, 233910][i.val]?.getD 0
  | 1, 3 => [547418, 500000, 409728, 690590, 521016, 633820][i.val]?.getD 0
  | 1, 4 => [1047418, 1000000, 992728, 1190590, 938016, 951730][i.val]?.getD 0
  | 1, 5 => [1547418, 1500000, 1492728, 1690590, 1438016, 1451730][i.val]?.getD 0
  | 1, 6 => [2000000, 1750000, 1861698, 1833336, 1938016, 1951730][i.val]?.getD 0
  | 1, 7 => [2000000, 1750000, 1861698, 1833336, 1938016, 1967820][i.val]?.getD 0
  | 1, 8 => [2000000, 1800000, 1911698, 1933336, 2000000, 2000000][i.val]?.getD 0
  | 1, 9 => [2000000, 1833333, 1945031, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 10 => [2000000, 1857142, 1968840, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 11 => [2000000, 1875000, 1986698, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 12 => [2000000, 1888888, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 13 => [2000000, 1900000, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 14 => [2000000, 1909090, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 15 => [2000000, 1916666, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 16 => [2000000, 1923076, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 17 => [2000000, 1928571, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 18 => [2000000, 1933333, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 19 => [2000000, 1937500, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 20 => [2000000, 1941176, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 21 => [2000000, 1944444, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 22 => [2000000, 1947368, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 23 => [2000000, 1950000, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 24 => [2000000, 1952380, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 25 => [2000000, 1954545, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | 1, 26 => [2000000, 1956521, 2000000, 2000000, 2000000, 2000000][i.val]?.getD 0
  | _,_ => 0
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
def raw (t : Cut) (p : Pair) := charge t (one p) (two p) p.f p.r p.c
def gain (t : Cut) (p : Pair) := credit t (one p) (two p) p.r p.c
theorem billMono (p : Price) (h k : Nat) (r c : Bool) (u v : Side) (n m : Nat)
    (hu : inside n h ≤ u.e+u.f) (hv : inside m k ≤ v.e+v.f) :
    bill (lite p) h k r c (small n h) (small m k) ≤ bill p h k r c u v := by
  have := Nat.mul_le_mul_left (p.p*k) hu
  have := Nat.mul_le_mul_left (p.r*h) hv
  simp only [bill,lite,small,Nat.add_zero,Nat.mul_zero,Nat.zero_mul]
  omega

theorem rawPair (t : Cut) (p : Pair) : req t p ≤ raw t p + gain t p := by
  have z := pairTable t p.i p.j p.ord p.f p.s p.w p.x p.y
  simp only [verify,p.legal,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.all_eq_true,
    basic,passes,decide_eq_true_eq] at z
  rcases z with z | z
  · obtain ⟨r1,r2,r3,r4⟩ := p.rowMin
    obtain ⟨c1,c2,c3,c4⟩ := p.colMin
    simp only [req,raw,gain,one,two,value,charge,plain,credit,r1,c1,r2,c2,baseAxis] at *
    refine Nat.le_trans z (Nat.add_le_add (Nat.add_le_add (billMono _ _ _ _ _ _ _ _ _ r4 c4) ?_) (Nat.le_refl _))
    split
    · exact billMono _ _ _ _ _ _ _ _ _ c3 r3
    · exact billMono _ _ _ _ _ _ _ _ _ r3 c3
  · exact z _ p.row _ p.col

-- Set core-core bills aside for the record calculation.
def cost (t : Cut) (p : Pair) := if p.s || p.w then raw t p else 0
theorem free : ∀ t : Cut, ∀ i : Kind, (price t ⟨i,false⟩).w=0 := by decide
theorem pair (t : Cut) (p : Pair) : req t p ≤ cost t p + gain t p := by
  unfold cost
  split
  · exact rawPair t p
  · rename_i h
    have s : p.s=false := by cases e : p.s <;> simp_all
    have w : p.w=false := by cases e : p.w <;> simp_all
    simp [req,value,one,two,s,w,free]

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
theorem zero {α : Type} (xs : List α) : tot xs (fun _ => 0) = 0 := by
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
  repaid : Nat
  space : 1800*(tot (ps++qs) (cost t) + repaid) ≤ tot cs (cap t)
  edges : tot ps (send t (fun _ => true)) + tot qs (send t (fun _ => false)) = tot rs (spent t)
  areas : tot cs (cash t) = 1800*tot rs (full t)

theorem master (t : Cut) (d : Data t) (small : ∀ v ∈ d.rs, v.paid≤lim t v.tag) :
    (param t).rate*tot d.cs vol + d.cs.length*(param t).gain + tot d.cs (reserve t) + d.repaid ≤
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

-- A repeated sender is assigned to one of its equal axes. An internal
-- partner step is a different loss and uses a slot on BOTH axes.
structure Inc where
  i : Kind
  u : Fin 2
  v : Fin 2
  b : Fin 3
def rep (x : Inc) := x.u.val+x.v.val
def valid (m : Nat) (x : Inc) : Bool :=
  rep x ≤ m-1 && 2*rep x+x.b.val ≤ 2*m-2 &&
    2*x.u.val+x.b.val ≤ a x.i-3 && 2*x.v.val+x.b.val ≤ b x.i-3

def labelCost (p : Price) (r c u v : Nat) := p.p*r+p.r*c+p.q*u+p.s*v
def refund (t : Cut) (x : Inc) :=
  labelCost (price t ⟨x.i,false⟩) (2*x.u.val+x.b.val) (2*x.v.val+x.b.val) x.u.val x.v.val

theorem slotBound (t : Cut) (x : Inc) (r c u v : Nat)
    (hr : 2*x.u.val+x.b.val ≤ r) (hc : 2*x.v.val+x.b.val ≤ c)
    (hu : x.u.val≤u) (hv : x.v.val≤v) :
    refund t x ≤ labelCost (price t ⟨x.i,false⟩) r c u v :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hc))
      (Nat.mul_le_mul_left _ hu)) (Nat.mul_le_mul_left _ hv)

-- In the 18-core small cells are weighted by the receiver. Everywhere
-- else normalize on the sending side before deducting internal steps.
def base (t : Cut) := if t.val=0 then 6 else 4
def smallTable (t : Cut) (m : Nat) := (t.val==0 && m≤7)
def reps6 (x : Inc) := (if a x.i=6 then x.u.val else 0) + (if b x.i=6 then x.v.val else 0)
def center6 (x : Inc) := if rep x=2 then reps6 x else 0
def shift (t : Cut) (m : Nat) := if t.val=1 ∧ m=3 then 83000 else 0
def gross (t : Cut) (m : Nat) (x : Inc) :=
  if smallTable t m then (2*m-2-2*rep x)*(W/max (a x.i) (m-1))
  else 2*min (base t) (m-1-rep x)*(W/base t)
def loss (t : Cut) (m : Nat) (x : Inc) :=
  if smallTable t m then x.b.val*(W/max (a x.i) (m-1))
  else x.b.val*(W/max (base t) (m-3))

theorem units : ∀ n : Fin 27, 3≤n.val → n.val≤25 →
    n.val*(W/n.val)=W := by decide +kernel

theorem weights : ∀ t : Cut, ∀ m n : Fin 27, n.val≤m.val-1 → m.val-3≤n.val →
    ∀ i : Kind,
    (smallTable t m.val=true →
      n.val*(W/max (a i) (m.val-1)) ≤ W ∧ a i*(W/max (a i) (m.val-1)) ≤ W) ∧
    (smallTable t m.val=false →
      n.val*(W/max (base t) n.val)=min (base t) n.val*(W/base t) ∧
      W/max (base t) n.val ≤ W/max (base t) (m.val-3) ∧
      base t*(W/max (base t) n.val) ≤ W) := by decide +kernel

theorem marks : ∀ t : Cut, ∀ m : Fin 27, ∀ i : Kind, ∀ u v : Fin 2, ∀ h : Fin 3,
    valid m.val ⟨i,u,v,h⟩ = true →
    W*(quota t m.val i + shift t m.val * reps6 ⟨i,u,v,h⟩) +
      1000000*loss t m.val ⟨i,u,v,h⟩ ≤ 1000000*gross t m.val ⟨i,u,v,h⟩ +
      W*(refund t ⟨i,u,v,h⟩ + 2*shift t m.val*center6 ⟨i,u,v,h⟩) := by decide +kernel

-- Each axis code is zero for no assignment, 1..3 for the omitted vertex
-- plus one, or 4..6 for the same choice with axis length six.
def touches (r : Fin 7) (i : Nat) := r.val != 0 && (r.val-1)%3 != i
def sixEnds (r c : Fin 7) (i : Nat) :=
  (if 4≤r.val ∧ touches r i then 1 else 0) + (if 4≤c.val ∧ touches c i then 1 else 0)
def central (r c : Fin 7) (i : Nat) :=
  if touches r i && touches c i then sixEnds r c i else 0
def sum3 (f : Nat → Nat) := f 0+f 1+f 2
def different (r c : Fin 7) := r.val=0 ∨ c.val=0 ∨ (r.val-1)%3 ≠ (c.val-1)%3
instance (r c : Fin 7) : Decidable (different r c) := by unfold different; infer_instance
theorem triple : ∀ r c : Fin 7, different r c →
    2*sum3 (central r c) ≤ sum3 (sixEnds r c) := by decide +kernel

structure Ends (c : Cell) where
  xs : List Inc
  kinds : xs.map Inc.i=c.xs
  legal : ∀ x ∈ xs, valid c.xs.length x=true
  six : c.xs.length=3 → ∃ r s, different r s ∧ tot xs reps6=sum3 (sixEnds r s) ∧
    tot xs center6=sum3 (central r s)
  amount : Nat

def accounted (t : Cut) (c : Cell) (e : Ends c) :=
  tot e.xs (gross t c.xs.length) ≤ e.amount+tot e.xs (loss t c.xs.length)

theorem correction (t : Cut) (c : Cell) (e : Ends c) :
    2*shift t c.xs.length * tot e.xs center6 ≤ shift t c.xs.length * tot e.xs reps6 := by
  unfold shift
  split
  · rename_i h
    obtain ⟨r,s,k,a,b⟩ := e.six h.2
    have := triple r s k
    omega
  · simp

theorem lower (t : Cut) (c : Cell) (e : Ends c) (h : accounted t c e) :
    W*floorSum t c ≤ 1000000*e.amount+W*tot e.xs (refund t) := by
  let m := c.xs.length
  have L : m<27 := by unfold m; have := c.size; omega
  have step (xs : List Inc) (k : ∀ x ∈ xs, valid m x=true) :
      W*(tot (xs.map Inc.i) (quota t m) + shift t m*tot xs reps6) +
      1000000*tot xs (loss t m) ≤
      1000000*tot xs (gross t m)+W*(tot xs (refund t)+2*shift t m*tot xs center6) := by
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      have z : W*(quota t m x.i + shift t m*reps6 x) + 1000000*loss t m x ≤
          1000000*gross t m x + W*(refund t x+2*shift t m*center6 x) :=
        marks t ⟨m,L⟩ x.i x.u x.v x.b (k x (by simp))
      have y := ih (by intro x hx; exact k _ (by simp [hx]))
      simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at y z ⊢
      unfold W at *
      omega
  have k := step e.xs e.legal
  rw [e.kinds,Nat.mul_add,Nat.mul_add] at k
  have a := correction t c e
  unfold m W at *
  unfold floorSum
  unfold accounted at h
  omega
-- The same list of records with either the actual endpoint or its owner on the left.
def project (owner : Nat → Nat) (p : Link) : Link := ((owner p.1.1,p.1.2),p.2)
def deg (g : List Link) (y : Nat) := tot g (fun p => if p.1.2=y then 1 else 0)

structure Site where
  cell : Cell
  out : Ends cell
  g : List Link
  owner : Nat → Nat
  endpoints : List Nat
  distinct : endpoints.Nodup
  support : ∀ p ∈ g, p.1.1 ∈ endpoints
  used : ∀ x ∈ endpoints, ∃ p ∈ g, p.1.1=x
  simple : (g.map Prod.fst).Nodup
  perLink : ∀ p ∈ g, 3*mass p ≤ W
  perEdge : ∀ x, load g Prod.fst x ≤ W
  perOwner : ∀ x, load (g.map (project owner)) Prod.fst x ≤ 2*W
  atMostSix : ∀ y, deg g y ≤ 6
  rows : ∀ m, fits m ((g.map (project owner)).map Prod.fst) → m.length≤cell.xs.length

def incoming (s : Site) := tot s.g mass
def outgoing (s : Site) := s.out.amount
def saved (t : Cut) (s : Site) := tot s.out.xs (refund t)
def height (s : Site) := (incoming s + (2*W-1))/(2*W)
def excess (s : Site) := height s-9
def flag (s : Site) := if 10≤height s then 1 else 0
def mixedFloor (k : Nat) := k*(k-1)/2 - k/2
def paths (s : Site) := mixedFloor s.endpoints.length

theorem projectEq (owner : Nat → Nat) (g : List Link) (y : Nat) :
    tot (g.map (project owner)) mass=tot g mass ∧
    load (g.map (project owner)) Prod.snd y=load g Prod.snd y := by
  induction g with
  | nil => exact ⟨rfl,rfl⟩
  | cons e g ih =>
    simp only [tot,load,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem colBound (s : Site) (y : Nat) :
    3*load s.g Prod.snd y ≤ W*deg s.g y := by
  suffices ∀ g : List Link, (∀ p ∈ g, 3*mass p ≤ W) → 3*load g Prod.snd y ≤ W*deg g y from
    this s.g s.perLink
  intro g
  induction g with
  | nil => simp [load,tot,deg]
  | cons p g ih =>
    intro h
    have z := ih (by intro q hq; exact h _ (by simp [hq]))
    have b := h p (by simp)
    simp only [deg,load,tot,List.map_cons,List.sum_cons,Nat.mul_add] at z ⊢
    split <;> omega

theorem atMiddle (s : Site) :
    (∃ m, fits m ((s.g.map (project s.owner)).map Prod.fst) ∧ height s ≤ m.length) ∧
    height s ≤ s.cell.xs.length ∧ 2*height s ≤ s.endpoints.length+1 := by
  have col (y : Nat) : load (s.g.map (project s.owner)) Prod.snd y ≤ 2*W := by
    rw [(projectEq s.owner s.g y).2]
    have := colBound s y
    have := s.atMostSix y
    unfold W at *
    omega
  obtain ⟨m,h,k⟩ := round _ s.perOwner col
  rw [(projectEq s.owner s.g 0).1] at k
  have z : height s ≤ m.length := by unfold height incoming; unfold W at *; omega
  refine ⟨⟨m,h,z⟩,Nat.le_trans z (s.rows m h),?_⟩
  have c : covers s.endpoints [] (s.g.map Prod.fst) := by
    intro p hp
    obtain ⟨e,b,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (s.support e b)
  have u := charge s.g s.endpoints [] c
  have aux (xs : List Nat) : tot xs (load s.g Prod.fst) ≤ W*xs.length := by
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      have := s.perEdge x
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at ih ⊢
      omega
  have a := aux s.endpoints
  change tot s.g mass ≤ tot s.endpoints (load s.g Prod.fst)+0 at u
  unfold height incoming
  unfold W at *
  omega

-- Remove duplicate cover vertices before using any receiver fee.
theorem trim (xs : List Nat) : ∃ ys, xs ⊆ ys ∧ ys.Nodup ∧ ys.length≤xs.length := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,h,k,z⟩ := ih
    by_cases w : x ∈ ys
    · exact ⟨ys,List.cons_subset.mpr ⟨w,h⟩,k,by simp; omega⟩
    · exact ⟨x::ys,List.cons_subset_cons x h,List.nodup_cons.mpr ⟨w,k⟩,by simpa⟩

theorem actual (k same : Nat) (paired : 2*same ≤ k) :
    mixedFloor k ≤ k*(k-1)/2-same := by unfold mixedFloor; omega

theorem monotone (n k : Nat) (h : n≤k) : mixedFloor n ≤ mixedFloor k := by
  induction k with
  | zero => have : n=0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : n≤k
    · apply Nat.le_trans (ih e)
      cases k with
      | zero => decide
      | succ k =>
        unfold mixedFloor
        simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]
        omega
    · have : n=k+1 := by omega
      rw [this]; exact Nat.le_refl _

theorem constants : ∀ h : Fin 27,
    64*(h.val-9) ≤ mixedFloor (2*h.val-1) ∧
    (10≤h.val → 162≤mixedFloor (2*h.val-1)) := by decide +kernel

theorem point (s : Site) : 64*excess s ≤ paths s ∧ excess s ≤ 17*flag s ∧
    (10≤height s → 19≤s.endpoints.length ∧ 162≤paths s) := by
  obtain ⟨_,a,b⟩ := atMiddle s
  have := s.cell.size
  have z : 64*(height s-9)≤mixedFloor (2*height s-1) ∧
      (10≤height s → 162≤mixedFloor (2*height s-1)) := constants ⟨height s,by omega⟩
  have u := monotone (2*height s-1) s.endpoints.length (by omega)
  unfold flag paths excess
  split <;> omega

theorem top (t : Cut) (ss : List Site) :
    1000000*tot ss incoming ≤
      W*(tot (ss.map Site.cell) (reserve t)+2000000*tot ss excess) := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have u := (atMiddle s).2.1
    have z : 1000000*incoming s ≤ W*(reserve t s.cell+2000000*excess s) := by
      unfold excess reserve
      rw [(by decide : ∀ u : Cut, (param u).r=9) t]
      change 1000000*incoming s ≤ W*(2000000*min s.cell.xs.length 9+2000000*(height s-9))
      unfold height at *
      unfold W at *
      omega
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih z ⊢
    unfold W at *
    omega

theorem bottom (t : Cut) (ss : List Site) (ok : ∀ s ∈ ss, accounted t s.cell s.out) :
    W*tot (ss.map Site.cell) (floorSum t) ≤ 1000000*tot ss outgoing+W*tot ss (saved t) := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have := lower t s.cell s.out (ok s (by simp))
    have y := ih (by intro a ha; exact ok a (by simp [ha]))
    clear ih
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add,outgoing,saved] at *
    unfold W at *
    omega

def supported (t : Cut) (s : Site) :=
  if t.val=0 then ∀ y, load s.g Prod.snd y ≤ W
  else ∀ p ∈ s.g, 4*mass p ≤ W
structure Ledger (t : Cut) where
  table : Data t
  bound : ∀ v ∈ table.rs, v.paid≤lim t v.tag
  sites : List Site
  ok : ∀ s ∈ sites, accounted t s.cell s.out
  gate : ∀ s ∈ sites, supported t s
  align : sites.map Site.cell=table.cs
  transfer : tot sites outgoing = tot sites incoming
  repayments : tot sites (saved t) = table.repaid

def D {t : Cut} (g : Ledger t) := tot g.table.cs vol
def C {t : Cut} (g : Ledger t) := g.table.cs.length
def X {t : Cut} (g : Ledger t) := tot g.sites excess
def B {t : Cut} (g : Ledger t) := tot g.sites flag
def M {t : Cut} (g : Ledger t) := tot g.sites paths

theorem countAll (ss : List Site) :
    64*tot ss excess ≤ tot ss paths ∧ tot ss excess ≤ 17*tot ss flag := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    obtain ⟨a,b,_⟩ := point s
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

-- Endpoint matching and two receiver slots per endpoint.
def twice (g : List Link) : List Link :=
  g.flatMap fun p => [((2*p.1.1,p.1.2),p.2),((2*p.1.1+1,p.1.2),p.2)]

theorem twiceMass (g : List Link) (y : Nat) :
    tot (twice g) mass=2*tot g mass ∧ load (twice g) Prod.snd y=2*load g Prod.snd y := by
  induction g with
  | nil => simp [twice,tot,load]
  | cons p g ih =>
    simp only [tot,load,twice,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,mass,Nat.mul_add] at ih ⊢
    omega

theorem twiceLeft (g : List Link) (x : Nat) :
    load (twice g) Prod.fst x=load g Prod.fst (x/2) := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    simp only [tot,load,twice,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,mass] at ih ⊢
    split <;> split <;> split <;> omega

-- The right side of an integral cover is deduplicated. A fee is needed
-- only for its receivers whose load exceeds one unit.
theorem withFee (g : List Link) (fee : Nat → Nat)
    (left : ∀ x, load g Prod.fst x≤W)
    (right : ∀ y, 4*load g Prod.snd y ≤ W*(4+fee y)) :
    ∃ m ys, fits m (g.map Prod.fst) ∧ ys.Nodup ∧ ys.length≤m.length ∧
      4*tot g mass ≤ W*(4*m.length+tot ys fee) := by
  obtain ⟨m,l,r,hm,hc,sz⟩ := dual (g.map Prod.fst)
  obtain ⟨ys,sub,nd,le⟩ := trim r
  have c : covers l ys (g.map Prod.fst) := by
    intro e he
    exact Or.imp_right (fun a => sub a) (hc e he)
  have k := charge _ l ys c
  have lp (vs : List Nat) : tot vs (load g Prod.fst) ≤ W*vs.length := by
    induction vs with
    | nil => simp [tot]
    | cons x xs ih =>
      have := left x
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at ih ⊢
      omega
  have rp (vs : List Nat) :
      4*tot vs (load g Prod.snd) ≤ W*(4*vs.length+tot vs fee) := by
    induction vs with
    | nil => simp [tot]
    | cons y vs ih =>
      have := right y
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at ih ⊢
      unfold W at *
      omega
  have := lp l
  have := rp ys
  refine ⟨m,ys,hm,nd,by omega,?_⟩
  unfold W at *
  omega

theorem spread18 (s : Site) (ok : supported 0 s) (hi : 10≤height s) :
    ∃ m, fits m (s.g.map Prod.fst) ∧ 19≤m.length := by
  have b : ∀ y, load s.g Prod.snd y≤W := ok
  obtain ⟨m,ys,h,_,_,w⟩ := withFee s.g (fun _ => 0) s.perEdge (by
    intro y
    have := b y
    change 4*load s.g Prod.snd y ≤ W*4
    omega)
  rw [zero] at w
  unfold height incoming at hi
  unfold W at *
  exact ⟨m,h,by omega⟩

def hit5 (s : Site) (y : Nat) := if 5≤deg s.g y then 1 else 0
def internalPairs (s : Site) (y : Nat) := mixedFloor (deg s.g y)
def fee1 (s : Site) (y : Nat) := deg s.g y-4
def fee2 (s : Site) (y : Nat) := 2*(deg s.g y-2)
theorem feeCheck : ∀ d : Fin 7,
    (d.val-4≤2*(if 5≤d.val then 1 else 0)) ∧
    6*(d.val-4)≤mixedFloor d.val ∧ 2*(d.val-2)≤mixedFloor d.val := by decide +kernel

theorem fees (s : Site) (xs : List Nat) :
    tot xs (fee1 s) ≤ 2*tot xs (hit5 s) ∧
    6*tot xs (fee1 s)≤tot xs (internalPairs s) ∧
    tot xs (fee2 s)≤tot xs (internalPairs s) := by
  induction xs with
  | nil => simp [tot]
  | cons y xs ih =>
    have h := s.atMostSix y
    have z : fee1 s y ≤ 2*hit5 s y ∧ 6*fee1 s y ≤ internalPairs s y ∧
        2*(deg s.g y-2) ≤ internalPairs s y := feeCheck ⟨deg s.g y,Nat.lt_succ_of_le h⟩
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add,fee2] at ih ⊢
    omega

theorem quarter (s : Site) (ok : supported 1 s) (y : Nat) :
    4*load s.g Prod.snd y ≤ W*deg s.g y := by
  suffices ∀ g : List Link, (∀ p ∈ g, 4*mass p ≤ W) → 4*load g Prod.snd y ≤ W*deg g y from
    this s.g ok
  intro g
  induction g with
  | nil => simp [load,tot,deg]
  | cons p g ih =>
    intro h
    have z := ih (by intro q hq; exact h _ (by simp [hq]))
    have b := h p (by simp)
    simp only [deg,load,tot,List.map_cons,List.sum_cons,Nat.mul_add] at z ⊢
    split <;> omega

theorem standard19 (s : Site) (ok : supported 1 s) (hi : 10≤height s) :
    ∃ m ys, fits m (s.g.map Prod.fst) ∧ ys.Nodup ∧
      19≤m.length+ys.length ∧ 13≤m.length ∧
      73≤4*m.length+tot ys (fee1 s) ∧
      73≤4*m.length+2*tot ys (hit5 s) ∧
      440≤24*m.length+tot ys (internalPairs s) := by
  obtain ⟨m,ys,h,nd,lenY,z⟩ := withFee s.g (fee1 s) s.perEdge (by
    intro y
    have := quarter s ok y
    unfold fee1 W at *
    omega)
  have f := fees s ys
  have len (xs : List Nat) : tot xs (hit5 s)≤xs.length := by
    induction xs with
    | nil => simp [tot]
    | cons y xs ih =>
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      unfold hit5 at *
      split <;> omega
  have := len ys
  have bill (xs : List Nat) : ∃ b, 6*tot xs (fee1 s)≤4*b ∧ 4*b≤tot xs (internalPairs s) := by
    induction xs with
    | nil => exact ⟨0,by simp [tot]⟩
    | cons y xs ih =>
      obtain ⟨b,u,v⟩ := ih
      have k : ∀ n : Fin 7, 6*(n.val-4)≤4*(mixedFloor n.val/4) := by decide
      have j : 6*fee1 s y≤4*(internalPairs s y/4) :=
        k ⟨deg s.g y,Nat.lt_succ_of_le (s.atMostSix y)⟩
      refine ⟨b+internalPairs s y/4,?_⟩
      simp only [tot,List.map_cons,List.sum_cons] at u v ⊢
      omega
  obtain ⟨b,u,v⟩ := bill ys
  unfold height incoming at hi
  unfold W at *
  exact ⟨m,ys,h,nd,by omega⟩

theorem doubled19 (s : Site) (ok : supported 1 s) (hi : 10≤height s) :
    ∃ m ys, fits m ((twice s.g).map Prod.fst) ∧ ys.Nodup ∧
      146≤4*m.length+tot ys (internalPairs s) ∧
      146≤4*m.length+tot ys (fee2 s) := by
  obtain ⟨m,ys,h,nd,lenY,z⟩ := withFee (twice s.g) (fee2 s)
    (by intro x; rw [twiceLeft]; exact s.perEdge _)
    (by
      intro y
      rw [(twiceMass s.g y).2]
      have := quarter s ok y
      unfold fee2 W at *
      omega)
  rw [(twiceMass s.g 0).1] at z
  have even (v : List Nat) : ∃ a, tot v (fee2 s)=2*a := by
    induction v with
    | nil => exact ⟨0,rfl⟩
    | cons y v ih =>
      obtain ⟨a,h⟩ := ih
      refine ⟨a+(deg s.g y-2),?_⟩
      simp only [tot,List.map_cons,List.sum_cons,fee2] at h ⊢
      omega
  have := even ys
  have f := fees s ys
  unfold height incoming at hi
  unfold W at *
  exact ⟨m,ys,h,nd,by omega⟩

theorem main (t : Cut) (g : Ledger t) :
    (param t).rate*D g+C g*(param t).gain ≤ C g*(28*(param t).rate)+2000000*X g ∧
    64*X g ≤ M g ∧ X g ≤ 17*B g := by
  have z := top t g.sites
  have q := bottom t g.sites g.ok
  rw [g.align,g.transfer,g.repayments] at q
  rw [g.align] at z
  have k := master t g.table g.bound
  refine ⟨?_,countAll g.sites⟩
  unfold W at *
  unfold D C X
  omega

theorem dense18 (g : Ledger 0) :
    (C g=3136 → 87624≤D g → 1≤B g) ∧
    (C g=3136 → 87638≤D g → 5≤X g ∧ 1≤B g ∧ 320≤M g) ∧
    (C g=3136 → 87808≤D g → 63≤X g ∧ 4≤B g ∧ 4032≤M g) ∧
    (C g=290472000 → 8133216000≤D g → 5805229≤X g ∧ 341485≤B g ∧ 371534656≤M g) := by
  have z := main 0 g
  simp only [param,Fin.val_zero] at z
  omega

theorem dense19 (g : Ledger 1) :
    (C g=3136 → 87702≤D g → 1≤B g) ∧
    (C g=3136 → 87808≤D g → 35≤X g ∧ 3≤B g ∧ 2240≤M g) ∧
    (C g=290472000 → 8133216000≤D g → 3234551≤X g ∧ 190268≤B g ∧ 207011264≤M g) := by
  have z := main 1 g
  change 654896*D g+C g*22271 ≤ C g*(28*654896)+2000000*X g ∧
    64*X g ≤ M g ∧ X g ≤ 17*B g at z
  omega

theorem findSite {t : Cut} (g : Ledger t) (h : 1≤B g) :
    ∃ s ∈ g.sites, 10≤height s := by
  unfold B at h
  suffices ∀ xs : List Site, 1≤tot xs flag → ∃ s ∈ xs, 10≤height s from this g.sites h
  intro xs
  induction xs with
  | nil => simp [tot]
  | cons s xs ih =>
    intro k
    by_cases e : 10≤height s
    · exact ⟨s,by simp,e⟩
    change 1≤flag s+tot xs flag at k
    simp only [flag,e,if_false,Nat.zero_add] at k
    obtain ⟨y,a,b⟩ := ih k
    exact ⟨y,by simp [a],b⟩

theorem atBase18 (g : Ledger 0) (c : C g=3136) (d : 87624≤D g) :
    ∃ s ∈ g.sites, ∃ m, fits m (s.g.map Prod.fst) ∧ 19≤m.length := by
  obtain ⟨s,h,k⟩ := findSite g ((dense18 g).1 c d)
  exact ⟨s,h,spread18 s (g.gate _ h) k⟩

theorem atBase19 (g : Ledger 1) (c : C g=3136) (d : 87702≤D g) :
    ∃ s ∈ g.sites, (∃ m ys, fits m (s.g.map Prod.fst) ∧ ys.Nodup ∧
      13≤m.length ∧ 73≤4*m.length+2*tot ys (hit5 s) ∧
      440≤24*m.length+tot ys (internalPairs s)) ∧
      (∃ m ys, fits m ((twice s.g).map Prod.fst) ∧ ys.Nodup ∧
      146≤4*m.length+tot ys (internalPairs s)) := by
  obtain ⟨s,h,k⟩ := findSite g ((dense19 g).1 c d)
  obtain ⟨m,ys,a,b,_,u,_,v,w⟩ := standard19 s (g.gate _ h) k
  obtain ⟨m',ys',a',b',v',_⟩ := doubled19 s (g.gate _ h) k
  exact ⟨s,h,⟨m,ys,a,b,u,v,w⟩,⟨m',ys',a',b',v'⟩⟩

theorem spread (d p q r : Nat) (big : 8133216000≤d)
    (a : d≤92625*87623+(244608-87623)*p)
    (b : d≤92625*87701+(244608-87701)*q)
    (c : d≤92625*87637+(244608-87637)*r) : 110≤p ∧ 64≤q ∧ 101≤r := by omega
theorem alternatives (d R A E : Nat) (earlier : 168*290472000+E ≤ 6*d+16*R+54*A) :
    (d≤92625*87623 → 102813750+E≤16*R+54*A) ∧
    (d≤92625*87701 → 59465250+E≤16*R+54*A) := by omega
end Flow
namespace Stars
open Sum
variable {V : Type}

-- Partner graph at a fixed base. The core predicate is fixed before deletions.
structure Base (V : Type) where
  edge : V → V → Prop
  core : Nat → V → Prop
  mass : Nat
  nested : ∀ v, core 19 v → core 18 v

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

theorem avoid (g : Base V) (p : Pick g) (d : 87624≤g.mass)
    (X : List V) (h : 29≤X.length ∧ X.length≤38) :
    ∃ s : Star g 19 (72-X.length) X, ∃ t : Star g 19 39 s.add,
    ∃ u : Star g 19 39 t.add, ∃ v : Star g 19 39 u.add, v.add.length=193 := by
  obtain ⟨s⟩ := p (72-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 39 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 39 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩

theorem reserve37 (g : Base V) (p : Pick g) (d : 87702≤g.mass)
    (X : List V) (h : 47≤X.length ∧ X.length≤63) :
    ∃ s : Star g 19 (90-X.length) X, ∃ t : Star g 19 30 s.add,
    ∃ u : Star g 19 30 t.add, ∃ v : Star g 19 39 u.add, v.add.length=193 := by
  obtain ⟨s⟩ := p (90-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 30 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 30 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩

theorem owners (o : Nat) :
    (19≤2*o → o≤19 → 29≤19+o ∧ 19+o≤38) ∧
    (37≤4*o → o≤26 → 47≤37+o ∧ 37+o≤63) := by omega
end Stars
namespace Six
-- Number the rows 0 to 5. Translate columns so the first entry is 0.
-- A jump of 1 in the next row or 2 two rows later would repeat
-- the receiver's own short path.
def skip (a b c : Nat) := (a+1)%6 != b && (a+2)%6 != c
def allowed (a b c d e : Nat) :=
  skip 0 a b && skip a b c && skip b c d && skip c d e && skip d e 0 &&
  skip e 0 a && decide ([0,a,b,c,d,e].Nodup)

theorem antipodes : ∀ a b c d e : Fin 6,
    allowed a.val b.val c.val d.val e.val=true →
    c.val=3 ∧ d.val=(a.val+3)%6 ∧ e.val=(b.val+3)%6 := by decide +kernel

-- At most eighteen unordered antipodal pairs. At most thirty-six
-- residual class-22 pairs, of which each fifth or sixth contact uses one.
theorem limits (five six : Nat) (diam : 3*six≤18)
    (blocks : five+2*six≤36) : six≤6 ∧ five+six≤36 := by omega

def extra (n : Nat) := n-1
theorem repeated (a b c d : Nat) :
    a+b+c+d ≤ 4+extra a+extra b+extra c+extra d := by
  unfold extra
  omega
end Six

end S895

#print axioms S895.table0
#print axioms S895.pairTable
#print axioms S895.unitOK
#print axioms S895.cellTable
#print axioms S895.Geometry.mixed
#print axioms S895.Geometry.threeFree
#print axioms S895.Geometry.matrix
#print axioms S895.Bip.size
#print axioms S895.Bip.join
#print axioms S895.Bip.combine
#print axioms S895.Bip.dual
#print axioms S895.Sum.billMono
#print axioms S895.Sum.rawPair
#print axioms S895.Sum.free
#print axioms S895.Sum.pair
#print axioms S895.Sum.pairs
#print axioms S895.Sum.worst
#print axioms S895.Sum.regroup
#print axioms S895.Sum.expand
#print axioms S895.Sum.zero
#print axioms S895.Sum.cell
#print axioms S895.Sum.cells
#print axioms S895.Sum.funding
#print axioms S895.Sum.funded
#print axioms S895.Sum.capped
#print axioms S895.Sum.master
#print axioms S895.Flow.charge
#print axioms S895.Flow.sumLimit
#print axioms S895.Flow.round
#print axioms S895.Flow.slotBound
#print axioms S895.Flow.units
#print axioms S895.Flow.weights
#print axioms S895.Flow.marks
#print axioms S895.Flow.triple
#print axioms S895.Flow.correction
#print axioms S895.Flow.lower
#print axioms S895.Flow.projectEq
#print axioms S895.Flow.colBound
#print axioms S895.Flow.atMiddle
#print axioms S895.Flow.trim
#print axioms S895.Flow.actual
#print axioms S895.Flow.monotone
#print axioms S895.Flow.constants
#print axioms S895.Flow.point
#print axioms S895.Flow.top
#print axioms S895.Flow.bottom
#print axioms S895.Flow.countAll
#print axioms S895.Flow.twiceMass
#print axioms S895.Flow.twiceLeft
#print axioms S895.Flow.withFee
#print axioms S895.Flow.spread18
#print axioms S895.Flow.feeCheck
#print axioms S895.Flow.fees
#print axioms S895.Flow.quarter
#print axioms S895.Flow.standard19
#print axioms S895.Flow.doubled19
#print axioms S895.Flow.main
#print axioms S895.Flow.dense18
#print axioms S895.Flow.dense19
#print axioms S895.Flow.findSite
#print axioms S895.Flow.atBase18
#print axioms S895.Flow.atBase19
#print axioms S895.Flow.spread
#print axioms S895.Flow.alternatives
#print axioms S895.Stars.size
#print axioms S895.Stars.avoid
#print axioms S895.Stars.reserve37
#print axioms S895.Stars.owners
#print axioms S895.Six.antipodes
#print axioms S895.Six.limits
#print axioms S895.Six.repeated
