import Std
set_option maxHeartbeats 160000000
set_option maxRecDepth 50000
namespace S898

abbrev Kind := Fin 6
abbrev Cut := Fin 1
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

def param (_ : Cut) : Limit :=
  ⟨8, 861195, 1797175⟩

def entry (_ : Cut) (i : Kind) (peel : Bool) : Price := 
  match i.val + (if peel then 6 else 0) with
  | 0 => ⟨0, 0, 0, 0, 0, 170076, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 20000000, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 0, 0, 133161, 20000000, 0, 0, 0⟩
  | 3 => ⟨0, 0, 9724, 18481, 18438, 924, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 96831, 72624, 0, 58938, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 118721, 118721, 0, 0, 8831, 0, 0, 0⟩
  | 6 => ⟨573976, 1147952, 0, 286989, 0, 0, 0, 0, 0, 2295908⟩
  | 7 => ⟨234460, 681667, 92385, 187952, 0, 0, 20000000, 0, 0, 2272543⟩
  | 8 => ⟨223443, 633072, 59096, 59096, 0, 111334, 20000000, 0, 0, 2681317⟩
  | 9 => ⟨220267, 660827, 93377, 93377, 179097, 179097, 85842, 0, 0, 2199680⟩
  | 10 => ⟨223443, 666760, 157443, 118082, 52269, 0, 95893, 0, 0, 2681317⟩
  | _ => ⟨223443, 580518, 118721, 118721, 0, 0, 200616, 0, 0, 2681317⟩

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
def bridge (_ : Cut) (i j : Kind) : Nat :=
  match i.val with
  | 0 => [744052, 545978, 533988, 535924, 537228, 529783][j.val]?.getD 0
  | 1 => [521942, 375059, 363820, 365849, 367152, 359250][j.val]?.getD 0
  | 2 => [517634, 376452, 362685, 368336, 369323, 358480][j.val]?.getD 0
  | 3 => [565417, 413462, 401881, 403733, 405037, 397584][j.val]?.getD 0
  | 4 => [527897, 440727, 433709, 435484, 436561, 441624][j.val]?.getD 0
  | _ => [580518, 456218, 446886, 445760, 446886, 446886][j.val]?.getD 0

def tariff (t : Cut) (u v : Tag) :=
  if u.peel then
    if v.peel then
      if u.i.val=0 then (price t v).cross
      else if v.i.val=0 then (price t u).cross
      else (price t u).w + (price t v).w
    else bridge t v.i u.i
  else if v.peel then bridge t u.i v.i else 0
def value (t : Cut) (u v : Tag) (r c : Axis) :=
  tariff t u v*r.h*c.h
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
def lim (_ : Cut) (u : Tag) := if u.peel then 18 else 0
def unit (t : Cut) (u : Tag) := 1800*(price t u).T / area u.i
def budget (t : Cut) (u : Tag) := lim t u * unit t u
def left (t : Cut) (u : Tag) :=
  1800*(param t).rate*density u.i + allowance t u + budget t u
def rawQuota (dry : Bool) (m : Nat) (i : Kind) : Nat :=
  match dry,m with
  | false, 0 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | false, 1 => [0, 0, 0, 0, 0, 0][i.val]?.getD 0
  | false, 2 => [170076, 0, 133161, 37886, 193662, 237442][i.val]?.getD 0
  | false, 3 => [836742, 500000, 383161, 75772, 397848, 474884][i.val]?.getD 0
  | false, 4 => [1503409, 1000000, 883161, 475772, 797848, 808217][i.val]?.getD 0
  | false, 5 => [1670076, 1500000, 1383161, 875772, 1197848, 1141550][i.val]?.getD 0
  | false, 6 => [1770076, 1600000, 1533161, 1275772, 1597848, 1474884][i.val]?.getD 0
  | false, 7 => [1836742, 1666666, 1633161, 1409105, 1731181, 1808217][i.val]?.getD 0
  | false, 8 => [2000000, 1833333, 1833333, 1723076, 2000000, 2000000][i.val]?.getD 0
  | false, 9 => [2000000, 1833333, 1833333, 1723076, 2000000, 2000000][i.val]?.getD 0
  | false, 10 => [2000000, 1857142, 1857142, 1770695, 2000000, 2000000][i.val]?.getD 0
  | false, 11 => [2000000, 1875000, 1875000, 1806410, 2000000, 2000000][i.val]?.getD 0
  | false, 12 => [2000000, 1888888, 1888888, 1834187, 2000000, 2000000][i.val]?.getD 0
  | false, 13 => [2000000, 1900000, 1900000, 1856410, 2000000, 2000000][i.val]?.getD 0
  | false, 14 => [2000000, 1909090, 1909090, 1874591, 2000000, 2000000][i.val]?.getD 0
  | false, 15 => [2000000, 1916666, 1916666, 1889743, 2000000, 2000000][i.val]?.getD 0
  | false, 16 => [2000000, 1923076, 1923076, 1902563, 2000000, 2000000][i.val]?.getD 0
  | false, 17 => [2000000, 1928571, 1928571, 1913552, 2000000, 2000000][i.val]?.getD 0
  | false, 18 => [2000000, 1933333, 1933333, 1923076, 2000000, 2000000][i.val]?.getD 0
  | false, 19 => [2000000, 1937500, 1937500, 1931410, 2000000, 2000000][i.val]?.getD 0
  | false, 20 => [2000000, 1941176, 1941176, 1938762, 2000000, 2000000][i.val]?.getD 0
  | false, 21 => [2000000, 1944444, 1944444, 1945298, 2000000, 2000000][i.val]?.getD 0
  | false, 22 => [2000000, 1947368, 1947368, 1951146, 2000000, 2000000][i.val]?.getD 0
  | false, 23 => [2000000, 1950000, 1950000, 1956410, 2000000, 2000000][i.val]?.getD 0
  | false, 24 => [2000000, 1952380, 1952380, 1961171, 2000000, 2000000][i.val]?.getD 0
  | false, 25 => [2000000, 1954545, 1954545, 1965500, 2000000, 2000000][i.val]?.getD 0
  | false, 26 => [2000000, 1956521, 1956521, 1969453, 2000000, 2000000][i.val]?.getD 0
  | true, 0 => [170076, 0, 133161, 75772, 470472, 721157][i.val]?.getD 0
  | true, 1 => [170076, 0, 133161, 75772, 470472, 721157][i.val]?.getD 0
  | true, 2 => [170076, 0, 133161, 75772, 470472, 721157][i.val]?.getD 0
  | true, 3 => [836742, 500000, 383161, 75772, 470472, 721157][i.val]?.getD 0
  | true, 4 => [1503409, 1000000, 883161, 475772, 870472, 887823][i.val]?.getD 0
  | true, 5 => [1670076, 1500000, 1383161, 875772, 1270472, 1221157][i.val]?.getD 0
  | true, 6 => [1770076, 1600000, 1533161, 1275772, 1670472, 1554490][i.val]?.getD 0
  | true, 7 => [1836742, 1666666, 1633161, 1409105, 1803805, 1887823][i.val]?.getD 0
  | true, 8 => [2170076, 1833333, 1966494, 1742438, 2137138, 2221157][i.val]?.getD 0
  | true, 9 => [2170076, 1833333, 1966494, 1742438, 2137138, 2387823][i.val]?.getD 0
  | true, 10 => [2170076, 1857142, 1990303, 1790057, 2184757, 2435442][i.val]?.getD 0
  | true, 11 => [2170076, 1875000, 2008161, 1825772, 2220472, 2471157][i.val]?.getD 0
  | true, 12 => [2170076, 1888888, 2022049, 1853549, 2248249, 2498934][i.val]?.getD 0
  | true, 13 => [2170076, 1900000, 2033161, 1875772, 2270472, 2521157][i.val]?.getD 0
  | true, 14 => [2170076, 1909090, 2042251, 1893953, 2288653, 2539338][i.val]?.getD 0
  | true, 15 => [2170076, 1916666, 2049827, 1909105, 2303805, 2554490][i.val]?.getD 0
  | true, 16 => [2170076, 1923076, 2056237, 1921925, 2316625, 2567310][i.val]?.getD 0
  | true, 17 => [2170076, 1928571, 2061732, 1932914, 2327614, 2578299][i.val]?.getD 0
  | true, 18 => [2170076, 1933333, 2066494, 1942438, 2337138, 2587823][i.val]?.getD 0
  | true, 19 => [2170076, 1937500, 2070661, 1950772, 2345472, 2596157][i.val]?.getD 0
  | true, 20 => [2170076, 1941176, 2074337, 1958124, 2352824, 2603509][i.val]?.getD 0
  | true, 21 => [2170076, 1944444, 2077605, 1964660, 2359360, 2610045][i.val]?.getD 0
  | true, 22 => [2170076, 1947368, 2080529, 1970508, 2365208, 2615893][i.val]?.getD 0
  | true, 23 => [2170076, 1950000, 2083161, 1975772, 2370472, 2621157][i.val]?.getD 0
  | true, 24 => [2170076, 1952380, 2085541, 1980533, 2375233, 2625918][i.val]?.getD 0
  | true, 25 => [2170076, 1954545, 2087706, 1984862, 2379562, 2630247][i.val]?.getD 0
  | true, 26 => [2170076, 1956521, 2089682, 1988815, 2383515, 2634200][i.val]?.getD 0
  | _,_ => 0
def mode (_m n c : Nat) : Nat := if n+c=0 then 0 else 1
def coeff (m k : Nat) : Nat × Nat :=
  match m,k with
  | 0, 0 => (9507930, 9507930)
  | 0, 1 => (9507930, 9507930)
  | 1, 0 => (9507928, 9999992)
  | 1, 1 => (9507928, 9999992)
  | 2, 0 => (3595620, 9999992)
  | 2, 1 => (9507928, 9964859)
  | 3, 0 => (7314964, 9999992)
  | 3, 1 => (9507928, 9999992)
  | 4, 0 => (9835970, 8864517)
  | 4, 1 => (9507928, 9999992)
  | 5, 0 => (9852185, 9729637)
  | 5, 1 => (9507928, 9999992)
  | 6, 0 => (9507928, 9999992)
  | 6, 1 => (9555685, 9976113)
  | 7, 0 => (9728901, 9911602)
  | 7, 1 => (9829512, 9871358)
  | 8, 0 => (9794068, 9904611)
  | 8, 1 => (9959173, 9827657)
  | 9, 0 => (9881792, 9893173)
  | 9, 1 => (9976552, 9847690)
  | 10, 0 => (9951970, 9879982)
  | 10, 1 => (9999664, 9859542)
  | 11, 0 => (10009389, 9873452)
  | 11, 1 => (10019370, 9869709)
  | 12, 0 => (10057238, 9871562)
  | 12, 1 => (10035791, 9878711)
  | 13, 0 => (10097725, 9843617)
  | 13, 1 => (10075694, 9878868)
  | 14, 0 => (10132429, 9823408)
  | 14, 1 => (10061596, 9893724)
  | 15, 0 => (10162506, 9814261)
  | 15, 1 => (10071917, 9899999)
  | 16, 0 => (10188823, 9811160)
  | 16, 1 => (10080949, 9905607)
  | 17, 0 => (10212043, 9811501)
  | 17, 1 => (10088918, 9910641)
  | 18, 0 => (10232684, 9813837)
  | 18, 1 => (10109339, 9912513)
  | 19, 0 => (10251152, 9817329)
  | 19, 1 => (10113943, 9917118)
  | 20, 0 => (10267773, 9821470)
  | 20, 1 => (10118087, 9921261)
  | 21, 0 => (10282812, 9825948)
  | 21, 1 => (10121836, 9925010)
  | 22, 0 => (10296483, 9830568)
  | 22, 1 => (10118075, 9929551)
  | 23, 0 => (10308965, 9835206)
  | 23, 1 => (10128356, 9931530)
  | 24, 0 => (10320407, 9839784)
  | 24, 1 => (10131209, 9934383)
  | 25, 0 => (10330934, 9844254)
  | 25, 1 => (10133833, 9937007)
  | 26, 0 => (10340651, 9848587)
  | 26, 1 => (9507930, 9507930)
  | _,_ => (0,0)
def rebate (m n c : Nat) (i : Kind) :=
  let pair := coeff m (mode m n c)
  if i.val=0 then pair.1 else pair.2
def quota (_ : Cut) (m n c : Nat) (i : Kind) :=
  rawQuota (decide (n+c=0)) m i + rebate m n c i
def mainRes (m : Nat) := 2000000*min m 8
def guardRes (x : Nat) := 246030*min (2*x) 16
def guardBill (x : Nat) := 82010*(2*x*min 3 (x-2))

theorem rebateTable : ∀ m x k : Fin 27, x.val ≤ m.val → k.val ≤ 3 →
    x.val*(coeff m.val k.val).1 + (m.val-x.val)*(coeff m.val k.val).2 +
    guardRes x.val ≤ 10000000*m.val + guardBill x.val := by decide +kernel

theorem unitOK : ∀ t : Cut, ∀ i : Kind, ∀ s : Bool,
    unit t ⟨i,s⟩ * area i=1800*(price t ⟨i,s⟩).T ∧
    (price t ⟨i,false⟩).T=0 ∧ area i*density i≤72 ∧ density i≤3 := by decide


def special (t : Cut) (c : Nat) := c*((c-1)*(price t ⟨0,true⟩).w)
def fringe (t : Cut) (n c : Nat) (j : Kind) :=
  (n-1)*(price t ⟨j,true⟩).w+c*(price t ⟨j,true⟩).cross

def testCell (t : Cut) (m n c : Nat) (i j : Kind) :=
  m*left t ⟨i,false⟩ + n*left t ⟨j,true⟩ + c*left t ⟨0,true⟩ +
    1800*((param t).gain+mainRes m+10000000*m) ≤
  1800*(28*(param t).rate + special t c + n*(fringe t n c j + m*bridge t i j) +
    m*(c*bridge t i 0 + quota t m n c i))
instance (t : Cut) (m n c : Nat) (i j : Kind) : Decidable (testCell t m n c i j) := by
  unfold testCell
  infer_instance

def checkCells (t : Cut) (i : Kind) := ∀ j : Kind, j.val≠0 → ∀ m n : Fin 27, m.val+n.val≤26 →
    ((List.range (27-m.val-n.val)).all fun c => decide (testCell t m.val n.val c i j)) = true
instance (t : Cut) (i : Kind) : Decidable (checkCells t i) := by
  unfold checkCells
  infer_instance
theorem slice0 : ∀ t : Cut, checkCells t 0 := by decide +kernel
theorem slice1 : ∀ t : Cut, checkCells t 1 := by decide +kernel
theorem slice2 : ∀ t : Cut, checkCells t 2 := by decide +kernel
theorem slice3 : ∀ t : Cut, checkCells t 3 := by decide +kernel
theorem slice4 : ∀ t : Cut, checkCells t 4 := by decide +kernel
theorem slice5 : ∀ t : Cut, checkCells t 5 := by decide +kernel

theorem cellTable (t : Cut) (m n c : Nat) (h : m+n+c≤26) (i j : Kind) (hj : j.val≠0) :
    testCell t m n c i j := by
  have A : checkCells t i := by
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by revert i; decide
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl
    · exact slice0 t
    · exact slice1 t
    · exact slice2 t
    · exact slice3 t
    · exact slice4 t
    · exact slice5 t
  have B := A j hj ⟨m,by omega⟩ ⟨n,by omega⟩ (by simp; omega)
  rw [List.all_eq_true] at B
  exact of_decide_eq_true (B c (List.mem_range.mpr (by simp; omega)))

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
    simp [req,value,tariff,one,two,s,w]

theorem pairs (t : Cut) (vs : List Pair) :
    tot vs (req t) ≤ tot vs (cost t) + tot vs (gain t) := by
  induction vs with
  | nil => simp [tot]
  | cons p vs ih =>
    have := pair t p
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

-- Replace each colour by its most costly type for these two multiplicities.
theorem worst (xs : List Kind) (p q : Kind → Nat) (P : Kind → Prop)
    (z : Kind) (hz : P z) (good : ∀ j ∈ xs, P j) :
    ∃ i, P i ∧ tot xs p + xs.length*q i ≤ tot xs q + xs.length*p i := by
  induction xs with
  | nil => exact ⟨z,hz,by simp [tot]⟩
  | cons x xs ih =>
    obtain ⟨i,hp,h⟩ := ih (by intro j b; exact good j (by simp [b]))
    by_cases e : p x+q i≤q x+p i
    · refine ⟨i,hp,?_⟩
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
      omega
    · have z := Nat.mul_le_mul_left xs.length (show q x+p i≤p x+q i by omega)
      refine ⟨x,good x (by simp),?_⟩
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add] at *
      omega

structure Cell where
  xs : List Kind
  ys : List Kind
  count : Nat
  other : ∀ j ∈ ys, j.val≠0
  size : xs.length+ys.length+count ≤ 26

def line (c : Cell) (w : Tag → Nat) :=
  tot c.xs (fun i => w ⟨i,false⟩) + tot c.ys (fun i => w ⟨i,true⟩) + c.count*w ⟨0,true⟩
def vol (c : Cell) := line c (fun u => density u.i)
def cap (t : Cut) (c : Cell) := line c (allowance t)
def cash (t : Cut) (c : Cell) := line c (budget t)
def crossCost (t : Cut) (c : Cell) (i : Kind) :=
  c.count*bridge t i 0 + tot c.ys (bridge t i)
def load (t : Cut) (c : Cell) :=
  tot c.xs (crossCost t c) + tot c.ys (fringe t c.ys.length c.count) + special t c.count
def floorSum (t : Cut) (c : Cell) := tot c.xs (quota t c.xs.length c.ys.length c.count)
def reserve (_ : Cut) (c : Cell) := mainRes c.xs.length+10000000*c.xs.length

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

theorem linear (xs : List Kind) (n : Nat) (q : Kind → Nat) :
    tot xs (fun i => n*q i) = n*tot xs q := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

-- Count all unordered meetings at a cell before reducing the two lists.
def insideSum (f : Kind → Kind → Nat) : List Kind → Nat
  | [] => 0
  | x::xs => tot xs (f x)+insideSum f xs

theorem plusList (xs : List Kind) (p q : Kind → Nat) :
    tot xs (fun i => p i+q i) = tot xs p+tot xs q := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

theorem flatList (xs : List Kind) (a : Nat) : tot xs (fun _ => a) = xs.length*a := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem doubleList (xs : List Kind) (w : Kind → Nat) (f : Kind → Kind → Nat)
    (ok : ∀ i ∈ xs, ∀ j ∈ xs, f i j = w i+w j) :
    insideSum f xs = (xs.length-1)*tot xs w := by
  induction xs with
  | nil => simp [tot,insideSum]
  | cons x xs ih =>
    have h := ih (fun _ a _ b => ok _ (List.mem_cons_of_mem _ a) _ (List.mem_cons_of_mem _ b))
    have a : tot xs (f x)=tot xs (fun j => w x+w j) :=
      congrArg List.sum (List.map_congr_left (fun j e => ok _ (by simp) _ (List.mem_cons_of_mem _ e)))
    rw [insideSum,a,plusList,flatList,h,List.length_cons,Nat.add_sub_cancel]
    have k : tot xs w+(xs.length-1)*tot xs w=xs.length*tot xs w := by
      cases xs with
      | nil => simp [tot,insideSum]
      | cons i ys => simp only [List.length_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]; omega
    change _ = xs.length*(w x+tot xs w)
    rw [Nat.mul_add]
    omega

def outer (t : Cut) (i j : Kind) := tariff t ⟨i,true⟩ ⟨j,true⟩
def rawCell (t : Cut) (c : Cell) :=
  tot c.xs (fun i => c.count*tariff t ⟨i,false⟩ ⟨0,true⟩+
    tot c.ys (fun j => tariff t ⟨i,false⟩ ⟨j,true⟩)) +
  insideSum (outer t) c.ys + c.count*tot c.ys (outer t 0) +
  insideSum (outer t) (List.replicate c.count 0)

theorem selfPrice : ∀ t : Cut, outer t 0 0 = (price t ⟨0,true⟩).w+(price t ⟨0,true⟩).w := by decide

theorem counted (t : Cut) (c : Cell) (nonzero : ∀ j ∈ c.ys, j.val≠0) :
    rawCell t c = load t c := by
  have a := doubleList c.ys (fun i => (price t ⟨i,true⟩).w) (outer t)
    (fun i x j y => by simp [outer,tariff,nonzero _ x,nonzero _ y])
  have b := doubleList (List.replicate c.count 0) (fun _ => (price t ⟨0,true⟩).w) (outer t)
    (by
      intro i hi j hj
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hj
      exact selfPrice t)
  rw [flatList,List.length_replicate,Nat.mul_left_comm] at b
  have e : tot c.ys (fringe t c.ys.length c.count) =
      (c.ys.length-1)*tot c.ys (fun i => (price t ⟨i,true⟩).w)+c.count*tot c.ys (outer t 0) := by
    unfold fringe
    rw [plusList,linear,linear]
    rfl
  unfold rawCell load
  rw [a,b,e]
  simp only [Nat.add_assoc]
  rfl

theorem cell (t : Cut) (c : Cell) :
    1800*((param t).rate*vol c + (param t).gain + reserve t c) + cap t c + cash t c ≤
    1800*(28*(param t).rate + load t c + floorSum t c) := by
  obtain ⟨i,_,h⟩ := worst c.xs (fun i => left t ⟨i,false⟩)
    (fun i => 1800*(crossCost t c i+quota t c.xs.length c.ys.length c.count i))
      (fun _ => True) 0 trivial (by simp)
  obtain ⟨j,hj,k⟩ := worst c.ys (fun j => left t ⟨j,true⟩)
    (fun j => 1800*(fringe t c.ys.length c.count j+c.xs.length*bridge t i j))
    (fun q => q.val≠0) 1 (by decide) c.other
  have z := cellTable t _ _ _ c.size i j hj
  rw [expand,regroup] at h
  rw [expand,regroup,linear] at k
  rw [crossCost] at h
  have H : c.count*left t ⟨0,true⟩ =
      1800*((param t).rate*(c.count*density 0)) + c.count*allowance t ⟨0,true⟩ +
        c.count*budget t ⟨0,true⟩ := by
    simp only [left,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm c.count 1800,
      Nat.mul_left_comm c.count (param t).rate]
  simp only [testCell,vol,cap,cash,line,reserve,load,floorSum,Nat.mul_add,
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
  meet : tot cs (rawCell t) = tot (ps++qs) (req t)
  repaid : Nat
  space : 1800*(tot (ps++qs) (cost t) + repaid) ≤ tot cs (cap t)
  edges : tot ps (send t (fun _ => true)) + tot qs (send t (fun _ => false)) = tot rs (spent t)
  areas : tot cs (cash t) = 1800*tot rs (full t)

theorem master (t : Cut) (d : Data t) (small : ∀ v ∈ d.rs, v.paid≤lim t v.tag) :
    (param t).rate*tot d.cs vol + d.cs.length*(param t).gain + tot d.cs (reserve t) + d.repaid ≤
      d.cs.length*(28*(param t).rate) + tot d.cs (floorSum t) := by
  have := capped t _ small
  have h := cells t d.cs
  have m : tot d.cs (rawCell t) = tot d.cs (load t) :=
    congrArg List.sum (List.map_congr_left (fun c e => counted t c c.other))
  rw [← m,d.meet,d.areas] at h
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

-- In the 19-core small cells are weighted by the receiver. Everywhere
-- else normalize on the sending side before deducting internal steps.
def base (_ : Cut) : Nat := 6
def smallTable (_ : Cut) (m : Nat) := decide (m≤7)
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

def paid (t : Cut) (dry : Bool) (x : Inc) :=
  if dry then allowance t ⟨x.i,false⟩/1800 else refund t x

theorem marks : ∀ t : Cut, ∀ dry : Bool, ∀ m : Fin 27, ∀ i : Kind, ∀ u v : Fin 2, ∀ h : Fin 3,
    valid m.val ⟨i,u,v,h⟩ = true →
    W*rawQuota dry m.val i + 1000000*loss t m.val ⟨i,u,v,h⟩ ≤
    1000000*gross t m.val ⟨i,u,v,h⟩ + W*paid t dry ⟨i,u,v,h⟩ := by decide +kernel

def dry (c : Cell) := decide (c.ys.length+c.count=0)
def number (xs : List Kind) := tot xs (fun i => if i.val=0 then 1 else 0)
def thin (c : Cell) := number c.xs

theorem numLe (xs : List Kind) : number xs ≤ xs.length := by
  induction xs with
  | nil => simp [number,tot]
  | cons i xs ih =>
    simp only [number,tot,List.map_cons,List.sum_cons,List.length_cons] at *
    split <;> omega

theorem bonusSum (xs : List Kind) (m n c : Nat) :
    tot xs (rebate m n c) =
    number xs*(coeff m (mode m n c)).1+(xs.length-number xs)*(coeff m (mode m n c)).2 := by
  induction xs with
  | nil => simp [number,tot]
  | cons i xs ih =>
    have e : number (i::xs)=(if i.val=0 then 1 else 0)+number xs := rfl
    have h := numLe xs
    change rebate m n c i + tot xs (rebate m n c) = _
    rw [e,List.length_cons,ih]
    by_cases z : i.val=0
    · rw [if_pos z,show xs.length+1-(1+number xs)=xs.length-number xs by omega]
      simp only [rebate,z,if_true,Nat.add_mul,Nat.one_mul]
      omega
    · rw [if_neg z,Nat.zero_add,show xs.length+1-number xs=xs.length-number xs+1 by omega]
      simp only [rebate,z,if_false,Nat.add_mul,Nat.one_mul]
      omega

theorem adjusted (t : Cut) (c : Cell) :
    floorSum t c + guardRes (thin c) ≤ tot c.xs (rawQuota (dry c) c.xs.length) +
      10000000*c.xs.length + guardBill (thin c) := by
  have z := c.size
  have k := numLe c.xs
  have gm : mode c.xs.length c.ys.length c.count ≤ 3 := by
    unfold mode
    split
    · omega
    · omega
  have h := rebateTable ⟨c.xs.length,by omega⟩ ⟨number c.xs,by omega⟩
    ⟨mode c.xs.length c.ys.length c.count,by omega⟩ k gm
  unfold floorSum quota thin dry
  rw [plusList,bonusSum]
  simp only at h
  omega

-- Second system. A type 35 receiver admits no internal step from a partner.
def share (n : Nat) := 2*n*(W/max 3 n)
theorem guardWeights : ∀ x n : Fin 27, x.val-2 ≤ n.val → n.val ≤ x.val-1 →
    3*(W/max 3 n.val) ≤ W ∧ n.val*(W/max 3 n.val) ≤ W ∧
    W*(82010*(2*min 3 (x.val-2))) ≤ 246030*share n.val := by decide +kernel

structure Ends (c : Cell) where
  xs : List Inc
  kinds : xs.map Inc.i=c.xs
  legal : ∀ x ∈ xs, valid c.xs.length x=true
  amount : Nat
  counts : List Nat
  many : counts.length=thin c
  range : ∀ n ∈ counts, thin c-2 ≤ n ∧ n ≤ thin c-1

def accounted (t : Cut) (c : Cell) (e : Ends c) :=
  tot e.xs (gross t c.xs.length) ≤ e.amount+tot e.xs (loss t c.xs.length)
def emitted {c : Cell} (e : Ends c) := 1000000*e.amount+246030*tot e.counts share

theorem guardLower (c : Cell) (e : Ends c) :
    W*guardBill (thin c) ≤ 246030*tot e.counts share := by
  have k : thin c<27 := by unfold thin; have := c.size; have := numLe c.xs; omega
  have bound (ns : List Nat) (h : ∀ n ∈ ns, thin c-2≤n ∧ n≤thin c-1) :
      ns.length*(W*(82010*(2*min 3 (thin c-2)))) ≤ 246030*tot ns share := by
    induction ns with
    | nil => simp [tot]
    | cons n ns ih =>
      obtain ⟨l,u⟩ := h n (by simp)
      have z := (guardWeights ⟨thin c,k⟩ ⟨n,by omega⟩ l u).2.2
      have a := ih (fun x m => h x (by simp [m]))
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add] at z a ⊢
      omega
  have h := bound e.counts e.range
  rw [e.many] at h
  simpa only [guardBill,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem lower (t : Cut) (c : Cell) (e : Ends c) (h : accounted t c e) :
    W*(floorSum t c+guardRes (thin c)) ≤ emitted e +
      W*(tot e.xs (paid t (dry c))+10000000*c.xs.length) := by
  let m := c.xs.length
  have L : m<27 := by unfold m; have := c.size; omega
  have step (xs : List Inc) (k : ∀ x ∈ xs, valid m x=true) :
      W*tot (xs.map Inc.i) (rawQuota (dry c) m) + 1000000*tot xs (loss t m) ≤
      1000000*tot xs (gross t m)+W*tot xs (paid t (dry c)) := by
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      have z : W*rawQuota (dry c) m x.i+1000000*loss t m x ≤
          1000000*gross t m x + W*paid t (dry c) x :=
        marks t (dry c) ⟨m,L⟩ x.i x.u x.v x.b (k x (by simp))
      have y := ih (by intro x hx; exact k _ (by simp [hx]))
      simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at y z ⊢
      omega
  have k := step e.xs e.legal
  rw [e.kinds] at k
  have a := adjusted t c
  have b := guardLower c e
  unfold m at *
  unfold accounted at h
  unfold emitted W at *
  omega

def project (owner : Nat → Nat) (p : Link) : Link := ((owner p.1.1,p.1.2),p.2)
def deg (g : List Link) (y : Nat) := tot g (fun p => if p.1.2=y then 1 else 0)

structure Site where
  cell : Cell
  out : Ends cell
  g : List Link
  normal : Nat
  narrow : Nat
  chosen : tot g mass=max normal narrow
  restrictedCap : narrow ≤ W*(2*thin cell)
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
def outgoing (s : Site) := emitted s.out
def combined (s : Site) := 1000000*s.normal+246030*s.narrow
def saved (t : Cut) (s : Site) := tot s.out.xs (paid t (dry s.cell))
def height (s : Site) := (incoming s + (2*W-1))/(2*W)
def excess (s : Site) := height s-8
def flag (s : Site) := if 9≤height s then 1 else 0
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
    56*(h.val-8) ≤ mixedFloor (2*h.val-1) ∧
    (9≤h.val → 128≤mixedFloor (2*h.val-1)) := by decide +kernel

theorem point (s : Site) : 56*excess s ≤ paths s ∧ excess s ≤ 18*flag s ∧
    (9≤height s → 17≤s.endpoints.length ∧ 128≤paths s) := by
  obtain ⟨_,a,b⟩ := atMiddle s
  have := s.cell.size
  have z : 56*(height s-8)≤mixedFloor (2*height s-1) ∧
      (9≤height s → 128≤mixedFloor (2*height s-1)) := constants ⟨height s,by omega⟩
  have u := monotone (2*height s-1) s.endpoints.length (by omega)
  unfold flag paths excess
  split <;> omega

def guard (c : Cell) := guardRes (thin c)
def bias (c : Cell) := 10000000*c.xs.length

theorem bottom (t : Cut) (ss : List Site) (ok : ∀ s ∈ ss, accounted t s.cell s.out) :
    W*(tot (ss.map Site.cell) (floorSum t)+tot (ss.map Site.cell) guard) ≤
      tot ss outgoing + W*(tot ss (saved t)+tot (ss.map Site.cell) bias) := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have z := lower t s.cell s.out (ok s (by simp))
    have y := ih (by intro a ha; exact ok a (by simp [ha]))
    clear ih
    simp only [tot,List.map_cons,List.sum_cons,guard,bias,Nat.mul_add,outgoing,saved] at z y ⊢
    omega

def supported (_ : Cut) (s : Site) := ∀ y, load s.g Prod.snd y ≤ W

theorem receiver (g : List Link) (y a : Nat) (lo : 3≤a) (capacity : deg g y ≤ a)
    (each : ∀ p ∈ g, p.1.2=y → a*mass p ≤ W) : load g Prod.snd y ≤ W := by
  have aux (xs : List Link) (h : ∀ p ∈ xs, p.1.2=y → a*mass p ≤ W) :
      a*load xs Prod.snd y ≤ W*deg xs y := by
    induction xs with
    | nil => simp [deg,load,tot]
    | cons p xs ih =>
      have z := ih (by intro q b; exact h q (by simp [b]))
      have k := h p (by simp)
      simp only [deg,load,tot,List.map_cons,List.sum_cons,Nat.mul_add] at z ⊢
      split
      · rename_i hy
        have r := k hy
        rw [Nat.mul_one]
        omega
      · simp only [Nat.mul_zero]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
  rw [Nat.mul_comm a W]
  exact Nat.le_trans (aux g each) (Nat.mul_le_mul_left W capacity)

def receiverData (s : Site) := ∀ y, ∃ a, 3≤a ∧ deg s.g y ≤ a ∧
    ∀ p ∈ s.g, p.1.2=y → a*mass p ≤ W

structure Ledger (t : Cut) where
  table : Data t
  bound : ∀ v ∈ table.rs, v.paid≤lim t v.tag
  sites : List Site
  ok : ∀ s ∈ sites, accounted t s.cell s.out
  receivers : ∀ s ∈ sites, receiverData s
  align : sites.map Site.cell=table.cs
  transfer : tot sites outgoing = tot sites combined
  repayments : tot sites (saved t) = table.repaid

theorem Ledger.gate {t : Cut} (g : Ledger t) (s : Site) (h : s ∈ g.sites) : supported t s := by
  intro y
  obtain ⟨a,l,k,b⟩ := g.receivers s h y
  exact receiver s.g y a l k b

def D {t : Cut} (g : Ledger t) := tot g.table.cs vol
def C {t : Cut} (g : Ledger t) := g.table.cs.length
def X {t : Cut} (g : Ledger t) := tot g.sites excess
def B {t : Cut} (g : Ledger t) := tot g.sites flag
def M {t : Cut} (g : Ledger t) := tot g.sites paths

theorem countAll (ss : List Site) :
    56*tot ss excess ≤ tot ss paths ∧ tot ss excess ≤ 18*tot ss flag := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    obtain ⟨a,b,_⟩ := point s
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega


-- Restrict the endpoint graph by forbidding individual endpoint-receiver records.
def cutOut (g : List Link) (x : List Edge) := g.filter fun p => decide (p.1 ∉ x)
theorem deletion (g : List Link) (x : List Edge)
    (simple : (g.map Prod.fst).Nodup) (unitCost : ∀ p ∈ g, 3*mass p ≤ W) :
    3*tot g mass ≤ 3*tot (cutOut g x) mass+W*x.length := by
  induction g generalizing x with
  | nil => simp [tot]
  | cons p g ih =>
    simp only [List.map_cons,List.nodup_cons] at simple
    have k := ih x simple.2 (by intro y hy; exact unitCost y (by simp [hy]))
    have a := unitCost p (by simp)
    by_cases m : p.1 ∈ x
    · have q : cutOut g (x.erase p.1)=cutOut g x := by
        apply List.filter_congr
        intro b hb
        have ne : b.1≠p.1 := fun e => simple.1 (List.mem_map.mpr ⟨_,hb,e⟩)
        simp only [List.mem_erase_of_ne ne]
      have z := ih (x.erase p.1) simple.2 (by intro y hy; exact unitCost y (by simp [hy]))
      rw [q,List.length_erase_of_mem m] at z
      have n : 0<x.length := List.length_pos_of_mem m
      have r : cutOut (p::g) x=cutOut g x := by simp [cutOut,m]
      rw [r]
      change 3*(mass p+tot g mass) ≤ _
      unfold W at *
      omega
    · have r : cutOut (p::g) x=p::cutOut g x := by simp [cutOut,m]
      rw [r]
      change 3*(mass p+tot g mass) ≤ 3*(mass p+tot (cutOut g x) mass)+_
      omega

theorem restricted (g : List Link) (f : Edge → Nat) (v : Nat) (x : List Edge) :
    load (cutOut g x) f v ≤ load g f v := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons e g ih =>
    simp only [load,tot,cutOut,List.filter_cons,List.map_cons,List.sum_cons] at *
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

theorem roundOne (g : List Link) (l : ∀ x, load g Prod.fst x ≤ W)
    (r : ∀ x, load g Prod.snd x ≤ W) :
    ∃ m, fits m (g.map Prod.fst) ∧ tot g mass ≤ W*m.length := by
  have aux (xs : List Nat) (f : Nat → Nat) (h : ∀ x, f x≤W) : tot xs f ≤ W*xs.length := by
    induction xs with
    | nil => simp [tot]
    | cons x xs ih =>
      have := h x
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
      omega
  obtain ⟨m,x,y,hm,hc,h⟩ := dual (g.map Prod.fst)
  have := charge g x y hc
  have := aux x _ l
  have := aux y _ r
  exact ⟨m,hm,by unfold W at *; omega⟩

def surplus (s : Site) := incoming s-16*W
def packs (s : Site) := (3*surplus s + (17*W-1))/(17*W)
def All17 (s : Site) (L : List (List Edge)) :=
  (∀ m ∈ L, fits m (s.g.map Prod.fst) ∧ m.length=17) ∧
    L.flatten.Nodup ∧ L.flatten.length=17*L.length

theorem unblocked (s : Site) (ok : supported 0 s) (x : List Edge) (h : W*x.length<3*surplus s) :
    ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=17 ∧ ∀ e ∈ m, e ∉ x := by
  obtain ⟨m,hm,k⟩ := roundOne (cutOut s.g x)
    (fun y => Nat.le_trans (restricted _ _ _ _) (s.perEdge y))
    (fun y => Nat.le_trans (restricted _ _ _ _) (ok y))
  have z := deletion s.g x s.simple s.perLink
  have n : 17 ≤ m.length := by
    unfold surplus incoming at h
    unfold W at *
    omega
  have A : ∀ e ∈ m.take 17, e ∈ s.g.map Prod.fst ∧ e ∉ x := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (hm.1 (List.take_subset _ _ he))
    obtain ⟨b,c⟩ := List.mem_filter.mp hp
    exact ⟨List.mem_map.mpr ⟨_,b,rfl⟩,of_decide_eq_true c⟩
  refine ⟨m.take 17,⟨fun e he => (A e he).1,?_,?_⟩,by simp [Nat.min_eq_left n],fun e he => (A e he).2⟩
  · rw [List.map_take]; exact (List.take_sublist _ _).nodup hm.2.1
  · rw [List.map_take]; exact (List.take_sublist _ _).nodup hm.2.2

theorem packing (s : Site) (ok : supported 0 s) (k : Nat) (bound : k≤packs s) :
    ∃ L, All17 s L ∧ L.length=k := by
  induction k with
  | zero => exact ⟨[],by simp [All17],rfl⟩
  | succ k ih =>
    obtain ⟨L,⟨h,d,a⟩,u⟩ := ih (by omega)
    have b : W*L.flatten.length<3*surplus s := by
      unfold packs at bound
      unfold W at *
      omega
    obtain ⟨m,f,n,z⟩ := unblocked s ok L.flatten b
    have nod : m.Nodup := List.Pairwise.of_map Prod.fst (fun _ _ y e => y (congrArg Prod.fst e)) f.2.1
    refine ⟨m::L,⟨?_,?_,?_⟩,by simp [u]⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|q
      · exact ⟨f,n⟩
      · exact h p q
    · rw [List.flatten_cons]
      exact List.pairwise_append.mpr ⟨nod,d,fun p hp q hq e => z p hp (e.symm ▸ hq)⟩
    · simp only [List.flatten_cons,List.length_append,List.length_cons]
      omega

def R {t : Cut} (g : Ledger t) := tot g.sites surplus
def K {t : Cut} (g : Ledger t) := tot g.sites packs

theorem direct (ss : List Site) :
    tot ss combined + W*tot (ss.map Site.cell) bias ≤
      W*(tot (ss.map Site.cell) (reserve 0)+tot (ss.map Site.cell) guard)+1246030*tot ss surplus ∧
    3*tot ss surplus ≤ 17*W*tot ss packs ∧ tot ss surplus ≤ 2*W*tot ss excess := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have h := (atMiddle s).2.1
    have u := s.restrictedCap
    have e : incoming s=max s.normal s.narrow := s.chosen
    have a : combined s + W*bias s.cell ≤
        W*(reserve 0 s.cell+guard s.cell) + 1246030*surplus s := by
      unfold height at h
      unfold combined reserve guard guardRes mainRes bias surplus
      unfold W at *
      omega
    have b : 3*surplus s ≤ 17*W*packs s := by unfold packs W; omega
    have q : surplus s ≤ 2*W*excess s := by unfold surplus excess height W; omega
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih a ⊢
    unfold W at *
    omega

theorem exactSurplus (g : Ledger 0) :
    W*((param 0).rate*D g+C g*(param 0).gain) ≤ W*(C g*(28*(param 0).rate))+1246030*R g ∧
    3*R g ≤ 17*W*K g ∧ R g ≤ 2*W*X g ∧ 56*X g ≤ M g ∧ X g ≤ 18*B g := by
  have z := direct g.sites
  have q := bottom 0 g.sites g.ok
  rw [g.align,g.transfer,g.repayments] at q
  rw [g.align] at z
  have k := master 0 g.table g.bound
  refine ⟨?_,z.2.1,z.2.2,countAll g.sites⟩
  unfold D C R
  unfold W at *
  omega


end Flow
end S898
