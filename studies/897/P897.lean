import Std
set_option maxHeartbeats 160000000
set_option maxRecDepth 50000
namespace S897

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
  ⟨9, 862481, 826987⟩

def entry (_ : Cut) (i : Kind) (peel : Bool) : Price := 
  match i.val + (if peel then 6 else 0) with
  | 0 => ⟨0, 0, 0, 0, 0, 7597, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 20000000, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 2147, 0, 130563, 20000000, 0, 0, 0⟩
  | 3 => ⟨0, 0, 114684, 51984, 0, 91251, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 110560, 56108, 17905, 38115, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 83334, 83334, 0, 0, 30553, 0, 0, 0⟩
  | 6 => ⟨512484, 1024968, 0, 256243, 0, 141503, 0, 0, 0, 2049939⟩
  | 7 => ⟨187156, 659910, 39950, 59925, 0, 285863, 20000000, 0, 0, 1684524⟩
  | 8 => ⟨171208, 571187, 77717, 77717, 0, 15777, 20000000, 0, 0, 1973887⟩
  | 9 => ⟨228884, 718146, 223821, 223821, 0, 0, 71945, 0, 0, 1905361⟩
  | 10 => ⟨209583, 638172, 172932, 129699, 92577, 0, 74240, 0, 0, 2257501⟩
  | _ => ⟨233973, 660031, 150641, 150641, 0, 0, 136115, 134615, 134615, 2807688⟩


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
  | 0 => [661582, 413308, 397289, 455236, 446035, 590170][j.val]?.getD 0
  | 1 => [334306, 225529, 218386, 251976, 270487, 412801][j.val]?.getD 0
  | 2 => [382802, 254807, 247172, 283226, 301468, 408334][j.val]?.getD 0
  | 3 => [447086, 286057, 273703, 318465, 332421, 436736][j.val]?.getD 0
  | 4 => [453870, 293071, 280749, 326481, 340641, 444957][j.val]?.getD 0
  | _ => [480545, 336309, 328981, 371766, 376250, 467947][j.val]?.getD 0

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
  | false, 2 => [7597, 0, 134857, 195219, 150331, 166668][i.val]?.getD 0
  | false, 3 => [674263, 500000, 387004, 424587, 389356, 333336][i.val]?.getD 0
  | false, 4 => [1340930, 1000000, 887004, 824587, 789356, 666669][i.val]?.getD 0
  | false, 5 => [1507597, 1500000, 1387004, 1224587, 1189356, 1000002][i.val]?.getD 0
  | false, 6 => [1607597, 1600000, 1537004, 1624587, 1589356, 1333336][i.val]?.getD 0
  | false, 7 => [1674263, 1666666, 1637004, 1757920, 1722689, 1666669][i.val]?.getD 0
  | false, 8 => [2000000, 1833333, 1835480, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 9 => [2000000, 1833333, 1835480, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 10 => [2000000, 1857142, 1859289, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 11 => [2000000, 1875000, 1877147, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 12 => [2000000, 1888888, 1891035, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 13 => [2000000, 1900000, 1902147, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 14 => [2000000, 1909090, 1911237, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 15 => [2000000, 1916666, 1918813, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 16 => [2000000, 1923076, 1925223, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 17 => [2000000, 1928571, 1930718, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 18 => [2000000, 1933333, 1935480, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 19 => [2000000, 1937500, 1939647, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 20 => [2000000, 1941176, 1943323, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 21 => [2000000, 1944444, 1946591, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 22 => [2000000, 1947368, 1949515, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 23 => [2000000, 1950000, 1952147, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 24 => [2000000, 1952380, 1954527, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 25 => [2000000, 1954545, 1956692, 2000000, 2000000, 2000000][i.val]?.getD 0
  | false, 26 => [2000000, 1956521, 1958668, 2000000, 2000000, 2000000][i.val]?.getD 0
  | true, 0 => [7597, 0, 137004, 424587, 445464, 530557][i.val]?.getD 0
  | true, 1 => [7597, 0, 137004, 424587, 445464, 530557][i.val]?.getD 0
  | true, 2 => [7597, 0, 137004, 424587, 445464, 530557][i.val]?.getD 0
  | true, 3 => [674263, 500000, 387004, 424587, 445464, 530557][i.val]?.getD 0
  | true, 4 => [1340930, 1000000, 887004, 824587, 845464, 697223][i.val]?.getD 0
  | true, 5 => [1507597, 1500000, 1387004, 1224587, 1245464, 1030557][i.val]?.getD 0
  | true, 6 => [1607597, 1600000, 1537004, 1624587, 1645464, 1363890][i.val]?.getD 0
  | true, 7 => [1674263, 1666666, 1637004, 1757920, 1778797, 1697223][i.val]?.getD 0
  | true, 8 => [2007597, 1833333, 1970337, 2091253, 2112130, 2030557][i.val]?.getD 0
  | true, 9 => [2007597, 1833333, 1970337, 2091253, 2112130, 2197223][i.val]?.getD 0
  | true, 10 => [2007597, 1857142, 1994146, 2138872, 2159749, 2244842][i.val]?.getD 0
  | true, 11 => [2007597, 1875000, 2012004, 2174587, 2195464, 2280557][i.val]?.getD 0
  | true, 12 => [2007597, 1888888, 2025892, 2202364, 2223241, 2308334][i.val]?.getD 0
  | true, 13 => [2007597, 1900000, 2037004, 2224587, 2245464, 2330557][i.val]?.getD 0
  | true, 14 => [2007597, 1909090, 2046094, 2242768, 2263645, 2348738][i.val]?.getD 0
  | true, 15 => [2007597, 1916666, 2053670, 2257920, 2278797, 2363890][i.val]?.getD 0
  | true, 16 => [2007597, 1923076, 2060080, 2270740, 2291617, 2376710][i.val]?.getD 0
  | true, 17 => [2007597, 1928571, 2065575, 2281729, 2302606, 2387699][i.val]?.getD 0
  | true, 18 => [2007597, 1933333, 2070337, 2291253, 2312130, 2397223][i.val]?.getD 0
  | true, 19 => [2007597, 1937500, 2074504, 2299587, 2320464, 2405557][i.val]?.getD 0
  | true, 20 => [2007597, 1941176, 2078180, 2306939, 2327816, 2412909][i.val]?.getD 0
  | true, 21 => [2007597, 1944444, 2081448, 2313475, 2334352, 2419445][i.val]?.getD 0
  | true, 22 => [2007597, 1947368, 2084372, 2319323, 2340200, 2425293][i.val]?.getD 0
  | true, 23 => [2007597, 1950000, 2087004, 2324587, 2345464, 2430557][i.val]?.getD 0
  | true, 24 => [2007597, 1952380, 2089384, 2329348, 2350225, 2435318][i.val]?.getD 0
  | true, 25 => [2007597, 1954545, 2091549, 2333677, 2354554, 2439647][i.val]?.getD 0
  | true, 26 => [2007597, 1956521, 2093525, 2337630, 2358507, 2443600][i.val]?.getD 0
  | _,_ => 0

-- The layer with no fringe can release the full allowance, even for routes.
def mode (m n c : Nat) : Nat :=
  if n+c=0 then 0 else if m=9 then 1+min 2 c else 1
def coeff (m k : Nat) : Nat × Nat :=
  match m,k with
  | 0, 0 => (0, 0)
  | 0, 1 => (0, 0)
  | 1, 0 => (414634, 999997)
  | 1, 1 => (414634, 999997)
  | 2, 0 => (414634, 999997)
  | 2, 1 => (414634, 999997)
  | 3, 0 => (414634, 999997)
  | 3, 1 => (414634, 999997)
  | 4, 0 => (707313, 707313)
  | 4, 1 => (414634, 999997)
  | 5, 0 => (414634, 999997)
  | 5, 1 => (414634, 999997)
  | 6, 0 => (414634, 999997)
  | 6, 1 => (551244, 931689)
  | 7, 0 => (589020, 930240)
  | 7, 1 => (850253, 819621)
  | 8, 0 => (999997, 765849)
  | 8, 1 => (999997, 765849)
  | 9, 0 => (996076, 806834)
  | 9, 1 => (999997, 804874)
  | 9, 2 => (975573, 817086)
  | 9, 3 => (897467, 856139)
  | 10, 0 => (1055212, 503055)
  | 10, 1 => (1020788, 812874)
  | 11, 0 => (1103597, 533796)
  | 11, 1 => (1035473, 840351)
  | 12, 0 => (1143917, 568236)
  | 12, 1 => (1048777, 853655)
  | 13, 0 => (1178034, 599412)
  | 13, 1 => (1060034, 864912)
  | 14, 0 => (1207277, 626891)
  | 14, 1 => (1069871, 874223)
  | 15, 0 => (1234144, 536807)
  | 15, 1 => (1078396, 882398)
  | 16, 0 => (1254798, 672395)
  | 16, 1 => (1142345, 816978)
  | 17, 0 => (1274365, 691332)
  | 17, 1 => (1157335, 822991)
  | 18, 0 => (1292680, 707313)
  | 18, 1 => (1171657, 828336)
  | 19, 0 => (1308085, 722717)
  | 19, 1 => (1103522, 906823)
  | 20, 0 => (1321949, 736581)
  | 20, 1 => (1108233, 911439)
  | 21, 0 => (1333998, 749495)
  | 21, 1 => (1112496, 915622)
  | 22, 0 => (1345896, 760528)
  | 22, 1 => (1223657, 845154)
  | 23, 0 => (1356307, 770940)
  | 23, 1 => (1235358, 848692)
  | 24, 0 => (1365851, 780484)
  | 24, 1 => (1246765, 851936)
  | 25, 0 => (1374632, 789264)
  | 25, 1 => (1126136, 929043)
  | 26, 0 => (1382737, 797369)
  | _,_ => (0,0)
def rebate (m n c : Nat) (i : Kind) :=
  let pair := coeff m (mode m n c)
  if i.val=0 then pair.1 else pair.2
def quota (_ : Cut) (m n c : Nat) (i : Kind) :=
  rawQuota (decide (n+c=0)) m i + rebate m n c i
def mainRes (m : Nat) := 2000000*min m 9
def guardRes (x : Nat) := 292683*min (2*x) 18
def guardBill (x : Nat) := 97561*(2*x*min 3 (x-2))

theorem rebateTable : ∀ m x k : Fin 27, x.val ≤ m.val → k.val ≤ 3 →
    x.val*(coeff m.val k.val).1 + (m.val-x.val)*(coeff m.val k.val).2 +
    guardRes x.val ≤ 1000000*m.val + guardBill x.val := by decide +kernel

theorem unitOK : ∀ t : Cut, ∀ i : Kind, ∀ s : Bool,
    unit t ⟨i,s⟩ * area i=1800*(price t ⟨i,s⟩).T ∧
    (price t ⟨i,false⟩).T=0 ∧ area i*density i≤72 ∧ density i≤3 := by decide


def special (t : Cut) (c : Nat) := c*((c-1)*(price t ⟨0,true⟩).w)
def fringe (t : Cut) (n c : Nat) (j : Kind) :=
  (n-1)*(price t ⟨j,true⟩).w+c*(price t ⟨j,true⟩).cross

def testCell (t : Cut) (m n c : Nat) (i j : Kind) :=
  m*left t ⟨i,false⟩ + n*left t ⟨j,true⟩ + c*left t ⟨0,true⟩ +
    1800*((param t).gain+mainRes m+1000000*m) ≤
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
def reserve (_ : Cut) (c : Cell) := mainRes c.xs.length+1000000*c.xs.length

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
      1000000*c.xs.length + guardBill (thin c) := by
  have z := c.size
  have k := numLe c.xs
  have gm : mode c.xs.length c.ys.length c.count ≤ 3 := by
    unfold mode
    split
    · omega
    · split <;> omega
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
    W*(97561*(2*min 3 (x.val-2))) ≤ 292683*share n.val := by decide +kernel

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
def emitted {c : Cell} (e : Ends c) := 1000000*e.amount+292683*tot e.counts share

theorem guardLower (c : Cell) (e : Ends c) :
    W*guardBill (thin c) ≤ 292683*tot e.counts share := by
  have k : thin c<27 := by unfold thin; have := c.size; have := numLe c.xs; omega
  have bound (ns : List Nat) (h : ∀ n ∈ ns, thin c-2≤n ∧ n≤thin c-1) :
      ns.length*(W*(97561*(2*min 3 (thin c-2)))) ≤ 292683*tot ns share := by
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
      W*(tot e.xs (paid t (dry c))+1000000*c.xs.length) := by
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
def combined (s : Site) := 1000000*s.normal+292683*s.narrow
def saved (t : Cut) (s : Site) := tot s.out.xs (paid t (dry s.cell))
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

def guard (c : Cell) := guardRes (thin c)
def bias (c : Cell) := 1000000*c.xs.length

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
    64*tot ss excess ≤ tot ss paths ∧ tot ss excess ≤ 17*tot ss flag := by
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

def surplus (s : Site) := incoming s-18*W
def packs (s : Site) := (3*surplus s + (19*W-1))/(19*W)
def All19 (s : Site) (L : List (List Edge)) :=
  (∀ m ∈ L, fits m (s.g.map Prod.fst) ∧ m.length=19) ∧
    L.flatten.Nodup ∧ L.flatten.length=19*L.length

theorem unblocked (s : Site) (ok : supported 0 s) (x : List Edge) (h : W*x.length<3*surplus s) :
    ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=19 ∧ ∀ e ∈ m, e ∉ x := by
  obtain ⟨m,hm,k⟩ := roundOne (cutOut s.g x)
    (fun y => Nat.le_trans (restricted _ _ _ _) (s.perEdge y))
    (fun y => Nat.le_trans (restricted _ _ _ _) (ok y))
  have z := deletion s.g x s.simple s.perLink
  have n : 19 ≤ m.length := by
    unfold surplus incoming at h
    unfold W at *
    omega
  have A : ∀ e ∈ m.take 19, e ∈ s.g.map Prod.fst ∧ e ∉ x := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (hm.1 (List.take_subset _ _ he))
    obtain ⟨b,c⟩ := List.mem_filter.mp hp
    exact ⟨List.mem_map.mpr ⟨_,b,rfl⟩,of_decide_eq_true c⟩
  refine ⟨m.take 19,⟨fun e he => (A e he).1,?_,?_⟩,by simp [Nat.min_eq_left n],fun e he => (A e he).2⟩
  · rw [List.map_take]; exact (List.take_sublist _ _).nodup hm.2.1
  · rw [List.map_take]; exact (List.take_sublist _ _).nodup hm.2.2

theorem packing (s : Site) (ok : supported 0 s) (k : Nat) (bound : k≤packs s) :
    ∃ L, All19 s L ∧ L.length=k := by
  induction k with
  | zero => exact ⟨[],by simp [All19],rfl⟩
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
      W*(tot (ss.map Site.cell) (reserve 0)+tot (ss.map Site.cell) guard)+1292683*tot ss surplus ∧
    3*tot ss surplus ≤ 19*W*tot ss packs ∧ tot ss surplus ≤ 2*W*tot ss excess := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have h := (atMiddle s).2.1
    have u := s.restrictedCap
    have e : incoming s=max s.normal s.narrow := s.chosen
    have a : combined s + W*bias s.cell ≤
        W*(reserve 0 s.cell+guard s.cell) + 1292683*surplus s := by
      unfold height at h
      unfold combined reserve guard guardRes mainRes bias surplus
      unfold W at *
      omega
    have b : 3*surplus s ≤ 19*W*packs s := by unfold packs W; omega
    have q : surplus s ≤ 2*W*excess s := by unfold surplus excess height W; omega
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih a ⊢
    unfold W at *
    omega

theorem exactSurplus (g : Ledger 0) :
    W*((param 0).rate*D g+C g*(param 0).gain) ≤ W*(C g*(28*(param 0).rate))+1292683*R g ∧
    3*R g ≤ 19*W*K g ∧ R g ≤ 2*W*X g ∧ 64*X g ≤ M g ∧ X g ≤ 17*B g := by
  have z := direct g.sites
  have q := bottom 0 g.sites g.ok
  rw [g.align,g.transfer,g.repayments] at q
  rw [g.align] at z
  have k := master 0 g.table g.bound
  refine ⟨?_,z.2.1,z.2.2,countAll g.sites⟩
  unfold D C R
  unfold W at *
  omega

theorem tight (ss : List Site) (h : ∀ s ∈ ss, supported 0 s)
    (limit : ∀ s ∈ ss, ∀ m, fits m (s.g.map Prod.fst) → m.length≤19) :
    tot ss surplus ≤ W*tot ss flag := by
  induction ss with
  | nil => simp [tot]
  | cons s ss ih =>
    have a := ih (fun _ v => h _ (List.mem_cons_of_mem _ v))
      (fun _ v => limit _ (List.mem_cons_of_mem _ v))
    obtain ⟨m,x,y⟩ := roundOne s.g s.perEdge (h s (by simp))
    have k := limit s (by simp) m x
    have z : surplus s ≤ W*flag s := by
      simp only [surplus,flag,height,incoming]
      unfold W at *
      split <;> omega
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at a ⊢
    omega

theorem dense (g : Ledger 0) :
    (C g=3136 → 84802≤D g → 1≤B g) ∧
    (C g=3136 → 85072≤D g → 91≤X g ∧ 6≤B g ∧ 5824≤M g ∧ 29≤K g) ∧
    (C g=3136 → 87808≤D g → 1004≤X g ∧ 60≤B g ∧ 64256≤M g ∧ 317≤K g ∧ 6019*W≤3*R g+W-1) ∧
    (C g=290472000 → 8133216000≤D g → 92913951≤X g ∧ 5465527≤B g ∧
      5946492864≤M g ∧ 29341248≤K g ∧ 557483702*W≤3*R g+W-1) := by
  have q := exactSurplus g
  simp only [param,W] at q ⊢
  omega

theorem manyOrTwenty (g : Ledger 0) (c : C g=3136) (d : 87808≤D g) :
    2007≤B g ∨ ∃ s ∈ g.sites, ∃ m, fits m (s.g.map Prod.fst) ∧ 20≤m.length := by
  apply Classical.or_iff_not_imp_right.mpr
  intro n
  have t : ∀ s ∈ g.sites, ∀ m, fits m (s.g.map Prod.fst) → m.length≤19 := by
    intro s h m u
    exact Nat.le_of_not_lt (fun k => n ⟨s,h,m,u,k⟩)
  have a : R g ≤ W*B g := tight g.sites g.gate t
  have b := exactSurplus g
  simp only [param,W] at a b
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


theorem atBase (g : Ledger 0) (c : C g=3136) (d : 84802≤D g) :
    ∃ s ∈ g.sites, ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=19 := by
  obtain ⟨s,h,k⟩ := findSite g ((dense g).1 c d)
  obtain ⟨m,a,b,_⟩ := unblocked s (g.gate _ h) [] (by
    unfold height at k
    simp only [List.length_nil,Nat.mul_zero,surplus,W] at *
    omega)
  exact ⟨s,h,m,a,b⟩

theorem afterRemoval (g : Ledger 0) (c : C g=3136) (d x : Nat)
    (loss : d≤D g+72*x) (h : 84801+72*x<d) :
    ∃ s ∈ g.sites, ∃ m, fits m (s.g.map Prod.fst) ∧ m.length=19 := atBase g c (by omega)


theorem spread (d p q r u : Nat) (big : 8133216000≤d)
    (a : d≤92625*84801+(244608-84801)*p)
    (b : d≤92625*87537+(244608-87537)*q)
    (c : d≤92625*87753+(244608-87753)*r)
    (h : d≤92625*87764+(244608-87764)*u) :
    1743≤p ∧ 160≤q ∧ 33≤r ∧ 26≤u := by omega
theorem alternatives (d R A E : Nat) (earlier : 168*290472000+E ≤ 6*d+16*R+54*A)
    (h : d≤92625*84801) : 1671140250+E≤16*R+54*A := by omega
end Flow

namespace Selection
open Flow Bip

-- Each base carries a roster of all possible senders through each middle.
structure Host where
  area : Nat
  roster : Nat → List Nat
  width : ∀ z, (roster z).length ≤ 26
  simple : ∀ z, (roster z).Nodup
  core : Nat → Prop
  eligible : Nat → Nat → Nat → Nat → Prop

structure Batch (h : Host) where
  z : Nat
  send : List Nat
  edges : List Edge
  owner : Nat → Nat
  size : edges.length=19
  left : (edges.map Prod.fst).Nodup
  right : (edges.map Prod.snd).Nodup
  endpoints : ∀ e ∈ edges, h.eligible z (owner e.1) e.1 e.2
  owners : ∀ u, u ∈ send ↔ ∃ e ∈ edges, owner e.1=u
  through : send ⊆ h.roster z
  separate : (send++edges.map Prod.snd).Nodup
  inside : ∀ u ∈ send++edges.map Prod.snd, h.core u
  two : edges.length≤2*send.length

def used {h : Host} (b : Batch h) := b.send++b.edges.map Prod.snd
def avoids {h : Host} (b : Batch h) (xs : List Nat) := ∀ u ∈ used b, u ∉ xs

theorem smaller (xs ys : List Nat) (d : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,u⟩ := List.nodup_cons.mp d
    have e : x ∈ ys := sub (by simp)
    have z := ih (ys.erase x) u (by
      intro a ha
      have n : a≠x := by intro eq; subst a; exact k ha
      exact (List.mem_erase_of_ne n).mpr (sub (by simp [ha])))
    rw [List.length_erase_of_mem e] at z
    have := List.length_pos_of_mem e
    simp only [List.length_cons]
    omega

theorem sizes {h : Host} (b : Batch h) :
    10≤b.send.length ∧ b.send.length≤19 ∧ 29≤(used b).length ∧ (used b).length≤38 := by
  have s : b.send.Nodup := (List.pairwise_append.mp b.separate).1
  have a := smaller b.send (b.edges.map (fun e => b.owner e.1)) s (by
    intro u hu
    obtain ⟨e,t,k⟩ := (b.owners u).mp hu
    exact List.mem_map.mpr ⟨e,t,k⟩)
  have k := b.two
  simp only [used,List.length_append,List.length_map,b.size] at a k ⊢
  omega

-- For each deletion set, a fresh ledger together with its geometric interpretation.
structure Family (h : Host) where
  book : List Nat → Ledger 0
  cells : ∀ X, C (book X)=3136
  loss : ∀ X, h.area≤D (book X)+72*X.length
  middle : List Nat → Site → Nat
  decode : ∀ X, ∀ s ∈ (book X).sites, ∀ m, fits m (s.g.map Prod.fst) → m.length=19 →
    ∃ b : Batch h, b.edges=m ∧ b.owner=s.owner ∧ b.z=middle X s ∧ avoids b X

theorem choose {h : Host} (f : Family h) (X : List Nat) (d : 84801+72*X.length<h.area) :
    ∃ b : Batch h, avoids b X := by
  obtain ⟨s,u,m,a,k⟩ := afterRemoval (f.book X) (f.cells X) h.area X.length (f.loss X) d
  obtain ⟨b,_,_,_,v⟩ := f.decode X s u m a k
  exact ⟨b,v⟩

def rest {h : Host} (b : Batch h) :=
  (h.roster b.z).filter (fun u => decide (u ∉ b.send))
def block {h : Host} (b : Batch h) := used b ++ (rest b).drop 9

theorem pad {h : Host} (b : Batch h) : (block b).length≤38 := by
  have sr : (rest b).Nodup := List.filter_sublist.nodup (h.simple b.z)
  have s : b.send.Nodup := (List.pairwise_append.mp b.separate).1
  have d : (b.send++rest b).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨s,sr,?_⟩
    intro u hu v hv eq
    subst v
    exact of_decide_eq_true (List.mem_filter.mp hv).2 hu
  have r := smaller _ (h.roster b.z) d (by
    intro u hu
    rcases List.mem_append.mp hu with a|a
    · exact b.through a
    · exact (List.mem_filter.mp a).1)
  have k := sizes b
  have w := h.width b.z
  simp only [block,used,List.length_append,List.length_drop,List.length_map,b.size] at r ⊢
  omega

theorem move {h : Host} (b t : Batch h) (d : avoids t (block b)) :
    t.z≠b.z ∧ avoids t (used b) := by
  refine ⟨?_,fun u a k => d u a (List.mem_append.mpr (Or.inl k))⟩
  intro e
  have sub : t.send ⊆ (rest b).take 9 := by
    intro v hv
    have a := d v (List.mem_append.mpr (Or.inl hv))
    have c : v ∈ rest b := by
      refine List.mem_filter.mpr ⟨e ▸ t.through hv,decide_eq_true ?_⟩
      intro m
      exact a (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m))))
    have g : v ∈ (rest b).take 9++(rest b).drop 9 := by rw [List.take_append_drop]; exact c
    exact (List.mem_append.mp g).resolve_right (fun k => a (List.mem_append.mpr (Or.inr k)))
  have k := smaller _ _ (List.pairwise_append.mp t.separate).1 sub
  rw [List.length_take] at k
  have := sizes t
  omega

theorem extend {h : Host} (f : Family h) (d : 87538≤h.area) (b : Batch h) :
    ∃ t : Batch h, t.z≠b.z ∧ avoids t (used b) := by
  obtain ⟨t,h⟩ := choose f (block b) (by have := pad b; omega)
  exact ⟨t,move b t h⟩

theorem twice {h : Host} (f : Family h) (d : 87538≤h.area) :
    ∃ b t : Batch h, t.z≠b.z ∧ avoids t (used b) ∧
      (used t++used b).Nodup ∧ 58≤(used t++used b).length ∧ (used t++used b).length≤76 := by
  obtain ⟨b,_⟩ := choose f [] (by simp; omega)
  obtain ⟨t,e,a⟩ := extend f d b
  have := sizes b
  have := sizes t
  refine ⟨b,t,e,a,List.pairwise_append.mpr ⟨t.separate,b.separate,?_⟩,by rw [List.length_append]; omega,
    by rw [List.length_append]; omega⟩
  intro u hu v hv eq
  subst v
  exact a u hu hv

theorem robust {h : Host} (f : Family h) (d : 87754≤h.area) (X : List Nat)
    (k : X.length≤41) : ∃ b : Batch h, avoids b X := choose f X (by omega)

theorem freshPair {h : Host} (f : Family h) (d : 87754≤h.area) (X : List Nat)
    (k : X.length≤3) : ∃ b t : Batch h, avoids b X ∧ avoids t X ∧ t.z≠b.z ∧ avoids t (used b) := by
  obtain ⟨b,u⟩ := choose f X (by omega)
  obtain ⟨t,v⟩ := choose f (X++block b) (by rw [List.length_append]; have := pad b; omega)
  exact ⟨b,t,u,fun j hj m => v j hj (List.mem_append.mpr (Or.inl m)),
    move b t (fun j hj m => v j hj (List.mem_append.mpr (Or.inr m)))⟩

end Selection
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

-- Interface to Study 892, thresholds for 44 and 39 leaves, trimming excess leaves.
def Pick (g : Base V) :=
  ∀ (n : Nat) (X : List V),
    ((n≤44 ∧ 80077+72*X.length<g.mass) ∨
     (n≤39 ∧ 76604+72*X.length<g.mass)) → Nonempty (Star g 19 n X)

theorem joint (g : Base V) (p : Pick g) (d : 87538≤g.mass)
    (X : List V) (h : 58≤X.length ∧ X.length≤76) :
    ∃ s : Star g 19 (100-X.length) X, ∃ t : Star g 19 24 s.add,
    ∃ u : Star g 19 24 t.add, ∃ v : Star g 19 39 u.add, v.add.length=191 := by
  obtain ⟨s⟩ := p (100-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 24 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 24 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩

theorem high (g : Base V) (p : Pick g) (d : 87765≤g.mass)
    (X : List V) (h : 58≤X.length ∧ X.length≤76) :
    ∃ s : Star g 19 (101-X.length) X, ∃ t : Star g 19 26 s.add,
    ∃ u : Star g 19 25 t.add, ∃ v : Star g 19 39 u.add, v.add.length=195 := by
  obtain ⟨s⟩ := p (101-X.length) X (by omega)
  have := size s
  obtain ⟨t⟩ := p 26 s.add (by omega)
  have := size t
  obtain ⟨u⟩ := p 25 t.add (by omega)
  have := size u
  obtain ⟨v⟩ := p 39 u.add (by omega)
  have := size v
  exact ⟨s,t,u,v,by omega⟩
end Stars

end S897

#print axioms S897.table0
#print axioms S897.pairTable
#print axioms S897.rebateTable
#print axioms S897.unitOK
#print axioms S897.slice0
#print axioms S897.slice1
#print axioms S897.slice2
#print axioms S897.slice3
#print axioms S897.slice4
#print axioms S897.slice5
#print axioms S897.cellTable
#print axioms S897.Geometry.mixed
#print axioms S897.Geometry.threeFree
#print axioms S897.Geometry.matrix
#print axioms S897.Bip.size
#print axioms S897.Bip.join
#print axioms S897.Bip.combine
#print axioms S897.Bip.dual
#print axioms S897.Sum.billMono
#print axioms S897.Sum.rawPair
#print axioms S897.Sum.free
#print axioms S897.Sum.pair
#print axioms S897.Sum.pairs
#print axioms S897.Sum.worst
#print axioms S897.Sum.regroup
#print axioms S897.Sum.expand
#print axioms S897.Sum.zero
#print axioms S897.Sum.linear
#print axioms S897.Sum.plusList
#print axioms S897.Sum.flatList
#print axioms S897.Sum.doubleList
#print axioms S897.Sum.selfPrice
#print axioms S897.Sum.counted
#print axioms S897.Sum.cell
#print axioms S897.Sum.cells
#print axioms S897.Sum.funding
#print axioms S897.Sum.funded
#print axioms S897.Sum.capped
#print axioms S897.Sum.master
#print axioms S897.Flow.charge
#print axioms S897.Flow.sumLimit
#print axioms S897.Flow.round
#print axioms S897.Flow.slotBound
#print axioms S897.Flow.units
#print axioms S897.Flow.weights
#print axioms S897.Flow.marks
#print axioms S897.Flow.numLe
#print axioms S897.Flow.bonusSum
#print axioms S897.Flow.adjusted
#print axioms S897.Flow.guardWeights
#print axioms S897.Flow.guardLower
#print axioms S897.Flow.lower
#print axioms S897.Flow.projectEq
#print axioms S897.Flow.colBound
#print axioms S897.Flow.atMiddle
#print axioms S897.Flow.actual
#print axioms S897.Flow.monotone
#print axioms S897.Flow.constants
#print axioms S897.Flow.point
#print axioms S897.Flow.bottom
#print axioms S897.Flow.receiver
#print axioms S897.Flow.Ledger
#print axioms S897.Flow.countAll
#print axioms S897.Flow.deletion
#print axioms S897.Flow.restricted
#print axioms S897.Flow.roundOne
#print axioms S897.Flow.unblocked
#print axioms S897.Flow.packing
#print axioms S897.Flow.direct
#print axioms S897.Flow.exactSurplus
#print axioms S897.Flow.tight
#print axioms S897.Flow.dense
#print axioms S897.Flow.manyOrTwenty
#print axioms S897.Flow.findSite
#print axioms S897.Flow.atBase
#print axioms S897.Flow.afterRemoval
#print axioms S897.Flow.spread
#print axioms S897.Flow.alternatives
#print axioms S897.Selection.smaller
#print axioms S897.Selection.sizes
#print axioms S897.Selection.choose
#print axioms S897.Selection.pad
#print axioms S897.Selection.move
#print axioms S897.Selection.extend
#print axioms S897.Selection.twice
#print axioms S897.Selection.robust
#print axioms S897.Selection.freshPair
#print axioms S897.Stars.size
#print axioms S897.Stars.joint
#print axioms S897.Stars.high
