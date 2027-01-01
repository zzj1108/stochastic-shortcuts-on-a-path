import Std
set_option maxHeartbeats 160000000
set_option maxRecDepth 50000
namespace S892

abbrev Kind := Fin 6
abbrev Cut := Fin 6
structure Limit where
  fringe : Nat
  ceiling : Nat
  B : Nat
  U : Nat
  localMin : Nat
  population : Nat
  stars : Nat
  bases : Nat
  margin : Nat
structure Price where
  w : Nat
  p : Nat
  r : Nat
  q : Nat
  s : Nat
  x : Nat
  y : Nat
  z : Nat
  T : Nat

def param (t : Cut) : Limit := match t.val with
  | 0 => ⟨18, 53, 27720926, 86932, 13, 1126938, 20490, 515, 486836999⟩
  | 1 => ⟨18, 49, 26788978, 84010, 53, 4885969, 95804, 2191, 2110738499⟩
  | 2 => ⟨18, 43, 25534803, 80077, 108, 9945610, 221014, 4353, 4296503249⟩
  | 3 => ⟨23, 46, 27826788, 87264, 8, 699834, 14580, 321, 302327999⟩
  | 4 => ⟨18, 48, 26586916, 83376, 62, 5701584, 114032, 2547, 2463083999⟩
  | _ => ⟨18, 38, 24427380, 76604, 156, 14413480, 360337, 6178, 6226622999⟩

def entry (t : Cut) (i : Kind) (peel : Bool) : Price := match t.val with
  | 0 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨248245, 0, 124123, 0, 0, 0, 0, 0, 496492⟩
    | 1 => ⟨58265, 58266, 58266, 0, 0, 379962, 0, 0, 116531⟩
    | 2 => ⟨110586, 64700, 55294, 0, 0, 248246, 248246, 0, 469419⟩
    | 3 => ⟨97786, 124123, 124123, 0, 0, 116531, 0, 0, 274614⟩
    | 4 => ⟨140350, 70176, 70176, 0, 0, 147968, 87763, 0, 689431⟩
    | 5 => ⟨168062, 84032, 84032, 0, 0, 58586, 50891, 50891, 1008375⟩
    | 6 => ⟨308007, 0, 110525, 0, 86958, 0, 0, 0, 1863434⟩
    | 7 => ⟨88258, 29420, 44130, 0, 0, 442100, 0, 0, 1025286⟩
    | 8 => ⟨101013, 50635, 50507, 0, 0, 212547, 123407, 0, 1310649⟩
    | 9 => ⟨101116, 62692, 62692, 0, 0, 0, 0, 0, 1385730⟩
    | 10 => ⟨107939, 53970, 40478, 0, 26985, 138372, 0, 0, 1594837⟩
    | _ => ⟨110560, 55281, 55281, 0, 0, 64106, 31724, 31724, 1863434⟩
  | 1 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨228921, 0, 114461, 0, 0, 0, 0, 0, 457843⟩
    | 1 => ⟨59863, 59864, 59864, 0, 0, 338115, 0, 0, 119728⟩
    | 2 => ⟨147190, 61908, 61908, 0, 23376, 143208, 48843, 0, 750132⟩
    | 3 => ⟨94007, 114461, 114461, 0, 0, 119728, 0, 0, 256304⟩
    | 4 => ⟨129862, 66156, 66156, 0, 0, 106878, 0, 0, 712670⟩
    | 5 => ⟨147190, 88582, 88582, 0, 0, 49064, 22169, 22169, 883141⟩
    | 6 => ⟨297651, 0, 123243, 0, 51166, 0, 0, 0, 1716725⟩
    | 7 => ⟨88842, 32562, 24422, 0, 40000, 475094, 0, 0, 973196⟩
    | 8 => ⟨105575, 24694, 24694, 0, 56190, 262948, 130549, 0, 1383587⟩
    | 9 => ⟨102331, 51166, 51166, 0, 0, 0, 0, 0, 1395267⟩
    | 10 => ⟨111619, 55810, 41858, 0, 27905, 110652, 0, 0, 1621381⟩
    | _ => ⟨109503, 72621, 72621, 0, 0, 22754, 0, 0, 1716725⟩
  | 2 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨207761, 0, 103881, 0, 0, 0, 0, 0, 415524⟩
    | 1 => ⟨63743, 46418, 46418, 0, 0, 322689, 0, 0, 162141⟩
    | 2 => ⟨141874, 45763, 45763, 0, 50349, 193075, 0, 0, 799969⟩
    | 3 => ⟨92835, 46418, 46418, 0, 0, 322689, 0, 0, 278506⟩
    | 4 => ⟨127889, 85260, 63945, 0, 0, 60996, 0, 0, 741697⟩
    | 5 => ⟨163682, 113945, 113945, 0, 0, 54561, 8547, 8547, 982094⟩
    | 6 => ⟨283715, 0, 95883, 0, 91952, 0, 0, 0, 1519309⟩
    | 7 => ⟨101902, 29344, 44057, 0, 13790, 321553, 0, 0, 1103548⟩
    | 8 => ⟨124236, 28126, 29427, 0, 65385, 258421, 0, 0, 1676239⟩
    | 9 => ⟨106929, 66294, 66294, 0, 0, 0, 0, 0, 1297407⟩
    | 10 => ⟨124212, 64087, 48065, 0, 28084, 117162, 0, 0, 1701730⟩
    | _ => ⟨128313, 93059, 93059, 0, 0, 42772, 7427, 7427, 1751976⟩
  | 3 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨176610, 0, 88306, 0, 0, 0, 0, 0, 353222⟩
    | 1 => ⟨58346, 29174, 29174, 0, 0, 294876, 0, 0, 175039⟩
    | 2 => ⟨79710, 47411, 39856, 0, 0, 176611, 176611, 0, 336033⟩
    | 3 => ⟨78915, 39458, 39458, 0, 0, 253737, 0, 0, 257316⟩
    | 4 => ⟨97651, 72345, 54259, 0, 0, 91512, 13976, 0, 512817⟩
    | 5 => ⟨170538, 128987, 128987, 0, 0, 56847, 24364, 24364, 1023230⟩
    | 6 => ⟨252967, 0, 105709, 0, 41552, 0, 0, 0, 1178077⟩
    | 7 => ⟨117225, 55318, 41489, 0, 34250, 163764, 0, 0, 1151057⟩
    | 8 => ⟨194902, 97452, 97452, 0, 0, 223598, 223598, 0, 2046459⟩
    | 9 => ⟨107133, 53567, 53567, 0, 0, 48062, 0, 0, 1178077⟩
    | 10 => ⟨169268, 135290, 127717, 0, 0, 10912, 0, 0, 1965747⟩
    | _ => ⟨170538, 128987, 128987, 0, 0, 56847, 24364, 24364, 2046459⟩
  | 4 => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨224243, 0, 112122, 0, 0, 0, 0, 0, 448488⟩
    | 1 => ⟨60161, 60162, 60162, 0, 0, 328165, 0, 0, 120324⟩
    | 2 => ⟨146080, 51447, 51447, 0, 43187, 167308, 69954, 0, 757070⟩
    | 3 => ⟨97982, 48992, 48992, 0, 0, 328165, 0, 0, 316289⟩
    | 4 => ⟨126778, 84520, 63390, 0, 0, 65337, 1080, 0, 700967⟩
    | 5 => ⟨170427, 105037, 105037, 0, 0, 56810, 19903, 19903, 1022563⟩
    | 6 => ⟨295406, 0, 91555, 0, 112299, 0, 0, 0, 1684932⟩
    | 7 => ⟨97005, 24648, 30845, 0, 35318, 366217, 0, 0, 1104843⟩
    | 8 => ⟨111939, 19903, 26664, 0, 58612, 277007, 0, 0, 1574788⟩
    | 9 => ⟨104798, 72366, 72366, 0, 0, 0, 0, 0, 1311359⟩
    | 10 => ⟨112874, 56438, 42329, 0, 28219, 100550, 0, 0, 1640106⟩
    | _ => ⟨114152, 77243, 77243, 0, 0, 53384, 0, 0, 1707478⟩
  | _ => match i.val + (if peel then 6 else 0) with
    | 0 => ⟨198139, 0, 99070, 0, 0, 0, 0, 0, 396279⟩
    | 1 => ⟨66144, 33073, 33073, 0, 0, 330134, 0, 0, 198433⟩
    | 2 => ⟨134215, 38166, 38166, 0, 57886, 235700, 124834, 0, 768402⟩
    | 3 => ⟨108690, 54346, 54346, 0, 0, 0, 0, 0, 613659⟩
    | 4 => ⟨127139, 63570, 63570, 0, 0, 136867, 0, 0, 744390⟩
    | 5 => ⟨185054, 137535, 137535, 0, 0, 61685, 6149, 6149, 1110327⟩
    | 6 => ⟨271413, 0, 108406, 0, 54602, 0, 0, 0, 1345020⟩
    | 7 => ⟨116642, 32600, 26285, 0, 64074, 211635, 0, 0, 1235450⟩
    | 8 => ⟨182798, 91400, 91400, 0, 0, 155420, 106230, 0, 2170228⟩
    | 9 => ⟨109203, 54602, 54602, 0, 0, 0, 0, 0, 1304060⟩
    | 10 => ⟨162307, 97466, 97466, 0, 0, 94217, 0, 0, 2065725⟩
    | _ => ⟨172147, 115994, 115994, 0, 0, 57383, 52139, 52139, 2143214⟩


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
  ((price t u).w+(price t v).w)*r.h*c.h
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
theorem table2 : ∀ i j : Kind, testPair 2 i j = true := by decide +kernel
theorem table3 : ∀ i j : Kind, testPair 3 i j = true := by decide +kernel
theorem table4 : ∀ i j : Kind, testPair 4 i j = true := by decide +kernel
theorem table5 : ∀ i j : Kind, testPair 5 i j = true := by decide +kernel
theorem pairTable (t : Cut) (i j : Kind) (ord : i.val ≤ j.val) (f s w : Bool)
    (x y : Kind) : verify t i j f s w (x.val+1) (y.val+1) = true := by
  have z : testPair t i j = true := by
    have d : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 :=
      (by decide : ∀ v : Cut, v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5) t
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl
    · exact table0 i j
    · exact table1 i j
    · exact table2 i j
    · exact table3 i j
    · exact table4 i j
    · exact table5 i j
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
def lim (t : Cut) (u : Tag) := if u.peel then (param t).fringe else (param t).ceiling
def unit (t : Cut) (u : Tag) := 1800*(price t u).T / area u.i
def ask (t : Cut) (m : Nat) (u : Tag) := (m-1)*(price t u).w
def budget (t : Cut) (u : Tag) := lim t u * unit t u
def left (t : Cut) (u : Tag) :=
  1800000000*density u.i + allowance t u + budget t u

theorem unitOK : ∀ t : Cut, ∀ i : Kind, ∀ s : Bool,
    unit t ⟨i,s⟩ * area i=1800*(price t ⟨i,s⟩).T ∧ area i*density i≤72 ∧ density i≤3 := by decide
theorem cellTable : ∀ t : Cut, ∀ i : Kind, ∀ s : Bool, ∀ m : Fin 27,
    m.val*left t ⟨i,s⟩ ≤ 1800*(m.val*ask t m.val ⟨i,s⟩+(param t).B) := by decide +kernel
theorem limits : ∀ t : Cut,
    1000000*(param t).U ≤ 3136*(param t).B ∧
    3136*(param t).B < 1000000*((param t).U+1) := by decide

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
def Route (g : Grid V R) (i : R) (x y : V) : Option V → Prop
  | none => g.owns i x y
  | some z => g.owns i x z ∧ g.owns i z y

theorem uniqueRoute (g : Grid V R) {i j : R} {x y : V} {u v : Option V}
    (ne : x ≠ y) (p : Route g i x y u) (q : Route g j x y v) : i=j ∧ u=v := by
  cases u <;> cases v <;> simp only [Route] at *
  · exact ⟨g.unique p q,trivial⟩
  · exact (g.noTriangle (g.edge p) (g.edge q.1) (g.edge q.2)).elim
  · exact (g.noTriangle (g.edge q) (g.edge p.1) (g.edge p.2)).elim
  · have h := g.noSquare ne (g.edge p.1) (g.edge p.2) (g.edge q.1) (g.edge q.2)
    subst_vars
    exact ⟨g.unique p.1 q.1,rfl⟩

structure Path (g : Grid V R) where
  ends : V × V
  mid : Option V
  owner : R
  diff : ends.1 ≠ ends.2
  valid : Route g owner ends.1 ends.2 mid

theorem subsetSize {α : Type} (xs ys : List α) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length≤ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have z := ih (ys.erase x) d (by
      intro a ha
      have ne : a ≠ x := by intro e; subst a; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [ha])))
    rw [List.length_erase_of_mem hx] at z
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem injection {g : Grid V R} {p q : Path g} (e : p.ends=q.ends) : p=q := by
  cases p with
  | mk a m i h t =>
    cases q with
    | mk b n j _ s =>
      change a=b at e
      subst b
      obtain ⟨rfl,rfl⟩ := uniqueRoute g h t s
      rfl

theorem capacity {g : Grid V R} (xs : List (Path g)) (pool : List (V × V))
    (d : xs.Nodup) (fit : ∀ p ∈ xs, p.ends ∈ pool) : xs.length ≤ pool.length := by
  have nd : (xs.map Path.ends).Nodup := d.map Path.ends (fun _ _ ne e => ne (injection e))
  have sub : xs.map Path.ends ⊆ pool := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact fit _ hp
  simpa using subsetSize _ _ nd sub

theorem alternating {g : Grid V R} (xs : List (Path g)) (pool : List (V × V))
    (d : xs.Nodup) (fit : ∀ p ∈ xs, p.ends ∈ pool) (senders : Nat)
    (used : 9+9*senders ≤ xs.length) (size : pool.length=18) : senders≤1 := by
  have := capacity xs pool d fit
  omega

theorem perReceiver {g : Grid V R} (xs : List (Path g)) (pool : List (V × V))
    (d : xs.Nodup) (fit : ∀ p ∈ xs, p.ends ∈ pool) (senders : Nat)
    (used : 36+9*senders ≤ xs.length) (size : pool.length=72) : senders≤4 := by
  have := capacity xs pool d fit
  omega

-- A 4 by 6 receiver spends all of its distance-(2,2) pairs.
theorem saturated {g : Grid V R} (xs : List (Path g)) (pool : List (V × V))
    (d : xs.Nodup) (fit : ∀ p ∈ xs, p.ends ∈ pool) (external : Nat)
    (used : 24+external ≤ xs.length) (size : pool.length=24) : external=0 := by
  have := capacity xs pool d fit
  omega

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

structure Cell where
  xs : List Tag
  size : xs.length≤26
def vol (c : Cell) := tot c.xs (fun u => density u.i)
def cap (t : Cut) (c : Cell) := tot c.xs (allowance t)
def cash (t : Cut) (c : Cell) := tot c.xs (budget t)
def load (t : Cut) (c : Cell) := tot c.xs (ask t c.xs.length)
theorem part (t : Cut) (m : Fin 27) (xs : List Tag) :
    m.val*(1800000000*tot xs (fun u => density u.i)+tot xs (allowance t)+tot xs (budget t)) ≤
    1800*(m.val*tot xs (ask t m.val)+xs.length*(param t).B) := by
  induction xs with
  | nil => simp [tot]
  | cons u xs ih =>
    cases u with
    | mk i s =>
     have z := cellTable t i s m
     simp only [tot,List.map_cons,List.sum_cons,List.length_cons,left,Nat.mul_add,
       Nat.add_mul,Nat.one_mul,Nat.mul_left_comm m.val 1800000000] at *
     omega

theorem cell (t : Cut) (c : Cell) :
    1800000000*vol c + cap t c + cash t c ≤ 1800*(load t c+(param t).B) := by
  by_cases h : 0<c.xs.length
  · have z := part t ⟨c.xs.length,by have := c.size; omega⟩ c.xs
    apply Nat.le_of_mul_le_mul_left _ h
    unfold vol cap cash load
    rw [Nat.mul_left_comm c.xs.length 1800,Nat.mul_add c.xs.length _ (param t).B]
    exact z
  · have eq : c.xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [vol,cap,cash,load,eq,tot]

theorem cells (t : Cut) (cs : List Cell) :
    1800000000*tot cs vol + tot cs (cap t) + tot cs (cash t) ≤
      1800*(tot cs (load t)+cs.length*(param t).B) := by
  induction cs with
  | nil => simp [tot]
  | cons c cs ih =>
    have := cell t c
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul] at *
    omega

-- A fringe endpoint pays when it is removed first. Both core endpoints pay.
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

theorem master (t : Cut) (d : Data t) :
    1000000*tot d.cs vol + tot d.rs (full t) ≤ d.cs.length*(param t).B + tot d.rs (spent t) := by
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

theorem oneBase (t : Cut) (d : Data t) (n : d.cs.length=3136)
    (h : ∀ v ∈ d.rs, v.paid ≤ lim t v.tag) : tot d.cs vol ≤ (param t).U := by
  have := master t d
  have := capped t _ h
  have := (limits t).2
  rw [n] at *
  omega
end Sum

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

-- The restricted family supplies actual core neighbour lists and
-- the fringe order supplies the bound on later neighbours.
structure Restriction (g : Base V) (t : Cut) (X : List V) where
  d : Data t
  cells : d.cs.length=3136
  loss : g.mass ≤ tot d.cs vol + 72*X.length
  fringe : ∀ v ∈ d.rs, v.tag.peel=true → v.paid≤(param t).fringe
  neighbors : ∀ v ∈ d.rs, v.tag.peel=false →
    ∃ u : V, ∃ ys : List V, ys.length=v.paid ∧ (u::ys).Nodup ∧
    (∀ x ∈ u::ys, fresh g ((param t).fringe+1) X x) ∧ (∀ x ∈ ys, g.edge u x)

def Model (g : Base V) := ∀ t X, Nonempty (Restriction g t X)

theorem select (g : Base V) (M : Model g) (t : Cut) (X : List V)
    (need : (param t).U + 72*X.length < g.mass) :
    Nonempty (Star g ((param t).fringe+1) ((param t).ceiling+1) X) := by
  obtain ⟨a⟩ := M t X
  have ex : ∃ v ∈ a.d.rs, lim t v.tag < v.paid := by
    apply Classical.byContradiction
    intro h
    have small : ∀ v ∈ a.d.rs, v.paid ≤ lim t v.tag := by
      intro v hv
      exact Nat.le_of_not_gt (fun z => h ⟨v,hv,z⟩)
    have := oneBase t a.d a.cells small
    have := a.loss
    omega
  obtain ⟨v,hv,h⟩ := ex
  cases E : v.tag.peel with
  | true =>
    have := a.fringe v hv E
    simp [lim,E] at h
    omega
  | false =>
    obtain ⟨u,ys,sz,nd,free,adj⟩ := a.neighbors v hv E
    let n := (param t).ceiling+1
    simp [lim,E] at h
    have len : n≤ys.length := by unfold n; omega
    have sub : (u::ys.take n).Sublist (u::ys) := List.Sublist.cons₂ u (List.take_sublist n ys)
    refine ⟨⟨u,ys.take n,by rw [List.length_take,Nat.min_eq_left len], nd.sublist sub,
      fun x hx => free _ (sub.subset hx), fun x hx => adj _ (List.mem_of_mem_take hx)⟩⟩

theorem hit (g : Base V) (M : Model g) (t : Cut) (X : List V)
    (h : ¬Nonempty (Star g ((param t).fringe+1) ((param t).ceiling+1) X)) :
    g.mass ≤ (param t).U + 72*X.length := Nat.le_of_not_gt (fun z => h (select g M t X z))

def Chain (g : Base V) (firstCore i j : Nat) : Prop :=
  ∃ s : Star g firstCore i [], ∃ t : Star g 19 j s.add,
    ∃ u : Star g 19 44 t.add, Nonempty (Star g 19 39 u.add)

theorem four (g : Base V) (M : Model g) (h : 87637 < g.mass) : Chain g 19 54 49 := by
  obtain ⟨s⟩ : Nonempty (Star g 19 54 []) := select g M 0 [] (by change 86932+72*0<g.mass; omega)
  have a := size s
  simp only [List.length_nil] at a
  obtain ⟨t⟩ : Nonempty (Star g 19 49 s.add) := select g M 4 _ (by
    change 83376+72*s.add.length<g.mass
    omega)
  have b := size t
  obtain ⟨u⟩ : Nonempty (Star g 19 44 t.add) := select g M 2 _ (by
    change 80077+72*t.add.length<g.mass
    omega)
  have c := size u
  exact ⟨s,t,u,select g M 5 u.add (by change 76604+72*u.add.length<g.mass; omega)⟩

theorem mixed (g : Base V) (M : Model g) (h : 87466 < g.mass) : Chain g 24 47 50 := by
  obtain ⟨s⟩ : Nonempty (Star g 24 47 []) := select g M 3 [] (by change 87264+72*0<g.mass; omega)
  have a := size s
  simp only [List.length_nil] at a
  obtain ⟨t⟩ : Nonempty (Star g 19 50 s.add) := select g M 1 _ (by
    change 84010+72*s.add.length<g.mass
    omega)
  have b := size t
  obtain ⟨u⟩ : Nonempty (Star g 19 44 t.add) := select g M 2 _ (by
    change 80077+72*t.add.length<g.mass
    omega)
  have c := size u
  exact ⟨s,t,u,select g M 5 u.add (by change 76604+72*u.add.length<g.mass; omega)⟩

theorem twins (g : Base V) (M : Model g) (h : 87682 < g.mass) : Chain g 19 50 50 := by
  obtain ⟨s⟩ : Nonempty (Star g 19 50 []) := select g M 1 [] (by change 84010+72*0<g.mass; omega)
  have a := size s
  simp only [List.length_nil] at a
  obtain ⟨t⟩ : Nonempty (Star g 19 50 s.add) := select g M 1 _ (by
    change 84010+72*s.add.length<g.mass
    omega)
  have b := size t
  obtain ⟨u⟩ : Nonempty (Star g 19 44 t.add) := select g M 2 _ (by
    change 80077+72*t.add.length<g.mass
    omega)
  have c := size u
  exact ⟨s,t,u,select g M 5 u.add (by change 76604+72*u.add.length<g.mass; omega)⟩

theorem arithmetic : ∀ t : Cut,
    let p := param t
    p.U+72*(p.localMin-1)<87808 ∧
    92625*p.U+72*(p.population-1)<8133216000 ∧
    92625*p.U+72*(p.ceiling+2)*(p.stars-1)<8133216000 ∧
    92625*p.U+(244608-p.U)*(p.bases-1)<8133216000 ∧
    6*92625*p.U+p.margin<6*8133216000 := by decide

theorem localHit (g : Base V) (M : Model g) (t : Cut) (X : List V)
    (h : ¬Nonempty (Star g ((param t).fringe+1) ((param t).ceiling+1) X))
    (heavy : 87808 ≤ g.mass) : (param t).localMin≤X.length := by
  have := hit g M t X h
  have := (arithmetic t).1
  omega

theorem totalHit (t : Cut) (D X : Nat) (h : D≤92625*(param t).U+72*X)
    (heavy : 8133216000≤D) : (param t).population≤X := by
  have := (arithmetic t).2.1
  omega
theorem packing (t : Cut) (D N : Nat) (h : D≤92625*(param t).U+72*((param t).ceiling+2)*N)
    (heavy : 8133216000≤D) : (param t).stars≤N := by
  have v := (arithmetic t).2.2.1
  apply Nat.le_of_not_gt
  intro l
  have := Nat.mul_le_mul_left (72*((param t).ceiling+2)) (show N≤(param t).stars-1 by omega)
  omega
theorem spread (t : Cut) (D N : Nat) (h : D≤92625*(param t).U+(244608-(param t).U)*N)
    (heavy : 8133216000≤D) : (param t).bases≤N := by
  have := (arithmetic t).2.2.2.1
  apply Nat.le_of_not_gt
  intro l
  have := Nat.mul_le_mul_left (244608-(param t).U) (show N≤(param t).bases-1 by omega)
  omega

def exceed (q : Nat) (g : Base V) := if q<g.mass then 1 else 0
theorem split (q : Nat) (gs : List (Base V)) (h : ∀ g ∈ gs, g.mass ≤ 244608) :
    tot gs Base.mass ≤ gs.length*q+(244608-q)*tot gs (exceed q) := by
  induction gs with
  | nil => simp [tot]
  | cons g gs ih =>
    have := ih (fun u hu => h _ (by simp [hu]))
    have := h g (by simp)
    simp only [tot,List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add] at *
    by_cases l : q<g.mass
    · rw [show exceed q g=1 by simp [exceed,l],Nat.mul_one]; omega
    · rw [show exceed q g=0 by simp [exceed,l],Nat.mul_zero]; omega

theorem across (gs : List (Base V)) (n : gs.length=92625)
    (h : ∀ g ∈ gs, g.mass ≤ 244608) (big : 8133216000≤tot gs Base.mass) :
    101≤tot gs (exceed 87637) ∧ 202≤tot gs (exceed 87466) ∧ 75≤tot gs (exceed 87682) ∧
    1≤tot gs (exceed 87807) := by
  have := split 87637 gs h
  have := split 87466 gs h
  have := split 87682 gs h
  have := split 87807 gs h
  rw [n] at *
  omega

theorem robust (t : Cut) (D R L E : Nat)
    (input : 6*8133216000+E ≤ 6*D+16*R+54*L)
    (small : 16*R+54*L≤(param t).margin+E) : 92625*(param t).U<D := by
  have := (arithmetic t).2.2.2.2
  omega
theorem robustFour (D R L E : Nat) (input : 6*8133216000+E ≤ 6*D+16*R+54*L)
    (small : 16*R+54*L≤95033249+E) : 92625*87637<D := by omega
end Stars

end S892

#print axioms S892.table0
#print axioms S892.table1
#print axioms S892.table2
#print axioms S892.table3
#print axioms S892.table4
#print axioms S892.table5
#print axioms S892.pairTable
#print axioms S892.unitOK
#print axioms S892.cellTable
#print axioms S892.limits
#print axioms S892.Geometry.uniqueRoute
#print axioms S892.Geometry.subsetSize
#print axioms S892.Geometry.injection
#print axioms S892.Geometry.capacity
#print axioms S892.Geometry.alternating
#print axioms S892.Geometry.perReceiver
#print axioms S892.Geometry.saturated
#print axioms S892.Geometry.matrix
#print axioms S892.Sum.billMono
#print axioms S892.Sum.pair
#print axioms S892.Sum.pairs
#print axioms S892.Sum.part
#print axioms S892.Sum.cell
#print axioms S892.Sum.cells
#print axioms S892.Sum.funding
#print axioms S892.Sum.funded
#print axioms S892.Sum.capped
#print axioms S892.Sum.master
#print axioms S892.Sum.oneBase
#print axioms S892.Stars.size
#print axioms S892.Stars.select
#print axioms S892.Stars.hit
#print axioms S892.Stars.four
#print axioms S892.Stars.mixed
#print axioms S892.Stars.twins
#print axioms S892.Stars.arithmetic
#print axioms S892.Stars.localHit
#print axioms S892.Stars.totalHit
#print axioms S892.Stars.packing
#print axioms S892.Stars.spread
#print axioms S892.Stars.split
#print axioms S892.Stars.across
#print axioms S892.Stars.robust
#print axioms S892.Stars.robustFour
