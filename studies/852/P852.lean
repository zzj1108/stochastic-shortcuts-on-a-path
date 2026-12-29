import Std
/- Study 852. Arithmetic certificates with an explicit graph interface.
   The matrix-to-quadratic implication and row constructions are paper inputs. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000
namespace S852

-- A reused pair pays only up to capacity two. The first count is
-- the number of incident nonzero even faces, the second the odd ones.
theorem pairBound (e f z m : Nat) (zz : z ≤ 1)
    (hit : z = 1 → 0 < e + f) (odd : m = f%2) :
    2*z + 2*(e-1) + (f-2) ≤ 2*e + f + m := by omega

theorem packing (E F d m u v p q : Nat)
    (cost : 2*d+2*u+v ≤ 6*E+3*F+m)
    (one : E ≤ p+u) (two : F ≤ q+v) :
    2*d ≤ 4*E+2*p+2*F+q+m := by omega

def live (n : Nat) := if 0 < n then 1 else 0
theorem capFour (p t r : Nat) (tri : r ≤ p+t) :
    min r 4 ≤ p+min t 4 := by omega

theorem capSum (p a b : Nat) :
    min (p+a+b) 4 ≤ p+min a 4+min b 4 := by omega

theorem truncation (s : List Nat) :
    min s.sum 4 ≤ (s.map (fun x => min x 4)).sum := by
  induction s with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons,List.map_cons] at *
    omega

theorem parityCharge (r low high : Nat) (a : r=low+high)
    (b : low%2 = 0) :
    r+r%2 ≤ low+2*high := by omega

theorem paritySum (s : List Nat) :
    (s.map (fun r => r+r%2)).sum =
      s.sum + (s.map (fun r => r%2)).sum := by
  induction s with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at *
    omega

-- Multiplicities on one table before summing its signed weights.
structure Pair where
  evenFaces : Nat
  oddFaces : Nat
  liveBit : Nat
  bit : liveBit ≤ 1
  occurs : liveBit = 1 → 0 < evenFaces+oddFaces

def tot (s : List Pair) (f : Pair → Nat) := (s.map f).sum
def spill1 (e : Pair) := e.evenFaces-1
def spill2 (e : Pair) := e.oddFaces-2
def modBit (e : Pair) := e.oddFaces%2

theorem pairSum (s : List Pair) :
    2*tot s Pair.liveBit + 2*tot s spill1 + tot s spill2 ≤
    2*tot s Pair.evenFaces + tot s Pair.oddFaces + tot s modBit := by
  induction s with
  | nil => simp [tot]
  | cons e xs ih =>
    have v := pairBound e.evenFaces e.oddFaces e.liveBit (e.oddFaces%2) e.bit e.occurs rfl
    simp only [tot,List.map_cons,List.sum_cons,spill1,spill2,modBit] at *
    omega

theorem globalUpper (s : List Pair) (E F p q : Nat)
    (a : tot s Pair.evenFaces = 3*E) (b : tot s Pair.oddFaces = 3*F)
    (one : E ≤ p+tot s spill1) (two : F ≤ q+tot s spill2) :
    2*tot s Pair.liveBit ≤ 4*E+2*p+2*F+q+tot s modBit := by
  have h := pairSum s
  omega

theorem priced (p d f z m : Nat) (h : z ≤ 1) (par : m = p%2)
    (zero : z = 0 → d = p)
    (nz : 0 < d → 2 ≤ d) (hh : f=live d) :
    2*f+m ≤ p+2*z := by
  unfold live at hh
  split at hh <;> omega

theorem rowResidue (c m neg f x y : Nat)
    (balance : (2*c+2*neg+2*x+4*y)%4 = (2*f+m)%4)
    (even : m%2 = 0) :
    (c+neg+f+m/2)%2 ≤ x := by omega

theorem oddExcess (d m o extra cost : Nat)
    (charge : 2*d + 2*extra ≤ cost+m) (both : o ≤ 2*extra) :
    2*d+o ≤ cost+m := by omega

-- Each entry is one test of a degree tail. Count is the claimed lower
-- bound. The polynomial uses count-1 as the hypothetical upper bound.
structure Test where
  k : Nat
  count : Nat
  l : Int
  a : Int
  b : Int
  d : Int

def height (z : Test) : Int := 1208-2*(z.count:Int)
def poly (t : Nat) (z : Test) (c : Int) : Int :=
  let n : Int := 3250
  let s : Int := t
  let k : Int := z.k
  let h := height z
  let x := h-2*c
  let g := (114-2*k)*n-115*s
  let a := z.a
  let b := z.b
  let d := z.d
  let l := z.l
  2*a*b*((115*(s+c)-(115-2*k)*n)*x*d-g*c*l)+
    15*(a*a*s*(n-s)*b+b*(n*(x*d*d+c*l*l)-(x*d+c*l)*(x*d+c*l))+
       b*b*c*(n-c)*a+a*d*d*x*(n-x))

structure Quad where
  u : Int
  v : Int
  w : Int

-- Twice the interpolating polynomial at 0,1,2. Its value at c is
-- w+v*c-u*c*c. The factor of two avoids integer division.
def coeff (t : Nat) (z : Test) : Quad :=
  let p := poly t z
  let u := 2*p 1-p 0-p 2
  ⟨u,2*(p 1-p 0)+u,2*p 0⟩

def admissible (t : Nat) (z : Test) : Bool :=
  let h := height z
  let y := 2*(t:Int)-3250
  decide (2 ≤ z.k ∧ z.k ≤ 56 ∧ 1 ≤ z.count ∧ z.count ≤ 604 ∧
    0 ≤ z.l ∧ 0 < z.d ∧ 0 < z.a ∧ 0 < z.b ∧
    15*z.a*y ≤ 230*h*z.d ∧ 30*z.a*y ≤ 230*z.l*h)

def good (t : Nat) (z : Test) : Bool :=
  let q := coeff t z
  admissible t z && decide (0 < q.u ∧ q.v*q.v+4*q.u*q.w < 0)

theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have y : 0 ≤ -x := by omega
    have z := Int.mul_nonneg y y
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z

theorem negQuad (u v w x : Int) (pos : 0 < u)
    (disc : v*v+4*u*w < 0) (h : 0 ≤ w+v*x-u*x*x) : False := by
  have a := square (v-2*u*x)
  have b := Int.mul_nonneg (show 0 ≤ 4*u by omega) h
  have eq : (v-2*u*x)*(v-2*u*x) + 4*u*(w+v*x-u*x*x) = v*v+4*u*w := by
    simp only [Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    rw [show (2:Int)*2=4 by decide]
    have h4 : u * (v * (x * 4)) = u * (v * (x * 2)) + u * (v * (x * 2)) := by
      rw [show (4:Int)=2+2 by decide, Int.mul_add,Int.mul_add,Int.mul_add]
    omega
  omega

-- The paper constructs the quadratic inequality from a principal
-- permutation of the residual matrix, mixing and the local injection.
def Input (s : Nat) (J : Nat → Nat) :=
  ∀ t z, s ≤ t → admissible t z = true → J z.k < z.count →
    ∃ c : Int, let q := coeff t z
               0 ≤ q.w+q.v*c-q.u*c*c

theorem testLower (s : Nat) (J : Nat → Nat) (hyp : Input s J)
    (t : Nat) (z : Test) (st : s ≤ t) (g : good t z = true) :
    z.count ≤ J z.k := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at g
  by_cases h : J z.k < z.count
  · obtain ⟨c,hc⟩ := hyp t z st g.1 h
    exact (negQuad _ _ _ c g.2.1 g.2.2 hc).elim
  · omega

def tails (J : Nat → Nat) (ks : List Nat) := (ks.map J).sum

def aligns : List Nat → List Test → Bool
  | _, [] => true
  | [], _::_ => false
  | k::ks, z::zs => (k == z.k) && aligns ks zs

theorem addTests (s : Nat) (J : Nat → Nat) (hyp : Input s J)
    (t : Nat) (st : s ≤ t) (ks : List Nat) (zs : List Test)
    (align : aligns ks zs = true) (valid : zs.all (good t) = true) :
    (zs.map Test.count).sum ≤ tails J ks := by
  induction zs generalizing ks with
  | nil => simp
  | cons z zs ih =>
    cases ks with
    | nil => simp [aligns] at align
    | cons k ks =>
      simp only [aligns,Bool.and_eq_true,beq_iff_eq] at align
      simp only [List.all_cons,Bool.and_eq_true] at valid
      have a := testLower s J hyp t z st valid.1
      have b := ih ks align.2 valid.2
      rw [align.1]
      simp only [tails,List.map_cons,List.sum_cons] at *
      omega

structure Block where
  stop : Nat
  tests : List Test

def scan (ks : List Nat) (m target : Nat) : Nat → List Block → Bool
  | low, [] => decide (target ≤ m*low)
  | low, q::qs =>
    decide (low ≤ q.stop) && aligns ks q.tests && q.tests.all (good q.stop) &&
    decide (target ≤ m*low+(q.tests.map Test.count).sum) &&
    scan ks m target (q.stop+1) qs

theorem series (s : Nat) (J : Nat → Nat) (hyp : Input s J)
    (ks : List Nat) (m target low : Nat) (qs : List Block)
    (h : scan ks m target low qs = true) (l : low ≤ s) :
    target ≤ m*s+tails J ks := by
  induction qs generalizing low with
  | nil =>
    simp only [scan,decide_eq_true_eq] at h
    have a := Nat.mul_le_mul_left m l
    omega
  | cons q qs ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases st : s ≤ q.stop
    · have u := addTests s J hyp q.stop st ks q.tests h.1.1.1.2 h.1.1.2
      have a := Nat.mul_le_mul_left m l
      omega
    · exact ih (q.stop+1) h.2 (by omega)

def K1 : List Nat := [4,5,6,7,8,9,10,11,12]
def K2 : List Nat := [2,4,6,8,10,12,14]
def K3 : List Nat := [12,15,18,21,24,27,30,33,36,39]

structure Row where
  r : Nat
  c : Nat
  p : Nat
  charge : r ≤ 3*p+c
  clean : 0 < r → c = 0 → 4 ≤ p

def sum (xs : List Row) (f : Row → Nat) := (xs.map f).sum
def flag (k r : Nat) := if k < r then 1 else 0
def degree (xs : List Row) (k : Nat) := sum xs (fun v => flag k v.r)
def count (xs : List Row) := degree xs 0
def visits (ks : List Nat) (r : Nat) := tails (fun k => flag k r) ks
def tail (v : Row) := v.r-4
def odd (v : Row) := v.r%2
def excess (v : Row) := v.c-4
def active (v : Row) := flag 0 v.c

theorem costs (v : Row) :
    visits K1 v.r ≤ tail v ∧
    2*flag 0 v.r+2*visits K2 v.r ≤ v.r+odd v ∧
    12*flag 0 v.r+3*visits K3 v.r ≤ 3*v.p+12*active v+excess v ∧
    13*flag 12 v.r ≤ v.r := by
  have a := v.charge
  have b := v.clean
  simp [visits,tails,K1,K2,K3,flag,tail,odd,active,excess]
  refine ⟨?_,?_,?_,?_⟩
  all_goals repeat' first | omega | split

theorem addTail (xs : List Row) (v : Row) (ks : List Nat) :
    tails (degree (v::xs)) ks = visits ks v.r + tails (degree xs) ks := by
  induction ks with
  | nil => simp [tails,visits]
  | cons k ks ih =>
    simp only [tails,visits,List.map_cons,List.sum_cons] at *
    have step : degree (v::xs) k = flag k v.r+degree xs k := by simp [degree,sum]
    omega

theorem accounting (xs : List Row) :
    tails (degree xs) K1 ≤ sum xs tail ∧
    2*count xs+2*tails (degree xs) K2 ≤ sum xs Row.r+sum xs odd ∧
    12*count xs+3*tails (degree xs) K3 ≤ 3*sum xs Row.p+12*sum xs active+sum xs excess ∧
    13*degree xs 12 ≤ sum xs Row.r ∧ degree xs 2 ≤ count xs := by
  induction xs with
  | nil => simp [tails,degree,sum,count,K1,K2,K3]
  | cons v xs ih =>
    rw [addTail, addTail, addTail]
    have a := costs v
    have g : flag 2 v.r ≤ flag 0 v.r := by unfold flag; split <;> split <;> omega
    simp only [count,degree,sum,List.map_cons,List.sum_cons] at *
    omega

def list1 : List Block := [
  ⟨1706,[⟨4,509,2229,712,647,1000⟩,⟨5,500,2202,733,665,1000⟩,⟨6,489,2210,769,695,1000⟩,⟨7,475,2269,825,743,1000⟩,⟨8,460,2267,865,774,1000⟩,⟨9,441,2306,924,820,1000⟩,⟨10,417,2373,1000,876,1000⟩,⟨11,388,2435,1082,932,1000⟩,⟨12,350,2538,1191,999,1000⟩]⟩,
  ⟨1930,[⟨4,465,2278,869,773,1000⟩,⟨5,447,2307,924,815,1000⟩,⟨6,424,2372,1000,871,1000⟩,⟨7,396,2437,1083,927,1000⟩,⟨8,360,2530,1188,991,1000⟩,⟨9,313,2657,1321,1062,1000⟩,⟨10,247,2868,1512,1148,1000⟩,⟨11,152,3192,1786,1243,1000⟩]⟩,
  ⟨2052,[⟨4,427,2366,1007,870,1000⟩,⟨5,399,2435,1094,928,1000⟩,⟨6,363,2532,1203,993,1000⟩,⟨7,315,2675,1347,1069,1000⟩,⟨8,249,2885,1541,1153,1000⟩,⟨9,152,3227,1831,1251,1000⟩]⟩,
  ⟨2126,[⟨4,395,2458,1126,943,1000⟩,⟨5,357,2566,1243,1011,1000⟩,⟨6,306,2722,1399,1089,1000⟩,⟨7,235,2954,1613,1176,1000⟩,⟨8,128,3349,1943,1279,1000⟩]⟩,
  ⟨2172,[⟨4,370,2537,1218,994,1000⟩,⟨5,323,2680,1365,1069,1000⟩,⟨6,258,2893,1565,1155,1000⟩,⟨7,162,3242,1865,1255,1000⟩,⟨8,8,3865,2363,1370,1000⟩]⟩,
  ⟨2206,[⟨4,347,2627,1308,1040,1000⟩,⟨5,292,2793,1477,1117,1000⟩,⟨6,212,3074,1729,1212,1000⟩,⟨7,90,3542,2119,1318,1000⟩]⟩,
  ⟨2228,[⟨4,331,2680,1367,1067,1000⟩,⟨5,269,2877,1560,1149,1000⟩,⟨6,177,3213,1854,1248,1000⟩,⟨7,30,3810,2339,1364,1000⟩]⟩,
  ⟨2244,[⟨4,318,2727,1416,1088,1000⟩,⟨5,250,2951,1630,1174,1000⟩,⟨6,147,3340,1964,1278,1000⟩]⟩,
  ⟨2259,[⟨4,305,2773,1465,1108,1000⟩,⟨5,230,3034,1705,1200,1000⟩,⟨6,116,3471,2077,1306,1000⟩]⟩,
  ⟨2272,[⟨4,293,2815,1509,1125,1000⟩,⟨5,211,3114,1777,1222,1000⟩,⟨6,85,3610,2194,1332,1000⟩]⟩,
  ⟨2282,[⟨4,283,2853,1547,1139,1000⟩,⟨5,196,3172,1832,1238,1000⟩,⟨6,59,3728,2293,1352,1000⟩]⟩,
  ⟨2289,[⟨4,275,2889,1579,1152,1000⟩,⟨5,184,3226,1878,1252,1000⟩,⟨6,39,3821,2370,1367,1000⟩]⟩,
  ⟨2294,[⟨4,270,2904,1597,1158,1000⟩,⟨5,176,3256,1907,1259,1000⟩,⟨6,24,3892,2428,1377,1000⟩]⟩,
  ⟨2297,[⟨4,266,2925,1614,1164,1000⟩,⟨5,170,3286,1932,1266,1000⟩,⟨6,15,3933,2462,1383,1000⟩]⟩,
  ⟨2299,[⟨4,264,2931,1621,1167,1000⟩,⟨5,167,3295,1942,1269,1000⟩,⟨6,9,3960,2485,1387,1000⟩]⟩,
  ⟨2300,[⟨4,263,2933,1625,1168,1000⟩,⟨5,165,3305,1950,1271,1000⟩,⟨6,5,3982,2502,1390,1000⟩]⟩,
  ⟨2301,[⟨4,262,2936,1628,1169,1000⟩,⟨5,163,3314,1958,1273,1000⟩]⟩,
  ⟨2302,[⟨4,260,2951,1638,1173,1000⟩,⟨5,161,3324,1966,1275,1000⟩]⟩,
  ⟨2303,[⟨4,259,2954,1641,1174,1000⟩,⟨5,159,3333,1973,1277,1000⟩]⟩,
  ⟨2305,[⟨4,257,2959,1648,1176,1000⟩,⟨5,156,3342,1983,1279,1000⟩]⟩,
  ⟨2307,[⟨4,254,2975,1661,1181,1000⟩,⟨5,152,3360,1999,1283,1000⟩]⟩,
  ⟨2310,[⟨4,251,2982,1671,1183,1000⟩,⟨5,146,3387,2022,1289,1000⟩]⟩,
  ⟨2313,[⟨4,247,3001,1687,1189,1000⟩,⟨5,140,3413,2046,1295,1000⟩]⟩,
  ⟨2317,[⟨4,242,3020,1707,1195,1000⟩,⟨5,132,3448,2076,1302,1000⟩]⟩,
  ⟨2321,[⟨4,237,3039,1726,1201,1000⟩,⟨5,123,3490,2112,1311,1000⟩]⟩,
  ⟨2326,[⟨4,230,3070,1754,1210,1000⟩,⟨5,112,3539,2155,1320,1000⟩]⟩,
  ⟨2331,[⟨4,223,3100,1781,1219,1000⟩,⟨5,100,3596,2203,1331,1000⟩]⟩,
  ⟨2336,[⟨4,216,3128,1808,1226,1000⟩,⟨5,88,3651,2250,1341,1000⟩]⟩,
  ⟨2341,[⟨4,208,3166,1841,1237,1000⟩,⟨5,76,3704,2297,1350,1000⟩]⟩,
  ⟨2346,[⟨4,200,3202,1873,1246,1000⟩,⟨5,62,3773,2354,1361,1000⟩]⟩,
  ⟨2350,[⟨4,194,3225,1896,1252,1000⟩,⟨5,51,3825,2398,1369,1000⟩]⟩,
  ⟨2354,[⟨4,187,3258,1925,1260,1000⟩,⟨5,40,3876,2442,1377,1000⟩]⟩,
  ⟨2358,[⟨4,181,3280,1948,1265,1000⟩,⟨5,28,3934,2491,1385,1000⟩]⟩,
  ⟨2361,[⟨4,175,3311,1973,1273,1000⟩,⟨5,19,3977,2528,1391,1000⟩]⟩,
  ⟨2363,[⟨4,172,3322,1984,1275,1000⟩,⟨5,12,4014,2557,1397,1000⟩]⟩,
  ⟨2365,[⟨4,168,3342,2001,1280,1000⟩,⟨5,6,4042,2581,1400,1000⟩]⟩,
  ⟨2367,[⟨4,165,3351,2012,1282,1000⟩]⟩,
  ⟨2371,[⟨4,157,3390,2045,1291,1000⟩]⟩,
  ⟨2379,[⟨4,141,3465,2111,1306,1000⟩]⟩,
  ⟨2394,[⟨4,109,3612,2242,1335,1000⟩]⟩,
  ⟨2417,[⟨4,50,3899,2492,1383,1000⟩]⟩]

theorem check1 : scan K1 4 9629 1400 list1 = true := by decide +kernel

def list2 : List Block := [
  ⟨2151,[⟨2,439,2368,997,858,1000⟩,⟨4,382,2499,1174,970,1000⟩,⟨6,281,2814,1487,1126,1000⟩,⟨8,69,3596,2147,1327,1000⟩]⟩,
  ⟨2393,[⟨2,309,2828,1540,1127,1000⟩,⟨4,111,3604,2235,1334,1000⟩]⟩,
  ⟨2498,[⟨2,178,3422,2125,1299,1000⟩]⟩,
  ⟨2547,[⟨2,72,3968,2631,1399,1000⟩]⟩,
  ⟨2563,[⟨2,25,4229,2866,1435,1000⟩]⟩,
  ⟨2568,[⟨2,9,4319,2948,1446,1000⟩]⟩,
  ⟨2570,[⟨2,2,4360,2984,1451,1000⟩]⟩]

theorem check2 : scan K2 1 2571 1400 list2 = true := by decide +kernel

def list3 : List Block := [
  ⟨629,[⟨12,578,2195,482,437,1000⟩,⟨15,572,2337,562,512,1000⟩,⟨18,565,2198,585,517,1000⟩,⟨21,554,2274,675,590,1000⟩,⟨24,539,2213,744,636,1000⟩,⟨27,514,2287,885,737,1000⟩,⟨30,470,2426,1101,877,1000⟩,⟨33,380,2721,1487,1072,1000⟩,⟨36,112,3894,2623,1391,1000⟩]⟩,
  ⟨663,[⟨12,576,2167,484,438,1000⟩,⟨15,570,2151,527,472,1000⟩,⟨18,561,2301,625,556,1000⟩,⟨21,549,2303,700,612,1000⟩,⟨24,532,2238,772,660,1000⟩,⟨27,503,2323,925,769,1000⟩,⟨30,451,2472,1160,917,1000⟩,⟨33,339,2844,1613,1129,1000⟩]⟩,
  ⟨705,[⟨12,573,2275,520,474,1000⟩,⟨15,566,2289,575,519,1000⟩,⟨18,557,2190,610,540,1000⟩,⟨21,543,2255,706,615,1000⟩,⟨24,522,2296,818,699,1000⟩,⟨27,488,2346,970,804,1000⟩,⟨30,424,2521,1234,963,1000⟩,⟨33,272,3073,1826,1210,1000⟩]⟩,
  ⟨746,[⟨12,570,2323,542,498,1000⟩,⟨15,563,2143,551,493,1000⟩,⟨18,552,2215,634,561,1000⟩,⟨21,536,2270,731,638,1000⟩,⟨24,512,2286,842,719,1000⟩,⟨27,471,2376,1019,841,1000⟩,⟨30,391,2604,1330,1018,1000⟩,⟨33,181,3411,2121,1297,1000⟩]⟩,
  ⟨776,[⟨12,568,2276,540,492,1000⟩,⟨15,560,2188,573,512,1000⟩,⟨18,548,2239,653,578,1000⟩,⟨21,531,2230,734,640,1000⟩,⟨24,504,2276,859,733,1000⟩,⟨27,457,2395,1056,868,1000⟩,⟨30,361,2697,1421,1066,1000⟩,⟨33,87,3799,2439,1370,1000⟩]⟩,
  ⟨795,[⟨12,567,2163,518,468,1000⟩,⟨15,558,2215,586,525,1000⟩,⟨18,546,2167,640,566,1000⟩,⟨21,527,2260,755,658,1000⟩,⟨24,498,2299,882,752,1000⟩,⟨27,447,2416,1085,888,1000⟩,⟨30,340,2752,1479,1093,1000⟩,⟨33,10,4135,2708,1417,1000⟩]⟩,
  ⟨819,[⟨12,565,2205,536,485,1000⟩,⟨15,555,2305,619,559,1000⟩,⟨18,542,2248,675,598,1000⟩,⟨21,522,2270,772,673,1000⟩,⟨24,490,2322,909,774,1000⟩,⟨27,433,2452,1127,917,1000⟩,⟨30,309,2846,1569,1133,1000⟩]⟩,
  ⟨850,[⟨12,562,2313,572,523,1000⟩,⟨15,552,2251,616,553,1000⟩,⟨18,538,2181,669,592,1000⟩,⟨21,516,2219,773,674,1000⟩,⟨24,479,2340,941,799,1000⟩,⟨27,413,2494,1181,952,1000⟩,⟨30,260,3010,1716,1191,1000⟩]⟩,
  ⟨883,[⟨12,560,2144,540,487,1000⟩,⟨15,548,2281,638,573,1000⟩,⟨18,532,2257,708,627,1000⟩,⟨21,508,2237,799,696,1000⟩,⟨24,467,2324,962,816,1000⟩,⟨27,388,2556,1251,994,1000⟩,⟨30,195,3230,1908,1253,1000⟩]⟩,
  ⟨912,[⟨12,557,2232,572,518,1000⟩,⟨15,545,2213,630,564,1000⟩,⟨18,527,2259,724,641,1000⟩,⟨21,500,2271,831,723,1000⟩,⟨24,454,2357,1002,846,1000⟩,⟨27,362,2628,1325,1036,1000⟩,⟨30,119,3520,2143,1317,1000⟩]⟩,
  ⟨933,[⟨12,555,2240,581,526,1000⟩,⟨15,542,2255,651,584,1000⟩,⟨18,524,2193,713,631,1000⟩,⟨21,494,2283,849,739,1000⟩,⟨24,444,2372,1028,865,1000⟩,⟨27,341,2682,1381,1065,1000⟩,⟨30,49,3803,2366,1365,1000⟩]⟩,
  ⟨948,[⟨12,554,2163,566,511,1000⟩,⟨15,540,2257,658,590,1000⟩,⟨18,521,2208,726,643,1000⟩,⟨21,490,2267,854,743,1000⟩,⟨24,436,2394,1052,883,1000⟩,⟨27,324,2732,1429,1088,1000⟩]⟩,
  ⟨971,[⟨12,551,2282,605,550,1000⟩,⟨15,537,2240,663,594,1000⟩,⟨18,516,2244,751,664,1000⟩,⟨21,483,2268,871,757,1000⟩,⟨24,423,2423,1088,908,1000⟩,⟨27,295,2817,1509,1125,1000⟩]⟩,
  ⟨1003,[⟨12,548,2233,604,547,1000⟩,⟨15,533,2177,659,589,1000⟩,⟨18,509,2259,774,685,1000⟩,⟨21,472,2287,903,783,1000⟩,⟨24,403,2463,1140,943,1000⟩,⟨27,247,2964,1642,1178,1000⟩]⟩,
  ⟨1038,[⟨12,544,2251,622,564,1000⟩,⟨15,527,2235,693,620,1000⟩,⟨18,501,2257,795,703,1000⟩,⟨21,458,2330,948,819,1000⟩,⟨24,377,2529,1212,987,1000⟩,⟨27,179,3197,1836,1244,1000⟩]⟩,
  ⟨1070,[⟨12,541,2156,608,549,1000⟩,⟨15,522,2209,700,627,1000⟩,⟨18,493,2256,815,720,1000⟩,⟨21,444,2360,988,849,1000⟩,⟨24,349,2604,1288,1031,1000⟩,⟨27,97,3499,2077,1310,1000⟩]⟩,
  ⟨1094,[⟨12,538,2166,621,560,1000⟩,⟨15,518,2191,707,633,1000⟩,⟨18,486,2281,840,741,1000⟩,⟨21,433,2367,1013,868,1000⟩,⟨24,324,2681,1358,1068,1000⟩,⟨27,17,3815,2320,1363,1000⟩]⟩,
  ⟨1127,[⟨12,533,2245,657,595,1000⟩,⟨15,511,2248,743,665,1000⟩,⟨18,476,2296,869,765,1000⟩,⟨21,415,2412,1064,904,1000⟩,⟨24,285,2789,1462,1117,1000⟩]⟩,
  ⟨1173,[⟨12,527,2200,664,600,1000⟩,⟨15,502,2216,758,678,1000⟩,⟨18,461,2294,903,793,1000⟩,⟨21,386,2474,1140,955,1000⟩,⟨24,214,3014,1656,1195,1000⟩]⟩,
  ⟨1221,[⟨12,520,2167,677,611,1000⟩,⟨15,490,2263,803,718,1000⟩,⟨18,442,2326,955,834,1000⟩,⟨21,348,2573,1243,1017,1000⟩,⟨24,109,3382,1952,1286,1000⟩]⟩,
  ⟨1267,[⟨12,512,2185,705,637,1000⟩,⟨15,478,2260,833,743,1000⟩,⟨18,420,2379,1018,881,1000⟩,⟨21,302,2699,1365,1081,1000⟩]⟩,
  ⟨1339,[⟨12,497,2248,766,690,1000⟩,⟨15,455,2292,897,796,1000⟩,⟨18,377,2476,1133,959,1000⟩,⟨21,199,3018,1643,1196,1000⟩]⟩,
  ⟨1412,[⟨12,480,2251,812,730,1000⟩,⟨15,425,2357,984,862,1000⟩,⟨18,316,2640,1298,1054,1000⟩,⟨21,19,3674,2153,1337,1000⟩]⟩,
  ⟨1528,[⟨12,444,2307,917,815,1000⟩,⟨15,357,2514,1170,986,1000⟩,⟨18,149,3167,1753,1236,1000⟩]⟩,
  ⟨1704,[⟨12,352,2525,1183,994,1000⟩,⟨15,135,3214,1791,1248,1000⟩]⟩]

theorem check3 : scan K3 4 6600 580 list3 = true := by decide +kernel

def start2 : Test := ⟨2,590,2419,404,395,1000⟩
theorem seed2 : good 580 start2 = true := by decide +kernel

def start12 : Test := ⟨12,483,2251,804,723,1000⟩
theorem seed12 : good 1400 start12 = true := by decide +kernel

theorem starter (xs : List Row) (h : Input (count xs) (degree xs)) :
    580 ≤ count xs := by
  by_cases v : count xs ≤ 580
  · have f := testLower _ _ h _ _ v seed2
    change 590 ≤ degree xs 2 at f
    have u := (accounting xs).2.2.2.2
    omega
  · omega

structure Ledger (xs : List Row) (P b d : Nat) where
  handshake : sum xs Row.r = 2*b
  copies : sum xs Row.p = 10*P
  devTail : sum xs tail + 4*count xs ≤ 4*b
  fixTail : sum xs excess + 4*sum xs active ≤ 4*d
  tests : Input (count xs) (degree xs)

theorem ladder (xs : List Row) (P b d : Nat) (data : Ledger xs P b d) :
    2408 ≤ b ∧ 5142 ≤ 2*b + sum xs odd ∧ 3300 ≤ 5*P+2*d := by
  obtain ⟨hr,hp,ht,hc,h⟩ := data
  have a := starter xs h
  have u := series _ _ h _ _ _ _ _ check3 a
  obtain ⟨i,j,k,l,_⟩ := accounting xs
  by_cases w : count xs ≤ 1400
  · have q := testLower _ _ h _ _ w seed12
    change 483 ≤ degree xs 12 at q
    omega
  · have p := series _ _ h _ _ _ _ _ check1 (by omega)
    have q := series _ _ h _ _ _ _ _ check2 (by omega)
    omega

-- Pure numerics for the two disjoint-set tests.
theorem smallRemainder (a b : Nat) (a1 : 13 ≤ a) (b1 : 13 ≤ b)
    (eq : a+b=2647) (mix : 13225*a*b ≤ 225*(3250-a)*(3250-b)) :
    False := by
  have ea : 3250-a=b+603 := by omega
  have eb : 3250-b=a+603 := by omega
  rw [ea,eb,Nat.mul_assoc 13225,Nat.mul_assoc 225,Nat.add_mul,Nat.mul_add b,Nat.mul_add 603,Nat.mul_comm b a] at mix
  have pa : a = (a-13)+13 := by omega
  have pb : b = (b-13)+13 := by omega
  have lo : 13*(a+b) ≤ a*b+169 := by
    conv => rhs; lhs; rw [pa,pb]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  omega

theorem outside (cap c j r : Nat) (h : cap ≤ 603)
    (a : c+j ≤ cap) (b : 1231 ≤ r) :
    1206-2*(cap-c)-2*c ≤ r-2*(j+c+12) := by omega

theorem projected (b P d m : Nat) (b0 : 2408 ≤ b)
    (input : 2*b+m ≤ 30*P+2*d) : 4816+m ≤ 30*P+2*d := by omega

theorem rankConsequences (xs : List Row) (P b d m K4 slack : Nat)
    (u : Ledger xs P b d)
    (tables : 2*b+m ≤ 30*P+2*d)
    (clip : 2*b+sum xs odd+slack ≤ 30*P+3*K4) :
    4816+m ≤ 30*P+2*d ∧ 5142+slack ≤ 30*P+3*K4 ∧
    (P=0 → 2408 ≤ d ∧ 1714 ≤ K4) ∧ (d=0 → 660 ≤ P) ∧
    (d ≤ 2407 → 0 < P) := by
  obtain ⟨a,b',c⟩ := ladder xs P b d u
  omega

theorem combine (P b d m E F p q U V K4 slack : Nat)
    (xs : List Row) (h : Ledger xs P b d)
    (tables : 2*b+m ≤ 30*P+2*d)
    (clip : 2*b+sum xs odd+slack ≤ 30*P+3*K4)
    (cost : 2*d+2*U+V ≤ 6*E+3*F+m)
    (one : E ≤ p+U) (two : F ≤ q+V) :
    4816 ≤ 30*P+4*E+2*p+2*F+q ∧ 5142+slack ≤ 30*P+3*K4 ∧
    (P = 0 → 2408 ≤ d ∧ 1714 ≤ K4 ∧ 4816 ≤ 4*E+2*p+2*F+q) ∧
    (d=0 → 660 ≤ P) := by
  have u := packing E F d m U V p q cost one two
  have v := rankConsequences xs P b d m K4 slack h tables clip
  omega

-- The representative agrees with the true correction modulo two.
theorem jump (x : Int) :
    let z : Int := if x = 0 then 0 else 1
    let m := x % 2
    let n : Int := if x < 0 then m else 0
    let a := 2*z-m-2*n
    let t : Int := if x%4 = a%4 then 0 else 1
    (x-a-2*t)%4 = 0 ∧ 2*z-m+2*t ≤ min (max x (-x)) 4 := by
  dsimp only
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hx with g | g <;> rw [g]
  all_goals repeat' first | omega | split

theorem zeroEnd (d o hi : Nat)
    (h : 5142 ≤ 2*d+o) (q : o ≤ 2*hi) :
    (d = 2408 → 326 ≤ o ∧ 163 ≤ hi) ∧ (hi=0 → 2571 ≤ d) := by omega

theorem twoBranches (P B F K D : Nat)
    (pos : 0 < B → P = 0 → 452 ≤ F)
    (even : B = 0 → 5142 ≤ 30*P+D)
    (bound : D ≤ 3*K) :
    (F < 452 → K < 1714 → 0 < P) ∧ (F < 452 → D < 5142 → 0 < P) := by omega

theorem oddTableSupport (d m o E F p q D : Nat)
    (a : 2*d ≤ 4*E+2*p+2*F+q+m)
    (b : 2*d+o ≤ D+m) :
    2*d ≤ m+min (4*E+2*p+2*F+q) (D-o) := by omega

end S852

#print axioms S852.pairBound
#print axioms S852.packing
#print axioms S852.capFour
#print axioms S852.capSum
#print axioms S852.truncation
#print axioms S852.parityCharge
#print axioms S852.paritySum
#print axioms S852.pairSum
#print axioms S852.globalUpper
#print axioms S852.priced
#print axioms S852.rowResidue
#print axioms S852.oddExcess
#print axioms S852.square
#print axioms S852.negQuad
#print axioms S852.testLower
#print axioms S852.addTests
#print axioms S852.series
#print axioms S852.costs
#print axioms S852.addTail
#print axioms S852.accounting
#print axioms S852.check1
#print axioms S852.check2
#print axioms S852.check3
#print axioms S852.seed2
#print axioms S852.seed12
#print axioms S852.starter
#print axioms S852.ladder
#print axioms S852.smallRemainder
#print axioms S852.outside
#print axioms S852.projected
#print axioms S852.rankConsequences
#print axioms S852.combine
#print axioms S852.jump
#print axioms S852.zeroEnd
#print axioms S852.twoBranches
#print axioms S852.oddTableSupport
