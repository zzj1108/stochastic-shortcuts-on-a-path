import Std
/- Study 863. The rows store the lower and upper order, the mark in
   thousandths, ten times the quadratic coefficient, and 27 weights
   in twentieths. A zero upper order indicates an unbounded interval. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace S863
structure Band where
  lo : Nat
  hi : Nat
  mark : Nat
  coeff : Nat
  weights : List Nat

def table : List Band := [
  ⟨597,777,469,37,[0,0,0,0,0,0,6,11,17,22,27,33,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]⟩,
  ⟨778,865,910,42,[0,0,0,0,0,0,2,7,11,16,21,26,30,35,35,35,35,35,35,35,35,35,35,35,35,35,35]⟩,
  ⟨866,923,1326,57,[0,0,0,0,0,0,0,3,7,10,14,17,21,24,28,30,30,30,30,30,30,30,30,30,30,30,30]⟩,
  ⟨924,962,1401,53,[0,0,0,0,0,0,0,2,6,10,14,18,21,25,29,31,31,31,31,31,31,31,31,31,31,31,31]⟩,
  ⟨963,984,1471,52,[0,0,0,0,0,0,0,2,6,9,13,17,21,25,29,32,32,32,32,32,32,32,32,32,32,32,32]⟩,
  ⟨985,997,1565,55,[0,0,0,0,0,0,0,1,5,9,12,16,20,23,27,30,31,31,31,31,31,31,31,31,31,31,31]⟩,
  ⟨998,1005,1719,65,[0,0,0,0,0,0,0,1,4,7,10,13,16,19,22,26,28,28,28,28,28,28,28,28,28,28,28]⟩,
  ⟨1006,1012,1888,83,[0,0,0,0,0,0,0,1,3,5,8,10,13,15,17,20,22,25,25,25,25,25,25,25,25,25,25]⟩,
  ⟨1013,1019,1899,82,[0,0,0,0,0,0,0,0,3,5,8,10,13,15,18,20,22,25,25,25,25,25,25,25,25,25,25]⟩,
  ⟨1020,1026,1954,88,[0,0,0,0,0,0,0,0,3,5,7,9,12,14,16,19,21,23,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1027,1034,1972,88,[0,0,0,0,0,0,0,0,2,5,7,9,12,14,16,18,21,23,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1035,1043,1992,88,[0,0,0,0,0,0,0,0,2,5,7,9,11,14,16,18,20,23,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1044,1052,2014,88,[0,0,0,0,0,0,0,0,2,4,7,9,11,14,16,18,20,23,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1053,1062,2037,88,[0,0,0,0,0,0,0,0,2,4,7,9,11,13,16,18,20,22,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1063,1074,2062,88,[0,0,0,0,0,0,0,0,2,4,6,9,11,13,15,18,20,22,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1075,1088,2092,88,[0,0,0,0,0,0,0,0,2,4,6,8,11,13,15,17,20,22,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1089,1105,2128,88,[0,0,0,0,0,0,0,0,1,4,6,8,10,13,15,17,19,22,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1106,1125,2164,87,[0,0,0,0,0,0,0,0,1,3,5,8,10,12,15,17,19,22,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1126,1150,2208,86,[0,0,0,0,0,0,0,0,0,3,5,7,10,12,14,17,19,21,24,25,25,25,25,25,25,25,25]⟩,
  ⟨1151,1182,2256,84,[0,0,0,0,0,0,0,0,0,2,5,7,9,12,14,17,19,21,24,25,25,25,25,25,25,25,25]⟩,
  ⟨1183,1218,2328,83,[0,0,0,0,0,0,0,0,0,2,4,6,9,11,14,16,19,21,23,25,25,25,25,25,25,25,25]⟩,
  ⟨1219,1259,2418,83,[0,0,0,0,0,0,0,0,0,1,3,6,8,11,13,15,18,20,23,25,25,25,25,25,25,25,25]⟩,
  ⟨1260,1306,2503,81,[0,0,0,0,0,0,0,0,0,0,2,5,7,10,12,15,17,20,22,25,25,25,25,25,25,25,25]⟩,
  ⟨1307,1360,2582,77,[0,0,0,0,0,0,0,0,0,0,2,4,7,9,12,15,17,20,22,25,26,26,26,26,26,26,26]⟩,
  ⟨1361,1427,2829,90,[0,0,0,0,0,0,0,0,0,0,0,2,5,7,9,11,14,16,18,20,22,24,24,24,24,24,24]⟩,
  ⟨1428,1513,3014,92,[0,0,0,0,0,0,0,0,0,0,0,1,3,5,7,10,12,14,16,18,20,23,24,24,24,24,24]⟩,
  ⟨1514,1634,3248,94,[0,0,0,0,0,0,0,0,0,0,0,0,1,3,5,7,10,12,14,16,18,20,22,23,23,23,23]⟩,
  ⟨1635,1674,3293,91,[0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,7,9,11,14,16,18,20,22,24,24,24,24]⟩,
  ⟨1675,1725,3463,100,[0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,6,8,10,12,14,16,18,20,22,23,23,23]⟩,
  ⟨1726,1797,3554,96,[0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,5,7,9,11,13,15,17,19,21,23,23,23]⟩,
  ⟨1798,1900,3761,100,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,5,7,9,11,13,15,17,19,21,23,23]⟩,
  ⟨1901,2057,4087,110,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,6,8,10,11,13,15,17,19,20]⟩,
  ⟨2058,2313,4531,118,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,4,6,7,9,11,12,14,16]⟩,
  ⟨2314,2940,5342,147,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,5,6]⟩,
  ⟨2941,0,6950,147,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]

def weight (r : Band) (b : Nat) := r.weights[b/2-1]?.getD 0
def credit (r : Band) (b : Nat) : Nat :=
  let w := weight r b
  2646000 + 9800*w*b - (150*w*r.hi+49*r.coeff*w*w)
def evenTotals : List Nat := (List.range 27).map (fun i => 2*(i+1))
def good (r : Band) (b : Nat) : Bool :=
  let w := weight r b
  decide (w≤40 ∧ 49*r.coeff*w*w ≤ 2646000 ∧
    150*w*r.hi+49*r.coeff*w*w ≤ 2646000+9800*w*b ∧
    (r.hi=0 → w=0))

def pair (r s : Band) (b : Nat) : Bool :=
  let loss := 392000*b - (credit r b + credit s b)
  decide (loss*loss ≤ 153664*b*r.mark*s.mark)

def fit (r : Band) : Bool :=
  decide (0<r.coeff ∧ 0<r.mark ∧ 597≤r.lo ∧
    140625*r.lo + r.coeff*(1931000+3136*r.mark) ≤ 9500*r.coeff*r.lo)

theorem parameters : table.all (fun r => fit r && evenTotals.all (good r)) = true := by
  decide +kernel

def fitsAll (r : Band) : Bool :=
  table.all (fun s => evenTotals.all (pair r s))

theorem simultaneous : table.all fitsAll = true := by
  decide +kernel
variable {V : Type}
def sum (l : List V) (f : V → Int) := (l.map f).sum
def sq (l : List V) (f : V → Int) := sum l fun x => f x * f x
def dot (l : List V) (f g : V → Int) := sum l fun x => f x * g x

theorem zeroSq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cons (v : V) (l : List V) (f : V → Int) : sum (v::l) f = f v + sum l f := by
  simp [sum]
theorem add (l : List V) (f g : V → Int) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cons,ih]; omega
theorem sub (l : List V) (f g : V → Int) :
    sum l (fun x => f x - g x) = sum l f - sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cons,ih]; omega
theorem scale (l : List V) (c : Int) (f : V → Int) :
    sum l (fun x => c*f x) = c * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [cons,ih,Int.mul_add]
theorem constSum (l : List V) (c : Int) :
    sum l (fun _ => c) = (l.length:Int)*c := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [cons,ih,List.length_cons,Int.natCast_add,
        Int.natCast_one,Int.add_mul,Int.one_mul]; omega
theorem mono (l : List V) (f g : V → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    rw [cons,cons]
    exact Int.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem diffSq (x y : Int) :
    (x-y)*(x-y) = x*x+y*y-2*(x*y) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm y x];omega
theorem cauchy (l : List V) (f : V → Int) :
    sum l f * sum l f ≤ (l.length:Int) * sq l f := by
  have v := mono l (fun _ => 0) (fun x => ((l.length:Int)*f x - sum l f)*
    ((l.length:Int)*f x - sum l f)) (fun _ _ => zeroSq _)
  let n : Int := l.length
  have e : ∀ t : Int, (n*t-sum l f)*(n*t-sum l f) =
      n*n*(t*t)+sum l f*sum l f - (2*(n*sum l f))*t := by
    intro t; rw [diffSq]; congr 1
    · congr 1; ac_rfl
    · ac_rfl
  change sum l (fun _ => 0) ≤ sum l (fun x => (n*f x-sum l f)*(n*f x-sum l f)) at v
  simp only [e,sub,add,scale,constSum,Int.mul_zero] at v
  unfold sq
  by_cases h : (l.length:Int) = 0
  · have nil := List.length_eq_zero_iff.mp (show l.length=0 by omega)
    subst l; simp [sum]
  apply Classical.byContradiction; intro neg
  have b := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge neg)
    (show 0 < (l.length:Int) by omega)
  unfold n at v
  simp only [Int.mul_assoc,Int.mul_left_comm (sum l f) (l.length:Int)] at v b
  omega

-- M = 2H + I. Row and column lists give the two projection energies.
structure Grid (V : Type) where
  L : List V
  n : L.length=3136
  M : (V → Int) → V → Int
  rows : (V → Int) → List Int
  cols : (V → Int) → List Int
  rn : ∀ f, (rows f).length=56
  cn : ∀ f, (cols f).length=56
  rs : ∀ f, sum (rows f) id = sum L f
  cs : ∀ f, sum (cols f) id = sum L f
  reg : ∀ f, sum L (M f) = 111*sum L f
  moment : ∀ f, sq L (M f) = 225*sq L f +
    4*(sum L f * sum L f - sq (rows f) id - sq (cols f) id)
  linearScale : ∀ (k : Int) f x, M (fun y => k*f y) x = k*M f x
  linearAdd : ∀ f g x, M (fun y => f y+g y) x = M f x + M g x
  linearSub : ∀ f g x, M (fun y => f y-g y) x = M f x - M g x
namespace Grid
variable (G : Grid V)
def score (f g : V → Int) := 98*dot G.L f (G.M g) - 3*(sum G.L f * sum G.L g)
theorem residual (f g : V → Int) :
    sq G.L (fun x => G.M g x - 15*f x) =
    sq G.L (G.M g) + 225*sq G.L f - 30*dot G.L f (G.M g) := by
  have e : ∀ a b : Int, (a-15*b)*(a-15*b) = a*a+225*(b*b)-30*(b*a) := by
    intro a b;rw [diffSq,Int.mul_comm a (15*b)]
    simp only [Int.mul_assoc,Int.mul_left_comm b 15]; omega
  unfold sq dot
  simp only [e,sub,add,scale]
theorem young (f g : V → Int) :
    G.score f g ≤ 735*(sq G.L f + sq G.L g) := by
  have a := cauchy G.L (fun x => G.M g x - 15*f x)
  rw [sub,scale,G.reg,G.n,G.residual,G.moment] at a
  have b := cauchy (G.rows g) id
  have c := cauchy (G.cols g) id
  rw [G.rn,G.rs] at b; rw [G.cn,G.cs] at c
  have d := zeroSq (sum G.L f-sum G.L g)
  rw [diffSq] at d
  have eq : ∀ x y : Int, (111*y-15*x)*(111*y-15*x) =
      12321*(y*y)+225*(x*x)-3330*(x*y) := by
    intro x y;rw [diffSq,Int.mul_comm (111*y) (15*x)]
    simp only [Int.mul_assoc,Int.mul_left_comm x 15,Int.mul_left_comm y 111,
               Int.mul_left_comm x 111];omega
  rw [eq] at a
  unfold score
  omega
end Grid
theorem sqScale (l : List V) (k : Int) (f : V → Int) :
    sq l (fun x => k*f x) = k*k*sq l f := by
  have e : ∀ t : Int, k*t*(k*t) = k*k*(t*t) := by intro;ac_rfl
  unfold sq; simp only [e,scale]
namespace Grid
variable (G : Grid V)
theorem scLeft (k : Int) (f g : V → Int) :
    G.score (fun x => k*f x) g = k*G.score f g := by
  unfold score dot
  simp only [Int.mul_assoc,scale,Int.mul_sub,Int.mul_left_comm k 98,Int.mul_left_comm k 3]
theorem scRight (k : Int) (f g : V → Int) :
    G.score f (fun x => k*g x) = k*G.score f g := by
  unfold score dot
  simp only [G.linearScale,Int.mul_left_comm (f _) k,scale,Int.mul_sub,
    Int.mul_left_comm (sum G.L f) k, Int.mul_left_comm k 98,Int.mul_left_comm k 3]
theorem weightedLayer (f g : V → Int) (a b : Int) :
    a*b*G.score f g ≤ 735*(b*b*sq G.L f + a*a*sq G.L g) := by
  have h := G.young (fun i => b*f i) (fun i => a*g i)
  rw [G.scLeft,G.scRight,sqScale,sqScale,← Int.mul_assoc b a,Int.mul_comm b a] at h
  exact h
end Grid

-- a / b is the free scale in the estimate.
def Test (m s t L : Int) : Prop := ∀ a b : Int, 0 ≤ a → 0 ≤ b →
  196*(a*b)*L ≤ 735*(b*b*t+a*a*m)+3*(a*b)*(m*s)
theorem weighted {K : Type} (G : Grid V) (l : List K) (X Y : K → V → Int)
    (m s t L : Int) (sizes : sum l (fun k => sq G.L (X k)) = t)
    (mass : sum l (fun k => sq G.L (Y k)) = m)
    (charge : 196*L ≤ sum l (fun k => G.score (X k) (Y k)) + 3*(m*s)) :
    Test m s t L := by
  intro a b ha hb
  have h := mono l _ _ (fun i _ => G.weightedLayer (X i) (Y i) a b)
  rw [scale,scale,add,scale,scale,sizes,mass] at h
  have g := Int.mul_le_mul_of_nonneg_left charge (Int.mul_nonneg ha hb)
  rw [Int.mul_add, Int.mul_left_comm (a*b) 196,Int.mul_left_comm (a*b) 3] at g
  rw [Int.mul_assoc 196,Int.mul_assoc 3]
  omega

-- Within one projected edge the used flags are a matching.
-- Weight 1 on a first prefix and an optional extra unit on another prefix.
theorem prefixWeight (k l h used hit : Int)
    (cap : used ≤ k ∧ used ≤ l) (top : hit ≤ h ∧ hit ≤ used) :
    used + hit ≤ min k l + min h l := by omega
theorem subsetWeight (l h hit : Int) (a : hit ≤ h) (b : hit ≤ l) :
    hit ≤ min h l := by omega
theorem upperChord (m lo hi : Int) (p : lo ≤ m) (q : m ≤ hi) :
    m*m ≤ (lo+hi)*m-lo*hi := by
  have v := Int.mul_nonneg (show 0 ≤ m-lo by omega) (show 0 ≤ hi-m by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_comm m hi] at v ⊢
  omega

-- Two choices of weights. L is a weighted degree sum, u a charge in units of 1/1000000.
-- Refine the first layer by integrality. A zero in both projections
-- makes the residual even at that cell.
theorem localSquare (w u : Int) (p : 0≤u) (hz : u=0 → w%2=0) :
    10*w-24-u ≤ w*w := by
  by_cases a : w=5
  · subst w;omega
  have z : 0 ≤ (w-4)*(w-6) := by
    by_cases t : w≤4
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm w 6] at z;omega

def bonus (a y : Int) :=
  3136*(10*(111*y-15*a)-24*3136-a-y)-12096*(y*y)+2880*(a*y)
theorem firstLayer (G : Grid V) (f g : V → Int)
    (p : ∀ x ∈ G.L, 0≤f x+g x)
    (hz : ∀ x ∈ G.L, f x+g x=0 → (G.M g x-15*f x)%2=0) :
    bonus (sum G.L f) (sum G.L g) ≤
    960*(735*(sq G.L f+sq G.L g)-G.score f g) := by
  let w := fun x => G.M g x-15*f x
  have h := mono G.L (fun x => 10*w x-24-(f x+g x)) (fun x => w x*w x)
    (fun x hx => localSquare _ _ (p x hx) (hz x hx))
  change sum G.L _ ≤ sq G.L w at h
  unfold w at h
  rw [sub,sub,scale,sub,scale,add,constSum,G.reg,G.n,G.residual,G.moment] at h
  have b := cauchy (G.rows g) id
  have c := cauchy (G.cols g) id
  rw [G.rn,G.rs] at b;rw [G.cn,G.cs] at c
  unfold bonus Grid.score;omega

-- D is bounded by y*(n+h), where y counts distinct second cells.
def Refined (n h L : Int) : Prop :=
  ∃ a y : Int, 0≤a ∧ a≤n+h ∧ 0≤y ∧ y≤n ∧
    960*(196*L - 735*(2*n+3*h) - 3*(y*(n+h))) + max (bonus a y) 0 ≤ 0

theorem refineSum (n h L a y s t q d : Int)
    (f : 0≤a ∧ a≤n+h) (g : 0≤y ∧ y≤n)
    (plain : s ≤ 735*q) (gain : bonus a y ≤ 960*(735*q-s))
    (tail : t ≤ 735*(2*n+3*h-q)) (mass : d≤y*(n+h))
    (proj : 196*L ≤ s+t+3*d) : Refined n h L := by
  exact ⟨a,y,f.1,f.2,g.1,g.2,by omega⟩

theorem boundary (n h L : Int) (lim : 143≤n ∧ n≤145)
    (hs : 0≤h ∧ h≤17) (r : Refined n h L) :
    1000000*L-13500000*h ≤ 1381000000 + 22500000*max (n-144) 0 := by
  obtain ⟨a,y,p,v,b,w,u⟩ := r
  by_cases s : y≤136
  · have k := Int.mul_le_mul_of_nonneg_right s (show 0 ≤ n+h by omega)
    rw [Int.mul_add 136] at k;omega
  have c := upperChord y 137 145 (by omega) (by omega)
  have k := Int.mul_le_mul_of_nonneg_right (show a≤162 by omega)
    (show 0≤3136*151-2880*y by omega)
  rw [Int.mul_sub,Int.mul_left_comm a 2880,Int.mul_comm a (3136*151)] at k
  have j := Int.mul_le_mul_of_nonneg_right (show y≤145 by omega) hs.1
  unfold bonus at u
  rw [Int.mul_add y] at u
  have z : n=143 ∨ n=144 ∨ n=145 := by omega
  rcases z with z|z|z <;> rw [z,Int.mul_comm y] at u <;> omega

structure Light where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m (m+h) (m+3*h) L
  pay : u ≤ 1000000*L-13500000*h
  extra : 143≤m ∧ m≤145 → Refined m h L

theorem extremes (m h s u : Int) (lo : 0 ≤ h) (hi : h ≤ m)
    (p : u ≤ s*h) : u ≤ 0 ∨ u ≤ s*m := by
  by_cases a : 0 ≤ s
  · exact Or.inr (Int.le_trans p (Int.mul_le_mul_of_nonneg_left hi a))
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) lo
    omega

-- Endpoint bounds in h, with all scales left integral.
theorem lightEnds (v : Light) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    196*(a*b)*v.u ≤ 735000000*(b*b+a*a)*v.m + 3000000*(a*b)*(v.m*v.m) ∨
    196*(a*b)*v.u ≤ (735000000*(4*b*b+a*a)-2646000000*(a*b))*v.m + 6000000*(a*b)*(v.m*v.m) := by
  have w := v.spec a b ha hb
  have k := Int.mul_le_mul_of_nonneg_left v.pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := 735000000*(b*b+a*a)*v.m + 3000000*(a*b)*(v.m*v.m)
  let C := 2205000000*(b*b) - 2646000000*(a*b) + 3000000*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm b (3:Int),Int.mul_left_comm a (3:Int),
      Int.mul_left_comm a (1000000:Int),Int.mul_left_comm b (1000000:Int),
      Int.mul_left_comm a (13500000:Int), Int.mul_left_comm b (13500000:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega
theorem low (v : Light) (lim : v.m≤400) :
    v.u ≤ 1381000000 + 22500000*max (v.m-144) 0 := by
  have z := v.bounds
  by_cases h : v.m ≤ 142
  · have p := lightEnds v 1 1 (by decide) (by decide)
    have q := upperChord v.m 0 142 (by omega) h;omega
  by_cases y : v.m ≤ 145
  · have l : 143≤v.m ∧ v.m≤145 := by omega
    have k := v.pay
    by_cases u : v.h≤17
    · have p := boundary v.m v.h v.L l (by omega) (v.extra l);omega
    have w := v.spec 6 5 (by decide) (by decide)
    have q := upperChord v.m 143 145 (by omega) y
    rw [Int.mul_add v.m (v.m) v.h] at w
    have r := Int.mul_le_mul_of_nonneg_right y z.1
    omega
  by_cases a : v.m ≤ 400
  · have p := lightEnds v 1 1 (by decide) (by decide)
    have q := upperChord v.m 146 400 (by omega) a;omega
  omega
def b (d : Int) := d - d%2

theorem capBlock (l : List Int) (p : sum l id ≤ 55) :
    sum l b ≤ 54 := by
  have e : sum l b % 2 = 0 := by
    clear p;induction l with
    | nil => rfl
    | cons a l ih =>
      rw [cons];unfold b at *;omega
  have h := mono l b id (by intro t _;unfold b;dsimp only [id];omega)
  omega
namespace Reading
variable {R C : Type}
def transpose (H : R × C → R × C → Int) (x y : C × R) := H x.swap y.swap
def flip (H : R × C → R × C → Int) (x y : R × C) := H (x.1,y.2) (y.1,x.2)
def load (l : List (R × C)) (H : R × C → R × C → Int) (x w : R × C) :=
  sum l (fun y => H w y * flip H x y)
theorem symmetry (H : R × C → R × C → Int) (sym : ∀ x y, H x y = H y x)
    (x y : R × C) : flip (transpose H) x.swap y.swap = flip H x y :=
  sym (y.1,x.2) (x.1,y.2)
theorem transfer (l : List (R × C)) (H : R × C → R × C → Int)
    (sym : ∀ x y, H x y = H y x) (x w : R × C) :
    load (l.map Prod.swap) (transpose H) x.swap w.swap = load l H x w := by
  unfold load sum
  simp only [List.map_map,Function.comp_def,symmetry H sym]
  rfl
theorem markProduct (rows : List R) (cols : List C) (r : R → Int) (s : C → Int) :
    sum rows (fun i => sum cols (fun j => (r i*s j)*(r i*s j))) =
    sq rows r * sq cols s := by
  have k : ∀ a b : Int, a*b*(a*b) = a*a*(b*b) := by intro a b;ac_rfl
  unfold sq
  simp only [k,scale]
  rw [Int.mul_comm (sum rows _),← scale]
  apply congrArg (sum rows);funext i;ac_rfl
end Reading

theorem oddNeighbourhood (l : List V) (f : V → Int)
    (n : l.length=55) (handshake : sum l f % 2=0) :
    sum l f ≤ sum l (fun x => b (f x)) + 54 := by
  have e : ∀ t : List V, sum t (fun x => b (f x)) % 2 = 0 := by
    intro t;induction t with
    | nil => rfl
    | cons a t ih => rw [cons];unfold b at *;omega
  have p := mono l f (fun x => b (f x)+1) (by intro i hi;dsimp only [b];omega)
  rw [add,constSum,n] at p;have := e l;omega

-- V is the second sphere, R the first sphere of a fixed root.
-- The root, row labels and children belong to disjoint vertex sorts.
structure Sphere (V R : Type) where
  row : V → R
  adj : V → V → Prop
  sym : ∀ {u v}, adj u v → adj v u
  diff : ∀ {u v}, adj u v → row u ≠ row v
  matchRow : ∀ {u v w}, adj u v → adj u w → row v=row w → v=w
  unique : ∀ {u p k l}, u≠p → adj u k → adj p k → adj u l → adj p l → k=l
  meet : ∀ {u p}, row u ≠ row p → ¬ adj u p → ∃ k, adj u k ∧ adj p k

namespace Sphere
variable {R : Type} (s : Sphere V R)
def flag (f : V × V) := s.row f.1=s.row f.2 ∧ f.1≠f.2
def cross (f g : V × V) := s.adj f.1 g.2 ∧ s.adj f.2 g.1
def positive (f g : V × V) :=
  ∃ k l, s.adj f.1 k ∧ s.adj g.1 k ∧ s.adj f.2 l ∧ s.adj g.2 l ∧ s.row k=s.row l

theorem noFour (f g a b : V × V) (d : f≠g) (p : s.flag a) (q : s.flag b)
    (u : s.cross f a) (v : s.cross g a) (w : s.cross f b) (x : s.cross g b) : a=b := by
  by_cases h : f.1=g.1
  · have ne : f.2≠g.2 := fun k => d (Prod.ext h k)
    have eq := s.unique ne u.2 v.2 w.2 x.2
    exact Prod.ext eq (s.matchRow u.1 w.1 (p.1.symm.trans ((congrArg s.row eq).trans q.1)))
  · have eq := s.unique h u.1 v.1 w.1 x.1
    exact Prod.ext (s.matchRow u.2 w.2 (p.1.trans ((congrArg s.row eq).trans q.1.symm))) eq

theorem centers (f g : V × V) (q : s.flag g) (a : s.cross f g) :
    ∃ k l, s.adj f.1 k ∧ s.adj g.1 k ∧ s.adj f.2 l ∧ s.adj g.2 l := by
  have d : s.row f.1 ≠ s.row g.1 := fun e => s.diff a.1 (e.trans q.1)
  have b : s.row f.2 ≠ s.row g.2 := fun e => s.diff a.2 (e.trans q.1.symm)
  obtain ⟨k,z,r⟩ := s.meet d (fun h => q.2 (s.matchRow h a.1 q.1))
  obtain ⟨l,t,u⟩ := s.meet b (fun h => q.2 (s.matchRow a.2 h q.1))
  exact ⟨k,l,z,r,t,u⟩

-- In child order (u,v,p,q,l,k), required edges make the hexagon
-- u q l v p k u. Attach the three pairs to their rows and all rows
-- to the root. This is the rooted Petersen pattern of section 4.
def pattern (f g h : V × V) :=
  s.flag f ∧ s.flag g ∧ s.flag h ∧
  s.row f.1≠s.row g.1 ∧ s.row f.1≠s.row h.1 ∧ s.row g.1≠s.row h.1 ∧
  s.cross f g ∧ s.cross f h ∧ s.cross g h

theorem complete (f g : V × V) (p : s.flag f) (q : s.flag g) (a : s.cross f g) :
    s.positive f g ↔ ∃ h, s.pattern f g h := by
  constructor
  · rintro ⟨k,l,u,v,w,x,r⟩
    have ne : l≠k := by
      intro eq;subst l
      exact p.2 (s.matchRow (s.sym u) (s.sym w) p.1)
    exact ⟨(l,k),p,q,⟨r.symm,ne⟩,(fun e => s.diff a.1 (e.trans q.1)),
      (fun e => s.diff u (e.trans r.symm)),(fun e => s.diff v (e.trans r.symm)),
      a,⟨u,w⟩,⟨v,x⟩⟩
  · rintro ⟨h,_,_,b,_,_,_,_,u,v⟩
    exact ⟨h.2,h.1,u.1,v.1,u.2,v.2,b.1.symm⟩

theorem checkRows (f g : V × V) (p : s.flag f) (q : s.flag g) (a : s.cross f g)
    (k l : V) (u : s.adj f.1 k) (v : s.adj g.1 k)
    (w : s.adj f.2 l) (x : s.adj g.2 l) :
    (∃ h, s.pattern f g h) ↔ s.row k=s.row l := by
  rw [← s.complete f g p q a]
  constructor
  · rintro ⟨k',l',u',v',w',x',r⟩
    have d : f.1 ≠ g.1 := fun e => s.diff a.1 ((congrArg s.row e).trans q.1)
    have b : f.2 ≠ g.2 := fun e => s.diff a.2 ((congrArg s.row e).trans q.1.symm)
    rw [s.unique d u v u' v',s.unique b w x w' x'];exact r
  · exact fun e => ⟨k,l,u,v,w,x,e⟩
end Sphere

theorem smallOrder (v : Light) (h : v.m ≤ 596) :
    v.u ≤ 1381000000+23000000*max (v.m-144) 0 := by
  by_cases t : v.m ≤ 400
  · have := low v t;omega
  have p := lightEnds v 2 1 (by decide) (by decide)
  have q := upperChord v.m 401 596 (by omega) h
  omega

theorem certificate (r s : Band) (b : Nat)
    (u : r ∈ table) (v : s ∈ table) (a : b ∈ evenTotals) :
    (392000*b - (credit r b + credit s b))*(392000*b - (credit r b + credit s b)) ≤
      153664*b*r.mark*s.mark := by
  have f := List.all_eq_true.mp simultaneous r u
  have k := List.all_eq_true.mp f s v
  exact of_decide_eq_true (List.all_eq_true.mp k b a)

theorem getParameters (r : Band) (u : r ∈ table) (b : Nat) (a : b ∈ evenTotals) :
    fit r = true ∧ good r b = true := by
  have f := List.all_eq_true.mp parameters r u
  have q := Bool.and_eq_true _ _ |>.mp f
  exact ⟨q.1,List.all_eq_true.mp q.2 b a⟩

def covers (r : Band) (n : Nat) := r.lo ≤ n ∧ (n ≤ r.hi ∨ r.hi=0)
def chain (i : Nat) : List Band → Bool
  | [] => false
  | t::ts => decide (t.lo=i) && (decide (t.hi=0) || chain (t.hi+1) ts)

theorem findBand (ts : List Band) (i n : Nat) (h : chain i ts=true) (b : i≤n) :
    ∃ r ∈ ts, covers r n := by
  induction ts generalizing i with
  | nil => simp [chain] at h
  | cons r ts ih =>
    simp only [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases t : n≤r.hi ∨ r.hi=0
    · exact ⟨r,List.mem_cons_self,by unfold covers;omega⟩
    have w := h.2.resolve_left (by omega)
    obtain ⟨s,f,g⟩ := ih _ w (by omega)
    exact ⟨s,List.mem_cons_of_mem _ f,g⟩
theorem allOrders (n : Nat) (b : 597 ≤ n) :
    ∃ r ∈ table, covers r n :=
  findBand table 597 n (by decide +kernel) b

theorem markBudget (r : Band) (n : Nat) (u : r ∈ table) (c : covers r n) :
    140625*n + r.coeff*(1931000+3136*r.mark) ≤ 9500*r.coeff*n ∧
    0 < r.coeff := by
  have p : fit r=true := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp parameters r u)).1
  simp only [fit,decide_eq_true_eq] at p
  have v : 140625 ≤ 9500*r.coeff := by
    apply Classical.byContradiction;intro ne
    have := Nat.mul_lt_mul_of_pos_right (show 9500*r.coeff < 140625 by omega) (show 0<r.lo by omega)
    omega
  have x := Nat.mul_le_mul_right (n-r.lo) v
  rw [Nat.mul_sub,Nat.mul_sub] at x
  have y := Nat.mul_le_mul_left (9500*r.coeff) c.1
  constructor <;> omega

theorem cheaperSmall (v : Light) (h : v.m ≤ 581) :
    v.u ≤ 1381000000+22500000*max (v.m-144) 0 := by
  by_cases t : v.m ≤ 400
  · have := low v t;omega
  have p := lightEnds v 2 1 (by decide) (by decide)
  have q := upperChord v.m 401 581 (by omega) h
  omega


-- One weight is used on a whole first-cell fibre. L, t, S use
-- integer weights (twentieths), whereas charges use units of 1/196000.
theorem fibre (r : Band) (n b k D : Nat)
    (u : r ∈ table) (c : covers r n) (a : b ∈ evenTotals)
    (p : 1 ≤ k) (h : b ≤ D) :
    credit r b + 150*weight r b*n + 49*r.coeff*weight r b*weight r b*k ≤
      2646000*k + 9800*weight r b*D := by
  have f := (getParameters r u b a).2
  simp only [good,decide_eq_true_eq] at f
  have j : 150*weight r b*n ≤ 150*weight r b*r.hi := by
    rcases c.2 with t|t
    · exact Nat.mul_le_mul_left _ t
    · rw [f.2.2.2 t];simp
  have y := Nat.mul_le_mul_left (9800*weight r b) h
  have g := Nat.mul_le_mul_right (k-1) f.2.1
  rw [Nat.mul_sub,Nat.mul_sub] at g
  have g' := Nat.mul_le_mul_left (49*r.coeff*weight r b*weight r b) p
  simp only [credit]
  rw [Nat.mul_one,Nat.mul_one] at g
  omega

theorem markedEstimate (n S t L C c M : Int) (h : Test n S t L)
    (pos : 0<c) (ledger : C + 150*(n*S) + 49*c*t ≤ 2646000*n + 9800*L)
    (reserve : 140625*n + c*(1931000+3136*M) ≤ 9500*c*n) :
    C + 614656*M ≤ 196000*(23*n-1931) := by
  have z := h 750 c (by decide) (by omega)
  have d := Int.mul_le_mul_of_nonneg_left ledger (show 0≤c by omega)
  apply Int.le_of_mul_le_mul_left _ pos
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm c (150:Int),Int.mul_left_comm c (49:Int),
    Int.mul_left_comm c (2646000:Int),Int.mul_left_comm c (9800:Int),
    Int.mul_left_comm c (614656:Int),Int.mul_left_comm c (196000:Int),
    Int.mul_left_comm c (23:Int),Int.mul_left_comm c (3136:Int),Int.mul_left_comm c (750:Int)] at z d reserve ⊢
  omega

theorem fromBand (r : Band) (n : Nat) (S t L C : Int)
    (u : r ∈ table) (a : covers r n) (h : Test n S t L)
    (ledger : C + 150*((n:Int)*S) + 49*r.coeff*t ≤ 2646000*n + 9800*L) :
    C + 614656*(r.mark:Int) ≤ 196000*(23*(n:Int)-1931) := by
  have k := markBudget r n u a
  have z := Int.ofNat_le.mpr k.1
  simp only [Int.natCast_add,Int.natCast_mul] at z
  exact markedEstimate n S t L C r.coeff r.mark h (by omega) ledger z

def tailOK (r : Band) : Bool := decide (r.hi≠0 ∧ r.hi≤1634 ∨
    140625*r.lo+r.coeff*(1859000+3136*r.mark)≤9000*r.coeff*r.lo)
theorem tailTable : table.all tailOK = true := by decide +kernel

theorem tailBudget (r : Band) (n : Nat) (u : r ∈ table) (c : covers r n)
    (large : 1635≤n) :
    140625*n + r.coeff*(1859000+3136*r.mark) ≤ 9000*r.coeff*n := by
  have z := List.all_eq_true.mp tailTable r u
  simp only [tailOK,decide_eq_true_eq] at z
  have p : fit r=true := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp parameters r u)).1
  simp only [fit,decide_eq_true_eq] at p
  have w := c.2
  have v : 140625 ≤ 9000*r.coeff := by
    apply Classical.byContradiction;intro ne
    have := Nat.mul_lt_mul_of_pos_right (show 9000*r.coeff < 140625 by omega) (show 0<r.lo by omega)
    omega
  have x := Nat.mul_le_mul_right (n-r.lo) v
  rw [Nat.mul_sub,Nat.mul_sub] at x
  have y := Nat.mul_le_mul_left (9000*r.coeff) c.1
  omega

theorem tailEstimate (n S t L C c M : Int) (h : Test n S t L)
    (pos : 0<c) (ledger : C + 150*(n*S) + 49*c*t ≤ 2646000*n + 9800*L)
    (reserve : 140625*n + c*(1859000+3136*M) ≤ 9000*c*n) :
    C + 614656*M ≤ 98000*(45*n-3718) := by
  have z := h 750 c (by decide) (by omega)
  have d := Int.mul_le_mul_of_nonneg_left ledger (show 0≤c by omega)
  apply Int.le_of_mul_le_mul_left _ pos
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm c (150:Int),Int.mul_left_comm c (49:Int),
    Int.mul_left_comm c (2646000:Int),Int.mul_left_comm c (9800:Int),
    Int.mul_left_comm c (614656:Int),Int.mul_left_comm c (98000:Int),
    Int.mul_left_comm c (45:Int),Int.mul_left_comm c (3136:Int),Int.mul_left_comm c (750:Int)] at z d reserve ⊢
  omega

theorem fromTail (r : Band) (n : Nat) (S t L C : Int)
    (large : 1635≤n) (u : r ∈ table) (a : covers r n) (h : Test n S t L)
    (ledger : C + 150*((n:Int)*S) + 49*r.coeff*t ≤ 2646000*n + 9800*L) :
    C + 614656*(r.mark:Int) ≤ 98000*(45*(n:Int)-3718) := by
  have k := markBudget r n u a
  have reserve := tailBudget r n u a large
  have z := Int.ofNat_le.mpr reserve
  simp only [Int.natCast_add,Int.natCast_mul] at z
  exact tailEstimate n S t L C r.coeff r.mark h (by omega) ledger z


-- At an unmarked end the excess over d covers the entire discount
-- at its partner, even if the partner has a different chart size.
def plain (d : Int) := if 2≤d then max (196000*d) (392000*d-2646000) else 0
def floorPay (d : Int) := min (196000*b d) 2646000
theorem coverSmall (d : Int) (nn : 0≤d) :
    392000*b d ≤ plain d+floorPay d ∧ floorPay d ≤ plain d := by
  unfold plain floorPay b;split <;> omega

theorem coverList (ds : List Int) (nn : ∀ d ∈ ds, 0≤d) (price : Int)
    (z : sum ds floorPay ≤ price) :
    392000*sum ds b ≤ sum ds plain+price := by
  have p := mono ds _ _ (fun d hd => (coverSmall d (nn d hd)).1)
  rw [scale,add] at p;omega

-- Young's inequality in the units used for the loss certificate.
theorem lossLocal (B L Q G : Int) (a : 0≤B) (m : 0≤Q)
    (pairBound : L*L ≤ 153664*B*Q) :
    112*(G*L) ≤ 196*((G*G)*B) + 2458624*Q := by
  by_cases h : B=0
  · rw [h] at pairBound
    have z : L=0 := by
      by_cases p : 0<L
      · have := Int.mul_pos p p;omega
      by_cases v : L<0
      · have u := Int.mul_pos (show 0 < -L by omega) (show 0 < -L by omega)
        rw [Int.neg_mul_neg] at u;omega
      omega
    rw [h,z];omega
  have p := zeroSq (56*L-196*(G*B))
  rw [diffSq,show 56*L*(56*L)=3136*(L*L) by
        rw [show (3136:Int)=56*56 by decide];ac_rfl,
      show 196*(G*B)*(196*(G*B))=196*(196*((G*G)*B))*B by ac_rfl,
      show 56*L*(196*(G*B))=196*(56*(G*L))*B by ac_rfl] at p
  rw [Int.mul_assoc 153664,Int.mul_comm B Q] at pairBound
  apply Int.le_of_mul_le_mul_right _ (show 0 < B by omega)
  rw [Int.add_mul,Int.mul_assoc 112,Int.mul_assoc 196,Int.mul_assoc 2458624]
  simp only [Int.mul_assoc] at p ⊢
  omega

theorem pairLoss (r s : Band) (b : Nat)
    (u : r ∈ table) (v : s ∈ table) (a : b ∈ evenTotals)
    (D : Int) (c : (credit r b:Int)+credit s b ≤ D) :
    let L := max (392000*(b:Int) - D) 0
    L*L ≤ 153664*(b:Int)*((r.mark:Int)*s.mark) := by
  let d := 392000*b - (credit r b + credit s b)
  have p := Int.ofNat_le.mpr (certificate r s b u v a)
  change ((d*d:Nat):Int) ≤ _ at p
  simp only [Int.natCast_add,Int.natCast_mul] at p
  have w : max (392000*(b:Int)-D) 0 ≤ (d:Int) := by unfold d;omega
  have z := Int.mul_le_mul_of_nonneg_left w (show 0 ≤ max (392000*(b:Int)-D) 0 by omega)
  have y := Int.mul_le_mul_of_nonneg_right w (show 0 ≤ (d:Int) by omega)
  rw [← Int.mul_assoc (153664*(b:Int))];dsimp only
  exact Int.le_trans z (Int.le_trans y p)

theorem rectSum {R A : Type} (l : List R) (t : List A)
    (m : R → Int) (n : A → Int) :
    sum l (fun i => sum t (fun j => m i*n j)) = sum l m * sum t n := by
  simp only [scale,Int.mul_comm _ (sum t n)]

theorem aggregateLoss (l : List V) (B L Q : V → Int) (X Y : Int)
    (h : ∀ i ∈ l, 0 ≤ B i ∧ 0 ≤ Q i ∧ L i * L i ≤ 153664*B i*Q i)
    (rect : sum l Q = X*Y) (g : 0 < X+Y) :
    112*sum l L ≤ 196*((X+Y)*sum l B) + 614656*(X+Y) := by
  let G := X+Y
  have p := mono l _ _ (fun i hi => lossLocal _ _ _ G (h i hi).1 (h i hi).2.1 (h i hi).2.2)
  rw [scale,scale,add,scale,scale,scale,rect] at p
  have z : 4*(X*Y) ≤ G*G := by
    have w := zeroSq (X-Y);rw [diffSq] at w
    unfold G;rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm Y X];omega
  apply Int.le_of_mul_le_mul_left _ (show 0<G from g)
  change G * _ ≤ G * (196*(G*sum l B) + 614656*G)
  rw [Int.mul_add,Int.mul_left_comm G 112,Int.mul_left_comm G 196,Int.mul_left_comm G 614656,
      ← Int.mul_assoc G G]
  omega

-- A zero sum of marks needs a separate argument without division.
theorem zeroLoss (l : List V) (B L Q : V → Int)
    (h : ∀ i ∈ l, 0 ≤ B i ∧ 0 ≤ Q i ∧ L i * L i ≤ 153664*B i*Q i)
    (rect : sum l Q = 0) : sum l L ≤ 0 := by
  have w : ∀ (t : List V), (∀ i ∈ t, 0 ≤ Q i) → sum t Q = 0 → ∀ i ∈ t, Q i=0 := by
    intro t;induction t with
    | nil => simp
    | cons x xs ih =>
      intro f z i hi
      have r := f x List.mem_cons_self
      have n := mono xs (fun _ => 0) Q (fun k hk => f k (List.mem_cons_of_mem _ hk))
      rw [constSum] at n;rw [cons] at z
      rcases List.mem_cons.mp hi with e|e
      · rw [e];omega
      · exact ih (fun k hk => f k (List.mem_cons_of_mem _ hk)) (by omega) _ e
  have r := w l (fun i hi => (h i hi).2.1) rect
  have d := mono l L (fun _ => 0) (by
    intro i hi
    have x := (h i hi).2.2
    rw [r i hi] at x
    apply Int.le_of_not_gt;intro b;have := Int.mul_pos b b;omega)
  rw [constSum] at d;omega

structure GridBill (V : Type) where
  cells : List V
  B : V → Int
  D : V → Int
  Q : V → Int
  L : V → Int
  X : Int
  Y : Int
  p : Int
  nn : 0≤X ∧ 0≤Y ∧ 0≤p
  data : ∀ i ∈ cells, 0≤B i ∧ 0≤Q i ∧ L i*L i ≤ 153664*B i*Q i
  paid : ∀ i ∈ cells, 0≤D i ∧ 392000*B i ≤ D i+L i
  rect : sum cells Q=X*Y
  demand : 3136 ≤ sum cells B+4*p

namespace GridBill
def price (v : GridBill V) := sum v.cells v.D
def marks (v : GridBill V) := v.X+v.Y
theorem estimate (v : GridBill V) :
    1229312000 ≤ v.price+1568000*v.p+10976*v.marks := by
  have z := v.nn;have d := v.demand
  have a := mono v.cells _ _ (fun i hi => (v.paid i hi).2)
  rw [scale,add] at a
  unfold price marks
  by_cases y : 112000 ≤ v.X+v.Y
  · have t := mono v.cells _ _ (fun i hi => (v.paid i hi).1)
    rw [constSum] at t;omega
  by_cases w : v.X+v.Y=0
  · have r := v.rect;rw [show v.X=0 by omega,Int.zero_mul] at r
    have := zeroLoss _ _ _ _ v.data r;omega
  have l := aggregateLoss _ _ _ _ _ _ v.data v.rect (by omega)
  by_cases b : sum v.cells v.B ≤ 3136
  · have := Int.mul_le_mul_of_nonneg_left b (show 0≤v.X+v.Y by omega);omega
  have k := Int.mul_le_mul_of_nonneg_right (show v.X+v.Y≤112000 by omega)
    (show 0≤sum v.cells v.B-3136 by omega)
  rw [Int.mul_sub] at k;omega
end GridBill

-- Rows other than the source row index the two lists U and V.
-- σ maps r to the row of the centre of u and V(r).
structure Around (R V : Type) where
  A : V → V → Prop
  U : R → V
  Vt : R → V
  σ : R → R
  back : R → R
  forward : ∀ r s, A (Vt r) (U s) ↔ σ r=s
  reverse : ∀ r s, A (Vt r) (U s) ↔ back s=r
  own : ∀ r, ¬A (Vt r) (U r)
  occurs : R → R → Prop
  avoids : ∀ z r, occurs z r → ¬A (Vt r) (U z)
  occursRev : R → R → Prop
  avoidsRev : ∀ z r, occursRev z r → ¬A (Vt z) (U r)
namespace Around
variable {R : Type} (t : Around R V)

theorem inverses (r : R) :
    t.back (t.σ r)=r ∧ t.σ (t.back r)=r ∧ t.σ r≠r := by
  exact ⟨(t.reverse _ _).mp ((t.forward _ _).mpr rfl),
         (t.forward _ _).mp ((t.reverse _ _).mpr rfl),
         fun e => t.own r ((t.forward r r).mpr e)⟩
theorem twoCycle (r : R) : t.σ r=t.back r ↔ t.σ (t.σ r)=r := by
  constructor
  · intro h;exact (congrArg t.σ h).trans (t.inverses r).2.1
  · intro h;exact (t.inverses (t.σ r)).1.symm.trans (congrArg t.back h)

def openArc (r s : R) := r≠s ∧ ¬t.occurs s r ∧ ¬t.occursRev r s
theorem permitted (r : R) : t.openArc r (t.σ r) := by
  have z := (t.forward r (t.σ r)).mpr rfl
  exact ⟨Ne.symm (t.inverses r).2.2, fun h => t.avoids _ _ h z,
    fun h => t.avoidsRev _ _ h z⟩

theorem forced (r s : R) (a : ∀ y, t.openArc r y → y=s)
    (b : ∀ y, t.openArc s y → y=r) : t.σ r=t.back r := by
  rw [t.twoCycle]
  exact (congrArg t.σ (a _ (t.permitted r))).trans (b _ (t.permitted s))
end Around

-- A residual transport on the 54 anchors for a fixed rooted edge.
structure Transport (R : Type) where
  next : R → R
  fixedFree : ∀ z, next z ≠ z
  seen : R → Prop
  test : ∀ z, seen z ↔ next (next z) = z

namespace Transport
variable {R : Type} (t : Transport R)
theorem mate (z : R) (h : t.seen z) :
    t.next z ≠ z ∧ t.seen (t.next z) ∧ t.next (t.next z)=z := by
  have e := (t.test z).mp h
  exact ⟨t.fixedFree z,(t.test _).mpr (congrArg t.next e),e⟩

theorem unionBound (inside outside orbits : Int) (p : inside+outside=2*orbits)
    (a : 0≤outside) : inside≤2*orbits ∧ (outside=0 → inside%2=0) := by omega
end Transport

-- For any T, the permutation sends at most 56-|T| elements to the outside.
-- Each usable unordered pair can carry a second arc only on a two-cycle.
theorem cut (t inside one two available hits : Int)
    (a : t-inside ≤ 56-t) (b : inside=one+2*two) (c : one+two≤available)
    (d : two≤hits) (e : 0≤hits) : max (2*t-56-available) 0 ≤ hits := by omega

theorem cuts (l : List V) (t available hits : V → Int) (P : Int)
    (h : ∀ i ∈ l, max (2*t i-56-available i) 0 ≤ hits i)
    (p : sum l hits=60*P) :
    sum l (fun i => max (2*t i-56-available i) 0) ≤ 60*P := by
  rw [← p];exact mono _ _ _ h

-- Direct chart arguments on the child graph. No permutation is supplied.
namespace Sphere
variable {R : Type} (s : Sphere V R)

-- u and p are the two first cells of a fixed crossed edge. At anchor z
-- their columns have labels a and b. The two intermediate cells c,d
-- in row t are adjacent respectively to b and a.
def turn (u p : V) (z t : R) : Prop :=
  ∃ a b c d, s.row a=z ∧ s.row b=z ∧ s.row c=t ∧ s.row d=t ∧
    s.adj u a ∧ s.adj p b ∧ a≠b ∧ s.adj u c ∧ s.adj p d ∧
    s.adj a d ∧ s.adj c b

variable (tri : ∀ {a b c}, s.adj a b → s.adj a c → ¬s.adj b c)
include tri in
theorem swapTurn {u p : V} {z t : R} (v : s.turn u p z t) :
    s.turn u p t z := by
  obtain ⟨a,b,c,d,ra,rb,rc,rd,ua,pb,_,uc,pd,ad,cb⟩ := v
  have ne : c≠d := by
    intro e
    exact tri ua uc (e.symm ▸ ad)
  exact ⟨c,d,a,b,rc,rd,ra,rb,uc,pd,ne,ua,pb,cb,ad⟩

theorem noFixed {u p : V} {z t : R} (v : s.turn u p z t) : z≠t := by
  obtain ⟨a,b,c,d,ra,_,_,rd,_,_,_,_,_,ad,_⟩ := v
  exact fun e => s.diff ad (ra.trans (e.trans rd.symm))

theorem turnUnique {u p : V} {z t t' : R} (v : s.turn u p z t)
    (w : s.turn u p z t') : t=t' := by
  obtain ⟨a,b,c,d,ra,rb,rc,_,ua,pb,_,uc,_,_,cb⟩ := v
  obtain ⟨a',b',c',d',_,rb',rc',_,_,pb',_,uc',_,_,cb'⟩ := w
  have e : b=b' := s.matchRow pb pb' (rb.trans rb'.symm)
  have ne : u≠b := fun h => s.diff ua ((congrArg s.row h).trans (rb.trans ra.symm))
  have eq : c=c' := s.unique ne uc (s.sym cb) uc' (s.sym (e.symm ▸ cb'))
  exact rc.symm.trans ((congrArg s.row eq).trans rc')

include tri in
theorem uniqueMate {u p : V} {z : R} (v : ∃ t, s.turn u p z t) :
    ∃ t, z≠t ∧ s.turn u p z t ∧ s.turn u p t z ∧
      (∀ r, s.turn u p z r → r=t) ∧ (∀ r, s.turn u p t r → r=z) := by
  obtain ⟨t,w⟩ := v
  have a := s.swapTurn tri w
  exact ⟨t,s.noFixed w,w,a,fun _ e => s.turnUnique e w,fun _ e => s.turnUnique e a⟩

theorem excludes {u p k : V} {z t : R} (v : s.turn u p z t)
    (a : s.adj u k) (b : s.adj p k) : s.row k≠z := by
  obtain ⟨x,y,_,_,rx,ry,_,_,ux,py,n,_,_,_,_⟩ := v
  exact fun e => n ((s.matchRow ux a (rx.trans e.symm)).trans
                       (s.matchRow b py (e.trans ry.symm)))

-- Exclusion by the given edge at z or by the reversed crossing
-- with a neighbour y of u in row z, observed at the row of p.
def forbidden (u v p : V) (z : R) :=
  (∃ t, s.turn u p z t) ∨
  (∃ y t, s.row y=z ∧ s.adj u y ∧ s.turn v y (s.row p) t)

theorem available {u v p k : V} (vp : s.adj v p)
    (uk : s.adj u k) (pk : s.adj p k) : ¬s.forbidden u v p (s.row k) := by
  rintro (⟨t,w⟩|⟨y,t,ry,uy,w⟩)
  · exact s.excludes w uk pk rfl
  · have e := s.matchRow uy uk ry
    subst y
    exact s.excludes w vp (s.sym pk) rfl

-- If no two distinct eligible rows remain, the crossed edge completes.
theorem forceFromCharts (f g : V × V) (p : s.flag f) (q : s.flag g) (a : s.cross f g)
    (blocked : ∀ z t, z≠s.row f.1 → z≠s.row g.1 →
      t≠s.row f.2 → t≠s.row g.2 → z≠t →
      s.forbidden f.1 f.2 g.1 z ∨ s.forbidden f.2 f.1 g.2 t) :
    ∃ h, s.pattern f g h := by
  obtain ⟨k,l,u,v,w,x⟩ := s.centers f g q a
  apply (s.checkRows f g p q a k l u v w x).mpr
  apply Classical.byContradiction
  intro ne
  exact (blocked _ _ (Ne.symm (s.diff u)) (Ne.symm (s.diff v))
      (Ne.symm (s.diff w)) (Ne.symm (s.diff x)) ne).elim
        (s.available a.2 u v) (s.available a.1 w x)
end Sphere

-- The residual component test. D, L, C are, respectively, degree sum,
-- degree on the flags of degree at least 14, and twice the plain charge.
theorem scarce (n D L h C : Int) (x : 582≤n ∧ n≤1634)
    (s : D≤16*n-1164) (y : Test n h h L)
    (a : C=2*D+2*L-27*h) (b : L≤D-8*(n-h)) :
    C≤45*n-3718 := by
  apply Classical.byContradiction;intro bad
  have p : 11*h≤3*n-938 := by omega
  have q := y 12 25 (by decide) (by decide)
  have t := Int.mul_le_mul_of_nonneg_left p (show 0≤n-372 by omega)
  rw [Int.sub_mul,Int.sub_mul,Int.mul_sub,Int.mul_left_comm n 11,Int.mul_left_comm n 3,Int.mul_comm n 938] at t
  have r := upperChord n 582 1634 x.1 x.2
  omega

theorem end310 (D : Int) (s : Test 310 310 310 D) :
    D≤16*310-1164 := by have h := s 1 1 (by decide) (by decide);omega

theorem tinyPiece (n D : Int) (s : Test n n n D) (a : 0≤n ∧ n≤310) :
    196*D ≤ 2400*n := by
  have h := s 1 1 (by decide) (by decide)
  have t := upperChord n 0 310 a.1 a.2
  omega

theorem smallPieces (l : List V) (n D : V → Int)
    (test : ∀ i ∈ l, Test (n i) (n i) (n i) (D i) ∧ 0≤n i ∧ n i≤310)
    (h : 310≤sum l n) : sum l D≤16*sum l n-1164 := by
  have x := mono l _ _ (fun i hi => tinyPiece _ _ (test i hi).1 (test i hi).2)
  rw [scale,scale] at x;omega

theorem peelTo310 (n D tailD : Int)
    (h : D≤tailD+16*(n-310)) (a : Test 310 310 310 tailD) :
    D≤16*n-1164 := by have := end310 tailD a;omega

theorem nine (n D r E : Int) (h : 310 < r) (d : 16*n-1164 < D)
    (v : D ≤ 2*E+16*(n-r)) : 16*r-1164<2*E ∧ 1907≤E := by omega

theorem deleted (d t : Int) (a : 0≤d ∧ d≤7 ∧ 0≤t) :
    196000*b (d+t) ≤ 196000*d+392000*t ∧
    392000*b (d+t) ≤ 196000*d+392000*t+floorPay (d+t) := by
  unfold b floorPay;unfold b;omega

theorem survivor (d t : Int) (a : 0≤d ∧ 0≤t) :
    plain (d+t) ≤ max (196000*d) (392000*d-2646000)+392000*t ∧
    floorPay (d+t) ≤ 2646000 := by
  unfold plain floorPay;split <;> omega

theorem shifted (w t : Int) (p : 0≤w ∧ w≤40) (h : 0≤t) :
    9800*w*t≤392000*t := by
  have := Int.mul_le_mul_of_nonneg_right p.2 h
  rw [Int.mul_assoc];omega

structure Chart where
  W : Int
  residual : Int
  J : Int
  mark : Int
  original : Int
  cost : Int
  E : Int
  nn : 0≤J ∧ J≤residual ∧ residual≤W
  ledger : original ≤ cost + 588000*E
  peeled : E≤7*(W-residual)
  budget : cost+614656*mark ≤ 98000*(2762+45*residual+J)

theorem liftChart (t : Chart) :
    t.original+614656*t.mark ≤ 98000*(2762+45*t.W+t.J) := by
  have := t.nn;have g := t.ledger;have y := t.peeled;have w := t.budget
  omega

theorem mainCount (bases : List (GridBill V)) (charts : List Chart) (P : Int)
    (n : bases.length=92625) (m : charts.length=185250)
    (copies : sum bases GridBill.p=15*P)
    (transfer : sum bases GridBill.price=sum charts Chart.original)
    (reuse : sum bases GridBill.marks=56*sum charts Chart.mark) :
    650227500 ≤ 240*P+45*sum charts Chart.W+sum charts Chart.J ∧
    325113750 ≤ 120*P+23*sum charts Chart.W := by
  have a := mono bases (fun _ => 1229312000)
    (fun t => t.price+1568000*t.p+10976*t.marks) (fun t _ => t.estimate)
  have b := mono charts _ _ (fun t _ => liftChart t)
  have c := mono charts Chart.J Chart.W
    (fun t _ => Int.le_trans t.nn.2.1 t.nn.2.2)
  rw [constSum,n,add,add,scale,scale,copies,transfer,reuse] at a
  rw [add,scale,scale,add,add,scale,constSum,m] at b
  omega

theorem thresholds (P W J : Int) (g : 650227500 ≤ 240*P+45*W+J)
    (a : 325113750≤120*P+23*W) :
    (W≤14135380 → 1≤P) ∧ (W≤13000000 → 217615≤P) ∧
    (W≤7143499 → 1340111≤P) ∧
    (J=0 → W≤14449499 → 1≤P) ∧
    (W≤14250000 → P=0 → 8977500≤J) := by omega

theorem counts (J N bases roots uses orbits edges hex : Int) (h : 8977500≤J)
    (a : J≤1490*N) (d : N≤2*bases) (e : N≤57*roots)
    (v : 1907*N≤uses) (w : uses≤2*orbits) (u : uses≤54*edges)
    (t : edges≤6*hex) :
    6026≤N ∧ 3013≤bases ∧ 106≤roots ∧ 11491582≤uses ∧
    5745791≤orbits ∧ 35468≤hex := by omega

end S863

#print axioms S863.parameters
#print axioms S863.simultaneous
#print axioms S863.zeroSq
#print axioms S863.cons
#print axioms S863.add
#print axioms S863.sub
#print axioms S863.scale
#print axioms S863.constSum
#print axioms S863.mono
#print axioms S863.diffSq
#print axioms S863.cauchy
#print axioms S863.Grid.residual
#print axioms S863.Grid.young
#print axioms S863.sqScale
#print axioms S863.Grid.scLeft
#print axioms S863.Grid.scRight
#print axioms S863.Grid.weightedLayer
#print axioms S863.weighted
#print axioms S863.prefixWeight
#print axioms S863.subsetWeight
#print axioms S863.upperChord
#print axioms S863.localSquare
#print axioms S863.firstLayer
#print axioms S863.refineSum
#print axioms S863.boundary
#print axioms S863.extremes
#print axioms S863.lightEnds
#print axioms S863.low
#print axioms S863.capBlock
#print axioms S863.Reading.symmetry
#print axioms S863.Reading.transfer
#print axioms S863.Reading.markProduct
#print axioms S863.oddNeighbourhood
#print axioms S863.Sphere.noFour
#print axioms S863.Sphere.centers
#print axioms S863.Sphere.complete
#print axioms S863.Sphere.checkRows
#print axioms S863.smallOrder
#print axioms S863.certificate
#print axioms S863.getParameters
#print axioms S863.findBand
#print axioms S863.allOrders
#print axioms S863.markBudget
#print axioms S863.cheaperSmall
#print axioms S863.fibre
#print axioms S863.markedEstimate
#print axioms S863.fromBand
#print axioms S863.tailTable
#print axioms S863.tailBudget
#print axioms S863.tailEstimate
#print axioms S863.fromTail
#print axioms S863.coverSmall
#print axioms S863.coverList
#print axioms S863.lossLocal
#print axioms S863.pairLoss
#print axioms S863.rectSum
#print axioms S863.aggregateLoss
#print axioms S863.zeroLoss
#print axioms S863.GridBill.estimate
#print axioms S863.Around.inverses
#print axioms S863.Around.twoCycle
#print axioms S863.Around.permitted
#print axioms S863.Around.forced
#print axioms S863.Transport.mate
#print axioms S863.Transport.unionBound
#print axioms S863.cut
#print axioms S863.cuts
#print axioms S863.Sphere.swapTurn
#print axioms S863.Sphere.noFixed
#print axioms S863.Sphere.turnUnique
#print axioms S863.Sphere.uniqueMate
#print axioms S863.Sphere.excludes
#print axioms S863.Sphere.available
#print axioms S863.Sphere.forceFromCharts
#print axioms S863.scarce
#print axioms S863.end310
#print axioms S863.tinyPiece
#print axioms S863.smallPieces
#print axioms S863.peelTo310
#print axioms S863.nine
#print axioms S863.deleted
#print axioms S863.survivor
#print axioms S863.shifted
#print axioms S863.liftChart
#print axioms S863.mainCount
#print axioms S863.thresholds
#print axioms S863.counts
