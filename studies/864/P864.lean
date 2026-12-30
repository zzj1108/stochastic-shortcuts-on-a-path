import Std
/- Study 864. The rows store the lower and upper order, the mark in
   thousandths, ten times the quadratic coefficient, and 27 weights
   in twentieths. A zero upper order indicates an unbounded interval. -/
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192
namespace S864
structure Band where
  lo : Nat
  hi : Nat
  mark : Nat
  coeff : Nat
  weights : List Nat

def table : List Band := [
  ⟨516,683,437,34,[0,0,0,0,0,5,10,16,22,28,34,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37]⟩,
  ⟨684,766,743,33,[0,0,0,0,0,1,7,13,19,25,31,37,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]⟩,
  ⟨767,818,1343,57,[0,0,0,0,0,0,3,6,10,13,17,20,24,27,29,29,29,29,29,29,29,29,29,29,29,29,29]⟩,
  ⟨819,856,1425,53,[0,0,0,0,0,0,2,5,9,13,17,21,24,28,30,30,30,30,30,30,30,30,30,30,30,30,30]⟩,
  ⟨857,881,1459,49,[0,0,0,0,0,0,1,5,9,13,17,21,26,30,31,31,31,31,31,31,31,31,31,31,31,31,31]⟩,
  ⟨882,896,1502,48,[0,0,0,0,0,0,1,5,9,13,17,21,26,30,31,31,31,31,31,31,31,31,31,31,31,31,31]⟩,
  ⟨897,905,1571,50,[0,0,0,0,0,0,0,4,8,12,16,20,24,28,30,30,30,30,30,30,30,30,30,30,30,30,30]⟩,
  ⟨906,911,1728,60,[0,0,0,0,0,0,0,3,7,10,13,17,20,23,27,28,28,28,28,28,28,28,28,28,28,28,28]⟩,
  ⟨912,915,1805,66,[0,0,0,0,0,0,0,3,6,9,12,15,18,21,24,26,26,26,26,26,26,26,26,26,26,26,26]⟩,
  ⟨916,919,1883,74,[0,0,0,0,0,0,0,3,5,8,11,13,16,19,22,24,25,25,25,25,25,25,25,25,25,25,25]⟩,
  ⟨920,923,1966,85,[0,0,0,0,0,0,0,2,5,7,9,12,14,16,19,21,23,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨924,928,1977,85,[0,0,0,0,0,0,0,2,4,7,9,12,14,16,19,21,23,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨929,933,1991,85,[0,0,0,0,0,0,0,2,4,7,9,11,14,16,18,21,23,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨934,939,2016,87,[0,0,0,0,0,0,0,2,4,6,9,11,13,16,18,20,23,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨940,946,2032,87,[0,0,0,0,0,0,0,2,4,6,9,11,13,16,18,20,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨947,955,2052,87,[0,0,0,0,0,0,0,2,4,6,8,11,13,15,18,20,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨956,966,2077,87,[0,0,0,0,0,0,0,1,4,6,8,11,13,15,17,20,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨967,980,2108,87,[0,0,0,0,0,0,0,1,3,6,8,10,13,15,17,20,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨981,997,2147,87,[0,0,0,0,0,0,0,1,3,5,8,10,12,15,17,19,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨998,1000,2205,89,[0,0,0,0,0,0,0,1,3,5,8,10,12,14,17,19,21,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1001,1004,2155,86,[0,0,0,0,0,0,0,1,3,5,8,10,12,15,17,19,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1005,1009,2166,86,[0,0,0,0,0,0,0,1,3,5,8,10,12,15,17,19,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1010,1016,2180,86,[0,0,0,0,0,0,0,1,3,5,7,10,12,14,17,19,21,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1017,1025,2193,85,[0,0,0,0,0,0,0,0,3,5,7,10,12,14,17,19,22,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1026,1037,2217,85,[0,0,0,0,0,0,0,0,3,5,7,10,12,14,17,19,21,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1038,1053,2243,84,[0,0,0,0,0,0,0,0,2,5,7,9,12,14,17,19,21,23,23,23,23,23,23,23,23,23,23]⟩,
  ⟨1054,1075,2280,83,[0,0,0,0,0,0,0,0,2,4,7,9,12,14,16,19,21,24,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1076,1105,2326,81,[0,0,0,0,0,0,0,0,1,4,6,9,11,14,16,19,21,24,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1106,1146,2375,77,[0,0,0,0,0,0,0,0,1,3,6,8,11,14,16,19,21,24,24,24,24,24,24,24,24,24,24]⟩,
  ⟨1147,1194,2466,75,[0,0,0,0,0,0,0,0,0,2,5,8,10,13,16,18,21,24,25,25,25,25,25,25,25,25,25]⟩,
  ⟨1195,1252,2564,72,[0,0,0,0,0,0,0,0,0,1,4,7,9,12,15,18,21,23,25,25,25,25,25,25,25,25,25]⟩,
  ⟨1253,1324,2844,86,[0,0,0,0,0,0,0,0,0,0,2,4,7,9,11,14,16,18,21,23,23,23,23,23,23,23,23]⟩,
  ⟨1325,1420,3092,93,[0,0,0,0,0,0,0,0,0,0,0,2,5,7,9,11,13,15,17,20,22,22,22,22,22,22,22]⟩,
  ⟨1421,1567,3335,90,[0,0,0,0,0,0,0,0,0,0,0,0,2,4,7,9,11,13,16,18,20,22,23,23,23,23,23]⟩,
  ⟨1568,1799,3789,96,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,7,9,11,13,15,17,19,21,22,22,22]⟩,
  ⟨1800,2213,4562,113,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,5,7,9,11,13,14,16,18]⟩,
  ⟨2214,0,5990,157,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]

def weight (r : Band) (b : Nat) := r.weights[b/2-1]?.getD 0
def credit (r : Band) (b : Nat) : Nat :=
  let w := weight r b
  2352000 + 9800*w*b - (150*w*r.hi+49*r.coeff*w*w)
def evenTotals : List Nat := (List.range 27).map (fun i => 2*(i+1))
def good (r : Band) (b : Nat) : Bool :=
  let w := weight r b
  decide (w≤40 ∧ 49*r.coeff*w*w ≤ 2352000 ∧
    150*w*r.hi+49*r.coeff*w*w ≤ 2352000+9800*w*b ∧
    (r.hi=0 → w=0))

def pair (r s : Band) (b : Nat) : Bool :=
  let loss := 392000*b - (credit r b + credit s b)
  decide (loss*loss ≤ 153664*b*r.mark*s.mark)

def fit (r : Band) : Bool :=
  decide (0<r.coeff ∧ 0<r.mark ∧ 516≤r.lo ∧
    140625*r.lo + r.coeff*(1834400+3136*r.mark) ≤ 10350*r.coeff*r.lo)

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
-- to the root. This is the rooted Petersen pattern of Study 863.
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
theorem allOrders (n : Nat) (b : 516 ≤ n) :
    ∃ r ∈ table, covers r n :=
  findBand table 516 n (by decide +kernel) b

theorem markBudget (r : Band) (n : Nat) (u : r ∈ table) (c : covers r n) :
    140625*n + r.coeff*(1834400+3136*r.mark) ≤ 10350*r.coeff*n ∧
    0 < r.coeff := by
  have p : fit r=true := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp parameters r u)).1
  simp only [fit,decide_eq_true_eq] at p
  have v : 140625 ≤ 10350*r.coeff := by
    apply Classical.byContradiction;intro ne
    have := Nat.mul_lt_mul_of_pos_right (show 10350*r.coeff < 140625 by omega) (show 0<r.lo by omega)
    omega
  have x := Nat.mul_le_mul_right (n-r.lo) v
  rw [Nat.mul_sub,Nat.mul_sub] at x
  have y := Nat.mul_le_mul_left (10350*r.coeff) c.1
  constructor <;> omega

-- One weight is used on a whole first-cell fibre. L, t, S use
-- integer weights (twentieths), whereas charges use units of 1/196000.
theorem fibre (r : Band) (n b k D : Nat)
    (u : r ∈ table) (c : covers r n) (a : b ∈ evenTotals)
    (p : 1 ≤ k) (h : b ≤ D) :
    credit r b + 150*weight r b*n + 49*r.coeff*weight r b*weight r b*k ≤
      2352000*k + 9800*weight r b*D := by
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
    (pos : 0<c) (ledger : C + 150*(n*S) + 49*c*t ≤ 2352000*n + 9800*L)
    (reserve : 140625*n + c*(1834400+3136*M) ≤ 10350*c*n) :
    C + 614656*M ≤ 9800*(447*n-36688) := by
  have z := h 750 c (by decide) (by omega)
  have d := Int.mul_le_mul_of_nonneg_left ledger (show 0≤c by omega)
  apply Int.le_of_mul_le_mul_left _ pos
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm c (150:Int),Int.mul_left_comm c (49:Int),
    Int.mul_left_comm c (2352000:Int),Int.mul_left_comm c (9800:Int),
    Int.mul_left_comm c (614656:Int),Int.mul_left_comm c (9800:Int),
    Int.mul_left_comm c (447:Int),Int.mul_left_comm c (3136:Int),Int.mul_left_comm c (750:Int)] at z d reserve ⊢
  omega

theorem fromBand (r : Band) (n : Nat) (S t L C : Int)
    (u : r ∈ table) (a : covers r n) (h : Test n S t L)
    (ledger : C + 150*((n:Int)*S) + 49*r.coeff*t ≤ 2352000*n + 9800*L) :
    C + 614656*(r.mark:Int) ≤ 9800*(447*(n:Int)-36688) := by
  have k := markBudget r n u a
  have z := Int.ofNat_le.mpr k.1
  simp only [Int.natCast_add,Int.natCast_mul] at z
  exact markedEstimate n S t L C r.coeff r.mark h (by omega) ledger z

def tailOK (r : Band) : Bool := decide (r.hi≠0 ∧ r.hi≤1000 ∨
    140625*r.lo+r.coeff*(1812800+3136*r.mark)≤10200*r.coeff*r.lo)
theorem tailTable : table.all tailOK = true := by decide +kernel

theorem tailBudget (r : Band) (n : Nat) (u : r ∈ table) (c : covers r n)
    (large : 1001≤n) :
    140625*n + r.coeff*(1812800+3136*r.mark) ≤ 10200*r.coeff*n := by
  have z := List.all_eq_true.mp tailTable r u
  simp only [tailOK,decide_eq_true_eq] at z
  have p : fit r=true := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp parameters r u)).1
  simp only [fit,decide_eq_true_eq] at p
  have w := c.2
  have v : 140625 ≤ 10200*r.coeff := by
    apply Classical.byContradiction;intro ne
    have := Nat.mul_lt_mul_of_pos_right (show 10200*r.coeff < 140625 by omega) (show 0<r.lo by omega)
    omega
  have x := Nat.mul_le_mul_right (n-r.lo) v
  rw [Nat.mul_sub,Nat.mul_sub] at x
  have y := Nat.mul_le_mul_left (10200*r.coeff) c.1
  omega

theorem tailEstimate (n S t L C c M : Int) (h : Test n S t L)
    (pos : 0<c) (ledger : C + 150*(n*S) + 49*c*t ≤ 2352000*n + 9800*L)
    (reserve : 140625*n + c*(1812800+3136*M) ≤ 10200*c*n) :
    C + 614656*M ≤ 39200*(111*n-9064) := by
  have z := h 750 c (by decide) (by omega)
  have d := Int.mul_le_mul_of_nonneg_left ledger (show 0≤c by omega)
  apply Int.le_of_mul_le_mul_left _ pos
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm c (150:Int),Int.mul_left_comm c (49:Int),
    Int.mul_left_comm c (2352000:Int),Int.mul_left_comm c (9800:Int),
    Int.mul_left_comm c (614656:Int),Int.mul_left_comm c (39200:Int),
    Int.mul_left_comm c (111:Int),Int.mul_left_comm c (3136:Int),Int.mul_left_comm c (750:Int)] at z d reserve ⊢
  omega

theorem fromTail (r : Band) (n : Nat) (S t L C : Int)
    (large : 1001≤n) (u : r ∈ table) (a : covers r n) (h : Test n S t L)
    (ledger : C + 150*((n:Int)*S) + 49*r.coeff*t ≤ 2352000*n + 9800*L) :
    C + 614656*(r.mark:Int) ≤ 39200*(111*(n:Int)-9064) := by
  have k := markBudget r n u a
  have reserve := tailBudget r n u a large
  have z := Int.ofNat_le.mpr reserve
  simp only [Int.natCast_add,Int.natCast_mul] at z
  exact tailEstimate n S t L C r.coeff r.mark h (by omega) ledger z


-- At an unmarked end the excess over d covers the entire discount
-- at its partner, even if the partner has a different chart size.
def plain (d : Int) := if 2≤d then max (196000*d) (392000*d-2352000) else 0
def floorPay (d : Int) := min (196000*b d) 2352000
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


-- The scaled residual 19 M Y - 240 X lies in 38 Z away from X,Y.
theorem localSquare (w u : Int) (p : 0≤u) (hz : u=0 → w%38=0) :
    190*w-8664-361*u ≤ w*w := by
  by_cases a : u=0
  · have b := hz a
    have z : 0 ≤ (w-76)*(w-114) := by
      by_cases t : w≤76
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm w 114] at z;omega
  have z := zeroSq (w-95)
  rw [diffSq] at z;omega

def bonus (a y : Int) :=
  3136*(190*(2109*y-240*a)-8664*3136-361*(a+y))-
  12096*361*(y*y)+2880*304*(a*y)

theorem firstLayer (G : Grid V) (f g : V → Int)
    (p : ∀ x ∈ G.L, 0≤f x+g x)
    (hz : ∀ x ∈ G.L, f x+g x=0 → (G.M g x)%2=0 ∧ f x=0) :
    bonus (sum G.L f) (sum G.L g) ≤
    960*(735*(256*sq G.L f+361*sq G.L g)-304*G.score f g) := by
  let w := fun x => 19*G.M g x-240*f x
  have h := mono G.L (fun x => 190*w x-8664-361*(f x+g x)) (fun x => w x*w x)
    (fun x hx => localSquare _ _ (p x hx) (fun e => by
      have := hz x hx e
      unfold w;omega))
  have v := G.residual (fun x => 16*f x) (fun x => 19*g x)
  simp only [G.linearScale,← Int.mul_assoc (15:Int) 16] at v
  have eq : dot G.L (fun x => 16*f x) (fun x => 19*G.M g x) = 304*dot G.L f (G.M g) := by
    unfold dot
    simp only [Int.mul_assoc,Int.mul_left_comm (f _) 19,scale]
    omega
  rw [show G.M (fun x => 19*g x)=(fun x => 19*G.M g x) by funext x;exact G.linearScale _ _ _] at v
  rw [sqScale,sqScale,eq,G.moment] at v
  rw [show (15:Int)*16=240 by decide] at v
  change sum G.L _ ≤ sq G.L w at h
  unfold w at h
  rw [sub,sub,scale,sub,scale,scale,scale,add,constSum,G.reg,G.n] at h
  have b := cauchy (G.rows g) id
  have c := cauchy (G.cols g) id
  rw [G.rn,G.rs] at b;rw [G.cn,G.cs] at c
  unfold bonus Grid.score;omega

def Refined (n h L : Int) : Prop :=
  ∃ a y : Int, 0≤a ∧ a≤n+h ∧ 0≤y ∧ y≤n ∧
    960*(304*196*L - 735*(256*(n+3*h)+361*n) - 912*(y*(n+h))) +
      max (bonus a y) 0 ≤ 0

theorem refineSum (n h L a y s t q b d : Int)
    (f : 0≤a ∧ a≤n+h) (g : 0≤y ∧ y≤n)
    (plain : 304*s ≤ 735*(256*q+361*b))
    (gain : bonus a y ≤ 960*(735*(256*q+361*b)-304*s))
    (tail : 304*t ≤ 735*(256*(n+3*h-q)+361*(n-b))) (mass : d≤y*(n+h))
    (proj : 196*L ≤ s+t+3*d) : Refined n h L := by
  exact ⟨a,y,f.1,f.2,g.1,g.2,by omega⟩

theorem boundary (n h L : Int) (lim : 142≤n ∧ n≤147)
    (hs : 0≤h) (r : Refined n h L) :
    1000000*L-12000000*h ≤ 1384000000 + 22200000*max (n-144) 0 := by
  obtain ⟨a,y,p,v,b,w,u⟩ := r
  by_cases s : y≤130
  · have k := Int.mul_le_mul_of_nonneg_right s (show 0 ≤ n+h by omega)
    rw [Int.mul_add 130] at k;omega
  have k := Int.mul_le_mul_of_nonneg_left v
    (show 0≤3136*45961-2880*304*y by omega)
  rw [Int.mul_add _ n h,Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.mul_assoc (2880*304) y a,
    Int.mul_comm y a,Int.mul_assoc (2880*304) y n, Int.mul_assoc (2880*304) y h] at k
  rw [Int.mul_add y] at u
  unfold bonus at u
  have z := upperChord y 131 n (by omega) w
  rw [Int.add_mul] at z
  rw [Int.mul_comm n y] at z
  have q : n=142 ∨ n=143 ∨ n=144 ∨ n=145 ∨ n=146 ∨ n=147 := by omega
  rcases q with q|q|q|q|q|q <;> subst n <;> rw [Int.mul_comm y] at u <;> omega

structure Light where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m (m+h) (m+3*h) L
  pay : u ≤ 1000000*L-12000000*h
  extra : 142≤m ∧ m≤147 → Refined m h L

theorem extremes (m h s u : Int) (lo : 0 ≤ h) (hi : h ≤ m)
    (p : u ≤ s*h) : u ≤ 0 ∨ u ≤ s*m := by
  by_cases a : 0 ≤ s
  · exact Or.inr (Int.le_trans p (Int.mul_le_mul_of_nonneg_left hi a))
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) lo
    omega

-- Endpoint bounds in h, with all scales left integral.
theorem lightEnds (v : Light) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    196*(a*b)*v.u ≤ 735000000*(b*b+a*a)*v.m + 3000000*(a*b)*(v.m*v.m) ∨
    196*(a*b)*v.u ≤ (735000000*(4*b*b+a*a)-2352000000*(a*b))*v.m + 6000000*(a*b)*(v.m*v.m) := by
  have w := v.spec a b ha hb
  have k := Int.mul_le_mul_of_nonneg_left v.pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := 735000000*(b*b+a*a)*v.m + 3000000*(a*b)*(v.m*v.m)
  let C := 2205000000*(b*b) - 2352000000*(a*b) + 3000000*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm b (3:Int),Int.mul_left_comm a (3:Int),
      Int.mul_left_comm a (1000000:Int),Int.mul_left_comm b (1000000:Int),
      Int.mul_left_comm a (12000000:Int), Int.mul_left_comm b (12000000:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega

theorem low (v : Light) (lim : v.m≤511) :
    v.u ≤ 1384000000+22200000*max (v.m-144) 0 := by
  have z := v.bounds
  by_cases x : v.m≤141
  · have p := lightEnds v 19 16 (by decide) (by decide)
    have q := upperChord v.m 0 141 (by omega) x;omega
  by_cases y : v.m≤147
  · have l : 142≤v.m ∧ v.m≤147 := by omega
    have k := v.pay
    have p := boundary v.m v.h v.L l z.1 (v.extra l);omega
  by_cases a : v.m ≤ 400
  · have p := lightEnds v 19 16 (by decide) (by decide)
    have q := upperChord v.m 148 400 (by omega) a;omega
  have p := lightEnds v 2 1 (by decide) (by decide)
  have q := upperChord v.m 401 511 (by omega) lim;omega

theorem smallOrder (v : Light) (h : v.m ≤ 515) :
    v.u ≤ 1384000000+22350000*max (v.m-144) 0 := by
  by_cases t : v.m ≤ 511
  · have := low v t;omega
  have p := lightEnds v 2 1 (by decide) (by decide)
  have q := upperChord v.m 512 515 (by omega) h
  omega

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

-- The companion anchor at a fixed flag determines the whole other flag.
namespace Sphere
variable {R : Type} (s : Sphere V R)
theorem recover {u p q : V} {z t : R} (v : s.turn u p z t)
    (w : s.turn u q z t) : p=q := by
  have ne := s.noFixed v
  obtain ⟨a,b,c,d,ra,rb,rc,rd,ua,pb,_,uc,pd,ad,cb⟩ := v
  obtain ⟨a',b',c',d',ra',rb',rc',rd',ua',qb,_,uc',qd,ad',cb'⟩ := w
  have ha := s.matchRow ua ua' (ra.trans ra'.symm)
  have hc := s.matchRow uc uc' (rc.trans rc'.symm)
  subst a';subst c'
  have hb := s.matchRow cb cb' (rb.trans rb'.symm)
  have hd := s.matchRow ad ad' (rd.trans rd'.symm)
  subst b';subst d'
  exact s.unique (fun e => ne (rb.symm.trans ((congrArg s.row e).trans rd)))
    (s.sym pb) (s.sym pd) (s.sym qb) (s.sym qd)

theorem distinctMates {f g h : V × V} {z t : R} (p : s.flag g) (q : s.flag h)
    (a : s.cross f g) (b : s.cross f h) (c : s.turn f.1 g.1 z t)
    (d : s.turn f.1 h.1 z t) : g=h := by
  have e := s.recover c d
  exact Prod.ext e (s.matchRow a.1 b.1 (p.1.symm.trans ((congrArg s.row e).trans q.1)))

def touched (u v : V) (z t : R) := ∃ p, s.adj v p ∧ s.turn u p z t

variable (tri : ∀ {a b c}, s.adj a b → s.adj a c → ¬s.adj b c)
include tri in
theorem flipTouched {u v : V} {z t : R} (m : s.touched u v z t) :
    s.touched u v t z := by
  obtain ⟨p,vp,w⟩ := m
  exact ⟨p,vp,s.swapTurn tri w⟩

-- No condition on whether the other occurrence is retained.
include tri in
theorem nonarc {u v y k : V} (m : s.touched u v (s.row y) (s.row k))
    (vy : s.adj v y) (uk : s.adj u k) : ¬s.adj y k := by
  obtain ⟨p,vp,_,b,c,_,_,rb,rc,_,_,pb,_,uc,_,_,cb⟩ := m
  intro yk
  have ec := s.matchRow uc uk rc
  subst c
  have eb := s.matchRow cb (s.sym yk) rb
  subst b
  exact tri vp vy pb

include tri in
theorem forceByMates (f g : V × V) (p : s.flag f) (q : s.flag g)
    (a : s.cross f g) (t : R)
    (sweep : ∀ j, j≠s.row f.1 → j≠s.row g.1 → j≠t →
       s.touched f.1 f.2 (s.row g.1) j) :
    ∃ h, s.pattern f g h := by
  obtain ⟨k,l,u,v,w,x⟩ := s.centers f g q a
  have h : s.row k=t := by
    apply Classical.byContradiction;intro ne
    have j := sweep _ (Ne.symm (s.diff u)) (Ne.symm (s.diff v)) ne
    exact s.nonarc tri j a.2 u v
  have j : s.row l=t := by
    apply Classical.byContradiction;intro ne
    have e := sweep _ (fun e => s.diff w (p.1.symm.trans e.symm))
      (fun e => s.diff x (q.1.symm.trans e.symm)) ne
    rw [q.1] at e
    exact s.nonarc tri (s.flipTouched tri e) w a.1 (s.sym x)
  exact (s.checkRows f g p q a k l u v w x).mpr (h.trans j.symm)
end Sphere

-- Fates of mates. Compare the two deletion times, using one common
-- final rank for every surviving vertex. An edge leaves at its first end.
theorem lostEnd (i j last : Nat) (lost : i<last ∨ j<last) :
    (i<last ∧ i≤j) ∨ (j<last ∧ j<i) := by omega

theorem peelCapacity (slots : List V) (active : V → Int) (loss : V → Int)
    (N K Q B : Int) (card : (slots.length:Int)=56*N)
    (kept : sum slots active=K) (total : sum slots loss=Q-2*B)
    (bound : ∀ x ∈ slots, loss x≤8*(1-active x)) :
    Q+8*K ≤ 448*N+2*B := by
  have h := mono slots loss (fun i => 8*(1-active i)) bound
  rw [total,scale,sub,constSum,card,kept] at h
  omega

-- An arbitrary subfamily of roots or edges may be used if Q counts
-- all surviving appearances on the selected two-element orbits.
theorem orbitCap (slots : List V) (atMost : V → Int) (Q B : Int)
    (sumQ : sum slots atMost=Q-2*B)
    (cap : ∀ x ∈ slots, atMost x ≤ 27) :
    Q ≤ 27*(slots.length:Int)+2*B := by
  have h := mono slots atMost (fun _ => 27) cap
  rw [sumQ,constSum,Int.mul_comm _ 27] at h;omega

-- A component of the complementary graph outside two disjoint sets.
structure Part where
  g : Int
  a : Int
  b : Int
  extra : Int
  valid : 0≤a ∧ 0≤extra ∧ b≤g+extra
  even : (a+b)%2=0
def oddCost (t : Part) := t.g%2
theorem parityPart (t : Part) :
    oddCost t ≤ t.a+t.g-t.b+2*t.extra := by
  have h := t.valid;have k := t.even
  unfold oddCost;omega

structure Barrier where
  parts : List Part
  s : Int
  t : Int
  gt : Int
  ss : Int
  tt : Int
  st : Int
  dup : Int
  c : Int
  Sdeg : 2*s=2*ss+st+sum parts Part.a
  Tdeg : 2*t=2*tt+st+sum parts Part.b
  intern : 0≤ss ∧ tt≤gt+dup
  doubles : dup+sum parts Part.extra ≤ c
  nn : 0≤c
def deficit (z : Barrier) :=
  max 0 (sum z.parts oddCost + 2*z.t - 2*z.s - 2*z.gt - sum z.parts Part.g)
theorem obstruction (z : Barrier) : deficit z≤2*z.c := by
  have m := mono z.parts oddCost (fun x => x.a+x.g-x.b+2*x.extra)
    (fun i _ => parityPart i)
  rw [add,sub,add,scale] at m
  have a := z.Sdeg;have b := z.Tdeg;have c := z.intern
  have d := z.doubles;have e := z.nn
  unfold deficit;omega

theorem barriers (fs : List Barrier) (P : Int) (copies : sum fs Barrier.c=60*P) :
    sum fs deficit ≤ 120*P := by
  have h := mono fs deficit (fun z => 2*z.c) (fun i _ => obstruction i)
  rw [scale,copies] at h;omega

-- For each active flag, count anchor pairs touching its s live anchors.
-- c is the total two-cycle count and b counts double survival at this flag.
theorem supportBound (s c used internal boundary remInside remCut : Int)
    (support : 2*used+2*internal+2*boundary ≤ 111*s-s*s)
    (perm : 2*s=2*remInside+remCut)
    (inside : remInside≤internal+c)
    (outside : remCut≤2*boundary) :
    2*used ≤ 109*s-s*s+2*c := by omega

theorem pairedCount (fs : List V) (s c used : V → Int) (Q B K P : Int)
    (copies : sum fs c=60*P) (touch : sum fs used=2*(Q-B)) (live : sum fs s=K)
    (cap : ∀ i ∈ fs, 2*used i≤109*s i-s i*s i+2*c i) :
    4*(Q-B)+sq fs s ≤ 109*K+120*P := by
  have m := mono fs (fun i => 2*used i) (fun i => 109*s i-s i*s i+2*c i) cap
  rw [scale,touch,add,sub,scale,scale,copies,live] at m
  unfold sq;omega

-- A pair surviving on both sides uses two active anchors at each end.
theorem doubleCap (fs : List V) (s : V → Int) (B : Int)
    (h : 4*B≤sum fs (fun i => s i*(s i-1))) : 4*B+sum fs s≤sq fs s := by
  simp only [Int.mul_sub,Int.mul_one,sub] at h
  unfold sq;omega

-- Ranks of endpoints in a two-chart pair. Values below last mean deletion.
-- The other values designate survivors. Both endpoints must survive for
-- an edge to survive. Charge its earlier deleted end only if its mate lives.
structure Orbit where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  last : Nat
namespace Orbit
def live (a b m : Nat) : Int := if a<m ∨ b<m then 0 else 1
def left (a b m : Nat) : Int := if a<m ∧ a≤b then 1 else 0
def right (a b m : Nat) : Int := if b<m ∧ b<a then 1 else 0
def hits (o : Orbit) := live o.a o.b o.last + live o.c o.d o.last
def both (o : Orbit) := live o.a o.b o.last * live o.c o.d o.last
def bill (o : Orbit) :=
  live o.a o.b o.last * (left o.c o.d o.last + right o.c o.d o.last) +
  live o.c o.d o.last * (left o.a o.b o.last + right o.a o.b o.last)
theorem splitBill (a b m : Nat) :
    left a b m + right a b m=1-live a b m := by
  unfold left right live
  split <;> split <;> split <;> omega
theorem rowBill (o : Orbit) : bill o = hits o - 2*both o ∧ bill o ≤ 1 := by
  unfold bill hits both
  rw [splitBill,splitBill]
  unfold live
  split <;> split <;> decide
theorem totalBill (pairs : List Orbit) :
    sum pairs bill=sum pairs hits - 2*sum pairs both := by
  have e : bill=(fun o => hits o - 2*both o) := funext (fun o => (rowBill o).1)
  rw [e,sub,scale]
end Orbit

theorem survival (pairs : List Orbit) (slots : List V) (active loss : V → Int)
    (N : Int) (card : (slots.length:Int)=56*N)
    (assignment : sum slots loss=sum pairs Orbit.bill)
    (bound : ∀ x ∈ slots, loss x≤8*(1-active x)) :
    sum pairs Orbit.hits+8*sum slots active ≤ 448*N+2*sum pairs Orbit.both :=
  peelCapacity slots active loss N _ _ _ card rfl
    (assignment.trans (Orbit.totalBill pairs)) bound


-- D is the degree sum in the 8-core. L sums degrees on the h flags
-- with degree at least 13. The unmarked charge is D+L-12h.
theorem scarce (n D L h : Int) (x : 512≤n ∧ n≤1000)
    (s : D≤16*n-1124) (y : Test n h h L)
    (b : L≤D-8*(n-h)) : 5*(D+L-12*h) ≤ 111*n-9064 := by
  apply Classical.byContradiction;intro bad
  have p : 20*h≤9*n-2176 := by omega
  have q := y 7 12 (by decide) (by decide)
  have t := Int.mul_le_mul_of_nonneg_left p (show 0≤n-364 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_left_comm n 20,Int.mul_left_comm n 9,Int.mul_comm n 2176] at t
  have r := upperChord n 512 1000 x.1 x.2
  omega

theorem end338 (D : Int) (s : Test 338 338 338 D) :
    D≤16*338-1124 := by have h := s 1 1 (by decide) (by decide);omega
theorem tinyPiece (n D : Int) (s : Test n n n D) (a : 0≤n ∧ n≤338) :
    196*D ≤ 2484*n := by
  have h := s 1 1 (by decide) (by decide)
  have t := upperChord n 0 338 a.1 a.2
  omega
theorem smallPieces (l : List V) (n D : V → Int)
    (test : ∀ i ∈ l, Test (n i) (n i) (n i) (D i) ∧ 0≤n i ∧ n i≤338)
    (h : 338≤sum l n) : sum l D≤16*sum l n-1124 := by
  have x := mono l _ _ (fun i hi => tinyPiece _ _ (test i hi).1 (test i hi).2)
  rw [scale,scale] at x;omega
theorem peelTo338 (n D tailD : Int)
    (h : D≤tailD+16*(n-338)) (a : Test 338 338 338 tailD) :
    D≤16*n-1124 := by have := end338 tailD a;omega
theorem nine (n D r E : Int) (h : 338 < r) (d : 16*n-1124 < D)
    (v : D ≤ 2*E+16*(n-r)) : 16*r-1124<2*E ∧ 2151≤E := by omega

theorem deleted (d t : Int) (a : 0≤d ∧ d≤7 ∧ 0≤t) :
    196000*b (d+t) ≤ 196000*d+392000*t ∧
    392000*b (d+t) ≤ 196000*d+392000*t+floorPay (d+t) := by
  unfold b floorPay;unfold b;omega

theorem survivor (d t : Int) (a : 0≤d ∧ 0≤t) :
    plain (d+t) ≤ max (196000*d) (392000*d-2352000)+392000*t ∧
    floorPay (d+t) ≤ 2352000 := by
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
  budget : cost+614656*mark ≤ 9800*(27680+444*residual+3*J)

theorem liftChart (t : Chart) :
    t.original+614656*t.mark ≤ 9800*(27680+444*t.W+3*t.J) := by
  have := t.nn;have g := t.ledger;have y := t.peeled;have w := t.budget
  omega

theorem mainCount (bases : List (GridBill V)) (charts : List Chart) (P : Int)
    (n : bases.length=92625) (m : charts.length=185250)
    (copies : sum bases GridBill.p=15*P)
    (transfer : sum bases GridBill.price=sum charts Chart.original)
    (reuse : sum bases GridBill.marks=56*sum charts Chart.mark) :
    6491160000 ≤ 2400*P+444*sum charts Chart.W+3*sum charts Chart.J ∧
    6491160000 ≤ 2400*P+447*sum charts Chart.W := by
  have a := mono bases (fun _ => 1229312000)
    (fun t => t.price+1568000*t.p+10976*t.marks) (fun t _ => t.estimate)
  have b := mono charts _ _ (fun t _ => liftChart t)
  have c := mono charts Chart.J Chart.W
    (fun t _ => Int.le_trans t.nn.2.1 t.nn.2.2)
  rw [constSum,n,add,add,scale,scale,copies,transfer,reuse] at a
  rw [add,scale,scale,add,add,scale,scale,constSum,m] at b
  omega

theorem thresholds (P W J : Int) (g : 6491160000 ≤ 2400*P+444*W+3*J)
    (a : 6491160000 ≤ 2400*P+447*W) :
    (W≤14521610 → 1≤P) ∧ (W≤14250000 → 50588≤P) ∧
    (W≤14500000 → 4025≤P) ∧ (W≤13000000 → 283400≤P) ∧
    (J=0 → W≤14619729 → 1≤P) ∧
    (W≤14550000 → P=0 → 10320000≤J) := by omega

theorem concentration (J charts K Q B N E : Int) (big : 10320000≤J)
    (capacity : J≤856*charts) (flags : 339*charts≤K) (uses : 2151*charts≤Q)
    (lost : Q+8*K≤448*N+2*B) (orbit : Q≤27*E+2*B) :
    12057≤charts ∧ 4087323≤K ∧ 25934607≤Q ∧
    58633191≤448*N+2*B ∧ 25934607≤27*E+2*B ∧
    (B=0 → 130878≤N ∧ 960541≤E) ∧
    (N≤100000 → 6916596≤B) := by omega

theorem joint (P W J charts K Q B N : Int)
    (g : 6491160000≤2400*P+444*W+3*J)
    (capacity : J≤856*charts) (flags : 339*charts≤K)
    (uses : 2151*charts≤Q) (lost : Q+8*K≤448*N+2*B) :
    31566511080000 ≤ 11671200*P+2159172*W+1150464*N+5136*B := by omega

end S864

#print axioms S864.parameters
#print axioms S864.simultaneous
#print axioms S864.zeroSq
#print axioms S864.cons
#print axioms S864.add
#print axioms S864.sub
#print axioms S864.scale
#print axioms S864.constSum
#print axioms S864.mono
#print axioms S864.diffSq
#print axioms S864.cauchy
#print axioms S864.Grid.residual
#print axioms S864.Grid.young
#print axioms S864.sqScale
#print axioms S864.Grid.scLeft
#print axioms S864.Grid.scRight
#print axioms S864.Grid.weightedLayer
#print axioms S864.weighted
#print axioms S864.prefixWeight
#print axioms S864.subsetWeight
#print axioms S864.upperChord
#print axioms S864.capBlock
#print axioms S864.Reading.symmetry
#print axioms S864.Reading.transfer
#print axioms S864.Reading.markProduct
#print axioms S864.oddNeighbourhood
#print axioms S864.Sphere.noFour
#print axioms S864.Sphere.centers
#print axioms S864.Sphere.complete
#print axioms S864.Sphere.checkRows
#print axioms S864.certificate
#print axioms S864.getParameters
#print axioms S864.findBand
#print axioms S864.allOrders
#print axioms S864.markBudget
#print axioms S864.fibre
#print axioms S864.markedEstimate
#print axioms S864.fromBand
#print axioms S864.tailTable
#print axioms S864.tailBudget
#print axioms S864.tailEstimate
#print axioms S864.fromTail
#print axioms S864.coverSmall
#print axioms S864.coverList
#print axioms S864.lossLocal
#print axioms S864.pairLoss
#print axioms S864.rectSum
#print axioms S864.aggregateLoss
#print axioms S864.zeroLoss
#print axioms S864.GridBill.estimate
#print axioms S864.localSquare
#print axioms S864.firstLayer
#print axioms S864.refineSum
#print axioms S864.boundary
#print axioms S864.extremes
#print axioms S864.lightEnds
#print axioms S864.low
#print axioms S864.smallOrder
#print axioms S864.Sphere.swapTurn
#print axioms S864.Sphere.noFixed
#print axioms S864.Sphere.turnUnique
#print axioms S864.Sphere.uniqueMate
#print axioms S864.Sphere.excludes
#print axioms S864.Sphere.available
#print axioms S864.Sphere.forceFromCharts
#print axioms S864.Sphere.recover
#print axioms S864.Sphere.distinctMates
#print axioms S864.Sphere.flipTouched
#print axioms S864.Sphere.nonarc
#print axioms S864.Sphere.forceByMates
#print axioms S864.lostEnd
#print axioms S864.peelCapacity
#print axioms S864.orbitCap
#print axioms S864.parityPart
#print axioms S864.obstruction
#print axioms S864.barriers
#print axioms S864.supportBound
#print axioms S864.pairedCount
#print axioms S864.doubleCap
#print axioms S864.Orbit.splitBill
#print axioms S864.Orbit.rowBill
#print axioms S864.Orbit.totalBill
#print axioms S864.survival
#print axioms S864.scarce
#print axioms S864.end338
#print axioms S864.tinyPiece
#print axioms S864.smallPieces
#print axioms S864.peelTo338
#print axioms S864.nine
#print axioms S864.deleted
#print axioms S864.survivor
#print axioms S864.shifted
#print axioms S864.liftChart
#print axioms S864.mainCount
#print axioms S864.thresholds
#print axioms S864.concentration
#print axioms S864.joint
