import Std
/- Study 859. Integer layer estimates on a 56 by 56 grid.
   Inputs for the grid, routing and incidence counts are listed in README.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace S859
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
theorem sqPlus (l : List V) (f g : V → Int) :
    sq l (fun x => f x+g x) = sq l f + sq l g + 2*dot l f g := by
  have e : ∀ u v : Int, (u+v)*(u+v) = u*u+v*v+2*(u*v) := by
    intro u v;simp only [Int.add_mul,Int.mul_add,Int.mul_comm v u];omega
  unfold sq dot; simp only [e,add,scale]
theorem sqMinus (l : List V) (f g : V → Int) :
    sq l (fun x => f x-g x) = sq l f + sq l g - 2*dot l f g := by
  unfold sq dot; simp only [diffSq,sub,add,scale]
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
theorem scAdd (f g h : V → Int) :
    G.score f (fun x => g x+h x) = G.score f g + G.score f h := by
  unfold score dot;simp only [G.linearAdd,Int.mul_add,add];omega
theorem scBoth (f g h k : V → Int) :
    G.score (fun x => f x+h x) (fun x => g x+k x) +
    G.score (fun x => f x-h x) (fun x => g x-k x) =
    2*(G.score f g + G.score h k) := by
  unfold score dot
  simp only [G.linearAdd,G.linearSub,add,sub,Int.mul_add,Int.mul_sub,
    Int.add_mul,Int.sub_mul]
  omega
theorem jointLayer (f g h k : V → Int) :
    32*(G.score f g + G.score h k) ≤
    1470*(72*(sq G.L f + sq G.L h) + 9*(sq G.L g + sq G.L k)
          -112*dot G.L f h + 14*dot G.L g k) := by
  have a := G.young (fun x => f x+h x) (fun x => g x+k x)
  have b := G.young (fun x => 8*(f x-h x)) (fun x => g x-k x)
  rw [sqPlus,sqPlus] at a
  rw [G.scLeft,sqScale,sqMinus,sqMinus] at b
  have c := G.scBoth f g h k
  omega
theorem sameLayer (f g k : V → Int) :
    91*(G.score f g + G.score f k) ≤
    735*(169*sq G.L f + 49*(sq G.L g + sq G.L k + 2*dot G.L g k)) := by
  have a := G.young (fun x => 13*f x) (fun x => 7*(g x+k x))
  rw [G.scLeft,G.scRight,G.scAdd,sqScale,sqScale,sqPlus] at a
  omega
end Grid

-- Level sets of two projections. The layer-size and edge charging
-- identities are the interface with the selected union of components.
structure Load {K : Type} (l : List K) (G : Grid V) where
  X : K → V → Int
  Y : K → V → Int
  m : Int
  L : Int
  B : Int
  m0 : 0 ≤ m
  even : B % 2 = 0
  budget : B ≤ L
  first : sum l (fun k => sq G.L (X k)) = m
  second : sum l (fun k => sq G.L (Y k)) = m
  charge : 196*L ≤ sum l (fun k => G.score (X k) (Y k)) +
    3*sum l (fun k => sum G.L (X k) * sum G.L (Y k))
  sizes : sum l (fun k => sum G.L (X k) * sum G.L (Y k)) ≤ m*m
namespace Load
variable {K : Type} {l : List K} {G : Grid V} (U W : Load l G)
def mass := sum l (fun k => G.score (U.X k) (U.Y k))
def cross := sum l (fun k => sum G.L (U.X k) * sum G.L (U.Y k))
def overlap (x y : K → V → Int) := sum l (fun k => dot G.L (x k) (y k))
theorem low : 196*U.L - 3*(U.m*U.m) ≤ U.mass := by
  have a := U.charge; have b := U.sizes; unfold mass; omega
theorem energy : 196*U.L ≤ 1470*U.m + 3*U.cross := by
  have h := mono l _ _ (fun i _ => G.young (U.X i) (U.Y i))
  rw [scale,add,U.first,U.second] at h
  have a := U.charge; unfold cross;omega
theorem spectral : 196*U.B ≤ 1470*U.m + 3*(U.m*U.m) := by
  have e := U.energy
  unfold cross at e
  have := U.sizes; have := U.budget; omega
theorem joint : 32*(U.mass+W.mass) ≤
    1470*(81*(U.m+W.m) -112*overlap (l:=l) (G:=G) U.X W.X
      +14*overlap (l:=l) (G:=G) U.Y W.Y) := by
  have h := mono l _ _ (fun i _ => G.jointLayer (U.X i) (U.Y i) (W.X i) (W.Y i))
  simp only [scale,add,sub,U.first,U.second,W.first,W.second] at h
  unfold mass overlap;omega
theorem same (eq : U.X=W.X) : 91*(U.mass+W.mass) ≤
    735*(169*U.m + 49*(U.m+W.m+2*overlap (l:=l) (G:=G) U.Y W.Y)) := by
  have h := mono l _ _ (fun i _ => G.sameLayer (U.X i) (U.Y i) (W.Y i))
  simp only [scale,add,U.first,U.second,W.second] at h
  unfold mass overlap; rw [← eq];omega
theorem both280 (u : U.m=280) (w : W.m=280) (p : 3136 ≤ U.L) (q : 3136 ≤ W.L)
    (a : 270 ≤ overlap (l:=l) (G:=G) U.X W.X) :
    101 ≤ overlap (l:=l) (G:=G) U.Y W.Y := by
  have h := U.joint W;have x := U.low;have y := W.low
  rw [u] at x;rw [w] at y;omega
theorem same280 (u : U.m=280) (w : W.m=280) (p : 3136 ≤ U.L) (q : 3136 ≤ W.L)
    (a : U.X=W.X) : 196 ≤ overlap (l:=l) (G:=G) U.Y W.Y := by
  have h := U.same W a;have x := U.low;have y := W.low
  rw [u] at x;rw [w] at y;omega
end Load

def ev (d : Int) := d - d % 2
theorem oneSlot (x y t : Int) (a : x=0 ∨ x=1) (b : y=0 ∨ y=1) (p : 0 ≤ t) :
    52*(x*ev t) + 18*(2*t+y) ≤ (2*t+y)*(2*t+y) + 400*x + (80+y) := by
  have h : 0 ≤ (t-4)*(t-5) := by
    by_cases e : t ≤ 4
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have k : -1 ≤ (t-10)*(t-12) := by
    have d := zeroSq (t-11)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm t (11:Int),Int.mul_comm t (10:Int),
      Int.mul_comm t (12:Int)] at d ⊢
    omega
  have r := zeroSq (t-10)
  have j : t%2=0 → 0 ≤ (t-10)*(t-12) := by
    intro odd
    by_cases e : t ≤ 10
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have l := zeroSq (t-4)
  unfold ev
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_zero,
      Int.zero_mul,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm t (2:Int),
      Int.mul_comm t (4:Int),Int.mul_comm t (5:Int),Int.mul_comm t (10:Int),
      Int.mul_comm t (12:Int)] at * <;> omega

theorem rowTangent (l : List Int) (n : l.length=56) :
    9*sum l id ≤ sq l id + 1120 := by
  have h := mono l (fun t => 9*id t) (fun t => id t * id t + 20) (by
    intro t _
    have e : 0 ≤ (t-4)*(t-5) := by
      by_cases p : t ≤ 4
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm t (5:Int)] at e
    simp only [id_eq];omega)
  rw [scale,add,constSum,n] at h
  unfold sq; omega
-- Round to even at a projected cell. Extra incidences are charged
-- only if both the source and a target have repeated projections.
theorem evenSpill (t q b : Int) (pos : 0 ≤ q) (e : b%2=0) (le : b ≤ t+q) :
    b ≤ ev t + 2*q := by unfold ev;omega

namespace Grid
variable (G : Grid V)
def rounded (X t : V → Int) := sum G.L (fun x => X x * ev (t x))
theorem integral (X Y t : V → Int)
    (data : ∀ i ∈ G.L, (X i=0 ∨ X i=1) ∧ (Y i=0 ∨ Y i=1) ∧
      0 ≤ t i ∧ G.M Y i = 2*t i+Y i) :
    52*G.rounded X t ≤ 400*sum G.L X - 1844*sum G.L Y +
      4*(sum G.L Y * sum G.L Y) + 259840 := by
  have v := mono G.L (fun i => 52*(X i * ev (t i)) + 18*G.M Y i)
      (fun i => G.M Y i * G.M Y i + 400*X i + (80+Y i)) (by
        intro i hi;obtain ⟨a,b,c,d⟩ := data i hi
        dsimp only; rw [d];exact oneSlot _ _ _ a b c)
  rw [add,scale,scale,G.reg,add,add,scale,add,constSum,G.n] at v
  have eq : sq G.L Y = sum G.L Y := by
    unfold sq
    apply Int.le_antisymm
    · apply mono; intro i hi;rcases (data i hi).2.1 with h|h <;> rw [h] <;> decide
    · apply mono; intro i hi;rcases (data i hi).2.1 with h|h <;> rw [h] <;> decide
  have a := rowTangent _ (G.rn Y)
  have b := rowTangent _ (G.cn Y)
  rw [G.rs] at a; rw [G.cs] at b
  have c := G.moment Y;rw [eq] at c
  unfold rounded;unfold sq at c a b
  omega
end Grid

-- p and q count projection repetitions. cross is the sum of products
-- of corresponding level sizes, including the first level.
theorem few (m p q c : Int) (m0 : 0 ≤ m) (cap : m ≤ 272)
    (pos : 0 ≤ p ∧ 0 ≤ q)
    (h : 196*3136 ≤ 1470*m+3*c)
    (s : c ≤ (m-p)*m ∧ c ≤ (m-q)*m ∧ c ≤ (m-p)*(m-q)+p*q) :
    270 ≤ m ∧ p+q ≤ 8 := by
  have a : 270 ≤ m := by
    by_cases small : m ≤ 269
    · have x := Int.mul_le_mul_of_nonneg_right (show m-p ≤ 269 by omega) m0
      omega
    · omega
  have ps : p ≤ 8 := by
    by_cases e : p ≤ 8
    · exact e
    have z := Int.mul_le_mul_of_nonneg_right (show m-p ≤ 263 by omega) m0
    omega
  have qs : q ≤ 8 := by
    by_cases e : q ≤ 8
    · exact e
    have z := Int.mul_le_mul_of_nonneg_right (show m-q ≤ 263 by omega) m0
    omega
  have r := Int.mul_le_mul_of_nonneg_left qs pos.1
  have t := Int.mul_le_mul_of_nonneg_right ps pos.2
  have u := zeroSq (p-q)
  rw [diffSq] at u
  by_cases small : p+q ≤ 8
  · exact ⟨a,small⟩
  have f := Int.mul_le_mul_of_nonneg_right (show p+q ≤ 16 by omega) (show 0 ≤ p+q-9 by omega)
  simp only [Int.add_mul,Int.mul_sub,Int.mul_add,Int.mul_comm q p] at f
  have g := Int.mul_le_mul_of_nonneg_right (show 270 ≤ m by omega) pos.2
  rw [Int.mul_comm m q] at g
  have i := Int.mul_le_mul_of_nonneg_left a pos.1
  have j := Int.mul_le_mul_of_nonneg_right cap m0
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm m q] at s
  omega
theorem refine272 (m p q B : Int) (range : 270 ≤ m ∧ m ≤ 272)
    (pos : 0 ≤ p ∧ 0 ≤ q) (small : p+q ≤ 8)
    (x : 52*B ≤ 400*(m-p)-1844*(m-q)+4*((m-q)*(m-q))+259840+104*(p*q))
    (y : 52*B ≤ 400*(m-q)-1844*(m-p)+4*((m-p)*(m-p))+259840+104*(p*q)) :
    B < 3136 := by
  have a := Int.mul_le_mul_of_nonneg_right range.2 (show 0 ≤ m-270 by omega)
  have b := Int.mul_le_mul_of_nonneg_right range.1 pos.1
  have c := Int.mul_le_mul_of_nonneg_right range.1 pos.2
  have d := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ p+q by omega)
  have e := zeroSq (p-q);rw [diffSq] at e
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm p m, Int.mul_comm q m] at x y a
  simp only [Int.mul_add,Int.add_mul,Int.mul_comm q p] at d
  omega

namespace Load
variable {K : Type} {l : List K} {G : Grid V} (U : Load l G)
theorem threshold (cap : U.m ≤ 272)
    (p q : Int) (pos : 0 ≤ p ∧ 0 ≤ q)
    (X Y t u : V → Int)
    (a : ∀ i ∈ G.L, (X i=0 ∨ X i=1) ∧ (Y i=0 ∨ Y i=1) ∧
      0 ≤ t i ∧ G.M Y i = 2*t i+Y i ∧ 0 ≤ u i ∧ G.M X i = 2*u i+X i)
    (sx : sum G.L X = U.m-p) (sy : sum G.L Y = U.m-q)
    (levels : U.cross ≤ (U.m-p)*U.m ∧ U.cross ≤ (U.m-q)*U.m ∧
       U.cross ≤ (U.m-p)*(U.m-q)+p*q)
    (tx : U.B ≤ G.rounded X t + 2*(p*q))
    (ty : U.B ≤ G.rounded Y u + 2*(p*q)) :
    U.B ≤ 3134 := by
  have e := U.even;have b := U.budget
  by_cases h : U.B < 3136
  · omega
  have f := U.energy
  obtain ⟨r,s⟩ := few U.m p q U.cross U.m0 cap pos (by omega) levels
  have ix := G.integral X Y t (fun i hi => by
    obtain ⟨h1,h2,h3,h4,_⟩ := a i hi;exact ⟨h1,h2,h3,h4⟩)
  have iy := G.integral Y X u (fun i hi => by
    obtain ⟨h1,h2,_,_,h3,h4⟩ := a i hi;exact ⟨h2,h1,h3,h4⟩)
  rw [sx,sy] at ix iy
  have := refine272 U.m p q U.B ⟨r,cap⟩ pos s (by omega) (by omega)
  omega
end Load

-- At high occupancy the intersection X and Y costs 32 per cell.
theorem highSlot (x y t : Int) (a : x=0 ∨ x=1) (b : y=0 ∨ y=1) :
    60*(x*ev t) + 144*(2*t+y) + 32*(x*y) ≤
        (2*t+y)*(2*t+y) + 2384*x + (5184-y) := by
  have h : 0 ≤ (t-35)*(t-36) := by
    by_cases z : t ≤ 35
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have j : t%2=0 → 0 ≤ (t-42)*(t-44) := by
    intro e; by_cases z : t ≤ 42
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have k : 0 ≤ (t-43)*(t-44) := by
    by_cases z : t ≤ 43
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have v := zeroSq (t-43)
  have u := zeroSq (t-36)
  unfold ev
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_zero,
      Int.zero_mul,Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm t (2:Int),
      Int.mul_comm t (36:Int),Int.mul_comm t (43:Int),Int.mul_comm t (44:Int)] at * <;> omega
theorem rowHigh (l : List Int) (n : l.length=56) :
    83*sum l id ≤ sq l id + 96432 := by
  have h := mono l (fun t => 83*id t) (fun t => id t * id t + 1722) (by
    intro t _
    have e : 0 ≤ (t-41)*(t-42) := by
      by_cases p : t ≤ 41
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm t (42:Int)] at e
    simp only [id_eq];omega)
  rw [scale,add,constSum,n] at h
  unfold sq;omega
namespace Grid
variable (G : Grid V)
theorem highIntegral (X Y t : V → Int)
    (data : ∀ i ∈ G.L, (X i=0 ∨ X i=1) ∧ (Y i=0 ∨ Y i=1) ∧ G.M Y i = 2*t i+Y i) :
    60*G.rounded X t + 32*(sum G.L X+sum G.L Y-3136) ≤
      2384*sum G.L X - 16424*sum G.L Y + 4*(sum G.L Y * sum G.L Y) + 17028480 := by
  have v := mono G.L (fun i => 60*(X i * ev (t i)) + 144*G.M Y i + 32*(X i*Y i))
      (fun i => G.M Y i * G.M Y i + 2384*X i + (5184-Y i)) (by
        intro i hi;obtain ⟨a,b,d⟩ := data i hi
        dsimp only;rw [d];exact highSlot _ _ _ a b)
  rw [add,add,scale,scale,G.reg,scale,add,add,scale,sub,constSum,G.n] at v
  have eq : sq G.L Y = sum G.L Y := by
    unfold sq
    apply Int.le_antisymm
    · apply mono; intro i hi;rcases (data i hi).2.1 with h|h <;> rw [h] <;> decide
    · apply mono; intro i hi;rcases (data i hi).2.1 with h|h <;> rw [h] <;> decide
  have ov := mono G.L (fun i => X i+Y i-1) (fun i => X i*Y i) (by
    intro i hi;obtain ⟨a,b,_⟩ := data i hi;dsimp only
    rcases a with h|h <;> rcases b with k|k <;> rw [h,k] <;> decide)
  rw [sub,add,constSum,G.n] at ov
  have a := rowHigh _ (G.rn Y)
  have b := rowHigh _ (G.cn Y)
  rw [G.rs] at a; rw [G.cs] at b
  have c := G.moment Y;rw [eq] at c
  unfold rounded;unfold sq at c a b
  omega
end Grid

-- Common input to both thresholds, with the top two supports supplied.
structure Support {K : Type} {l : List K} {G : Grid V} (U : Load l G) where
  p : Int
  q : Int
  nonneg : 0 ≤ p ∧ 0 ≤ q
  X : V → Int
  Y : V → Int
  t : V → Int
  u : V → Int
  data : ∀ i ∈ G.L, (X i=0 ∨ X i=1) ∧ (Y i=0 ∨ Y i=1) ∧
      0 ≤ t i ∧ G.M Y i = 2*t i+Y i ∧ 0 ≤ u i ∧ G.M X i = 2*u i+X i
  sx : sum G.L X = U.m-p
  sy : sum G.L Y = U.m-q
  levels : U.cross ≤ (U.m-p)*U.m ∧ U.cross ≤ (U.m-q)*U.m ∧
       U.cross ≤ (U.m-p)*(U.m-q)+p*q
  tx : U.B ≤ G.rounded X t + 2*(p*q)
  ty : U.B ≤ G.rounded Y u + 2*(p*q)
  diag : 196*U.L+98*(2*U.m-p-q-3136) ≤ 1470*U.m+3*U.cross

theorem topRange (m B p q c : Int) (lo : 2339 ≤ m) (hi : m ≤ 2341)
    (pos : 0 ≤ p ∧ 0 ≤ q)
    (a : c ≤ (m-p)*m) (b : c ≤ (m-q)*m)
    (diag : 196*B+98*(2*m-p-q-3136) ≤ 1470*m+3*c)
    (r : 60*B + 32*(2*m-p-q-3136) ≤
      2384*(m-p)-16424*(m-q)+4*((m-q)*(m-q))+17028480+120*(p*q))
    (_s : 60*B + 32*(2*m-p-q-3136) ≤
      2384*(m-q)-16424*(m-p)+4*((m-p)*(m-p))+17028480+120*(p*q)) :
    2197*(B-1396) ≤ 99178*(m-144) := by
  have d := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ m-2339 by omega)
  have e := Int.mul_le_mul_of_nonneg_left lo pos.1
  have f := Int.mul_le_mul_of_nonneg_left lo pos.2
  simp only [Int.mul_sub,Int.sub_mul] at d a b
  by_cases z : 2197*(B-1396) ≤ 99178*(m-144)
  · exact z
  have ps : p ≤ 8 := by omega
  have qs : q ≤ 8 := by omega
  have j := Int.mul_le_mul_of_nonneg_right ps pos.1
  have k := Int.mul_le_mul_of_nonneg_right qs pos.2
  have t := Int.mul_le_mul_of_nonneg_left qs pos.1
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm m p,Int.mul_comm m q] at r _s
  omega

namespace Support
variable {K : Type} {l : List K} {G : Grid V} {U : Load l G} (S : Support U)
include S
theorem cap272 (n : U.m ≤ 272) : U.B ≤ 3134 :=
  U.threshold n S.p S.q S.nonneg S.X S.Y S.t S.u S.data S.sx S.sy S.levels S.tx S.ty
theorem line (n : U.m ≤ 2341) :
    2197*(U.B-1396) ≤ 99178*max (U.m-144) 0 := by
  have a := U.spectral
  have b := U.m0
  by_cases h : U.m ≤ 144
  · have c := Int.mul_self_le_mul_self b h
    have e := U.even;omega
  rw [show max (U.m-144) 0 = U.m-144 by omega]
  by_cases h1 : U.m ≤ 2300
  · have c := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ U.m-145 by omega)
    rw [Int.mul_sub,Int.mul_sub] at c;omega
  have r := S.diag; have q := U.budget; have hpos := S.nonneg
  have x := S.levels.1;have y := S.levels.2.1
  by_cases h2 : U.m ≤ 2338
  · have c := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ U.m-2300 by omega)
    have d := Int.mul_le_mul_of_nonneg_left (show 2300 ≤ U.m by omega) S.nonneg.1
    have e := Int.mul_le_mul_of_nonneg_left (show 2300 ≤ U.m by omega) S.nonneg.2
    simp only [Int.mul_sub,Int.sub_mul] at c x y
    omega
  have tx := S.tx;have ty := S.ty
  have ix := G.highIntegral S.X S.Y S.t (fun i hi => by
    obtain ⟨h1,h2,_,h4,_⟩ := S.data i hi;exact ⟨h1,h2,h4⟩)
  have iy := G.highIntegral S.Y S.X S.u (fun i hi => by
    obtain ⟨h1,h2,_,_,_,h4⟩ := S.data i hi;exact ⟨h2,h1,h4⟩)
  rw [S.sx,S.sy] at ix iy
  exact topRange U.m U.B S.p S.q U.cross (by omega) n S.nonneg x y (by omega)
    (by omega) (by omega)
end Support

-- A 55-position neighbourhood in an original grid has even total.
theorem evenList (l : List Int) : sum l ev % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons]; unfold ev at *;omega
theorem oddRow (l : List Int) (n : l.length=55) (paired : sum l id % 2 = 0) :
    sum l id ≤ sum l ev + 54 := by
  have a := mono l id (fun t => ev t + 1) (by
    intro t _;dsimp only [id,ev];omega)
  rw [add,constSum,n] at a
  have := evenList l;omega
def raw (l : List Int) := sum l id
def paid (l : List Int) := sum l ev
structure Original where
  slots : List (List Int)
  n : slots.length=3136
  paired : ∀ l ∈ slots, l.length=55 ∧ raw l % 2 = 0
  p : Int
  balance : sum slots raw + 4*p = 172480
def Original.b (g : Original) := sum g.slots paid
theorem originalBound (g : Original) : 3136 ≤ g.b + 4*g.p := by
  have h := mono g.slots raw (fun l => paid l + 54)
    (fun l hl => oddRow l (g.paired l hl).1 (g.paired l hl).2)
  rw [add,constSum,g.n] at h
  have := g.balance; unfold Original.b;omega

structure Dir where
  m : Int
  B : Int
  nonneg : 0 ≤ m
  cap : m ≤ 272 → B ≤ 3134
  line : m ≤ 2341 → 2197*(B-1396) ≤ 99178*max (m-144) 0

def asDir {K : Type} {l : List K} {G : Grid V} {U : Load l G} (S : Support U) : Dir :=
  ⟨U.m,U.B,U.m0,S.cap272,S.line⟩
def Dir.spill (v : Dir) := max (v.m-144) 0
structure Star where
  old : List Original
  fresh : List Dir
  through : Int
  nn : 0 ≤ through
  deg : old.length = 57
  deg' : fresh.length = 57
  internal : sum old Original.p = 3*through
  regroup : sum old Original.b = sum fresh Dir.B

theorem nonnegative (l : List V) (f : V → Int) (pos : ∀ x, 0 ≤ f x) : 0 ≤ sum l f := by
  have h := mono l (fun _ => 0) f (fun x _ => pos x)
  rw [constSum,Int.mul_zero] at h;exact h
theorem singleTerm (l : List V) (f : V → Int) (pos : ∀ x, 0 ≤ f x)
    {x : V} (hx : x ∈ l) : f x ≤ sum l f := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cons]
    rcases List.mem_cons.mp hx with e|h
    · rw [e];have := nonnegative l f pos;omega
    · have := ih h;have := pos a;omega
namespace Star
variable (z : Star)
def W := sum z.fresh Dir.spill
theorem demand : 178752 ≤ sum z.fresh Dir.B + 12*z.through := by
  have v := mono z.old (fun _ => 3136) (fun e => e.b + 4*e.p)
    (fun e _ => originalBound e)
  rw [constSum,z.deg,add,scale,z.internal,z.regroup] at v
  omega
theorem small (w : z.W ≤ 2197) :
    2197*99180 ≤ 12*2197*z.through + 99178*z.W := by
  have h := mono z.fresh (fun d => 2197*(d.B-1396)) (fun d => 99178*d.spill) (by
    intro d hd
    have e := singleTerm z.fresh Dir.spill (fun x => by unfold Dir.spill;omega) hd
    change d.spill ≤ z.W at e;unfold Dir.spill at e
    exact d.line (by omega))
  rw [scale,sub,constSum,z.deg',scale] at h
  have := z.demand; unfold W;omega
theorem spread : 2198 ≤ z.through + z.W := by
  have a := z.nn
  by_cases h : z.W ≤ 2197
  · have := z.small h; omega
  · omega
theorem linear : 2197*99180 ≤ 12*2197*z.through + 99180*z.W := by
  have a := z.nn
  by_cases h : z.W ≤ 2197
  · have b := z.small h;have c : 0 ≤ z.W := nonnegative _ _ (fun x => by
      unfold Dir.spill;omega)
    omega
  · omega
theorem oneBig (h : z.through = 0) : ∃ d ∈ z.fresh, 273 ≤ d.m := by
  apply Classical.byContradiction;intro no
  have a := mono z.fresh Dir.B (fun _ => 3134) (by
    intro d hd; apply d.cap
    have e : ¬273 ≤ d.m := fun p => no ⟨d,hd,p⟩
    omega)
  rw [constSum,z.deg'] at a;have := z.demand;omega
theorem allSmall (h : ∀ d ∈ z.fresh, d.m ≤ 272) : 10 ≤ z.through := by
  have a := mono z.fresh Dir.B (fun _ => 3134) (fun d hd => d.cap (h d hd))
  rw [constSum,z.deg'] at a;have := z.demand;omega
theorem components (h : ∀ d ∈ z.fresh, 196*d.B ≤ 2286*d.m) :
    196*178752 ≤ 2352*z.through + 2286*(z.W+8208) := by
  have a := mono z.fresh (fun d => 196*d.B) (fun d => 2286*(d.spill+144)) (by
    intro d hd; dsimp only; have := h d hd;unfold Dir.spill;omega)
  rw [scale,scale,add,constSum,z.deg'] at a
  have := z.demand;unfold W;omega
end Star
theorem componentCap (l : List Dir) (h : ∀ d ∈ l, 196*d.B ≤ 1470*d.m + 3*(d.m*d.m))
    (small : ∀ d ∈ l, d.m ≤ 272) : 196*sum l Dir.B ≤ 2286*sum l Dir.m := by
  have a := mono l (fun d => 196*d.B) (fun d => 2286*d.m) (by
    intro d hd;have b := Int.mul_le_mul_of_nonneg_right (small d hd) d.nonneg
    have := h d hd;dsimp only;omega)
  rw [scale,scale] at a;exact a

theorem global (l : List Star) (P : Int) (n : l.length=3250)
    (incidence : sum l Star.through = 10*P) :
    7143500 ≤ 10*P+sum l Star.W ∧
    708169995000 ≤ 263640*P + 99180*sum l Star.W := by
  have a := mono l (fun _ => 2198) (fun z => z.through+z.W) (fun z _ => z.spread)
  have b := mono l (fun _ => 2197*99180) (fun z => 12*2197*z.through+99180*z.W)
    (fun z _ => z.linear)
  rw [constSum,n,add,incidence] at a
  rw [constSum,n,add,scale,scale,incidence] at b
  omega
theorem consequences (P W : Int) (a : 7143500 ≤ 10*P+W)
    (b : 708169995000 ≤ 263640*P + 99180*W) :
    (W ≤ 7143499 → 1 ≤ P) ∧ (W ≤ 55249 → 2665341 ≤ P) ∧
    (W = 0 → 2686125 ≤ P) := by omega
theorem boundedComponents (l : List Star) (P : Int) (n : l.length=3250)
    (incidence : sum l Star.through = 10*P)
    (rule : ∀ z ∈ l, ∀ d ∈ z.fresh, 196*d.B ≤ 2286*d.m) (zero : P = 0) :
    23136750 ≤ sum l Star.W := by
  have a := mono l (fun z => 7119) (fun z => z.W + 2*z.through) (by
    intro z hz;dsimp only;have h := z.components (rule z hz);have := z.nn;omega)
  rw [constSum,n,add,scale,incidence,zero] at a
  omega

-- Local charging lemmas for the graph-to-array interfaces.
theorem transposeSum {K : Type} (l : List V) (r : List K) (h : V → K → Int) :
    sum l (fun x => sum r (h x)) = sum r (fun y => sum l (fun x => h x y)) := by
  induction l with
  | nil => change 0 = sum r (fun _ => 0);rw [constSum,Int.mul_zero]
  | cons a l ih => simp only [cons,ih,add]

def layer (u : Nat) (k : Nat) : Int := if k < u then 1 else 0
theorem layerMin (u v n : Nat) (a : u ≤ n) (b : v ≤ n) :
    sum (List.range n) (fun i => layer u i * layer v i) = (min u v : Nat) := by
  induction n generalizing u v with
  | zero => simp [show u=0 by omega, show v=0 by omega,sum]
  | succ n ih =>
    have part : ∀ f : Nat → Int,
        sum (List.range (n+1)) f = sum (List.range n) f + f n := by
      intro f; simp [sum,List.range_succ]
      induction List.map f (List.range n) with
      | nil => simp
      | cons a l ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]
    rw [part]
    have eq : sum (List.range n) (fun i => layer u i * layer v i) =
        sum (List.range n) (fun i => layer (min u n) i * layer (min v n) i) := by
      have h : ∀ i ∈ List.range n, layer u i * layer v i =
          layer (min u n) i * layer (min v n) i := by
        intro i hi; have := List.mem_range.mp hi
        unfold layer; simp only [Nat.lt_min, this, and_true]
      exact Int.le_antisymm (mono _ _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))
        (mono _ _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))
    rw [eq,ih _ _ (by omega) (by omega)]
    unfold layer;split <;> split <;> simp only [Int.one_mul,Int.zero_mul] <;> omega

theorem congestion (u v n : Nat) (e h : Int) (a : u ≤ n) (b : v ≤ n)
    (cap : e ≤ u ∧ e ≤ v) (binary : h=0 ∨ h=1) (absent : h=0 → e=0) :
    e ≤ sum (List.range n) (fun i => h*(layer u i * layer v i)) := by
  rw [scale,layerMin u v n a b]
  rcases binary with c|c
  · rw [absent c,c,Int.zero_mul];exact Int.le_refl _
  · rw [c,Int.one_mul];omega

-- A projected source with p surplus flags has at most p*q
-- incidences above its first use of each neighbour.
theorem spillCell (t b p q : Int) (np : 0 ≤ p) (nq : 0 ≤ q)
    (par : b%2=0) (simple : p=0 → b ≤ t) (all : b ≤ t+q) :
    b ≤ ev t + 2*(p*q) := by
  by_cases h : p=0
  · have := evenSpill t 0 b (by omega) par (by have := simple h;omega)
    rw [h,Int.zero_mul];omega
  have e := evenSpill t q b nq par all
  have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) nq
  omega

theorem spillTotal (l : List V) (t b p : V → Int) (q : Int) (nq : 0 ≤ q)
    (data : ∀ i ∈ l, 0 ≤ p i ∧ b i % 2 = 0 ∧ (p i=0 → b i ≤ t i) ∧ b i ≤ t i+q) :
    sum l b ≤ sum l (fun i => ev (t i)) + 2*(sum l p*q) := by
  have h := mono l b (fun i => ev (t i) + 2*(q*p i)) (by
    intro i hi;obtain ⟨a,c,d,e⟩ := data i hi
    dsimp only;rw [Int.mul_comm q (p i)]
    exact spillCell _ _ _ _ a nq c d e)
  rw [add,scale,scale,Int.mul_comm q (sum l p)] at h
  exact h

theorem layersProduct (l : List V) (a b : V → Int)
    (ap : ∀ i ∈ l, 0 ≤ a i) (bp : ∀ i, 0 ≤ b i) :
    sum l (fun i => a i*b i) ≤ sum l a * sum l b := by
  have h := mono l (fun i => a i*b i) (fun i => sum l b * a i) (by
    intro i hi;dsimp only
    rw [Int.mul_comm (a i) (b i)]
    exact Int.mul_le_mul_of_nonneg_right (singleTerm _ _ bp hi) (ap i hi))
  rw [scale,Int.mul_comm (sum l b)] at h;exact h

namespace Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
def h : List Nat := [0, 36, 8, 13, 50, 12, 52, 39, 9, 15, 23, 25, 1, 34, 26, 53, 21, 27, 18, 32, 2, 7, 37, 10, 16, 42, 11, 51, 28, 5, 45, 14, 40, 46, 19, 49, 54, 24, 38, 29, 35, 3, 30, 22, 55, 31, 33, 41, 47, 17, 4, 44, 6, 43, 48, 20]
def inv : List Nat := [0, 12, 20, 41, 50, 29, 52, 21, 2, 8, 23, 26, 5, 3, 31, 9, 24, 49, 18, 34, 55, 16, 43, 10, 37, 11, 14, 17, 28, 39, 42, 45, 19, 46, 13, 40, 1, 22, 38, 7, 32, 47, 25, 53, 51, 30, 33, 48, 54, 35, 4, 27, 6, 15, 36, 44]
def at56 (f : List Nat) (i : Nat) := f[i%56]?.getD 0
def laws (f g : List Nat) := (List.range 56).all fun i =>
  at56 g (at56 f i) == i && (at56 f i + at56 f (56-i)) % 56 == 0
def clean (f : List Nat) := (List.range 56).all fun i =>
  (List.range 56).all fun j => i==0 || j==0 || (i+j)%56==0 ||
    (at56 f i + at56 f j)%56 != at56 f (i+j)
def increments (f g : List Nat) (r : Nat) :=
  (List.range 56).filterMap fun j =>
    let t := (2*at56 f j)%56
    if t != 0 && (j+56-at56 g t)%56==r then some (t,j) else none
theorem inverseOdd : laws h inv = true ∧ laws inv h = true := by decide
theorem noTriangle : clean h = true := by decide
theorem east : increments h inv 8 = [(48,6),(12,13),(52,14),(54,44)] := by decide
theorem north : increments inv h 23 = [(40,2),(26,34),(10,46),(14,49)] := by decide
theorem spansEast (x a : Int) :
    ∃ i j k : Int, (20*i+4*j+6*k-2*x)%56 = 0 ∧ (7*i+8*j+38*k-a)%56 = 0 := by
  exact ⟨6*x-5*a,-3*x,x-2*a,by omega,by omega⟩
theorem spansNorth (x a : Int) :
    ∃ i j k : Int, (42*i+26*j+30*k-2*x)%56 = 0 ∧ (32*i+44*j+47*k-a)%56 = 0 := by
  exact ⟨-3*x-5*a,-8*x,7*a,by omega,by omega⟩
end Model
end S859

#print axioms S859.zeroSq
#print axioms S859.cons
#print axioms S859.add
#print axioms S859.sub
#print axioms S859.scale
#print axioms S859.constSum
#print axioms S859.mono
#print axioms S859.diffSq
#print axioms S859.cauchy
#print axioms S859.Grid.residual
#print axioms S859.Grid.young
#print axioms S859.sqScale
#print axioms S859.sqPlus
#print axioms S859.sqMinus
#print axioms S859.Grid.scLeft
#print axioms S859.Grid.scRight
#print axioms S859.Grid.scAdd
#print axioms S859.Grid.scBoth
#print axioms S859.Grid.jointLayer
#print axioms S859.Grid.sameLayer
#print axioms S859.Load.low
#print axioms S859.Load.energy
#print axioms S859.Load.spectral
#print axioms S859.Load.joint
#print axioms S859.Load.same
#print axioms S859.Load.both280
#print axioms S859.Load.same280
#print axioms S859.oneSlot
#print axioms S859.rowTangent
#print axioms S859.evenSpill
#print axioms S859.Grid.integral
#print axioms S859.few
#print axioms S859.refine272
#print axioms S859.Load.threshold
#print axioms S859.highSlot
#print axioms S859.rowHigh
#print axioms S859.Grid.highIntegral
#print axioms S859.topRange
#print axioms S859.Support.cap272
#print axioms S859.Support.line
#print axioms S859.evenList
#print axioms S859.oddRow
#print axioms S859.originalBound
#print axioms S859.nonnegative
#print axioms S859.singleTerm
#print axioms S859.Star.demand
#print axioms S859.Star.small
#print axioms S859.Star.spread
#print axioms S859.Star.linear
#print axioms S859.Star.oneBig
#print axioms S859.Star.allSmall
#print axioms S859.Star.components
#print axioms S859.componentCap
#print axioms S859.global
#print axioms S859.consequences
#print axioms S859.boundedComponents
#print axioms S859.transposeSum
#print axioms S859.layerMin
#print axioms S859.congestion
#print axioms S859.spillCell
#print axioms S859.spillTotal
#print axioms S859.layersProduct
#print axioms S859.Model.inverseOdd
#print axioms S859.Model.noTriangle
#print axioms S859.Model.east
#print axioms S859.Model.north
#print axioms S859.Model.spansEast
#print axioms S859.Model.spansNorth
