import Std
/- Study 860. Paired slots and weighted grid estimates. Sections on basic sums and Grid.young adapted from Study 859.
   Inputs for the grid, routing and incidence counts are listed in README.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace S860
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

-- Two choices of weights. L is a weighted degree sum, u a charge in hundredths.
structure Light where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m (m+h) (m+3*h) L
  pay : u ≤ 100*L-1400*h
  even : u % 200 = 0

structure Heavy where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m h h L
  ceiling : L ≤ 54*h

def Heavy.pay (v : Heavy) (r : Int) :=
  v.u ≤ 1400*(v.m-v.h)+(125-10*r)*v.L

theorem extremes (m h s u : Int) (lo : 0 ≤ h) (hi : h ≤ m)
    (p : u ≤ s*h) : u ≤ 0 ∨ u ≤ s*m := by
  by_cases a : 0 ≤ s
  · exact Or.inr (Int.le_trans p (Int.mul_le_mul_of_nonneg_left hi a))
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) lo
    omega

-- Endpoint bounds in h, with all scales left integral.
theorem lightEnds (v : Light) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    196*(a*b)*v.u ≤ 73500*(b*b+a*a)*v.m + 300*(a*b)*(v.m*v.m) ∨
    196*(a*b)*v.u ≤ (73500*(4*b*b+a*a)-274400*(a*b))*v.m + 600*(a*b)*(v.m*v.m) := by
  have w := v.spec a b ha hb
  have k := Int.mul_le_mul_of_nonneg_left v.pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := 73500*(b*b+a*a)*v.m + 300*(a*b)*(v.m*v.m)
  let C := 220500*(b*b) - 274400*(a*b) + 300*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm b (3:Int),Int.mul_left_comm a (3:Int),
      Int.mul_left_comm a (100:Int),Int.mul_left_comm b (100:Int),
      Int.mul_left_comm a (1400:Int), Int.mul_left_comm b (1400:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega
theorem heavyEnds (v : Heavy) (r a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ 125-10*r) (pay : v.pay r) :
    196*(a*b)*v.u ≤ (274400*(a*b)+(125-10*r)*735*(a*a))*v.m ∨
    196*(a*b)*v.u ≤ (125-10*r)*(735*(b*b+a*a)*v.m+3*(a*b)*(v.m*v.m)) := by
  let c := 125-10*r
  have w := Int.mul_le_mul_of_nonneg_left (v.spec a b ha hb) (show 0 ≤ c from hr)
  change v.u ≤ 1400*(v.m-v.h)+c*v.L at pay
  have k := Int.mul_le_mul_of_nonneg_left pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := (274400*(a*b)+c*735*(a*a))*v.m
  let C := c*735*(b*b) - 274400*(a*b) + c*3*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm c (735:Int),Int.mul_left_comm c (196:Int),Int.mul_left_comm c (3:Int),
      Int.mul_left_comm a c,Int.mul_left_comm b c,
      Int.mul_left_comm a (1400:Int),Int.mul_left_comm b (1400:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  change 196*(a*b)*v.u ≤ A ∨ _ ≤ c*_
  unfold A
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega

theorem lightSmall (v : Light) (n : v.m ≤ 400) :
    v.u ≤ 139600 + 1700*max (v.m-144) 0 ∧ 10*v.u ≤ 14300*v.m := by
  have pos := v.bounds
  by_cases a : v.m ≤ 144
  · have e := lightEnds v 1 1 (by decide) (by decide)
    have h := upperChord v.m 0 144 (by omega) a
    have f := v.even;omega
  by_cases b : v.m ≤ 200
  · have e := lightEnds v 1 1 (by decide) (by decide)
    have h := upperChord v.m 145 200 (by omega) b
    omega
  have e := lightEnds v 3 2 (by decide) (by decide)
  have h := upperChord v.m 200 400 (by omega) n
  omega
theorem lightMain (v : Light) (n : v.m ≤ 729) :
    v.u ≤ 139600 + 2700*max (v.m-144) 0 ∧ 2*v.u ≤ 4700*v.m := by
  by_cases a : v.m ≤ 400
  · have := lightSmall v a;have := v.bounds;omega
  have e := lightEnds v 2 1 (by decide) (by decide)
  have h := upperChord v.m 400 729 (by omega) n
  omega
theorem medium (v : Heavy) (n : 730 ≤ v.m ∧ v.m ≤ 1223) (p : v.pay 5) :
    v.u + 23072*25 ≤ 2700*v.m-249200 := by
  by_cases a : v.m ≤ 900
  · have e := heavyEnds v 5 1 2 (by decide) (by decide) (by decide) p
    have h := upperChord v.m 730 900 n.1 a
    omega
  have e := heavyEnds v 5 1 1 (by decide) (by decide) (by decide) p
  have h := upperChord v.m 900 1223 (by omega) n.2
  omega
theorem large (v : Heavy) (n : 1224 ≤ v.m ∧ v.m ≤ 1724) (p : v.pay 7) :
    v.u + 23072*49 ≤ 2700*v.m-249200 := by
  have e := heavyEnds v 7 3 4 (by decide) (by decide) (by decide) p
  have h := upperChord v.m 1224 1724 n.1 n.2
  omega
theorem giant (v : Heavy) (n : 1725 ≤ v.m) (p : v.pay 9) :
    v.u + 23072*81 ≤ 2700*v.m-249200 := by
  by_cases a : v.m ≤ 2615
  · have e := heavyEnds v 9 1 2 (by decide) (by decide) (by decide) p
    have h := upperChord v.m 1725 2615 n a
    omega
  unfold Heavy.pay at p;have := v.ceiling; have := v.bounds; omega

-- Summing the certificates over components in a chart.
structure Part where
  m : Int
  u : Int
  r : Int
  nonneg : 0 ≤ m
  cases' : (r=0 ∧ m≤729 ∧ 2*u ≤ 4700*m) ∨
    (730 ≤ m ∧ u + 23072*(r*r) ≤ 2700*m-249200)

theorem combine (l : List V) (f g : V → Int) (a b c : Int) (positive : ∀ x, 0 ≤ f x)
    (valid : ∀ x, g x ≤ a*f x - min (b*f x) c) (bn : 0 ≤ b) (cn : 0 ≤ c) :
    0 ≤ sum l f ∧ sum l g ≤ a*sum l f - min (b*sum l f) c := by
  induction l with
  | nil => simp [sum];omega
  | cons x l ih =>
    rw [cons,cons,Int.mul_add,Int.mul_add]
    have p := positive x
    have u := Int.mul_nonneg bn p;have v := Int.mul_nonneg bn ih.1
    have := valid x;omega

theorem chart27 (l : List Part) (k : Int) (cost : k ≤ sum l (fun v => v.r*v.r))
    (tiny : sum l Part.m ≤ 729 → sum l Part.u ≤ 139600+2700*max (sum l Part.m-144) 0)
    (tinyK : sum l Part.m ≤ 729 → k=0) :
    sum l Part.u + 23072*k ≤ 139600+2700*max (sum l Part.m-144) 0 := by
  by_cases a : sum l Part.m ≤ 729
  · have := tiny a;rw [tinyK a]; omega
  have h := combine l Part.m (fun v => v.u+23072*(v.r*v.r)) 2700 350 249200
    Part.nonneg (by
      intro v;dsimp only;rcases v.cases' with b|b
      · rw [b.1];omega
      · omega) (by decide) (by decide)
  rw [add,scale] at h
  omega

-- Threshold at 400, with full transfer. Charges still in hundredths.
theorem chart17 (l : List V) (m u : V → Int) (pos : ∀ i, 0 ≤ m i)
    (piece : ∀ i, (m i ≤ 400 ∧ 10*u i ≤ 14300*m i) ∨ (401 ≤ m i ∧ u i ≤ 1400*m i))
    (tiny : sum l m ≤ 400 → sum l u ≤ 139600+1700*max (sum l m-144) 0) :
    sum l u ≤ 139600+1700*max (sum l m-144) 0 := by
  by_cases a : sum l m ≤ 400
  · exact tiny a
  have h := mono l u (fun i => 1430*m i) (by
    intro i hi;dsimp only;have := piece i;have := pos i;omega)
  rw [scale] at h;omega

def b (d : Int) := d - d%2
def tip (d : Int) := max (b d - 14) 0
def ClassR (r : Int) := r=0 ∨ r=5 ∨ r=7 ∨ r=9
def fee (r d : Int) :=
  if r=0 then 100*(b d + tip d)
  else 100*b d - min (100*tip d) ((10*r-25)*b d)
theorem feeSmall (d : Int) :
    fee 0 d ≤ 100*((if 14 < b d then 2 else 1)*d) -
      1400*(if 14 < b d then 1 else 0) ∧ fee 0 d % 200=0 := by
  by_cases h : 14 < b d
  · simp [fee,tip,h]; unfold b at *;omega
  · simp [fee,tip,h]; unfold b at *;omega
theorem feeLarge (d r : Int) (hr : r=5 ∨ r=7 ∨ r=9) (pos : 0 ≤ d) :
    fee r d ≤ (if 1400 < (125-10*r)*d then (125-10*r)*d else 1400) := by
  unfold fee tip b
  rcases hr with rfl|rfl|rfl <;> split <;> split <;> omega

theorem chargePair (d r s : Int) (p : 0 ≤ d) (a : ClassR r) (c : ClassR s) :
    (200-2*(r*s))*b d ≤ fee r d + fee s d := by
  unfold ClassR at a c
  rcases a with rfl|rfl|rfl|rfl <;> rcases c with rfl|rfl|rfl|rfl <;>
    simp [fee,tip,b] <;> omega

theorem startCharge (l : List V) (d r s : V → Int) (x y w : Int)
    (valid : ∀ i ∈ l, 0 ≤ d i ∧ ClassR (r i) ∧ ClassR (s i) ∧ r i ≤ x ∧ s i ≤ y)
    (cx : ClassR x) (cy : ClassR y) (take : w ≤ sum l (fun i => b (d i))) :
    200*w ≤ sum l (fun i => fee (r i) (d i) + fee (s i) (d i)) + 2*(w*(x*y)) := by
  have h := mono l (fun i => (200-2*(x*y))*b (d i))
    (fun i => fee (r i) (d i) + fee (s i) (d i)) (by
      intro i hi;dsimp only
      obtain ⟨p,a,c,hx,hy⟩ := valid i hi
      have k := chargePair _ _ _ p a c
      have t := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ s i by unfold ClassR at c; omega)
      have u := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ x by unfold ClassR at cx;omega)
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega)
        (show 0 ≤ b (d i) by unfold b;omega)) k)
  rw [scale] at h
  have e : 0 ≤ 200-2*(x*y) := by
    rcases cx with rfl|rfl|rfl|rfl <;> rcases cy with rfl|rfl|rfl|rfl <;> decide
  have g := Int.le_trans (Int.mul_le_mul_of_nonneg_left take e) h
  rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm (x*y) w] at g
  omega

theorem capBlock (l : List Int) (p : sum l id ≤ 55) :
    sum l b ≤ 54 := by
  have e : sum l b % 2 = 0 := by
    clear p;induction l with
    | nil => rfl
    | cons a l ih =>
      rw [cons];unfold b at *;omega
  have h := mono l b id (by intro t _;unfold b;dsimp only [id];omega)
  omega

-- c is the product of the two chart marks. The weight w is the part
-- of the block retained after cutting the old demand at 3136.
theorem twoSquares (l : List V) (w c : V → Int) (a e : Int) :
    2*(a*e)*dot l w c ≤ a*a*sq l w + e*e*sq l c := by
  have p : ∀ x y : Int, 2*(a*e)*(x*y) ≤ a*a*(x*x)+e*e*(y*y) := by
    intro x y;have t := zeroSq (a*x-e*y)
    rw [diffSq] at t
    rw [show a*x*(a*x)=a*a*(x*x) by ac_rfl,show e*y*(e*y)=e*e*(y*y) by ac_rfl,
      show a*x*(e*y)=a*e*(x*y) by ac_rfl] at t
    rw [Int.mul_assoc 2];omega
  have h := mono l _ _ (fun i _ => p (w i) (c i))
  rw [scale,add,scale,scale] at h;exact h

theorem oldEdgeLoss (l : List V) (w c : V → Int) (A B : Int)
    (nn : 0 ≤ A ∧ 0 ≤ B) (mass : sum l w ≤ 3136)
    (cap : ∀ i ∈ l, 0 ≤ w i ∧ w i ≤ 54) (rect : sq l c = A*B) :
    2*dot l w c ≤ 412*(A+B) := by
  have h := mono l (fun i => w i*w i) (fun i => 54*w i) (by
    intro i hi;exact Int.mul_le_mul_of_nonneg_right (cap i hi).2 (cap i hi).1)
  rw [scale] at h
  have f : sq l w ≤ 169344 := by unfold sq;omega
  have a := zeroSq (A-B);rw [diffSq] at a
  by_cases e : 0 < A+B
  · have d := twoSquares l w c (A+B) 824
    rw [rect,Int.mul_assoc 2,Int.mul_assoc (A+B) 824] at d
    have q := Int.mul_le_mul_of_nonneg_left f (zeroSq (A+B))
    have v := Int.le_trans d (Int.add_le_add q (Int.le_refl _))
    rw [show 2*((A+B)*(824*dot l w c))=(A+B)*(824*(2*dot l w c)) by ac_rfl,
        Int.mul_comm ((A+B)*(A+B)) (169344:Int)] at v
    have g : 4*(A*B) ≤ (A+B)*(A+B) := by
      rw [Int.add_mul, Int.mul_add,Int.mul_add,Int.mul_comm B A];omega
    have r := zeroSq (A+B)
    apply Classical.byContradiction;intro ne
    have u := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge ne) e
    rw [Int.mul_left_comm (A+B) (412:Int)] at u
    rw [Int.mul_left_comm (A+B) (824:Int)] at v
    omega
  · have z := twoSquares l w c 1 169345
    rw [rect,show A=0 by omega,Int.zero_mul] at z;omega

-- Actual charges of the two transposed readings, aggregated by the
-- 3136 starts. A and B sum the squares of the marks on the two sides.
structure Edge (V : Type) where
  cells : List V
  weight : V → Int
  product : V → Int
  received : V → Int
  A : Int
  B : Int
  p : Int
  paid : Int
  coincidence : Int
  nonneg : 0 ≤ A ∧ 0 ≤ B
  mass : sum cells weight ≤ 3136
  demand : 3136 ≤ sum cells weight + 4*p
  cap : ∀ i ∈ cells, 0 ≤ weight i ∧ weight i ≤ 54
  rect : sq cells product = A*B
  bound : ∀ i ∈ cells, 200*weight i ≤ received i + 2*(weight i*product i)
  alt : 627200 ≤ paid + 800*p + 8000*coincidence

def Edge.base (e : Edge (V:=V)) := sum e.cells e.received
def Edge.marks (e : Edge (V:=V)) := e.A+e.B
theorem edgeBound (e : Edge (V:=V)) :
    627200 ≤ e.base + 800*e.p + 412*e.marks := by
  have h := oldEdgeLoss e.cells e.weight e.product e.A e.B e.nonneg e.mass e.cap e.rect
  have r := mono e.cells (fun i => 200*e.weight i)
    (fun i => e.received i + 2*(e.weight i*e.product i)) e.bound
  rw [scale,add,scale] at r
  have a := e.demand; unfold Edge.base Edge.marks; unfold dot at h;omega

def altFee (d : Int) (big : Bool) := if big then b d - tip d else b d + tip d
def double (d : Int) (x y : Bool) := if x && y then tip d else 0
theorem pairedAlt (d : Int) (x y : Bool) :
    2*b d ≤ altFee d x+altFee d y+2*double d x y := by
  cases x <;> cases y <;> simp [altFee,double,tip] <;> omega
theorem countDouble (l : List V) (d : V → Int) (x y : V → Bool)
    (nn : ∀ i ∈ l, 0 ≤ d i) (cap : sum l (fun i => b (d i)) ≤ 54)
    (j : Int) (pos : 0 ≤ j)
    (witness : ∀ i ∈ l, x i = true → y i = true → 16 ≤ d i → 1 ≤ j) :
    sum l (fun i => double (d i) (x i) (y i)) ≤ 40*j := by
  have p : ∀ i ∈ l, 0 ≤ b (d i) := by intro i hi;have := nn i hi;unfold b;omega
  have a : ∀ i ∈ l, double (d i) (x i) (y i) ≤ b (d i) := by
    intro i hi;have := p i hi;unfold double tip;split <;> omega
  by_cases h : ∃ i ∈ l, 0 < double (d i) (x i) (y i)
  · obtain ⟨i,hi,v⟩ := h
    have z := witness i hi
    have t : 1 ≤ j ∧ double (d i) (x i) (y i) + 14 ≤ b (d i) := by
      unfold double tip b at v ⊢
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at v z ⊢ <;> omega
    have r : ∀ (l : List V), i ∈ l → (∀ k ∈ l, double (d k) (x k) (y k) ≤ b (d k)) →
        sum l (fun k => double (d k) (x k) (y k)) + 14 ≤ sum l (fun k => b (d k)) := by
      intro L;induction L with
      | nil => intro e; contradiction
      | cons u L ih =>
        intro e q
        have sub := fun k (hk : k ∈ L) => q k (List.mem_cons_of_mem _ hk)
        rw [cons,cons]
        rcases List.mem_cons.mp e with rfl|h'
        · have m := mono L (fun k => double (d k) (x k) (y k)) (fun k => b (d k)) sub
          omega
        · have m := ih h' sub;have g := q u List.mem_cons_self;omega
    have := r l hi a;omega
  · have t := mono l (fun i => double (d i) (x i) (y i)) (fun _ => 0)
       (fun i hi => Int.le_of_not_gt (fun v => h ⟨i,hi,v⟩))
    rw [constSum,Int.mul_zero] at t;omega

structure Chart where
  u : Int
  alt : Int
  spill : Int
  mark2 : Int
  main : u + 23072*mark2 ≤ 139600+2700*spill
  second : alt ≤ 139600+1700*spill

theorem globalBounds (edges : List (Edge (V:=V))) (charts : List Chart)
    (ne : edges.length=92625) (nc : charts.length=185250)
    (P : Int) (copies : sum edges Edge.p = 15*P)
    (transfer : sum edges Edge.base = sum charts Chart.u)
    (marks : sum edges Edge.marks = 56*sum charts Chart.mark2)
    (alt : sum edges Edge.paid = sum charts Chart.alt) :
    322335000 ≤ 120*P + 27*sum charts Chart.spill ∧
    322335000 ≤ 120*P + 17*sum charts Chart.spill + 80*sum edges Edge.coincidence := by
  have h := mono edges (fun _ => 627200) (fun e => e.base + 800*e.p + 412*e.marks)
    (fun e _ => edgeBound e)
  have t := mono edges (fun _ => 627200) (fun e => e.paid + 800*e.p + 8000*e.coincidence)
    (fun e _ => e.alt)
  have r := mono charts (fun c => c.u + 23072*c.mark2)
    (fun c => 139600+2700*c.spill) (fun c _ => c.main)
  have s := mono charts Chart.alt (fun c => 139600+1700*c.spill) (fun c _ => c.second)
  rw [constSum,ne,add,add,scale,scale,transfer,marks,copies] at h
  rw [constSum,ne,add,add,scale,scale,alt,copies] at t
  rw [add,scale,add,constSum,nc,scale] at r
  rw [add,constSum,nc,scale] at s
  omega
theorem consequences (P W J : Int) (p : 322335000 ≤ 120*P+27*W)
    (q : 322335000 ≤ 120*P+17*W+80*J) :
    (P=0 → 11938334 ≤ W) ∧ (W≤11938333 → 1≤P) ∧ (W≤7143499 → 1078838≤P) ∧
    (P=0 → J=0 → 18960883≤W) ∧ (P=0 → W≤12000000 → 1479188≤J) := by omega

-- A leaf of a retained component is always adjacent to a high vertex.
-- e counts edges between high vertices, q counts removed single edges.
theorem defect (m p q e leaves high excess : Int)
    (order : m=leaves+high)
    (upper : 2*high+excess=leaves+2*e)
    (arcs : leaves+2*high+excess+2*q+4*p=172480) :
    2*m+6*p+3*q+e+excess=258720 := by omega
theorem spillCap (m p : Int) (pos : 0 ≤ m ∧ 0 ≤ p) (lim : m+3*p ≤ 129360) :
    43120*max (m-144) 0 + 129216*p ≤ 43120*129216 := by omega
theorem globalUpper (l : List V) (m p : V → Int) (n : l.length=185250)
    (P : Int) (copies : sum l p=30*P)
    (valid : ∀ x ∈ l, 0 ≤ m x ∧ 0 ≤ p x ∧ m x+3*p x ≤ 129360) :
    43120*sum l (fun x => max (m x-144) 0)+3876480*P ≤ 43120*23937264000 := by
  have h := mono l (fun x => 43120*max (m x-144) 0 + 129216*p x)
    (fun _ => 43120*129216) (by
      intro x hx; obtain ⟨a,b,c⟩ := valid x hx
      exact spillCap _ _ ⟨a,b⟩ c)
  rw [add,scale,scale,copies,constSum,n] at h;omega

-- The two readings of a cell of the old grid.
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

theorem evenTotal (l : List V) (f : V → Int) (p : ∀ i, f i % 200=0) :
    sum l f % 200=0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons];have := p x;omega
theorem oddNeighbourhood (l : List V) (f : V → Int)
    (n : l.length=55) (handshake : sum l f % 2=0) :
    sum l f ≤ sum l (fun x => b (f x)) + 54 := by
  have e : ∀ t : List V, sum t (fun x => b (f x)) % 2 = 0 := by
    intro t;induction t with
    | nil => rfl
    | cons a t ih => rw [cons];unfold b at *;omega
  have p := mono l f (fun x => b (f x)+1) (by intro i hi;dsimp only [b];omega)
  rw [add,constSum,n] at p;have := e l;omega

-- Construct Light and Heavy inputs from actual lists of nonnegative loads
-- and the indicated weighted bound.
def flagBin (d : Int) : Int := if 14 < b d then 1 else 0
theorem lightData (l : List Int)
    (tested : Test l.length (l.length+sum l flagBin) (l.length+3*sum l flagBin)
        (sum l (fun d => (if 14 < b d then 2 else 1)*d))) :
    ∃ v : Light, v.m=l.length ∧ v.u = sum l (fee 0) := by
  have a := mono l (fun _ => 0) flagBin (by intro i hi;dsimp only [flagBin];split <;> decide)
  have z := mono l flagBin (fun _ => 1) (by intro i hi;dsimp only [flagBin];split <;> decide)
  rw [constSum] at a z
  have h := mono l (fee 0) (fun d => 100*((if 14 < b d then 2 else 1)*d)-1400*flagBin d)
    (fun d _ => (feeSmall d).1)
  rw [sub,scale,scale] at h
  exact ⟨⟨l.length,sum l flagBin,_,sum l (fee 0),by omega,tested,h,
      evenTotal l (fee 0) (fun d => (feeSmall d).2)⟩,rfl,rfl⟩
def sel (r d : Int) : Int := if 1400 < (125-10*r)*d then 1 else 0
def selLoad (r d : Int) : Int := if 1400 < (125-10*r)*d then d else 0
theorem heavyData (l : List Int) (r : Int) (a : r=5 ∨ r=7 ∨ r=9)
    (valid : ∀ d ∈ l, 0 ≤ d ∧ d ≤ 54)
    (tested : Test l.length (sum l (sel r)) (sum l (sel r)) (sum l (selLoad r))) :
    ∃ v : Heavy, v.m=l.length ∧ v.u=sum l (fee r) ∧ v.pay r := by
  have h := mono l (fee r)
    (fun d => 1400*(1-sel r d) + (125-10*r)*selLoad r d) (by
      intro d hd;dsimp only [sel,selLoad]
      have t := feeLarge d r a (valid d hd).1
      split <;> rename_i k
      · rw [if_pos k] at t;rw [Int.sub_self,Int.mul_zero,Int.zero_add];exact t
      · rw [if_neg k] at t;rw [Int.sub_zero,Int.mul_zero,Int.add_zero,Int.mul_one];exact t)
  rw [add,scale,sub,constSum,scale,Int.mul_one] at h
  have x := mono l (fun _ => 0) (sel r) (by intro i hi;dsimp only [sel];split <;> decide)
  have y := mono l (sel r) (fun _ => 1) (by intro i hi;dsimp only [sel];split <;> decide)
  rw [constSum] at x y
  have z := mono l (selLoad r) (fun d => 54*sel r d) (by
    intro i hi;have := valid i hi;dsimp only [sel,selLoad];split <;> omega)
  rw [scale] at z
  exact ⟨⟨l.length,_,_,sum l (fee r),by omega,tested,z⟩,rfl,rfl,h⟩
theorem secondWitness (l : List V) (d : V → Int) (x y : V → Bool)
    (nn : ∀ i ∈ l, 0 ≤ d i) (cap : sum l (fun i => b (d i)) ≤ 54)
    (j : Int) (pos : 0 ≤ j)
    (witness : ∀ i ∈ l, x i = true → y i = true → 16 ≤ d i → 1 ≤ j) :
    200*sum l (fun i => b (d i)) ≤
      100*sum l (fun i => altFee (d i) (x i) + altFee (d i) (y i)) + 8000*j := by
  have h := countDouble l d x y nn cap j pos witness
  have r := mono l _ _ (fun i _ => pairedAlt (d i) (x i) (y i))
  rw [scale,add,scale] at r
  omega
theorem witness13 (P W J : Int) (q : 322335000 ≤ 120*P+17*W+80*J)
    (zero : P=0) (small : W ≤ 13000000) : 1266688 ≤ J := by omega

-- Connect the slot lists and the odd neighbourhoods to Edge.
-- The clipping does not assume that different starts have distinct loads.
theorem restrictSum (l : List V) (f g : V → Int) (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g := by
  exact Int.le_antisymm (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))
    (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))

theorem greedy (l : List V) (f : V → Int) (nd : l.Nodup)
    (nn : ∀ i ∈ l, 0 ≤ f i) (m : Int) (pos : 0 ≤ m) :
    ∃ v : V → Int, (∀ i ∈ l, 0 ≤ v i ∧ v i ≤ f i) ∧ sum l v = min m (sum l f) := by
  classical
  induction l generalizing m with
  | nil =>
    refine ⟨f,by simp,?_⟩
    simp [sum];omega
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    have a0 := nn a (by simp)
    obtain ⟨v,hv,p⟩ := ih nd.2 (fun i hi => nn i (List.mem_cons_of_mem _ hi))
      (m - min m (f a)) (by omega)
    let w := fun i => if i = a then min m (f a) else v i
    have h : ∀ i ∈ l, w i = v i := by
      intro i hi
      have ne : i ≠ a := by intro eq;exact nd.1 (eq ▸ hi)
      simp [w,ne]
    have e : w a = min m (f a) := by simp [w]
    refine ⟨w,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · rw [h i hi];exact hv i hi
    · have z := mono l (fun _ => 0) f (fun i hi => nn i (List.mem_cons_of_mem _ hi))
      rw [constSum,Int.mul_zero] at z
      rw [cons,cons,e,restrictSum _ _ _ h,p];omega

structure Slot where
  d : Int
  r : Int
  s : Int
  left : Bool
  right : Bool
  pos : 0 ≤ d
  marks : ClassR r ∧ ClassR s

def Slot.hit (u : Slot) : Bool := u.left && u.right && decide (16 ≤ u.d)
structure Start where
  slots : List Slot
  x : Int
  y : Int
  marks : ClassR x ∧ ClassR y
  dom : ∀ u ∈ slots, u.r ≤ x ∧ u.s ≤ y
  cap : sum slots Slot.d ≤ 55

namespace Start
def total (t : Start) := sum t.slots Slot.d
def even (t : Start) := sum t.slots (fun u => b u.d)
def charge (t : Start) := sum t.slots (fun u => fee u.r u.d + fee u.s u.d)
def price (t : Start) := 100*sum t.slots (fun u => altFee u.d u.left + altFee u.d u.right)
def count (t : Start) : Int := if t.slots.any Slot.hit then 1 else 0
def prod (t : Start) := t.x*t.y
theorem bounds (t : Start) : 0 ≤ t.even ∧ t.even ≤ 54 := by
  have s := mono t.slots (fun _ => 0) (fun u => b u.d) (by
    intro i _; have := i.pos;dsimp only [b];omega)
  rw [constSum,Int.mul_zero] at s
  have h := capBlock (t.slots.map Slot.d) (by simpa [sum] using t.cap)
  exact ⟨s,by simpa [sum,even,Function.comp_def] using h⟩
theorem first (t : Start) (v : Int) (h : v ≤ t.even) :
    200*v ≤ t.charge + 2*(v*t.prod) := by
  exact startCharge t.slots Slot.d Slot.r Slot.s t.x t.y v
    (fun u hu => ⟨u.pos,u.marks.1,u.marks.2,(t.dom u hu).1,(t.dom u hu).2⟩)
    t.marks.1 t.marks.2 h
theorem second (t : Start) : 200*t.even ≤ t.price + 8000*t.count := by
  apply secondWitness t.slots Slot.d Slot.left Slot.right (fun u _ => u.pos)
    t.bounds.2 t.count (by unfold count;split <;> decide)
  intro u hu a b c
  have yes : t.slots.any Slot.hit = true :=
    List.any_eq_true.mpr ⟨u,hu,by simp [Slot.hit,a,b,c]⟩
  simp [count,yes]
end Start

-- Rows in the second listing are the 55 loads into a fixed intermediate.
structure Old (V : Type) where
  cells : List V
  unique : cells.Nodup
  t : V → Start
  incoming : List (List Int)
  n : incoming.length = 3136
  row : ∀ l ∈ incoming, l.length=55 ∧ sum l id % 2=0
  even : sum cells (fun i => (t i).even) = sum incoming (fun l => sum l b)
  p : Int
  routes : sum incoming (fun l => sum l id) + 4*p = 172480
  A : Int
  B : Int
  nn : 0 ≤ A ∧ 0 ≤ B
  rect : sq cells (fun i => (t i).prod) = A*B
namespace Old
variable (o : Old V)
theorem demand : 3136 ≤ sum o.cells (fun i => (o.t i).even) + 4*o.p := by
  have h := mono o.incoming (fun l => sum l id) (fun l => sum l b + 54)
    (fun l hl => oddNeighbourhood l id (o.row l hl).1 (o.row l hl).2)
  rw [add,constSum,o.n] at h
  rw [o.even]
  have := o.routes;omega

theorem second :
    627200 ≤ sum o.cells (fun i => (o.t i).price) + 800*o.p +
      8000*sum o.cells (fun i => (o.t i).count) := by
  have h := mono o.cells (fun i => 200*(o.t i).even)
    (fun i => (o.t i).price + 8000*(o.t i).count) (fun i _ => (o.t i).second)
  rw [scale,add,scale] at h
  have := o.demand;omega

theorem clip (hp : 0 ≤ o.p) :
    ∃ v : V → Int, (∀ i ∈ o.cells, 0 ≤ v i ∧ v i ≤ (o.t i).even) ∧
      sum o.cells v ≤ 3136 ∧ 3136 ≤ sum o.cells v + 4*o.p := by
  obtain ⟨v,hv,h⟩ := greedy o.cells (fun i => (o.t i).even) o.unique
    (fun i _ => (o.t i).bounds.1) 3136 (by decide)
  have := o.demand
  exact ⟨v,hv,by omega,by omega⟩

noncomputable def asEdge (hp : 0 ≤ o.p) : Edge V where
  cells := o.cells
  weight := Classical.choose (o.clip hp)
  product := fun i => (o.t i).prod
  received := fun i => (o.t i).charge
  A := o.A
  B := o.B
  p := o.p
  paid := sum o.cells (fun i => (o.t i).price)
  coincidence := sum o.cells (fun i => (o.t i).count)
  nonneg := o.nn
  mass := (Classical.choose_spec (o.clip hp)).2.1
  demand := (Classical.choose_spec (o.clip hp)).2.2
  cap := by
    intro i hi
    have h := (Classical.choose_spec (o.clip hp)).1 i hi
    exact ⟨h.1,Int.le_trans h.2 (o.t i).bounds.2⟩
  rect := o.rect
  bound := fun i hi => (o.t i).first _ ((Classical.choose_spec (o.clip hp)).1 i hi).2
  alt := o.second
end Old

-- Component lists with the weighted projection tests, before taking
-- any piecewise linear bounds. Units for fees are hundredths.
def smallTest (l : List Int) :=
  Test l.length (l.length+sum l flagBin) (l.length+3*sum l flagBin)
    (sum l (fun d => (if 14 < b d then 2 else 1)*d))
def bigTest (l : List Int) (j : Int) :=
  Test l.length (sum l (sel j)) (sum l (sel j)) (sum l (selLoad j))
structure Piece where
  l : List Int
  r : Int
  valid : ∀ d ∈ l, 0 ≤ d ∧ d ≤ 54
  sized : (r=0 ∧ l.length≤729 ∧ smallTest l) ∨
    (((r=5 ∧ 730≤l.length ∧ l.length≤1223) ∨
      (r=7 ∧ 1224≤l.length ∧ l.length≤1724) ∨
      (r=9 ∧ 1725≤l.length)) ∧ bigTest l r)
namespace Piece
def n (v : Piece) : Int := v.l.length
def u (v : Piece) := sum v.l (fee v.r)
def alt (v : Piece) := if v.n ≤ 400 then sum v.l (fee 0)
  else 100*sum v.l (fun d => altFee d true)
theorem bounds (v : Piece) :
    (v.r=0 ∧ v.n≤729 ∧ 2*v.u ≤ 4700*v.n) ∨
    (730 ≤ v.n ∧ v.u + 23072*(v.r*v.r) ≤ 2700*v.n-249200) := by
  unfold n u
  rcases v.sized with a|a
  · obtain ⟨t,b,c⟩ := lightData v.l a.2.2
    rw [a.1]
    have := lightMain t (by omega)
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · obtain ⟨t,b,c,p⟩ := heavyData v.l v.r (by omega) v.valid a.2
    right
    rcases a.1 with h|h|h
    · rw [h.1] at p c ⊢
      have := medium t (by omega) p;omega
    · rw [h.1] at p c ⊢
      have := large t (by omega) p;omega
    · rw [h.1] at p c ⊢
      have := giant t (by omega) p;omega
def part (v : Piece) : Part := ⟨v.n,v.u,v.r,by unfold n;omega,v.bounds⟩
theorem second (v : Piece) :
    (v.n ≤ 400 ∧ 10*v.alt ≤ 14300*v.n) ∨ (401 ≤ v.n ∧ v.alt ≤ 1400*v.n) := by
  unfold alt n
  split
  · rename_i h
    have a : smallTest v.l := by
      rcases v.sized with s|s
      · exact s.2.2
      · omega
    obtain ⟨t,b,c⟩ := lightData v.l a
    have := lightSmall t (by omega)
    omega
  · have k := mono v.l (fun d => altFee d true) (fun _ => 14)
      (by intro d _;dsimp only [altFee,tip];simp;omega)
    rw [constSum] at k;omega
end Piece

structure Bundle where
  parts : List Piece
  k : Int
  marked : k*k ≤ sum parts (fun p => p.r*p.r)
  -- For a small union supply (7) once on the entire list, with the
  -- totals identified by flattening the component lists.
  unionTest : sum parts Piece.n ≤ 729 → k=0 ∧
    ∃ l : List Int, smallTest l ∧ l.length = sum parts Piece.n ∧
      sum l (fee 0) = sum parts Piece.u ∧
      (sum parts Piece.n ≤ 400 → sum l (fee 0) = sum parts Piece.alt)
namespace Bundle
variable (c : Bundle)
def m := sum c.parts Piece.n
def u := sum c.parts Piece.u
def alt := sum c.parts Piece.alt
def spill := max (c.m-144) 0
theorem first : c.u + 23072*(c.k*c.k) ≤ 139600+2700*c.spill := by
  have a : c.m ≤ 729 → c.u ≤ 139600 + 2700*max (c.m-144) 0 := by
    intro h
    obtain ⟨l,t,b,d,_⟩ := (c.unionTest h).2
    obtain ⟨v,x,y⟩ := lightData l t
    unfold m u at *
    have := lightMain v (by omega);omega
  have z : c.m ≤ 729 → c.k*c.k=0 := by
    intro h;rw [(c.unionTest h).1];decide
  have v := chart27 (c.parts.map Piece.part) (c.k*c.k)
  simp only [sum,List.map_map,Function.comp_def,Piece.part] at v
  exact v c.marked a z
theorem second : c.alt ≤ 139600+1700*c.spill := by
  apply chart17 c.parts Piece.n Piece.alt (fun i => by unfold Piece.n;omega)
    (fun i => i.second)
  intro h
  obtain ⟨l,t,b,_,d⟩ := (c.unionTest (by omega)).2
  obtain ⟨v,x,y⟩ := lightData l t
  have := lightSmall v (by omega)
  rw [← d h];omega
def asChart : Chart := ⟨c.u,c.alt,c.spill,c.k*c.k,c.first,c.second⟩
end Bundle

-- End-to-end across the *lists*. The construction of these lists from
-- the graph and the incidence equalities are external.
structure BaseData (V : Type) where
  grid : Old V
  pos : 0 ≤ grid.p
namespace BaseData
noncomputable def edge (b : BaseData V) := b.grid.asEdge b.pos
def p (b : BaseData V) := b.grid.p
def marks (b : BaseData V) := b.grid.A+b.grid.B
def charge (b : BaseData V) := sum b.grid.cells (fun i => (b.grid.t i).charge)
def price (b : BaseData V) := sum b.grid.cells (fun i => (b.grid.t i).price)
def count (b : BaseData V) := sum b.grid.cells (fun i => (b.grid.t i).count)
end BaseData

theorem fromLists (bases : List (BaseData V)) (charts : List Bundle)
    (ne : bases.length=92625) (nc : charts.length=185250)
    (P : Int) (copies : sum bases BaseData.p = 15*P)
    (transfer : sum bases BaseData.charge = sum charts Bundle.u)
    (marks : sum bases BaseData.marks = 56*sum charts (fun c => c.k*c.k))
    (alt : sum bases BaseData.price = sum charts Bundle.alt) :
    322335000 ≤ 120*P + 27*sum charts Bundle.spill ∧
    322335000 ≤ 120*P + 17*sum charts Bundle.spill + 80*sum bases BaseData.count := by
  have h := globalBounds (bases.map BaseData.edge) (charts.map Bundle.asChart)
    (by simpa using ne) (by simpa using nc) P
  simp only [sum,List.map_map,Function.comp_def] at h
  exact h copies transfer marks alt
end S860

#print axioms S860.zeroSq
#print axioms S860.cons
#print axioms S860.add
#print axioms S860.sub
#print axioms S860.scale
#print axioms S860.constSum
#print axioms S860.mono
#print axioms S860.diffSq
#print axioms S860.cauchy
#print axioms S860.Grid.residual
#print axioms S860.Grid.young
#print axioms S860.sqScale
#print axioms S860.Grid.scLeft
#print axioms S860.Grid.scRight
#print axioms S860.Grid.weightedLayer
#print axioms S860.weighted
#print axioms S860.prefixWeight
#print axioms S860.subsetWeight
#print axioms S860.upperChord
#print axioms S860.extremes
#print axioms S860.lightEnds
#print axioms S860.heavyEnds
#print axioms S860.lightSmall
#print axioms S860.lightMain
#print axioms S860.medium
#print axioms S860.large
#print axioms S860.giant
#print axioms S860.combine
#print axioms S860.chart27
#print axioms S860.chart17
#print axioms S860.feeSmall
#print axioms S860.feeLarge
#print axioms S860.chargePair
#print axioms S860.startCharge
#print axioms S860.capBlock
#print axioms S860.twoSquares
#print axioms S860.oldEdgeLoss
#print axioms S860.edgeBound
#print axioms S860.pairedAlt
#print axioms S860.countDouble
#print axioms S860.globalBounds
#print axioms S860.consequences
#print axioms S860.defect
#print axioms S860.spillCap
#print axioms S860.globalUpper
#print axioms S860.Reading.symmetry
#print axioms S860.Reading.transfer
#print axioms S860.Reading.markProduct
#print axioms S860.evenTotal
#print axioms S860.oddNeighbourhood
#print axioms S860.lightData
#print axioms S860.heavyData
#print axioms S860.secondWitness
#print axioms S860.witness13
#print axioms S860.restrictSum
#print axioms S860.greedy
#print axioms S860.Start.bounds
#print axioms S860.Start.first
#print axioms S860.Start.second
#print axioms S860.Old.demand
#print axioms S860.Old.second
#print axioms S860.Old.clip
#print axioms S860.Piece.bounds
#print axioms S860.Piece.second
#print axioms S860.Bundle.first
#print axioms S860.Bundle.second
#print axioms S860.fromLists
