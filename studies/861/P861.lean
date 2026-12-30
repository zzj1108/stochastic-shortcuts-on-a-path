import Std
/- Study 861. Core profiles and distinct witnesses. Grid and list lemmas adapted from Studies 859-860.
   Inputs for the grid, routing and incidence counts are listed in README.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace S861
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

-- Two choices of weights. L is a weighted degree sum, u a charge in units of 1/10000.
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
    10000*L-135000*h ≤ 13810000 + 260000*max (n-144) 0 := by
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
  pay : u ≤ 10000*L-135000*h
  extra : 143≤m ∧ m≤145 → Refined m h L

structure Heavy where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m h h L
  ceiling : L ≤ 54*h

def Heavy.pay (v : Heavy) (r : Int) :=
  v.u ≤ 135000*(v.m-v.h)+(12209-94*r)*v.L

theorem extremes (m h s u : Int) (lo : 0 ≤ h) (hi : h ≤ m)
    (p : u ≤ s*h) : u ≤ 0 ∨ u ≤ s*m := by
  by_cases a : 0 ≤ s
  · exact Or.inr (Int.le_trans p (Int.mul_le_mul_of_nonneg_left hi a))
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) lo
    omega

-- Endpoint bounds in h, with all scales left integral.
theorem lightEnds (v : Light) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    196*(a*b)*v.u ≤ 7350000*(b*b+a*a)*v.m + 30000*(a*b)*(v.m*v.m) ∨
    196*(a*b)*v.u ≤ (7350000*(4*b*b+a*a)-26460000*(a*b))*v.m + 60000*(a*b)*(v.m*v.m) := by
  have w := v.spec a b ha hb
  have k := Int.mul_le_mul_of_nonneg_left v.pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := 7350000*(b*b+a*a)*v.m + 30000*(a*b)*(v.m*v.m)
  let C := 22050000*(b*b) - 26460000*(a*b) + 30000*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm b (3:Int),Int.mul_left_comm a (3:Int),
      Int.mul_left_comm a (10000:Int),Int.mul_left_comm b (10000:Int),
      Int.mul_left_comm a (135000:Int), Int.mul_left_comm b (135000:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega
theorem heavyEnds (v : Heavy) (r a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ 12209-94*r) (pay : v.pay r) :
    196*(a*b)*v.u ≤ (26460000*(a*b)+(12209-94*r)*735*(a*a))*v.m ∨
    196*(a*b)*v.u ≤ (12209-94*r)*(735*(b*b+a*a)*v.m+3*(a*b)*(v.m*v.m)) := by
  let c := 12209-94*r
  have w := Int.mul_le_mul_of_nonneg_left (v.spec a b ha hb) (show 0 ≤ c from hr)
  change v.u ≤ 135000*(v.m-v.h)+c*v.L at pay
  have k := Int.mul_le_mul_of_nonneg_left pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := (26460000*(a*b)+c*735*(a*a))*v.m
  let C := c*735*(b*b) - 26460000*(a*b) + c*3*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm c (735:Int),Int.mul_left_comm c (196:Int),Int.mul_left_comm c (3:Int),
      Int.mul_left_comm a c,Int.mul_left_comm b c,
      Int.mul_left_comm a (135000:Int),Int.mul_left_comm b (135000:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  change 196*(a*b)*v.u ≤ A ∨ _ ≤ c*_
  unfold A
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega

theorem low (v : Light) (lim : v.m≤686) :
    v.u ≤ 13810000 + 260000*max (v.m-144) 0 := by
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
  have p := lightEnds v 2 1 (by decide) (by decide)
  have q := upperChord v.m 401 686 (by omega) lim;omega

def mark (n : Int) : Int :=
  if n≤686 then 0 else
  if n≤931 then 47 else
  if n≤1197 then 55 else
  if n≤1291 then 66 else
  if n≤1352 then 70 else
  if n≤1414 then 72 else
  if n≤1511 then 75 else
  if n≤1695 then 79 else
  if n≤2167 then 86 else
  if n≤2700 then 96 else
  96

def Proper (j : Int) := j=0 ∨ (47≤j ∧ j≤96)
theorem validMark (n : Int) : Proper (mark n) := by
  unfold mark Proper
  repeat first | omega | split

theorem upper (v : Heavy) (lim : 687 ≤ v.m) (p : v.pay (mark v.m)) :
    v.u + 23072*(mark v.m * mark v.m) ≤ 13810000+260000*max (v.m-144) 0 := by
  unfold mark at p ⊢
  rw [if_neg (by omega)] at p ⊢
  by_cases h931 : v.m ≤ 931
  · rw [if_pos h931] at p ⊢
    have y := heavyEnds v 47 5 9 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 687 931 (by omega) h931
    omega
  rw [if_neg h931] at p ⊢
  by_cases h1197 : v.m ≤ 1197
  · rw [if_pos h1197] at p ⊢
    have y := heavyEnds v 55 12 13 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 932 1197 (by omega) h1197
    omega
  rw [if_neg h1197] at p ⊢
  by_cases h1291 : v.m ≤ 1291
  · rw [if_pos h1291] at p ⊢
    have y := heavyEnds v 66 12 13 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1198 1291 (by omega) h1291
    omega
  rw [if_neg h1291] at p ⊢
  by_cases h1352 : v.m ≤ 1352
  · rw [if_pos h1352] at p ⊢
    have y := heavyEnds v 70 10 11 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1292 1352 (by omega) h1352
    omega
  rw [if_neg h1352] at p ⊢
  by_cases h1414 : v.m ≤ 1414
  · rw [if_pos h1414] at p ⊢
    have y := heavyEnds v 72 12 13 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1353 1414 (by omega) h1414
    omega
  rw [if_neg h1414] at p ⊢
  by_cases h1511 : v.m ≤ 1511
  · rw [if_pos h1511] at p ⊢
    have y := heavyEnds v 75 6 7 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1415 1511 (by omega) h1511
    omega
  rw [if_neg h1511] at p ⊢
  by_cases h1695 : v.m ≤ 1695
  · rw [if_pos h1695] at p ⊢
    have y := heavyEnds v 79 7 9 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1512 1695 (by omega) h1695
    omega
  rw [if_neg h1695] at p ⊢
  by_cases h2167 : v.m ≤ 2167
  · rw [if_pos h2167] at p ⊢
    have y := heavyEnds v 86 2 3 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 1696 2167 (by omega) h2167
    omega
  rw [if_neg h2167] at p ⊢
  by_cases h2700 : v.m ≤ 2700
  · rw [if_pos h2700] at p ⊢
    have y := heavyEnds v 96 2 3 (by decide) (by decide) (by decide) p
    have z := upperChord v.m 2168 2700 (by omega) h2700
    omega
  rw [if_neg h2700] at p ⊢

  have h := v.bounds;have a := v.ceiling
  unfold Heavy.pay at p;omega

def b (d : Int) := d - d%2
def rate (j : Int) := 12209-94*j
def fee (j d : Int) :=
  if j=0 then max (10000*d) (20000*d-135000)
  else min (10000*d) (max 135000 (rate j*d))
def raw (j d : Int) := if 2 ≤ d then fee j d else 0
def inc (d : Int) : Int := if 14 ≤ d then 1 else 0
def select (j d : Int) : Int := if 135000 < rate j*d then 1 else 0
def selected (j d : Int) := if 135000 < rate j*d then d else 0
def Small (l : List Int) := Test l.length (l.length+sum l inc) (l.length+3*sum l inc)
  (sum l (fun d => (if 14 ≤ d then 2 else 1)*d)) ∧
  (143≤l.length ∧ l.length≤145 → Refined l.length (sum l inc) (sum l (fun d => (if 14 ≤ d then 2 else 1)*d)))
def Big (l : List Int) (j : Int) := Test l.length (sum l (select j)) (sum l (select j))
  (sum l (selected j))

-- Connect the slot lists and the odd neighbourhoods to Edge.
-- The clipping does not assume that different starts have distinct loads.
theorem restrictSum (l : List V) (f g : V → Int) (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g := by
  exact Int.le_antisymm (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))
    (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))


theorem smallData (l : List Int) (tested : Small l) :
    ∃ v : Light, v.m=l.length ∧ v.u=sum l (fee 0) := by
  have a := mono l (fun _ => 0) inc (by intro i _;dsimp only [inc];split <;> decide)
  have z := mono l inc (fun _ => 1) (by intro i _;dsimp only [inc];split <;> decide)
  rw [constSum] at a z
  have h := restrictSum l (fee 0)
    (fun d => 10000*((if 14 ≤ d then 2 else 1)*d)-135000*inc d)
    (by intro d _;dsimp only [fee,inc];simp only [if_true];split <;> omega)
  rw [sub,scale,scale] at h
  exact ⟨⟨l.length,sum l inc,_,sum l (fee 0),by omega,tested.1,by omega,(fun h => tested.2 (by omega))⟩,rfl,rfl⟩

theorem bigData (l : List Int) (j : Int) (a : j ≠ 0)
    (valid : ∀ d ∈ l, 0 ≤ d ∧ d ≤ 54) (tested : Big l j) :
    ∃ v : Heavy, v.m=l.length ∧ v.u=sum l (fee j) ∧ v.pay j := by
  have h := mono l (fee j)
    (fun d => 135000*(1-select j d) + (12209-94*j)*selected j d) (by
      intro d _;dsimp only [select,selected,fee,rate]
      rw [if_neg a];split <;> simp <;> omega)
  rw [add,scale,sub,constSum,scale,Int.mul_one] at h
  have x := mono l (fun _ => 0) (select j) (by intro d _;dsimp only [select];split <;> decide)
  have y := mono l (select j) (fun _ => 1) (by intro d _;dsimp only [select];split <;> decide)
  rw [constSum] at x y
  have z := mono l (selected j) (fun d => 54*select j d) (by
    intro d hd;have := valid d hd;dsimp only [selected,select];split <;> omega)
  rw [scale] at z
  exact ⟨⟨l.length,_,_,sum l (fee j),by omega,tested,z⟩,rfl,rfl,h⟩

structure Core where
  ds : List Int
  valid : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ 54
  small : ds.length≤686 → Small ds
  big : 687≤ds.length → Big ds (mark ds.length)
namespace Core
def size (c : Core) : Int := c.ds.length
def k (c : Core) := mark c.size
def charge (c : Core) := sum c.ds (fee c.k)
def spill (c : Core) := max (c.size-144) 0
theorem estimate (c : Core) :
    c.charge + 23072*(c.k*c.k) ≤ 13810000 + 260000*c.spill := by
  unfold charge k spill size
  by_cases h : c.ds.length ≤ 686
  · have k0 : mark c.ds.length = 0 := by unfold mark;rw [if_pos (by omega)]
    rw [k0]
    obtain ⟨v,e,f⟩ := smallData c.ds (c.small h)
    have := low v (by omega);omega
  · have ne : mark c.ds.length ≠ 0 := by unfold mark;repeat first | omega | split
    obtain ⟨v,e,f,p⟩ := bigData c.ds _ ne c.valid (c.big (by omega))
    rw [← e] at p f ⊢
    have := upper v (by omega) p
    rw [← f];exact this
end Core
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

theorem oddNeighbourhood (l : List V) (f : V → Int)
    (n : l.length=55) (handshake : sum l f % 2=0) :
    sum l f ≤ sum l (fun x => b (f x)) + 54 := by
  have e : ∀ t : List V, sum t (fun x => b (f x)) % 2 = 0 := by
    intro t;induction t with
    | nil => rfl
    | cons a t ih => rw [cons];unfold b at *;omega
  have p := mono l f (fun x => b (f x)+1) (by intro i hi;dsimp only [b];omega)
  rw [add,constSum,n] at p;have := e l;omega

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


theorem prodBound (j k : Int) (a : Proper j) (z : Proper k) :
    0 ≤ j*k ∧ j*k ≤ 9216 := by
  unfold Proper at a z
  have p := Int.mul_le_mul_of_nonneg_right (show j ≤ 96 by omega) (show 0 ≤ k by omega)
  have y := Int.mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ k by omega)
  omega

theorem paired (j k d : Int) (a : Proper j) (z : Proper k) (p : 0 ≤ d) :
    (20000-2*(j*k))*b d ≤ raw j d + raw k d := by
  by_cases u : 2 ≤ d
  · unfold raw
    rw [if_pos u,if_pos u]
    have L := prodBound j k a z
    have r := Int.mul_le_mul_of_nonneg_left (show b d ≤ d by unfold b;omega)
      (show 0 ≤ 20000-2*(j*k) by omega)
    apply Int.le_trans r
    unfold fee
    by_cases x : j=0
    · rw [if_pos x,x,Int.zero_mul];split <;> omega
    by_cases y : k=0
    · rw [if_pos y,y,Int.mul_zero];split <;> omega
    rw [if_neg x,if_neg y]
    unfold Proper at a z
    have h := Int.mul_nonneg (show 0 ≤ j-47 by omega) (show 0 ≤ k-47 by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm j 47] at h
    have v := Int.mul_le_mul_of_nonneg_right
      (show 20000-2*(j*k) ≤ rate j+rate k by unfold rate;omega) p
    have vj := Int.mul_le_mul_of_nonneg_right (show rate j ≤ 10000 by unfold rate;omega) p
    have vk := Int.mul_le_mul_of_nonneg_right (show rate k ≤ 10000 by unfold rate;omega) p
    rw [Int.add_mul] at v;omega
  · have e : b d = 0 := by unfold b;omega
    simp [e,raw,u]

structure Start where
  slots : List Int
  j : Int
  k : Int
  marks : Proper j ∧ Proper k
  pos : ∀ d ∈ slots, 0 ≤ d
  cap : sum slots id ≤ 55
namespace Start
def even (t : Start) := sum t.slots b
def prod (t : Start) := t.j*t.k
def price (t : Start) := sum t.slots (fun d => raw t.j d + raw t.k d)
theorem bounds (t : Start) : 0 ≤ t.even ∧ t.even ≤ 54 := by
  have z := mono t.slots (fun _ => 0) b (by
    intro d hd;have := t.pos d hd;dsimp only [b];omega)
  rw [constSum,Int.mul_zero] at z
  exact ⟨z,capBlock t.slots t.cap⟩
theorem take (t : Start) (v : Int) (h : v ≤ t.even) :
    20000*v ≤ t.price + 2*(v*t.prod) := by
  have p := mono t.slots (fun d => (20000-2*(t.j*t.k))*b d)
    (fun d => raw t.j d + raw t.k d) (fun d hd => paired _ _ _ t.marks.1 t.marks.2 (t.pos d hd))
  rw [scale] at p
  have e := prodBound _ _ t.marks.1 t.marks.2
  have q := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 20000-2*(t.j*t.k) by omega)
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm (t.j*t.k)] at q
  unfold price prod;unfold even at q;omega
end Start

-- A vertex account is (final or deletion degree, neighbours lost earlier).
-- The remaining vertices use degree at the stopping time.
theorem slope (j d t : Int) (a : Proper j) (p : 0 ≤ d) (z : 0 ≤ t) :
    raw j (d+t) ≤ fee j d + 20000*t := by
  have h := Int.mul_le_mul_of_nonneg_right (show rate j ≤ 20000 by
    unfold Proper at a;unfold rate;omega) z
  have w := Int.mul_nonneg (show 0 ≤ rate j by unfold rate;unfold Proper at a;omega) p
  unfold raw fee
  rw [Int.mul_add (rate j)]
  split <;> split <;> omega

theorem deleted (j d t : Int) (a : Proper j) (p : 0 ≤ d) (h : d ≤ 13) (z : 0 ≤ t) :
    raw j (d+t) ≤ 10000*d + 20000*t := by
  have r := slope j d t a p z
  unfold fee at r; split at r <;> omega

structure Record where
  d : Int
  t : Int
  nn : 0 ≤ d ∧ 0 ≤ t

def pay (j : Int) (v : Record) := raw j (v.d+v.t)

structure Trace where
  core : Core
  stay : List Record
  gone : List Record
  ids : stay.map Record.d = core.ds
  ledger : sum stay Record.t + sum gone Record.t = sum gone Record.d
  degrees : ∀ v ∈ gone, v.d ≤ 13

namespace Trace
def cost (t : Trace) := sum t.stay (pay t.core.k) + sum t.gone (pay t.core.k)
def old (t : Trace) := max (t.core.size+t.gone.length-144) 0
def cut (t : Trace) := sum t.gone Record.d
def marks (t : Trace) := t.core.k*t.core.k

theorem chargeBound (t : Trace) :
    t.cost + 23072*t.marks ≤ 13810000 + 260000*t.core.spill + 30000*t.cut := by
  have a := mono t.stay (pay t.core.k)
    (fun v => fee t.core.k v.d + 20000*v.t)
    (fun v _ => slope _ _ _ (validMark _) v.nn.1 v.nn.2)
  have g := mono t.gone (pay t.core.k)
    (fun v => 10000*v.d + 20000*v.t)
    (fun v hv => deleted _ _ _ (validMark _) v.nn.1 (t.degrees v hv) v.nn.2)
  rw [add,scale] at a
  rw [add,scale,scale] at g
  have r : sum t.stay (fun v => fee t.core.k v.d) = t.core.charge := by
    unfold Core.charge sum;rw [← t.ids,List.map_map];rfl
  rw [r] at a
  have := t.ledger
  have k := t.core.estimate
  unfold cost marks cut
  omega
def stops (t : Trace) (s : Int) :=
  t.gone.length = t.old - t.core.spill ∧ ∀ v ∈ t.gone, v.d ≤ s

theorem stopped (t : Trace) (s : Int) (z : t.stops s) :
    t.cut ≤ s*(t.old-t.core.spill) := by
  have h := mono t.gone Record.d (fun _ => s) z.2
  rw [constSum,z.1,Int.mul_comm] at h
  exact h
end Trace

structure Base (V : Type) where
  cells : List V
  unique : cells.Nodup
  t : V → Start
  incoming : List (List Int)
  n : incoming.length = 3136
  row : ∀ l ∈ incoming, l.length=55 ∧ sum l id % 2=0
  even : sum cells (fun i => (t i).even) = sum incoming (fun l => sum l b)
  p : Int
  nn : 0 ≤ p
  routes : sum incoming (fun l => sum l id) + 4*p = 172480
  A : Int
  B : Int
  pos : 0 ≤ A ∧ 0 ≤ B
  rect : sq cells (fun i => (t i).prod) = A*B
namespace Base
variable (o : Base V)
def cost := sum o.cells (fun i => (o.t i).price)
def marks := o.A+o.B
theorem demand : 3136 ≤ sum o.cells (fun i => (o.t i).even) + 4*o.p := by
  have h := mono o.incoming (fun l => sum l id) (fun l => sum l b + 54)
    (fun l hl => oddNeighbourhood l id (o.row l hl).1 (o.row l hl).2)
  rw [add,constSum,o.n] at h
  rw [o.even]
  have := o.routes;omega

theorem estimate : 62720000 ≤ o.cost + 80000*o.p + 412*o.marks := by
  obtain ⟨v,hv,h⟩ := greedy o.cells (fun i => (o.t i).even) o.unique
    (fun i _ => (o.t i).bounds.1) 3136 (by decide)
  have d := o.demand;have p := o.nn
  have u := oldEdgeLoss o.cells v (fun i => (o.t i).prod) o.A o.B o.pos (by omega)
    (fun i hi => ⟨(hv i hi).1,Int.le_trans (hv i hi).2 (o.t i).bounds.2⟩) o.rect
  have z := mono o.cells (fun i => 20000*v i)
    (fun i => (o.t i).price + 2*(v i*(o.t i).prod))
    (fun i hi => (o.t i).take _ (hv i hi).2)
  rw [scale,add,scale] at z
  unfold cost marks;dsimp only [dot] at u;omega
end Base

def remain (t : Trace) := t.core.spill
theorem fromTraces (bases : List (Base V)) (charts : List Trace)
    (ne : bases.length=92625) (nc : charts.length=185250)
    (P : Int) (copies : sum bases Base.p = 15*P)
    (transfer : sum bases Base.cost = sum charts Trace.cost)
    (marks : sum bases Base.marks = 56*sum charts Trace.marks) :
    325113750 ≤ 120*P + 26*sum charts remain + 3*sum charts Trace.cut := by
  have a := mono bases (fun _ => 62720000)
    (fun v => v.cost+80000*v.p+412*v.marks) (fun v _ => v.estimate)
  have b := mono charts (fun v => v.cost+23072*v.marks)
    (fun v => 13810000+260000*remain v+30000*v.cut) (fun v _ => v.chargeBound)
  rw [constSum,ne,add,add,scale,scale,transfer,marks,copies] at a
  rw [add,scale,add,add,constSum,nc,scale,scale] at b
  omega

theorem coreProfile (charts : List Trace) (P s : Int)
    (given : 325113750 ≤ 120*P + 26*sum charts remain + 3*sum charts Trace.cut)
    (stops : ∀ t ∈ charts, t.stops s) :
    325113750 ≤ 120*P + 3*s*sum charts Trace.old + (26-3*s)*sum charts remain := by
  have r := mono charts Trace.cut (fun t => s*(t.old-remain t))
    (fun t ht => t.stopped s (stops t ht))
  rw [scale,sub,Int.mul_sub] at r
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc]
  omega

theorem thresholds (P W : Int) (h : 325113750 ≤ 120*P+26*W) :
    (P=0 → 12504375 ≤ W) ∧ (W≤12504374 → 1≤P) ∧
    (W≤7143499 → 1161524≤P) ∧ (W≤11938333 → 122643≤P) := by omega

theorem coreCounts (W R : Int) (h : W≤13000000) :
    (325113750 ≤ 3*W+23*R → 12439729≤R) ∧
    (325113750 ≤ 6*W+20*R → 12355688≤R) ∧
    (325113750 ≤ 12*W+14*R → 12079554≤R) ∧
    (325113750 ≤ 18*W+8*R → 11389219≤R) ∧
    (325113750 ≤ 24*W+2*R → 6556875≤R) := by omega

theorem lowOnly (W : Int) :
    (325113750 ≤ 3*W → 108371250 ≤ W) ∧
    (325113750 ≤ 6*W → 54185625 ≤ W) ∧
    (325113750 ≤ 24*W → 13546407 ≤ W) := by omega

-- A second inequality using the prices of Study 860, section 17.
def isEven (d : Int) := 1 - d%2
theorem evenSlots (l : List Int) (n : l.length=55) (d : Int)
    (a : sum l id + d=55) : sum l isEven = sum l b + d := by
  have h := restrictSum l isEven (fun x => 1 - id x + b x)
    (by intro x _;dsimp only [isEven,b,id];omega)
  rw [add,sub,constSum,n] at h;omega

def tip (d : Int) := max (b d-14) 0
def charge (d : Int) (big : Bool) := if big then b d-tip d else b d+tip d
theorem slotLoss (d : Int) (x y : Bool) (nn : 0≤d) (cap : d≤54) :
    14*b d ≤ 27*(charge d x+charge d y) ∧
    ((x=true ∧ y=true ∧ 16≤d) ∨ 2*b d ≤ charge d x+charge d y) := by
  cases x <;> cases y <;> simp [charge,b,tip] <;> omega

-- inSet marks a subset T of the exceptional starts Y. OUT counts
-- even demand b outside T. rest marks Y outside T.
structure Entry where
  d : Int
  left : Bool
  right : Bool
  nn : 0≤d ∧ d≤54
structure CoverStart where
  loads : List Entry
  cap : sum loads Entry.d ≤ 55
  inSet : Bool
  rest : Bool
  cover : ∀ d ∈ loads, d.left=true → d.right=true → 16≤d.d → inSet=true ∨ rest=true
namespace CoverStart
variable (v : CoverStart)
def n := sum v.loads (fun d => b d.d)
def price := sum v.loads (fun d => charge d.d d.left+charge d.d d.right)
def outMass := if v.inSet then 0 else v.n
def other : Int := if v.rest then 1 else 0

theorem estimate : 14*v.n+40*v.outMass ≤ 27*v.price+2160*v.other := by
  have a := mono v.loads (fun d => 14*b d.d)
    (fun d => 27*(charge d.d d.left+charge d.d d.right))
    (fun d _ => (slotLoss _ _ _ d.nn.1 d.nn.2).1)
  rw [scale,scale] at a
  have h : v.n ≤ 54 := by
    have t := capBlock (v.loads.map Entry.d) (by simpa [sum] using v.cap)
    simpa [n,sum,Function.comp_def] using t
  have q : 14*v.n ≤ 27*v.price := a
  unfold outMass other
  split <;> split <;> try omega
  rename_i x y
  have p := mono v.loads (fun d => 2*b d.d)
    (fun d => charge d.d d.left+charge d.d d.right) (by
      intro d hd
      rcases (slotLoss _ d.left d.right d.nn.1 d.nn.2).2 with e|e
      · exact False.elim ((v.cover d hd e.1 e.2.1 e.2.2).elim x y)
      · exact e)
  rw [scale] at p
  have s : 2*v.n ≤ v.price := p
  omega
end CoverStart

structure Cover where
  starts : List CoverStart
  p : Int
  reach : Int
  all : 3136 ≤ sum starts CoverStart.n + 4*p
  outside : 3136 ≤ sum starts CoverStart.outMass + 4*p + reach

namespace Cover
def cost (c : Cover) := sum c.starts CoverStart.price
def volume (c : Cover) := c.reach + 54*sum c.starts CoverStart.other
theorem estimate (c : Cover) :
    27*6272 ≤ 27*c.cost+216*c.p+40*c.volume := by
  have s := mono c.starts (fun v => 14*v.n+40*v.outMass)
    (fun v => 27*v.price+2160*v.other) (fun v _ => v.estimate)
  rw [add,scale,scale,add,scale,scale] at s
  have := c.all;have h := c.outside;unfold cost volume;omega
end Cover
theorem coverBound (l : List Cover) (P W : Int) (n : l.length=92625)
    (p : sum l Cover.p=15*P)
    (alt : sum l Cover.cost ≤ 1396*185250 + 17*W) :
    27*322335000 ≤ 27*(120*P+17*W)+40*sum l Cover.volume := by
  have s := mono l (fun _ => 27*6272)
    (fun c => 27*c.cost+216*c.p+40*c.volume) (fun c _ => c.estimate)
  rw [constSum,n,add,add,scale,scale,scale,p] at s;omega

theorem needCoverage (W U : Int) (h : 27*322335000 ≤ 27*(17*W)+40*U)
    (cap : W≤13000000) : 68401125≤U := by omega

-- Distinct neighbours in a grid. R,C sum squared row and column counts.
theorem collisions (l : List V) (a : V → Int) (n R C e k : Int)
    (active : ∀ x ∈ l, 1 ≤ a x ∧ a x ≤ k)
    (mass : sum l a=55*n) (moment : sq l a=56*n+n*n-R-C-2*e) :
    n*n+n-R-C-2*e ≤ k*(55*n-l.length) := by
  have t := mono l (fun x => a x*a x-a x) (fun x => k*(a x-1)) (by
    intro x hx
    obtain ⟨p,q⟩ := active x hx
    have h := Int.mul_le_mul_of_nonneg_right q (show 0 ≤ a x-1 by omega)
    rw [Int.mul_sub (a x),Int.mul_one] at h;exact h)
  unfold sq at moment
  rw [sub,scale,sub,constSum,Int.mul_one,mass,moment] at t
  omega
theorem rectangle (reach : Int)
    (h : 56*56+56-448-392-2*168 ≤ 7*(55*56-reach)) :
    reach ≤ 2792 ∧ reach+232 ≤ 54*56 := by omega

-- The second handshake is on the closures of a fixed two-edge path.
theorem bEven (l : List Int) : sum l b % 2=0 := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [cons];unfold b at *;omega

theorem parityList (l : List Int) (hand : sum l id % 2=0) :
    sum l isEven % 2=(l.length:Int)%2 ∧ 0≤sum l isEven := by
  have h := restrictSum l isEven (fun x => 1 - id x + b x)
    (by intro x _;dsimp only [isEven,b,id];omega)
  rw [add,sub,constSum] at h
  have g := mono l (fun _ => 0) isEven (by intro i _;dsimp only [isEven];omega)
  rw [constSum,Int.mul_zero] at g
  have := bEven l;omega

theorem mates (l : List Int) (hand : sum l id % 2=0) (n : l.length=56) :
    sum l isEven % 2=0 ∧ (0 < sum l isEven → 2 ≤ sum l isEven) := by
  have := parityList l hand;omega

theorem pairCount (incoming closures : List (List Int))
    (ni : incoming.length=290472000)
    (odd : ∀ l ∈ incoming, l.length=55 ∧ sum l id % 2=0)
    (blocks : ∀ l ∈ closures, l.length=56 ∧ sum l id % 2=0)
    (same : sum incoming (fun l => sum l isEven) = sum closures (fun l => sum l isEven)) :
    145236000 ≤ sum closures (fun l => sum l isEven / 2) := by
  have a := mono incoming (fun _ => 1) (fun l => sum l isEven)
    (by intro l hl;obtain ⟨p,q⟩ := odd l hl;have := parityList l q;dsimp;omega)
  have b := restrictSum closures (fun l => sum l isEven) (fun l => 2*(sum l isEven/2))
    (by intro l hl;obtain ⟨p,q⟩ := blocks l hl;have := mates l q p;dsimp;omega)
  rw [constSum,ni,same,b,scale] at a
  omega

theorem manyCrossings (n k inside outside total : Int)
    (mass : n*k ≤ total) (count : total=2*inside+outside)
    (simple : 2*inside ≤ n*(n-1)) :
    n*(k+1-n) ≤ outside := by
  simp only [Int.mul_sub,Int.mul_add,Int.mul_one] at simple ⊢;omega

-- The two types of conditional numerical consequences use the same W.
theorem joint (P W R U : Int)
    (profile : 325113750 ≤ 120*P+24*W+2*R)
    (cover : 27*322335000 ≤ 27*(120*P+17*W)+40*U)
    (zero : P=0) (bound : W≤13000000) :
    6556875 ≤ R ∧ 68401125 ≤ U := by omega

theorem untouched (charts : List Trace) (P : Int)
    (h : 325113750 ≤ 120*P+26*sum charts remain+3*sum charts Trace.cut)
    (no : ∀ t ∈ charts, t.gone=[]) :
    325113750 ≤ 120*P+26*sum charts Trace.old := by
  have r := restrictSum charts Trace.cut (fun _ => 0) (by
    intro t ht;unfold Trace.cut;rw [no t ht];rfl)
  have u := restrictSum charts remain Trace.old (by
    intro t ht;unfold remain Core.spill Trace.old;rw [no t ht];simp)
  rw [r,u,constSum] at h;omega

end S861

#print axioms S861.zeroSq
#print axioms S861.cons
#print axioms S861.add
#print axioms S861.sub
#print axioms S861.scale
#print axioms S861.constSum
#print axioms S861.mono
#print axioms S861.diffSq
#print axioms S861.cauchy
#print axioms S861.Grid.residual
#print axioms S861.Grid.young
#print axioms S861.sqScale
#print axioms S861.Grid.scLeft
#print axioms S861.Grid.scRight
#print axioms S861.Grid.weightedLayer
#print axioms S861.weighted
#print axioms S861.prefixWeight
#print axioms S861.subsetWeight
#print axioms S861.upperChord
#print axioms S861.localSquare
#print axioms S861.firstLayer
#print axioms S861.refineSum
#print axioms S861.boundary
#print axioms S861.extremes
#print axioms S861.lightEnds
#print axioms S861.heavyEnds
#print axioms S861.low
#print axioms S861.validMark
#print axioms S861.upper
#print axioms S861.restrictSum
#print axioms S861.smallData
#print axioms S861.bigData
#print axioms S861.Core.estimate
#print axioms S861.capBlock
#print axioms S861.twoSquares
#print axioms S861.oldEdgeLoss
#print axioms S861.Reading.symmetry
#print axioms S861.Reading.transfer
#print axioms S861.Reading.markProduct
#print axioms S861.oddNeighbourhood
#print axioms S861.greedy
#print axioms S861.prodBound
#print axioms S861.paired
#print axioms S861.Start.bounds
#print axioms S861.Start.take
#print axioms S861.slope
#print axioms S861.deleted
#print axioms S861.Trace.chargeBound
#print axioms S861.Trace.stopped
#print axioms S861.Base.demand
#print axioms S861.Base.estimate
#print axioms S861.fromTraces
#print axioms S861.coreProfile
#print axioms S861.thresholds
#print axioms S861.coreCounts
#print axioms S861.lowOnly
#print axioms S861.evenSlots
#print axioms S861.slotLoss
#print axioms S861.CoverStart.estimate
#print axioms S861.Cover.estimate
#print axioms S861.coverBound
#print axioms S861.needCoverage
#print axioms S861.collisions
#print axioms S861.rectangle
#print axioms S861.bEven
#print axioms S861.parityList
#print axioms S861.mates
#print axioms S861.pairCount
#print axioms S861.manyCrossings
#print axioms S861.joint
#print axioms S861.untouched
