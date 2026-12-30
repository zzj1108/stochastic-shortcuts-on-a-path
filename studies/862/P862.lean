import Std
/- Study 862. Petersen tests and component bounds. Grid and list lemmas adapted from Studies 859-861.
   Inputs for the grid, routing and incidence counts are listed in README.md. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace S862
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
    1000000*L-13500000*h ≤ 1381000000 + 24000000*max (n-144) 0 := by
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

structure Heavy where
  m : Int
  h : Int
  L : Int
  u : Int
  bounds : 0 ≤ h ∧ h ≤ m
  spec : Test m h h L
  ceiling : L ≤ 54*h

def Heavy.pay (v : Heavy) (r : Int) :=
  v.u ≤ 13500000*(v.m-v.h)+(r)*v.L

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
theorem heavyEnds (v : Heavy) (r a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (pay : v.pay r) :
    196*(a*b)*v.u ≤ (2646000000*(a*b)+(r)*735*(a*a))*v.m ∨
    196*(a*b)*v.u ≤ (r)*(735*(b*b+a*a)*v.m+3*(a*b)*(v.m*v.m)) := by
  let c := r
  have w := Int.mul_le_mul_of_nonneg_left (v.spec a b ha hb) (show 0 ≤ c from hr)
  change v.u ≤ 13500000*(v.m-v.h)+c*v.L at pay
  have k := Int.mul_le_mul_of_nonneg_left pay
    (Int.mul_nonneg (by decide : (0:Int) ≤ 196) (Int.mul_nonneg ha hb))
  let A := (2646000000*(a*b)+c*735*(a*a))*v.m
  let C := c*735*(b*b) - 2646000000*(a*b) + c*3*(a*b)*v.m
  have bound : 196*(a*b)*v.u - A ≤ C*v.h := by
    unfold A C
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
      Int.mul_left_comm c (735:Int),Int.mul_left_comm c (196:Int),Int.mul_left_comm c (3:Int),
      Int.mul_left_comm a c,Int.mul_left_comm b c,
      Int.mul_left_comm a (13500000:Int),Int.mul_left_comm b (13500000:Int)] at w k ⊢
    omega
  have e := extremes _ _ _ _ v.bounds.1 v.bounds.2 bound
  unfold A C at e
  change 196*(a*b)*v.u ≤ A ∨ _ ≤ c*_
  unfold A
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc] at e ⊢
  omega

theorem low (v : Light) (lim : v.m≤400) :
    v.u ≤ 1381000000 + 24000000*max (v.m-144) 0 := by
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

def Proper (m : Bool) (j : Int) : Prop :=
  if m then j=0 ∨ (39≤j ∧ j≤89) else j=0 ∨ (41≤j ∧ j≤96)
def rate (m : Bool) (j : Int) : Int :=
  if m then
    if 57≤j then 1314721-11220*j else 1683859-17800*j
  else
    if 50≤j then 1250000-10000*j else 1710000-19200*j

theorem rateRange (m : Bool) (j : Int) (p : Proper m j) :
    0 ≤ j ∧ j ≤ 96 ∧ 0 ≤ rate m j ∧ rate m j ≤ 2000000 ∧ (j≠0 → rate m j ≤ 1000000) := by
  cases m <;> simp [Proper,rate] at * <;> split <;> omega
def fee (m : Bool) (j d : Int) :=
  if j=0 then max (1000000*d) (2000000*d-13500000)
  else min (1000000*d) (max 13500000 (rate m j*d))
def raw (m : Bool) (j d : Int) := if 2 ≤ d then fee m j d else 0
def inc (d : Int) : Int := if 14 ≤ d then 1 else 0
def select (m : Bool) (j d : Int) : Int := if 13500000 < rate m j*d then 1 else 0
def selected (m : Bool) (j d : Int) := if 13500000 < rate m j*d then d else 0
def Small (l : List Int) := Test l.length (l.length+sum l inc) (l.length+3*sum l inc)
  (sum l (fun d => (if 14 ≤ d then 2 else 1)*d)) ∧
  (143≤l.length ∧ l.length≤145 → Refined l.length (sum l inc) (sum l (fun d => (if 14 ≤ d then 2 else 1)*d)))
def Big (m : Bool) (l : List Int) (j : Int) := Test l.length (sum l (select m j)) (sum l (select m j))
  (sum l (selected m j))

-- Connect the slot lists and the odd neighbourhoods to Edge.
-- The clipping does not assume that different starts have distinct loads.
theorem restrictSum (l : List V) (f g : V → Int) (h : ∀ x ∈ l, f x = g x) :
    sum l f = sum l g := by
  exact Int.le_antisymm (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))
    (mono l _ _ (fun i hi => by rw [h i hi];exact Int.le_refl _))


theorem smallData (m : Bool) (l : List Int) (tested : Small l) :
    ∃ v : Light, v.m=l.length ∧ v.u=sum l (fee m 0) := by
  have a := mono l (fun _ => 0) inc (by intro i _;dsimp only [inc];split <;> decide)
  have z := mono l inc (fun _ => 1) (by intro i _;dsimp only [inc];split <;> decide)
  rw [constSum] at a z
  have h := restrictSum l (fee m 0)
    (fun d => 1000000*((if 14 ≤ d then 2 else 1)*d)-13500000*inc d)
    (by intro d _;dsimp only [fee,inc];simp only [if_true];split <;> omega)
  rw [sub,scale,scale] at h
  exact ⟨⟨l.length,sum l inc,_,sum l (fee m 0),by omega,tested.1,by omega,(fun h => tested.2 (by omega))⟩,rfl,rfl⟩

theorem bigData (m : Bool) (l : List Int) (j : Int) (a : j ≠ 0)
    (valid : ∀ d ∈ l, 0 ≤ d ∧ d ≤ 54) (tested : Big m l j) :
    ∃ v : Heavy, v.m=l.length ∧ v.u=sum l (fee m j) ∧ v.pay (rate m j) := by
  have h := mono l (fee m j)
    (fun d => 13500000*(1-select m j d) + (rate m j)*selected m j d) (by
      intro d _;dsimp only [select,selected,fee]
      rw [if_neg a];split <;> simp <;> omega)
  rw [add,scale,sub,constSum,scale,Int.mul_one] at h
  have x := mono l (fun _ => 0) (select m j) (by intro d _;dsimp only [select];split <;> decide)
  have y := mono l (select m j) (fun _ => 1) (by intro d _;dsimp only [select];split <;> decide)
  rw [constSum] at x y
  have z := mono l (selected m j) (fun d => 54*select m j d) (by
    intro d hd;have := valid d hd;dsimp only [selected,select];split <;> omega)
  rw [scale] at z
  exact ⟨⟨l.length,_,_,sum l (fee m j),by omega,tested,z⟩,rfl,rfl,h⟩


-- A block may be the entire residual chart or a single component.
structure Block where
  ds : List Int
  valid : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ 54
  small : Small ds
  big : ∀ m j, Proper m j → j≠0 → Big m ds j

def size (x : Block) : Int := x.ds.length
def cost (m : Bool) (j : Int) (x : Block) := sum x.ds (fee m j)
def rent (j : Int) := 2307200*(j*j)
def OfferA (n : Int) := ∃ j : Int, Proper false j ∧
    ∀ x : Block, size x = n → cost false j x + rent j ≤ 25700000*n-2319800000
def OfferB (n : Int) := ∃ j : Int, Proper true j ∧
    (∀ x : Block, size x = n → cost true j x + rent j ≤
      24000000*n-2075000000+(if 627≤n ∧ n≤1830 then 1311000000 else 0)) ∧
    ∀ x : Block, size x ≤ n → cost true j x ≤ 24000000*size x

theorem bandA0 (n : Int) (l : 401 ≤ n) (u : n ≤ 678) : OfferA n := by
  have ok : Proper false 0 := by unfold Proper;simp
  refine ⟨0,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f⟩ := smallData false x.ds x.small
    have t := lightEnds v 2 1 (by decide) (by decide)
    have d := v.bounds
    have c := upperChord v.m 401 678 (by omega) (by omega)
    omega

theorem bandA1 (n : Int) (l : 679 ≤ n) (u : n ≤ 689) : OfferA n := by
  have ok : Proper false 41 := by unfold Proper;simp
  refine ⟨41,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 41 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 922800 at p
    have t := heavyEnds v 922800 39 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 679 689 (by omega) (by omega)
    omega

theorem bandA2 (n : Int) (l : 690 ≤ n) (u : n ≤ 732) : OfferA n := by
  have ok : Proper false 42 := by unfold Proper;simp
  refine ⟨42,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 42 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 903600 at p
    have t := heavyEnds v 903600 13 15 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 690 732 (by omega) (by omega)
    omega

theorem bandA3 (n : Int) (l : 733 ≤ n) (u : n ≤ 865) : OfferA n := by
  have ok : Proper false 46 := by unfold Proper;simp
  refine ⟨46,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 46 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 826800 at p
    have t := heavyEnds v 826800 13 17 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 733 865 (by omega) (by omega)
    omega

theorem bandA4 (n : Int) (l : 866 ≤ n) (u : n ≤ 1124) : OfferA n := by
  have ok : Proper false 51 := by unfold Proper;simp
  refine ⟨51,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 51 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 740000 at p
    have t := heavyEnds v 740000 41 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 866 1124 (by omega) (by omega)
    omega

theorem bandA5 (n : Int) (l : 1125 ≤ n) (u : n ≤ 1235) : OfferA n := by
  have ok : Proper false 62 := by unfold Proper;simp
  refine ⟨62,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 62 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 630000 at p
    have t := heavyEnds v 630000 41 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1125 1235 (by omega) (by omega)
    omega

theorem bandA6 (n : Int) (l : 1236 ≤ n) (u : n ≤ 1320) : OfferA n := by
  have ok : Proper false 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 580000 at p
    have t := heavyEnds v 580000 42 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1236 1320 (by omega) (by omega)
    omega

theorem bandA7 (n : Int) (l : 1321 ≤ n) (u : n ≤ 1425) : OfferA n := by
  have ok : Proper false 70 := by unfold Proper;simp
  refine ⟨70,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 70 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 550000 at p
    have t := heavyEnds v 550000 21 23 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1321 1425 (by omega) (by omega)
    omega

theorem bandA8 (n : Int) (l : 1426 ≤ n) (u : n ≤ 1618) : OfferA n := by
  have ok : Proper false 75 := by unfold Proper;simp
  refine ⟨75,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 75 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 500000 at p
    have t := heavyEnds v 500000 29 37 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1426 1618 (by omega) (by omega)
    omega

theorem bandA9 (n : Int) (l : 1619 ≤ n) (u : n ≤ 2102) : OfferA n := by
  have ok : Proper false 82 := by unfold Proper;simp
  refine ⟨82,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 82 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 430000 at p
    have t := heavyEnds v 430000 36 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1619 2102 (by omega) (by omega)
    omega

theorem bandA10 (n : Int) (l : 2103 ≤ n) (u : n ≤ 3953) : OfferA n := by
  have ok : Proper false 96 := by unfold Proper;simp
  refine ⟨96,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 96 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 290000 at p
    have t := heavyEnds v 290000 28 31 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 2103 3953 (by omega) (by omega)
    omega

theorem bandA11 (n : Int) (l : 3954 ≤ n) : OfferA n := by
  have ok : Proper false 96 := by unfold Proper;simp
  refine ⟨96,ok, ?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    obtain ⟨v,e,f,p⟩ := bigData false x.ds 96 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 290000 at p
    have t := v.ceiling;have d := v.bounds;unfold Heavy.pay at p
    omega

theorem chunkA0 (n : Int) (l : 401 ≤ n) (u : n ≤ 1425) : OfferA n := by
  by_cases t0 : n≤678
  · exact bandA0 n (by omega) t0
  by_cases t1 : n≤689
  · exact bandA1 n (by omega) t1
  by_cases t2 : n≤732
  · exact bandA2 n (by omega) t2
  by_cases t3 : n≤865
  · exact bandA3 n (by omega) t3
  by_cases t4 : n≤1124
  · exact bandA4 n (by omega) t4
  by_cases t5 : n≤1235
  · exact bandA5 n (by omega) t5
  by_cases t6 : n≤1320
  · exact bandA6 n (by omega) t6
  exact bandA7 n (by omega) u

theorem chunkA8 (n : Int) (l : 1426 ≤ n) : OfferA n := by
  by_cases t8 : n≤1618
  · exact bandA8 n (by omega) t8
  by_cases t9 : n≤2102
  · exact bandA9 n (by omega) t9
  by_cases t10 : n≤3953
  · exact bandA10 n (by omega) t10
  exact bandA11 n (by omega)

theorem offerA (n : Int) (l : 401 ≤ n) : OfferA n := by
  by_cases t0 : n≤1425
  · exact chunkA0 n (by omega) t0
  exact chunkA8 n (by omega)

theorem bandB0 (n : Int) (l : 401 ≤ n) (u : n ≤ 626) : OfferB n := by
  have ok : Proper true 0 := by unfold Proper;simp
  refine ⟨0,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f⟩ := smallData true x.ds x.small
    have t := lightEnds v 2 1 (by decide) (by decide)
    have d := v.bounds
    have c := upperChord v.m 401 626 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f⟩ := smallData true x.ds x.small
    have t := lightEnds v 2 1 (by decide) (by decide)
    have d := v.bounds
    have c := upperChord v.m 0 626 (by omega) (by omega)
    omega

theorem bandB1 (n : Int) (l : 627 ≤ n) (u : n ≤ 699) : OfferB n := by
  have ok : Proper true 0 := by unfold Proper;simp
  refine ⟨0,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f⟩ := smallData true x.ds x.small
    have t := lightEnds v 2 1 (by decide) (by decide)
    have d := v.bounds
    have c := upperChord v.m 627 699 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f⟩ := smallData true x.ds x.small
    have t := lightEnds v 2 1 (by decide) (by decide)
    have d := v.bounds
    have c := upperChord v.m 0 699 (by omega) (by omega)
    omega

theorem bandB2 (n : Int) (l : 700 ≤ n) (u : n ≤ 723) : OfferB n := by
  have ok : Proper true 44 := by unfold Proper;simp
  refine ⟨44,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 44 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 900659 at p
    have t := heavyEnds v 900659 43 48 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 700 723 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 44 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 900659 at p
    have t := heavyEnds v 900659 43 48 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 723 (by omega) (by omega)
    omega

theorem bandB3 (n : Int) (l : 724 ≤ n) (u : n ≤ 739) : OfferB n := by
  have ok : Proper true 45 := by unfold Proper;simp
  refine ⟨45,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 45 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 882859 at p
    have t := heavyEnds v 882859 37 41 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 724 739 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 45 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 882859 at p
    have t := heavyEnds v 882859 37 41 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 739 (by omega) (by omega)
    omega

theorem bandB4 (n : Int) (l : 740 ≤ n) (u : n ≤ 751) : OfferB n := by
  have ok : Proper true 46 := by unfold Proper;simp
  refine ⟨46,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 46 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 865059 at p
    have t := heavyEnds v 865059 38 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 740 751 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 46 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 865059 at p
    have t := heavyEnds v 865059 38 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 751 (by omega) (by omega)
    omega

theorem bandB5 (n : Int) (l : 752 ≤ n) (u : n ≤ 759) : OfferB n := by
  have ok : Proper true 46 := by unfold Proper;simp
  refine ⟨46,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 46 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 865059 at p
    have t := heavyEnds v 865059 35 38 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 752 759 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 46 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 865059 at p
    have t := heavyEnds v 865059 35 38 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 759 (by omega) (by omega)
    omega

theorem bandB6 (n : Int) (l : 760 ≤ n) (u : n ≤ 768) : OfferB n := by
  have ok : Proper true 47 := by unfold Proper;simp
  refine ⟨47,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 47 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 847259 at p
    have t := heavyEnds v 847259 43 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 760 768 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 47 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 847259 at p
    have t := heavyEnds v 847259 43 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 768 (by omega) (by omega)
    omega

theorem bandB7 (n : Int) (l : 769 ≤ n) (u : n ≤ 775) : OfferB n := by
  have ok : Proper true 47 := by unfold Proper;simp
  refine ⟨47,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 47 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 847259 at p
    have t := heavyEnds v 847259 19 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 769 775 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 47 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 847259 at p
    have t := heavyEnds v 847259 19 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 775 (by omega) (by omega)
    omega

theorem bandB8 (n : Int) (l : 776 ≤ n) (u : n ≤ 781) : OfferB n := by
  have ok : Proper true 48 := by unfold Proper;simp
  refine ⟨48,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 41 48 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 776 781 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 41 48 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 781 (by omega) (by omega)
    omega

theorem bandB9 (n : Int) (l : 782 ≤ n) (u : n ≤ 789) : OfferB n := by
  have ok : Proper true 48 := by unfold Proper;simp
  refine ⟨48,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 7 8 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 782 789 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 7 8 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 789 (by omega) (by omega)
    omega

theorem bandB10 (n : Int) (l : 790 ≤ n) (u : n ≤ 796) : OfferB n := by
  have ok : Proper true 48 := by unfold Proper;simp
  refine ⟨48,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 9 10 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 790 796 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 48 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 829459 at p
    have t := heavyEnds v 829459 9 10 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 796 (by omega) (by omega)
    omega

theorem bandB11 (n : Int) (l : 797 ≤ n) (u : n ≤ 805) : OfferB n := by
  have ok : Proper true 49 := by unfold Proper;simp
  refine ⟨49,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 49 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 811659 at p
    have t := heavyEnds v 811659 17 20 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 797 805 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 49 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 811659 at p
    have t := heavyEnds v 811659 17 20 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 805 (by omega) (by omega)
    omega

theorem bandB12 (n : Int) (l : 806 ≤ n) (u : n ≤ 816) : OfferB n := by
  have ok : Proper true 49 := by unfold Proper;simp
  refine ⟨49,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 49 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 811659 at p
    have t := heavyEnds v 811659 22 25 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 806 816 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 49 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 811659 at p
    have t := heavyEnds v 811659 22 25 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 816 (by omega) (by omega)
    omega

theorem bandB13 (n : Int) (l : 817 ≤ n) (u : n ≤ 830) : OfferB n := by
  have ok : Proper true 50 := by unfold Proper;simp
  refine ⟨50,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 50 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 793859 at p
    have t := heavyEnds v 793859 37 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 817 830 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 50 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 793859 at p
    have t := heavyEnds v 793859 37 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 830 (by omega) (by omega)
    omega

theorem bandB14 (n : Int) (l : 831 ≤ n) (u : n ≤ 847) : OfferB n := by
  have ok : Proper true 51 := by unfold Proper;simp
  refine ⟨51,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 51 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 776059 at p
    have t := heavyEnds v 776059 17 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 831 847 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 51 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 776059 at p
    have t := heavyEnds v 776059 17 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 847 (by omega) (by omega)
    omega

theorem bandB15 (n : Int) (l : 848 ≤ n) (u : n ≤ 873) : OfferB n := by
  have ok : Proper true 51 := by unfold Proper;simp
  refine ⟨51,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 51 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 776059 at p
    have t := heavyEnds v 776059 13 15 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 848 873 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 51 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 776059 at p
    have t := heavyEnds v 776059 13 15 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 873 (by omega) (by omega)
    omega

theorem bandB16 (n : Int) (l : 874 ≤ n) (u : n ≤ 919) : OfferB n := by
  have ok : Proper true 53 := by unfold Proper;simp
  refine ⟨53,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 53 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 740459 at p
    have t := heavyEnds v 740459 35 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 874 919 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 53 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 740459 at p
    have t := heavyEnds v 740459 35 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 919 (by omega) (by omega)
    omega

theorem bandB17 (n : Int) (l : 920 ≤ n) (u : n ≤ 1009) : OfferB n := by
  have ok : Proper true 55 := by unfold Proper;simp
  refine ⟨55,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 55 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 704859 at p
    have t := heavyEnds v 704859 37 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 920 1009 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 55 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 704859 at p
    have t := heavyEnds v 704859 37 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1009 (by omega) (by omega)
    omega

theorem bandB18 (n : Int) (l : 1010 ≤ n) (u : n ≤ 1111) : OfferB n := by
  have ok : Proper true 57 := by unfold Proper;simp
  refine ⟨57,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 57 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 675181 at p
    have t := heavyEnds v 675181 11 12 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1010 1111 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 57 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 675181 at p
    have t := heavyEnds v 675181 11 12 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1111 (by omega) (by omega)
    omega

theorem bandB19 (n : Int) (l : 1112 ≤ n) (u : n ≤ 1154) : OfferB n := by
  have ok : Proper true 61 := by unfold Proper;simp
  refine ⟨61,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 61 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 630301 at p
    have t := heavyEnds v 630301 38 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1112 1154 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 61 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 630301 at p
    have t := heavyEnds v 630301 38 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1154 (by omega) (by omega)
    omega

theorem bandB20 (n : Int) (l : 1155 ≤ n) (u : n ≤ 1179) : OfferB n := by
  have ok : Proper true 62 := by unfold Proper;simp
  refine ⟨62,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 62 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 619081 at p
    have t := heavyEnds v 619081 13 14 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1155 1179 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 62 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 619081 at p
    have t := heavyEnds v 619081 13 14 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1179 (by omega) (by omega)
    omega

theorem bandB21 (n : Int) (l : 1180 ≤ n) (u : n ≤ 1196) : OfferB n := by
  have ok : Proper true 63 := by unfold Proper;simp
  refine ⟨63,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 63 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 607861 at p
    have t := heavyEnds v 607861 11 12 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1180 1196 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 63 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 607861 at p
    have t := heavyEnds v 607861 11 12 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1196 (by omega) (by omega)
    omega

theorem bandB22 (n : Int) (l : 1197 ≤ n) (u : n ≤ 1208) : OfferB n := by
  have ok : Proper true 64 := by unfold Proper;simp
  refine ⟨64,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 64 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 596641 at p
    have t := heavyEnds v 596641 29 33 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1197 1208 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 64 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 596641 at p
    have t := heavyEnds v 596641 29 33 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1208 (by omega) (by omega)
    omega

theorem bandB23 (n : Int) (l : 1209 ≤ n) (u : n ≤ 1217) : OfferB n := by
  have ok : Proper true 64 := by unfold Proper;simp
  refine ⟨64,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 64 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 596641 at p
    have t := heavyEnds v 596641 43 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1209 1217 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 64 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 596641 at p
    have t := heavyEnds v 596641 43 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1217 (by omega) (by omega)
    omega

theorem bandB24 (n : Int) (l : 1218 ≤ n) (u : n ≤ 1222) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 40 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1218 1222 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 40 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1222 (by omega) (by omega)
    omega

theorem bandB25 (n : Int) (l : 1223 ≤ n) (u : n ≤ 1228) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 13 15 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1223 1228 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 13 15 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1228 (by omega) (by omega)
    omega

theorem bandB26 (n : Int) (l : 1229 ≤ n) (u : n ≤ 1234) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 31 35 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1229 1234 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 31 35 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1234 (by omega) (by omega)
    omega

theorem bandB27 (n : Int) (l : 1235 ≤ n) (u : n ≤ 1239) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 19 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1235 1239 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 19 21 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1239 (by omega) (by omega)
    omega

theorem bandB28 (n : Int) (l : 1240 ≤ n) (u : n ≤ 1242) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 23 25 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1240 1242 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 23 25 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1242 (by omega) (by omega)
    omega

theorem bandB29 (n : Int) (l : 1243 ≤ n) (u : n ≤ 1244) : OfferB n := by
  have ok : Proper true 65 := by unfold Proper;simp
  refine ⟨65,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 40 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1243 1244 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 65 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 585421 at p
    have t := heavyEnds v 585421 40 43 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1244 (by omega) (by omega)
    omega

theorem bandB30 (n : Int) (l : 1245 ≤ n) (u : n ≤ 1245) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 16 19 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1245 1245 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 16 19 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1245 (by omega) (by omega)
    omega

theorem bandB31 (n : Int) (l : 1246 ≤ n) (u : n ≤ 1247) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 38 45 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1246 1247 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 38 45 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1247 (by omega) (by omega)
    omega

theorem bandB32 (n : Int) (l : 1248 ≤ n) (u : n ≤ 1250) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 23 27 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1248 1250 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 23 27 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1250 (by omega) (by omega)
    omega

theorem bandB33 (n : Int) (l : 1251 ≤ n) (u : n ≤ 1254) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 31 36 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1251 1254 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 31 36 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1254 (by omega) (by omega)
    omega

theorem bandB34 (n : Int) (l : 1255 ≤ n) (u : n ≤ 1258) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 41 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1255 1258 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 41 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1258 (by omega) (by omega)
    omega

theorem bandB35 (n : Int) (l : 1259 ≤ n) (u : n ≤ 1262) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 39 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1259 1262 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 39 44 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1262 (by omega) (by omega)
    omega

theorem bandB36 (n : Int) (l : 1263 ≤ n) (u : n ≤ 1265) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 44 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1263 1265 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 44 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1265 (by omega) (by omega)
    omega

theorem bandB37 (n : Int) (l : 1266 ≤ n) (u : n ≤ 1268) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 10 11 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1266 1268 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 10 11 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1268 (by omega) (by omega)
    omega

theorem bandB38 (n : Int) (l : 1269 ≤ n) (u : n ≤ 1270) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 45 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1269 1270 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 45 49 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1270 (by omega) (by omega)
    omega

theorem bandB39 (n : Int) (l : 1271 ≤ n) (u : n ≤ 1271) : OfferB n := by
  have ok : Proper true 66 := by unfold Proper;simp
  refine ⟨66,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 12 13 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1271 1271 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 66 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 574201 at p
    have t := heavyEnds v 574201 12 13 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1271 (by omega) (by omega)
    omega

theorem bandB40 (n : Int) (l : 1272 ≤ n) (u : n ≤ 1272) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 39 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1272 1272 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 39 47 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1272 (by omega) (by omega)
    omega

theorem bandB41 (n : Int) (l : 1273 ≤ n) (u : n ≤ 1273) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 5 6 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1273 1273 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 5 6 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1273 (by omega) (by omega)
    omega

theorem bandB42 (n : Int) (l : 1274 ≤ n) (u : n ≤ 1276) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 31 37 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1274 1276 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 31 37 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1276 (by omega) (by omega)
    omega

theorem bandB43 (n : Int) (l : 1277 ≤ n) (u : n ≤ 1281) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 39 46 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1277 1281 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 39 46 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1281 (by omega) (by omega)
    omega

theorem bandB44 (n : Int) (l : 1282 ≤ n) (u : n ≤ 1287) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 19 22 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1282 1287 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 19 22 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1287 (by omega) (by omega)
    omega

theorem bandB45 (n : Int) (l : 1288 ≤ n) (u : n ≤ 1293) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 15 17 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1288 1293 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 15 17 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1293 (by omega) (by omega)
    omega

theorem bandB46 (n : Int) (l : 1294 ≤ n) (u : n ≤ 1299) : OfferB n := by
  have ok : Proper true 67 := by unfold Proper;simp
  refine ⟨67,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 37 41 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1294 1299 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 67 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 562981 at p
    have t := heavyEnds v 562981 37 41 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1299 (by omega) (by omega)
    omega

theorem bandB47 (n : Int) (l : 1300 ≤ n) (u : n ≤ 1306) : OfferB n := by
  have ok : Proper true 68 := by unfold Proper;simp
  refine ⟨68,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 14 17 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1300 1306 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 14 17 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1306 (by omega) (by omega)
    omega

theorem bandB48 (n : Int) (l : 1307 ≤ n) (u : n ≤ 1317) : OfferB n := by
  have ok : Proper true 68 := by unfold Proper;simp
  refine ⟨68,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 11 13 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1307 1317 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 11 13 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1317 (by omega) (by omega)
    omega

theorem bandB49 (n : Int) (l : 1318 ≤ n) (u : n ≤ 1330) : OfferB n := by
  have ok : Proper true 68 := by unfold Proper;simp
  refine ⟨68,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 37 42 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1318 1330 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 68 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 551761 at p
    have t := heavyEnds v 551761 37 42 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1330 (by omega) (by omega)
    omega

theorem bandB50 (n : Int) (l : 1331 ≤ n) (u : n ≤ 1349) : OfferB n := by
  have ok : Proper true 69 := by unfold Proper;simp
  refine ⟨69,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 69 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 540541 at p
    have t := heavyEnds v 540541 33 40 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1331 1349 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 69 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 540541 at p
    have t := heavyEnds v 540541 33 40 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1349 (by omega) (by omega)
    omega

theorem bandB51 (n : Int) (l : 1350 ≤ n) (u : n ≤ 1372) : OfferB n := by
  have ok : Proper true 69 := by unfold Proper;simp
  refine ⟨69,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 69 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 540541 at p
    have t := heavyEnds v 540541 31 35 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1350 1372 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 69 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 540541 at p
    have t := heavyEnds v 540541 31 35 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1372 (by omega) (by omega)
    omega

theorem bandB52 (n : Int) (l : 1373 ≤ n) (u : n ≤ 1411) : OfferB n := by
  have ok : Proper true 70 := by unfold Proper;simp
  refine ⟨70,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 70 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 529321 at p
    have t := heavyEnds v 529321 31 36 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1373 1411 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 70 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 529321 at p
    have t := heavyEnds v 529321 31 36 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1411 (by omega) (by omega)
    omega

theorem bandB53 (n : Int) (l : 1412 ≤ n) (u : n ≤ 1481) : OfferB n := by
  have ok : Proper true 72 := by unfold Proper;simp
  refine ⟨72,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 72 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 506881 at p
    have t := heavyEnds v 506881 18 23 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1412 1481 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 72 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 506881 at p
    have t := heavyEnds v 506881 18 23 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1481 (by omega) (by omega)
    omega

theorem bandB54 (n : Int) (l : 1482 ≤ n) (u : n ≤ 1617) : OfferB n := by
  have ok : Proper true 74 := by unfold Proper;simp
  refine ⟨74,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 74 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 484441 at p
    have t := heavyEnds v 484441 4 5 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1482 1617 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 74 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 484441 at p
    have t := heavyEnds v 484441 4 5 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1617 (by omega) (by omega)
    omega

theorem bandB55 (n : Int) (l : 1618 ≤ n) (u : n ≤ 1830) : OfferB n := by
  have ok : Proper true 78 := by unfold Proper;simp
  refine ⟨78,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_pos (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 78 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 439561 at p
    have t := heavyEnds v 439561 8 11 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1618 1830 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 78 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 439561 at p
    have t := heavyEnds v 439561 8 11 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1830 (by omega) (by omega)
    omega

theorem bandB56 (n : Int) (l : 1831 ≤ n) (u : n ≤ 1846) : OfferB n := by
  have ok : Proper true 81 := by unfold Proper;simp
  refine ⟨81,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 81 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 405901 at p
    have t := heavyEnds v 405901 13 18 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1831 1846 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 81 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 405901 at p
    have t := heavyEnds v 405901 13 18 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1846 (by omega) (by omega)
    omega

theorem bandB57 (n : Int) (l : 1847 ≤ n) (u : n ≤ 1936) : OfferB n := by
  have ok : Proper true 82 := by unfold Proper;simp
  refine ⟨82,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 82 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 394681 at p
    have t := heavyEnds v 394681 33 50 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1847 1936 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 82 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 394681 at p
    have t := heavyEnds v 394681 33 50 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 1936 (by omega) (by omega)
    omega

theorem bandB58 (n : Int) (l : 1937 ≤ n) (u : n ≤ 2343) : OfferB n := by
  have ok : Proper true 85 := by unfold Proper;simp
  refine ⟨85,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 85 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 361021 at p
    have t := heavyEnds v 361021 17 28 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 1937 2343 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 85 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 361021 at p
    have t := heavyEnds v 361021 17 28 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 2343 (by omega) (by omega)
    omega

theorem bandB59 (n : Int) (l : 2344 ≤ n) (u : n ≤ 3123) : OfferB n := by
  have ok : Proper true 89 := by unfold Proper;simp
  refine ⟨89,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 89 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 316141 at p
    have t := heavyEnds v 316141 1 1 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 2344 3123 (by omega) (by omega)
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 89 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 316141 at p
    have t := heavyEnds v 316141 1 1 (by decide) (by decide) (by decide) p
    have d := v.bounds
    have c := upperChord v.m 0 3123 (by omega) (by omega)
    omega

theorem bandB60 (n : Int) (l : 3124 ≤ n) : OfferB n := by
  have ok : Proper true 89 := by unfold Proper;simp
  refine ⟨89,ok, ?_,?_⟩
  · intro x hx
    unfold size at hx
    unfold cost rent
    rw [if_neg (by omega)]
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 89 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 316141 at p
    have t := v.ceiling;have d := v.bounds;unfold Heavy.pay at p
    omega
  · intro x hx
    unfold size at hx
    unfold cost size
    obtain ⟨v,e,f,p⟩ := bigData true x.ds 89 (by decide) x.valid (x.big _ _ ok (by decide))
    change v.pay 316141 at p
    have t := v.ceiling;have d := v.bounds;unfold Heavy.pay at p
    omega

theorem chunkB0 (n : Int) (l : 401 ≤ n) (u : n ≤ 775) : OfferB n := by
  by_cases t0 : n≤626
  · exact bandB0 n (by omega) t0
  by_cases t1 : n≤699
  · exact bandB1 n (by omega) t1
  by_cases t2 : n≤723
  · exact bandB2 n (by omega) t2
  by_cases t3 : n≤739
  · exact bandB3 n (by omega) t3
  by_cases t4 : n≤751
  · exact bandB4 n (by omega) t4
  by_cases t5 : n≤759
  · exact bandB5 n (by omega) t5
  by_cases t6 : n≤768
  · exact bandB6 n (by omega) t6
  exact bandB7 n (by omega) u

theorem chunkB8 (n : Int) (l : 776 ≤ n) (u : n ≤ 873) : OfferB n := by
  by_cases t8 : n≤781
  · exact bandB8 n (by omega) t8
  by_cases t9 : n≤789
  · exact bandB9 n (by omega) t9
  by_cases t10 : n≤796
  · exact bandB10 n (by omega) t10
  by_cases t11 : n≤805
  · exact bandB11 n (by omega) t11
  by_cases t12 : n≤816
  · exact bandB12 n (by omega) t12
  by_cases t13 : n≤830
  · exact bandB13 n (by omega) t13
  by_cases t14 : n≤847
  · exact bandB14 n (by omega) t14
  exact bandB15 n (by omega) u

theorem chunkB16 (n : Int) (l : 874 ≤ n) (u : n ≤ 1217) : OfferB n := by
  by_cases t16 : n≤919
  · exact bandB16 n (by omega) t16
  by_cases t17 : n≤1009
  · exact bandB17 n (by omega) t17
  by_cases t18 : n≤1111
  · exact bandB18 n (by omega) t18
  by_cases t19 : n≤1154
  · exact bandB19 n (by omega) t19
  by_cases t20 : n≤1179
  · exact bandB20 n (by omega) t20
  by_cases t21 : n≤1196
  · exact bandB21 n (by omega) t21
  by_cases t22 : n≤1208
  · exact bandB22 n (by omega) t22
  exact bandB23 n (by omega) u

theorem chunkB24 (n : Int) (l : 1218 ≤ n) (u : n ≤ 1247) : OfferB n := by
  by_cases t24 : n≤1222
  · exact bandB24 n (by omega) t24
  by_cases t25 : n≤1228
  · exact bandB25 n (by omega) t25
  by_cases t26 : n≤1234
  · exact bandB26 n (by omega) t26
  by_cases t27 : n≤1239
  · exact bandB27 n (by omega) t27
  by_cases t28 : n≤1242
  · exact bandB28 n (by omega) t28
  by_cases t29 : n≤1244
  · exact bandB29 n (by omega) t29
  by_cases t30 : n≤1245
  · exact bandB30 n (by omega) t30
  exact bandB31 n (by omega) u

theorem chunkB32 (n : Int) (l : 1248 ≤ n) (u : n ≤ 1271) : OfferB n := by
  by_cases t32 : n≤1250
  · exact bandB32 n (by omega) t32
  by_cases t33 : n≤1254
  · exact bandB33 n (by omega) t33
  by_cases t34 : n≤1258
  · exact bandB34 n (by omega) t34
  by_cases t35 : n≤1262
  · exact bandB35 n (by omega) t35
  by_cases t36 : n≤1265
  · exact bandB36 n (by omega) t36
  by_cases t37 : n≤1268
  · exact bandB37 n (by omega) t37
  by_cases t38 : n≤1270
  · exact bandB38 n (by omega) t38
  exact bandB39 n (by omega) u

theorem chunkB40 (n : Int) (l : 1272 ≤ n) (u : n ≤ 1306) : OfferB n := by
  by_cases t40 : n≤1272
  · exact bandB40 n (by omega) t40
  by_cases t41 : n≤1273
  · exact bandB41 n (by omega) t41
  by_cases t42 : n≤1276
  · exact bandB42 n (by omega) t42
  by_cases t43 : n≤1281
  · exact bandB43 n (by omega) t43
  by_cases t44 : n≤1287
  · exact bandB44 n (by omega) t44
  by_cases t45 : n≤1293
  · exact bandB45 n (by omega) t45
  by_cases t46 : n≤1299
  · exact bandB46 n (by omega) t46
  exact bandB47 n (by omega) u

theorem chunkB48 (n : Int) (l : 1307 ≤ n) (u : n ≤ 1830) : OfferB n := by
  by_cases t48 : n≤1317
  · exact bandB48 n (by omega) t48
  by_cases t49 : n≤1330
  · exact bandB49 n (by omega) t49
  by_cases t50 : n≤1349
  · exact bandB50 n (by omega) t50
  by_cases t51 : n≤1372
  · exact bandB51 n (by omega) t51
  by_cases t52 : n≤1411
  · exact bandB52 n (by omega) t52
  by_cases t53 : n≤1481
  · exact bandB53 n (by omega) t53
  by_cases t54 : n≤1617
  · exact bandB54 n (by omega) t54
  exact bandB55 n (by omega) u

theorem chunkB56 (n : Int) (l : 1831 ≤ n) : OfferB n := by
  by_cases t56 : n≤1846
  · exact bandB56 n (by omega) t56
  by_cases t57 : n≤1936
  · exact bandB57 n (by omega) t57
  by_cases t58 : n≤2343
  · exact bandB58 n (by omega) t58
  by_cases t59 : n≤3123
  · exact bandB59 n (by omega) t59
  exact bandB60 n (by omega)

theorem offerB (n : Int) (l : 401 ≤ n) : OfferB n := by
  by_cases t0 : n≤775
  · exact chunkB0 n (by omega) t0
  by_cases t8 : n≤873
  · exact chunkB8 n (by omega) t8
  by_cases t16 : n≤1217
  · exact chunkB16 n (by omega) t16
  by_cases t24 : n≤1247
  · exact chunkB24 n (by omega) t24
  by_cases t32 : n≤1271
  · exact chunkB32 n (by omega) t32
  by_cases t40 : n≤1306
  · exact chunkB40 n (by omega) t40
  by_cases t48 : n≤1830
  · exact chunkB48 n (by omega) t48
  exact chunkB56 n (by omega)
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


theorem prodBound (m : Bool) (j k : Int) (a : Proper m j) (z : Proper m k) :
    0 ≤ j*k ∧ j*k ≤ 9216 := by
  have u := rateRange m j a
  have v := rateRange m k z
  have p := Int.mul_le_mul_of_nonneg_right u.2.1 v.1
  have y := Int.mul_nonneg u.1 v.1
  omega

theorem compatible (m : Bool) (j k : Int) (a : Proper m j) (z : Proper m k) :
    2000000-200*(j*k) ≤ rate m j + rate m k := by
  cases m <;> simp only [Proper,rate,Bool.false_eq_true,if_false,if_true] at *
  · split <;> split
    · have h := Int.mul_nonneg (show 0 ≤ j-50 by omega) (show 0 ≤ k-50 by omega)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm j 50] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 96-j by omega) (show 0 ≤ 50-k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm j 50] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 50-j by omega) (show 0 ≤ 96-k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm j 96] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 50-j by omega) (show 0 ≤ 50-k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm j 50] at h;omega
  · split <;> split
    · have h := Int.mul_nonneg (show 0 ≤ 10*j-561 by omega) (show 0 ≤ 10*k-561 by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm j 561,Int.mul_left_comm j 10] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 89-j by omega) (show 0 ≤ 561-10*k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm j 561,Int.mul_left_comm j 10] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 561-10*j by omega) (show 0 ≤ 89-k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm j 89] at h;omega
    · have h := Int.mul_nonneg (show 0 ≤ 561-10*j by omega) (show 0 ≤ 561-10*k by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm j 561,Int.mul_left_comm j 10] at h;omega

theorem paired (m : Bool) (j k d : Int) (a : Proper m j) (z : Proper m k) (p : 0 ≤ d) :
    (2000000-200*(j*k))*b d ≤ raw m j d + raw m k d := by
  by_cases u : 2 ≤ d
  · unfold raw
    rw [if_pos u,if_pos u]
    have L := prodBound m j k a z
    have r := Int.mul_le_mul_of_nonneg_left (show b d ≤ d by unfold b;omega)
      (show 0 ≤ 2000000-200*(j*k) by omega)
    apply Int.le_trans r
    unfold fee
    by_cases x : j=0
    · rw [if_pos x,x,Int.zero_mul];split <;> omega
    by_cases y : k=0
    · rw [if_pos y,y,Int.mul_zero];split <;> omega
    rw [if_neg x,if_neg y]
    have v := Int.mul_le_mul_of_nonneg_right (compatible m j k a z) p
    have vj := Int.mul_le_mul_of_nonneg_right ((rateRange m j a).2.2.2.2 x) p
    have vk := Int.mul_le_mul_of_nonneg_right ((rateRange m k z).2.2.2.2 y) p
    rw [Int.add_mul] at v;omega
  · have e : b d = 0 := by unfold b;omega
    simp [e,raw,u]
structure Start where
  m : Bool
  slots : List Int
  j : Int
  k : Int
  marks : Proper m j ∧ Proper m k
  pos : ∀ d ∈ slots, 0 ≤ d
  cap : sum slots id ≤ 55
namespace Start
def even (t : Start) := sum t.slots b
def prod (t : Start) := t.j*t.k
def price (t : Start) := sum t.slots (fun d => raw t.m t.j d + raw t.m t.k d)
theorem bounds (t : Start) : 0 ≤ t.even ∧ t.even ≤ 54 := by
  have z := mono t.slots (fun _ => 0) b (by
    intro d hd;have := t.pos d hd;dsimp only [b];omega)
  rw [constSum,Int.mul_zero] at z
  exact ⟨z,capBlock t.slots t.cap⟩
theorem take (t : Start) (v : Int) (h : v ≤ t.even) :
    2000000*v ≤ t.price + 200*(v*t.prod) := by
  have p := mono t.slots (fun d => (2000000-200*(t.j*t.k))*b d)
    (fun d => raw t.m t.j d + raw t.m t.k d) (fun d hd => paired t.m _ _ _ t.marks.1 t.marks.2 (t.pos d hd))
  rw [scale] at p
  have e := prodBound t.m _ _ t.marks.1 t.marks.2
  have q := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 2000000-200*(t.j*t.k) by omega)
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm (t.j*t.k)] at q
  unfold price prod;unfold even at q;omega
end Start
-- A vertex account is (final or deletion degree, neighbours lost earlier).
-- The remaining vertices use degree at the stopping time.
theorem slope (m : Bool) (j d t : Int) (a : Proper m j) (p : 0 ≤ d) (z : 0 ≤ t) :
    raw m j (d+t) ≤ fee m j d + 2000000*t := by
  have c := rateRange m j a
  have h := Int.mul_le_mul_of_nonneg_right (show rate m j ≤ 2000000 by
    omega) z
  have w := Int.mul_nonneg (show 0 ≤ rate m j by omega) p
  unfold raw fee
  rw [Int.mul_add (rate m j)]
  split <;> split <;> omega

theorem deleted (m : Bool) (j d t : Int) (a : Proper m j) (p : 0 ≤ d) (h : d ≤ 13) (z : 0 ≤ t) :
    raw m j (d+t) ≤ 1000000*d + 2000000*t := by
  have r := slope m j d t a p z
  unfold fee at r; split at r <;> omega

structure Record where
  d : Int
  t : Int
  nn : 0 ≤ d ∧ 0 ≤ t

def pay (m : Bool) (j : Int) (v : Record) := raw m j (v.d+v.t)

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

theorem estimate : 6272000000 ≤ o.cost + 8000000*o.p + 41200*o.marks := by
  obtain ⟨v,hv,h⟩ := greedy o.cells (fun i => (o.t i).even) o.unique
    (fun i _ => (o.t i).bounds.1) 3136 (by decide)
  have d := o.demand;have p := o.nn
  have u := oldEdgeLoss o.cells v (fun i => (o.t i).prod) o.A o.B o.pos (by omega)
    (fun i hi => ⟨(hv i hi).1,Int.le_trans (hv i hi).2 (o.t i).bounds.2⟩) o.rect
  have z := mono o.cells (fun i => 2000000*v i)
    (fun i => (o.t i).price + 200*(v i*(o.t i).prod))
    (fun i hi => (o.t i).take _ (hv i hi).2)
  rw [scale,add,scale] at z
  unfold cost marks;dsimp only [dot] at u;omega
end Base

theorem wholeA (x : Block) :
    ∃ j : Int, Proper false j ∧
    cost false j x + rent j ≤ 1381000000+25700000*max (size x-144) 0 := by
  by_cases a : size x ≤ 400
  · refine ⟨0,by simp [Proper],?_⟩
    obtain ⟨v,e,f⟩ := smallData false x.ds x.small
    unfold cost rent size;unfold size at a
    have := low v (by omega);omega
  obtain ⟨j,p,q⟩ := offerA (size x) (by omega)
  exact ⟨j,p,by have := q x rfl;omega⟩

theorem wholeB (x : Block) (a : size x ≤ 626) :
    cost true 0 x + rent 0 ≤ 1381000000+24000000*max (size x-144) 0 := by
  by_cases b : size x ≤ 400
  · obtain ⟨v,e,f⟩ := smallData true x.ds x.small
    unfold cost rent size;unfold size at b
    have := low v (by omega);omega
  obtain ⟨v,e,f⟩ := smallData true x.ds x.small
  unfold cost rent size;unfold size at a b
  have t := lightEnds v 2 1 (by decide) (by decide)
  have c := upperChord v.m 401 626 (by omega) (by omega)
  omega

theorem tiny (x : Block) (a : size x ≤ 626) :
    cost true 0 x ≤ 20670000*size x := by
  obtain ⟨v,e,f⟩ := smallData true x.ds x.small
  unfold cost size;unfold size at a
  have t := lightEnds v 2 1 (by decide) (by decide)
  have d := v.bounds
  have c := upperChord v.m 0 626 (by omega) (by omega)
  omega

theorem fragmented (l : List Block) (h : ∀ x ∈ l, size x ≤ 626) (b : 627 ≤ sum l size) :
    sum l (cost true 0) + rent 0 ≤ 24000000*sum l size - 2075000000 := by
  have t := mono l _ _ (fun x hx => tiny x (h x hx))
  rw [scale] at t;unfold rent;omega

def sparse (x : Block) := sum x.ds id ≤ 15*size x
theorem modest (x : Block) (h : sparse x) : cost true 39 x ≤ 15000000*size x := by
  have t := mono x.ds (fee true 39) (fun v => 1000000*id v)
    (by intro v _;simp only [fee,id];rw [if_neg (by decide)];omega)
  rw [scale] at t;unfold sparse at h;unfold cost;omega
theorem avoidWindow (x : Block) (l : List Block) (h : 627 ≤ size x)
    (u : sparse x) (v : ∀ y ∈ l, 627 ≤ size y → sparse y) :
    sum (x::l) (cost true 39) + rent 39 ≤ 24000000*sum (x::l) size-2075000000 := by
  have r := mono l (cost true 39) (fun y => 24000000*size y) (by
    intro y hy;dsimp only
    have nn : 0 ≤ size y := by unfold size;omega
    by_cases a : 627 ≤ size y
    · have := modest y (v y hy a);omega
    have p := tiny y (by omega)
    have q := mono y.ds (fee true 39) (fee true 0) (by
      intro d _;simp only [fee];rw [if_neg (by decide),if_pos trivial];omega)
    unfold cost at p ⊢;omega)
  rw [scale] at r
  have t := modest x u
  unfold rent;rw [cons,cons];omega

theorem largest (x : Block) (l : List Block) (h : 627 ≤ size x)
    (u : ∀ y ∈ l, size y ≤ size x) :
    ∃ j, Proper true j ∧ sum (x::l) (cost true j) + rent j ≤
      24000000*sum (x::l) size-2075000000+(if size x ≤ 1830 then 1311000000 else 0) := by
  obtain ⟨j,p,q,r⟩ := offerB (size x) (by omega)
  have a := q x rfl
  have t := mono l _ _ (fun y hy => r y (u y hy))
  rw [scale] at t
  refine ⟨j,p,?_⟩
  rw [cons,cons];split <;> split at a <;> omega

def unusual (l : List Block) : Prop :=
  (∀ x ∈ l, size x ≤ 1830) ∧ ∃ x ∈ l, 627 ≤ size x ∧ ¬sparse x

theorem components (x : Block) (l : List Block) (h : 627 ≤ sum (x::l) size)
    (u : ∀ y ∈ l, size y ≤ size x) (w : Int) (flag : w=0 ∨ w=1)
    (recorded : unusual (x::l) ↔ w=1) :
    ∃ j, Proper true j ∧ sum (x::l) (cost true j) + rent j ≤
      24000000*sum (x::l) size-2075000000+1311000000*w := by
  by_cases b : size x ≤ 626
  · have f := fragmented (x::l) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact b
      · have := u y hy;omega) h
    exact ⟨0,by simp [Proper],by omega⟩
  obtain ⟨j,p,q⟩ := largest x l (by omega) u
  by_cases d : size x ≤ 1830 ∧ w=0
  · have s : ∀ y ∈ x::l, 627 ≤ size y → sparse y := by
      intro y hy cy
      apply Classical.byContradiction;intro bad
      have t : unusual (x::l) := by
        refine ⟨?_,y,hy,cy,bad⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact d.1
        · have := u z hz;omega
      have := recorded.mp t;omega
    have r := avoidWindow x l (by omega) (s x (by simp) (by omega))
      (fun y hy => s y (List.mem_cons_of_mem _ hy))
    exact ⟨39,by simp [Proper],by omega⟩
  exact ⟨j,p,by split at q <;> omega⟩

-- Traces use one list of survivor degrees. Component sums are invariant under
-- concatenating their degree lists in any order. The budget is supplied by
-- wholeA, wholeB or components, according to the stopping rule.
structure Trace where
  m : Bool
  j : Int
  ok : Proper m j
  stay : List Record
  gone : List Record
  ledger : sum stay Record.t + sum gone Record.t = sum gone Record.d
  degrees : ∀ v ∈ gone, v.d ≤ 8

namespace Trace
def original (t : Trace) := sum t.stay (pay t.m t.j) + sum t.gone (pay t.m t.j)
def old (t : Trace) := max ((t.stay.length:Int)+t.gone.length-144) 0
def now (t : Trace) := max ((t.stay.length:Int)-144) 0
def cut (t : Trace) := sum t.gone Record.d
def marks (t : Trace) := t.j*t.j
def charge (t : Trace) := sum t.stay (fun v => fee t.m t.j v.d)

theorem account (t : Trace) :
    t.original ≤ t.charge + 3000000*t.cut ∧ t.cut ≤ 8*(t.gone.length:Int) := by
  have a := mono t.stay (pay t.m t.j)
    (fun v => fee t.m t.j v.d + 2000000*v.t)
    (fun v _ => slope _ _ _ _ t.ok v.nn.1 v.nn.2)
  have g := mono t.gone (pay t.m t.j)
    (fun v => 1000000*v.d + 2000000*v.t)
    (fun v hv => deleted _ _ _ _ t.ok v.nn.1 (by have := t.degrees v hv;omega) v.nn.2)
  have h := mono t.gone Record.d (fun _ => 8) t.degrees
  rw [constSum] at h
  rw [add,scale] at a
  rw [add,scale,scale] at g
  have := t.ledger
  unfold original cut charge;omega
end Trace

theorem globalBound (bases : List (Base V)) (charts : List Trace)
    (ne : bases.length=92625) (nc : charts.length=185250)
    (P : Int) (copies : sum bases Base.p = 15*P)
    (transfer : sum bases Base.cost = sum charts Trace.original)
    (marks : sum bases Base.marks = 56*sum charts Trace.marks)
    (a b : Int) (price : 24000000 ≤ a)
    (flag : Trace → Int)
    (stops : ∀ t ∈ charts, (t.gone.length:Int) = t.old-t.now)
    (caps : ∀ t ∈ charts, t.charge+rent t.j ≤ 1381000000+a*t.now+b*flag t) :
    325113750000000 ≤ 120000000*P+a*sum charts Trace.old+b*sum charts flag := by
  have g := mono bases (fun _ => 6272000000)
    (fun v => v.cost+8000000*v.p+41200*v.marks) (fun v _ => v.estimate)
  have d := mono charts (fun t => t.original+2307200*t.marks)
    (fun t => 1381000000+a*t.old+b*flag t) (by
      intro t ht
      have c := caps t ht;unfold rent at c
      have h := stops t ht
      have r := Int.mul_le_mul_of_nonneg_right price (show 0 ≤ t.old-t.now by omega)
      rw [Int.mul_sub a] at r
      have k := t.account
      dsimp only [Trace.marks];omega)
  rw [constSum,ne,add,add,scale,scale,transfer,marks,copies] at g
  rw [add,scale,add,add,constSum,nc,scale,scale] at d
  omega

theorem targetA (P W N : Int)
    (h : 325113750000000 ≤ 120000000*P+25700000*W+0*N) :
    3251137500 ≤ 1200*P+257*W ∧
    (W≤12650340 → 1≤P) ∧ (W≤7143499 → 1179382≤P) := by omega

theorem targetB (P W N : Int)
    (h : 325113750000000 ≤ 120000000*P+24000000*W+1311000000*N) :
    325113750 ≤ 120*P+24*W+1311*N ∧
    (W≤13546406 → N=0 → 1≤P) ∧
    (W≤13000000 → N=0 → 109282≤P) ∧
    (W≤13000000 → P=0 → 10003≤N) := by omega

theorem repetitions (N edges roots tests rooted hex : Int) (a : 10003≤N)
    (b : N≤2*edges) (c : N≤57*roots)
    (d : 4703*N≤tests) (e : tests≤54*rooted) (f : rooted≤6*hex) :
    5002≤edges ∧ 176≤roots ∧ 47044109≤tests ∧ 871188≤rooted ∧ 145198≤hex := by omega


-- The line and point inequalities for a pair of projected supports.
theorem lineBound (l : List Int) (h : l.length = 56) :
    5*sum l id - 336 ≤ sq l id := by
  have a := mono l (fun t => 5*id t-6) (fun t => id t*id t) (by
    intro t _
    have v : 0 ≤ (t-2)*(t-3) := by
      by_cases b : 3 ≤ t
      · exact Int.mul_nonneg (by omega) (by omega)
      · rw [show t-2= -(2-t) by omega,show t-3= -(3-t) by omega,Int.neg_mul_neg]
        exact Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm t 3] at v
    simp;omega)
  rw [sub,scale,constSum,h] at a;unfold sq;omega

def bit (x : Int) := x=0 ∨ x=1
theorem atCell (t x y : Int) (p : 0 ≤ t) (b : bit x) (c : bit y)
    (_d : x=1 → 9≤t) :
    56*x + y + 16*(x*t-9*x) ≤ t*t-3*t+2+y*t := by
  unfold bit at b c
  have w : 0 ≤ (t-9)*(t-10) := by
    by_cases r : 10 ≤ t
    · exact Int.mul_nonneg (by omega) (by omega)
    · rw [show t-9= -(9-t) by omega,show t-10= -(10-t) by omega,Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm t 10] at w
  have a := zeroSq (t-1)
  rw [diffSq] at a
  have u : 0 ≤ (t-1)*(t-2) := by
    by_cases r : 2 ≤ t
    · exact Int.mul_nonneg (by omega) (by omega)
    · rw [show t-1= -(1-t) by omega,show t-2= -(2-t) by omega,Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm t 2] at u
  rcases b with b|b <;> rcases c with c|c <;> rw [b,c] <;> omega

theorem supportMoment (l : List V) (X Y t : V → Int) (rows cols : List Int)
    (n : l.length=3136) (a : rows.length=56) (b : cols.length=56)
    (r : sum rows id=sum l Y) (s : sum cols id=sum l Y)
    (p : ∀ i ∈ l, 0 ≤ t i ∧ bit (X i) ∧ bit (Y i) ∧ (X i=1 → 9≤t i))
    (first : sum l t=55*sum l Y)
    (second : sq l t=56*sum l Y + sum l Y*sum l Y-sq rows id-sq cols id-dot l Y t) :
    56*sum l X+16*(dot l X t-9*sum l X) ≤ sum l Y*sum l Y-120*sum l Y+6944 := by
  have z := mono l _ _ (fun i hi => atCell _ _ _ (p i hi).1 (p i hi).2.1
    (p i hi).2.2.1 (p i hi).2.2.2)
  rw [add,add,scale,scale,sub,scale,add,add,sub,scale,constSum,n,first] at z
  have u := lineBound rows a;have v := lineBound cols b
  rw [r] at u;rw [s] at v
  unfold sq dot at second;unfold sq at u v;unfold dot;omega

theorem supportSize (x y cross : Int) (a : 73≤y ∧ y≤x) (h : 9*x≤cross)
    (z : 56*x+16*(cross-9*x) ≤ y*y-120*y+6944) :
    117 ≤ y ∧ (x=117 → cross≤1055) := by
  have p : 117 ≤ y := by
    by_cases b : y≤116
    · have := upperChord y 73 116 a.1 b;omega
    omega
  refine ⟨p,?_⟩
  intro q
  rw [show y=117 by omega] at z;omega

theorem minimumCase (n D cross : Int) (h : n=117) (a : 9*n≤D) (b : D%2=0)
    (p : D≤cross) (q : cross≤1055) : D=1054 ∧ D-9*n=1 := by omega

theorem capacity (flags components : Int) (f : 9*flags≤55) :
    flags≤6 ∧ (117*components ≤ 3136*6 → components ≤ 160) := by omega

theorem twoSteps (order rowSize d first second : Int)
    (a : d≤first) (b : 8*d≤second) (c : rowSize+first+second≤order) :
    9*d+rowSize≤order := by omega

theorem rootCount (e w m good copies : Int) (a : e+w-good ≤ m) (b : good≤6*copies)
    (c : 0≤copies) : max (e+w-m) 0 ≤ 6*copies := by omega

theorem globalRoots (l : List V) (e w m good copies : V → Int) (P : Int)
    (h : ∀ i ∈ l, e i+w i-good i ≤ m i ∧ good i≤6*copies i ∧ 0≤copies i)
    (incidence : sum l copies=10*P) :
    sum l (fun i => max (e i+w i-m i) 0) ≤ 60*P := by
  have t := mono l _ _ (fun i hi =>
    rootCount _ _ _ _ _ (h i hi).1 (h i hi).2.1 (h i hi).2.2)
  rw [scale,incidence] at t;omega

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

-- Collision count for two sets of unordered pairs, represented by indicators.
theorem unions (l : List V) (e w : V → Int) (he : ∀ i ∈ l, bit (e i))
    (hw : ∀ i ∈ l, bit (w i)) :
    sum l e + sum l w - dot l e w ≤ (l.length:Int) := by
  have z := mono l (fun i => e i+w i-e i*w i) (fun _ => 1) (by
    intro i hi
    rcases he i hi with a|a <;> rcases hw i hi with b|b <;>
      dsimp only <;> rw [a,b] <;> decide)
  rw [sub,add,constSum] at z;unfold dot;omega

end S862

#print axioms S862.zeroSq
#print axioms S862.cons
#print axioms S862.add
#print axioms S862.sub
#print axioms S862.scale
#print axioms S862.constSum
#print axioms S862.mono
#print axioms S862.diffSq
#print axioms S862.cauchy
#print axioms S862.Grid.residual
#print axioms S862.Grid.young
#print axioms S862.sqScale
#print axioms S862.Grid.scLeft
#print axioms S862.Grid.scRight
#print axioms S862.Grid.weightedLayer
#print axioms S862.weighted
#print axioms S862.prefixWeight
#print axioms S862.subsetWeight
#print axioms S862.upperChord
#print axioms S862.localSquare
#print axioms S862.firstLayer
#print axioms S862.refineSum
#print axioms S862.boundary
#print axioms S862.extremes
#print axioms S862.lightEnds
#print axioms S862.heavyEnds
#print axioms S862.low
#print axioms S862.rateRange
#print axioms S862.restrictSum
#print axioms S862.smallData
#print axioms S862.bigData
#print axioms S862.bandA0
#print axioms S862.bandA1
#print axioms S862.bandA2
#print axioms S862.bandA3
#print axioms S862.bandA4
#print axioms S862.bandA5
#print axioms S862.bandA6
#print axioms S862.bandA7
#print axioms S862.bandA8
#print axioms S862.bandA9
#print axioms S862.bandA10
#print axioms S862.bandA11
#print axioms S862.chunkA0
#print axioms S862.chunkA8
#print axioms S862.offerA
#print axioms S862.bandB0
#print axioms S862.bandB1
#print axioms S862.bandB2
#print axioms S862.bandB3
#print axioms S862.bandB4
#print axioms S862.bandB5
#print axioms S862.bandB6
#print axioms S862.bandB7
#print axioms S862.bandB8
#print axioms S862.bandB9
#print axioms S862.bandB10
#print axioms S862.bandB11
#print axioms S862.bandB12
#print axioms S862.bandB13
#print axioms S862.bandB14
#print axioms S862.bandB15
#print axioms S862.bandB16
#print axioms S862.bandB17
#print axioms S862.bandB18
#print axioms S862.bandB19
#print axioms S862.bandB20
#print axioms S862.bandB21
#print axioms S862.bandB22
#print axioms S862.bandB23
#print axioms S862.bandB24
#print axioms S862.bandB25
#print axioms S862.bandB26
#print axioms S862.bandB27
#print axioms S862.bandB28
#print axioms S862.bandB29
#print axioms S862.bandB30
#print axioms S862.bandB31
#print axioms S862.bandB32
#print axioms S862.bandB33
#print axioms S862.bandB34
#print axioms S862.bandB35
#print axioms S862.bandB36
#print axioms S862.bandB37
#print axioms S862.bandB38
#print axioms S862.bandB39
#print axioms S862.bandB40
#print axioms S862.bandB41
#print axioms S862.bandB42
#print axioms S862.bandB43
#print axioms S862.bandB44
#print axioms S862.bandB45
#print axioms S862.bandB46
#print axioms S862.bandB47
#print axioms S862.bandB48
#print axioms S862.bandB49
#print axioms S862.bandB50
#print axioms S862.bandB51
#print axioms S862.bandB52
#print axioms S862.bandB53
#print axioms S862.bandB54
#print axioms S862.bandB55
#print axioms S862.bandB56
#print axioms S862.bandB57
#print axioms S862.bandB58
#print axioms S862.bandB59
#print axioms S862.bandB60
#print axioms S862.chunkB0
#print axioms S862.chunkB8
#print axioms S862.chunkB16
#print axioms S862.chunkB24
#print axioms S862.chunkB32
#print axioms S862.chunkB40
#print axioms S862.chunkB48
#print axioms S862.chunkB56
#print axioms S862.offerB
#print axioms S862.capBlock
#print axioms S862.twoSquares
#print axioms S862.oldEdgeLoss
#print axioms S862.Reading.symmetry
#print axioms S862.Reading.transfer
#print axioms S862.Reading.markProduct
#print axioms S862.oddNeighbourhood
#print axioms S862.greedy
#print axioms S862.prodBound
#print axioms S862.compatible
#print axioms S862.paired
#print axioms S862.Start.bounds
#print axioms S862.Start.take
#print axioms S862.slope
#print axioms S862.deleted
#print axioms S862.Base.demand
#print axioms S862.Base.estimate
#print axioms S862.wholeA
#print axioms S862.wholeB
#print axioms S862.tiny
#print axioms S862.fragmented
#print axioms S862.modest
#print axioms S862.avoidWindow
#print axioms S862.largest
#print axioms S862.components
#print axioms S862.Trace.account
#print axioms S862.globalBound
#print axioms S862.targetA
#print axioms S862.targetB
#print axioms S862.repetitions
#print axioms S862.lineBound
#print axioms S862.atCell
#print axioms S862.supportMoment
#print axioms S862.supportSize
#print axioms S862.minimumCase
#print axioms S862.capacity
#print axioms S862.twoSteps
#print axioms S862.rootCount
#print axioms S862.globalRoots
#print axioms S862.Sphere.noFour
#print axioms S862.Sphere.centers
#print axioms S862.Sphere.complete
#print axioms S862.Sphere.checkRows
#print axioms S862.unions
