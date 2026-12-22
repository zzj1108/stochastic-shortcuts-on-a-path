import Std
namespace Study521

def sq : List Int → Int
  | [] => 0
  | a::l => a*a + sq l
theorem point (x : Int) : x ≤ x*x := by
  have h : 0 ≤ x*(x-1) := by
    by_cases p : 0≤x
    · by_cases q : x=0
      · simp [q]
      · exact Int.mul_nonneg p (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub, Int.mul_one] at h
  omega
theorem mass (l : List Int) : l.sum ≤ sq l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    simp only [List.sum_cons,sq]
    have := point a
    omega
theorem tests (l : List Int) (d : Int) (h : d≤ -1) :
    (l.sum=110 → 1000+66836+25893*d-500*sq l<0) ∧
    (l.sum=220 → 4000+2*66836+2*25893*d-500*sq l<0) := by
  have := mass l
  constructor <;> intro <;> omega
theorem binary (l : List Int) (a : Int) (h : 0 ≤ l.sum-sq l-a*a) :
    a=0 ∧ ∀ x ∈ l, x=0 ∨ x=1 := by
  have n := mass l
  have z : 0≤a*a := by
    by_cases u : 0≤a
    · exact Int.mul_nonneg u u
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e : a*a=0 := by omega
  refine ⟨(Int.mul_eq_zero.mp e).elim id id,?_⟩
  rw [e] at h
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.sum_cons,sq] at h n
    have p := point b
    have t := mass l
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have q : x*(x-1)=0 := by rw [Int.mul_sub,Int.mul_one]; omega
      rcases Int.mul_eq_zero.mp q with u|u <;> omega
    · exact ih (by omega) t x hx

-- audit
#print axioms point
#print axioms mass
#print axioms tests
#print axioms binary
end Study521

namespace Study522

def sq : List Int → Int
  | [] => 0
  | a::l => a*a + sq l
theorem negmass (l : List Int) : -l.sum ≤ sq l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have t : 0≤a*(a+1) := by
      by_cases p : 0≤a
      · exact Int.mul_nonneg p (by omega)
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp only [Int.mul_add,Int.mul_one] at t
    simp only [List.sum_cons,sq]
    omega
theorem claw (l : List Int) (h : l.sum= -220) :
    4000+4*66836-6*25893-500*(12+sq l) ≤ -14 := by
  have := negmass l
  omega
theorem edges (e : Nat)
    (h : 62500*(2*e) ≤ 125*110*26893+308*12836) : e≤2989 := by omega

-- audit
#print axioms negmass
#print axioms claw
#print axioms edges
end Study522

namespace Study523

theorem gap (k a b c : Nat) (x : 2≤b) (y : 2≤c)
    (h : a+b+c≤k) : a+2<k := by omega
theorem oddBound (k b e : Nat) (l : 5≤k) (u : k≤110)
    (p : 4*b≤(110-k)^2) (t : e≤b+2*(110-k)+k) : e≤2971 := by
  have v : ∀ i : Fin 111, 5≤i.val →
      (110-i.val)^2+8*(110-i.val)+4*i.val ≤ 11885 := by decide
  have h := v ⟨k,by omega⟩ l
  change (110-k)^2+8*(110-k)+4*k ≤ 11885 at h
  omega
theorem split (a b e : Nat) (h : e≤2989) (s : a+b=110)
    (u : 56*(a+1)≤3136) (v : 56*(b+1)≤3136) :
    2971 < 5995-e ∧ a=55 ∧ b=55 := by omega

-- audit
#print axioms gap
#print axioms oddBound
#print axioms split
end Study523

namespace Study524

theorem code (x y : Int) (p : x=0 ∨ x=1)
    (h : y=54*x+56-55) : (x=0 ∧ y=1) ∨ (x=1 ∧ y=55) := by omega
theorem incidence (p q l : Nat) (n : 1≤q) (h : p=q*q)
    (c : q*l=2*p) : l=q+q := by
  apply Nat.eq_of_mul_eq_mul_left n
  rw [c,h,Nat.mul_add]
  omega
theorem complete (q l missing r : Nat) (p : l=q+q)
    (s : q+r=l) (h : q+missing=r) : r=q ∧ missing=0 := by omega

-- audit
#print axioms code
#print axioms incidence
#print axioms complete
end Study524

namespace Study525

theorem coverage (m : Nat) (h : 3136+2*m+2=3250) :
    m=56 ∧ 1+57+57*m=3250 := by omega
theorem multiplicities (r s : Nat) (n : 1+110+r+s=3136)
    (t : 55+7*r=110+8*s) : r=1617 ∧ s=1408 := by omega
theorem endpoint (t : Int) (h : t=7 ∨ t= -8 ∨ t= -1) :
    t*t+t≤56 ∧ (t≠ -1 → t*t+t=56) := by
  rcases h with h|h|h <;> subst t <;> decide

-- audit
#print axioms coverage
#print axioms multiplicities
#print axioms endpoint
end Study525

namespace Study526

theorem gain (n : Int) (h : n≤ -1) : n+2≤n*n := by
  have p := Int.mul_nonneg (show 0≤ -n-1 by omega) (show 0≤ -n-1 by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,Int.neg_neg] at p
  omega
theorem sign (q v : Int) (l : 5≤q) (a : v=4*q-1) :
    15*v-4*(q*v)+32<0 := by
  have x := Int.mul_le_mul_of_nonneg_right l (show 0≤v by omega)
  omega
theorem pair (b h u t : Int) (p : b<0) (a : u≥2*h+4)
    (y : t≤2*b+4+2*h-u) : t<0 := by omega
theorem strict (scaled q : Int) (h : 0<scaled)
    (a : scaled ≤ 8*(4*q-1)-8*(4*q-1)) : False := by omega

-- audit
#print axioms gain
#print axioms sign
#print axioms pair
#print axioms strict
end Study526

namespace Study527

theorem gap (q L base : Int) (n : 5≤q)
    (u : 16*(L-base)≤12*q-7) (v : 2*(L-base)≥4*q-9) : False := by omega
theorem parts (q a b : Nat) (n : 5≤q)
    (p : a+b=2*q-2) (u : a+1≤q) (v : b+1≤q) :
    a=q-1 ∧ b=q-1 := by omega
theorem size (q : Nat) : q^2+2*q+2=(q+1)^2+1 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega
theorem precision : 25183*125>7058*446 ∧ 25183=113*223-16 := by decide

-- audit
#print axioms gap
#print axioms parts
#print axioms size
#print axioms precision
end Study527

namespace Study528

theorem widths (q u : Nat) (h : 5≤u) (b : u ∣ 15)
    (p : u*u=4*q+1) : q=6 ∨ q=56 := by
  have m : u≤15 := Nat.le_of_dvd (by decide) b
  have k : ∀ a : Fin 16, 5≤a.val → a.val ∣ 15 → a.val=5 ∨ a.val=15 := by decide
  have t : u=5 ∨ u=15 := k ⟨u,by omega⟩ h b
  rcases t with t|t <;> subst u <;> omega
theorem rad (q : Int) (h : 5≤q) :
    625*(4*q+1)≤576*(q*q) := by
  have p := Int.mul_le_mul_of_nonneg_right h (show 0≤q by omega)
  omega
theorem margin (q : Int) (h : 6≤q) : 80<4*(4*q-1) ∧ 250<100*(q*q) := by
  have p := Int.mul_le_mul_of_nonneg_right h (show 0≤q by omega)
  omega

-- audit
#print axioms widths
#print axioms rad
#print axioms margin
end Study528

namespace Study529

theorem sizes (n b d : Nat) (a : n+5+5*55=3250)
    (c : 54*b=5*n) (e : d+5=5*54) :
    n=2970 ∧ b=275 ∧ d=265 := by omega
theorem contacts (a b c : Nat) (p : a≤4*4) (q : b≤4*3)
    (r : c≤5*4) : 52+a≤68 ∧ 52+b≤64 ∧ c≤20 := by omega
theorem row : 56+2970=52*52+52+270 ∧ 2970*265=275*54*53 := by decide

-- audit
#print axioms sizes
#print axioms contacts
#print axioms row
end Study529

namespace Study530

theorem overlap (a b j c : Nat) (p : 46≤a) (q : 46≤b)
    (r : j≤20) (t : a+b≤c+j+2) (u : c≤68) : False := by omega
theorem degree (x : Nat) (l : 45*x≤265) (h : 265≤55*x) : x=5 := by omega
theorem variance (m v : Int) (b : m≤275) (a : 0≤v)
    (e : v=801900-108*14850+2916*m) : m=275 ∧ v=0 := by omega

-- audit
#print axioms overlap
#print axioms degree
#print axioms variance
end Study530

namespace Study531

theorem uncovered (l w : Nat) (h : 53*l+w=2970) (s : l=56) : w=2 := by omega
theorem ray (a : Int) (h : a≤1) (p : 6*2<5*2+2*a) : False := by omega
theorem product (x : Int) (a : 46≤x) (b : x≤55) :
    x*x+2530≤101*x := by
  have h := Int.mul_nonneg (show 0≤x-46 by omega) (show 0≤55-x by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm x 55] at h
  omega
theorem moments (m : Int) (h : 801900+2530*m≤101*14850)
    (a : 0≤801900-108*14850+2916*m) : m=275 := by omega

-- audit
#print axioms uncovered
#print axioms ray
#print axioms product
#print axioms moments
end Study531

namespace Study532

theorem outside (k w t : Nat) (a : 46≤k) (b : w≤68)
    (p : k-2+1≤w) (c : t≤18+(w-(k-2)-1)) : t≤41 := by omega
theorem threshold (k d : Nat) (h : 46≤k) (p : k-3≤d) : 42≤d := by omega
theorem correction (c d t : Nat) (a : t≤7) (p : c≤d+2*t)
    (q : d≤c+2*t) (h : c≤20 ∨ 52≤c) : 36≤d ↔ 52≤c := by omega

-- audit
#print axioms outside
#print axioms threshold
#print axioms correction
end Study532

namespace Study533

def loss (h : Nat) := (54-h)*(h-8)^2
def total (l : List Nat) := (l.map loss).sum
def sq (l : List Nat) := (l.map (fun x => x*x)).sum
theorem small : ∀ i : Fin 54, 16*loss i.val≤289*108 →
    5*(i.val*i.val)≤40*i.val+loss i.val := by decide
theorem aggregate (l : List Nat) (a : ∀ x ∈ l, x<54)
    (b : 16*total l≤289*108) : 5*sq l≤40*l.sum+total l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have h : total (x::l) = loss x + total l := by simp [total]
    have g : sq (x::l) = x*x + sq l := by simp [sq]
    have t : 5*(x*x)≤40*x+loss x := small ⟨x,a x (by simp)⟩ (by change 16*loss x≤_; omega)
    have p := ih (fun y hy => a y (by simp [hy])) (by omega)
    rw [List.sum_cons]
    omega
theorem line (l : List Nat) (m : Nat) (a : ∀ x ∈ l, x≤54)
    (b : 16*total l≤289*m) (p : l.sum=5*m) (q : 191*m≤4*sq l)
    (i : 0<m) (j : m≤108) : 54 ∈ l := by
  by_cases h : 54 ∈ l
  · exact h
  · have t := aggregate l (by
      intro x hx
      have u := a x hx
      have v : x≠54 := by intro e; subst x; exact h hx
      omega) (by omega)
    omega

-- audit
#print axioms small
#print axioms aggregate
#print axioms line
end Study533

namespace Study534

theorem center (m : Nat) (h : m≤108) : 218*m≤8*2970 := by omega
theorem excess (z b : Int) (a : b≤8*2970) (p : 8≤z) :
    (2970*(z-8))*(2970*(z-8))≤(2970*z-b)*(2970*z-b) := by
  have g : 0≤2970*(z-8) := by omega
  have h : 2970*(z-8)≤2970*z-b := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h g)
    (Int.mul_le_mul_of_nonneg_right h (by omega))
theorem peel (m k : Nat) (p : m=54*k) (b : m≤108) :
    (m=0 ∧ k=0) ∨ (m=54 ∧ k=1) ∨ (m=108 ∧ k=2) := by omega
theorem count : 275*(274-54*4)=2*7975 := by decide

-- audit
#print axioms center
#print axioms excess
#print axioms peel
#print axioms count
end Study534

namespace Study535

theorem weight : 2970-53*54=2*54 ∧ 275*2=550 := by decide
theorem decode (x c s : Nat) (a : x≤1) (b : c≤2) (h : s=54*x+c) :
    (2<s ↔ x=1) := by omega
theorem symmetry (x y c d s : Nat)
    (u : c≤2) (v : d≤2) (p : s=54*x+c) (q : s=54*y+d) :
    x=y := by omega

-- audit
#print axioms weight
#print axioms decode
#print axioms symmetry
end Study535

namespace Study536

theorem residual : 52-2=50 ∧ 54-50=4 ∧ 5-4=1 ∧
    56+275-4-2-270=55 ∧ 56+1-2-54=1 := by decide
theorem unit (k : Int) (l : -1≤k) (u : k≤1)
    (p : k= -1 → (55:Int)+55=0) : k=0 ∨ k=1 := by omega
theorem count (m r d : Nat) (h : 55*m=275) (n : d+1=m)
    (p : r+d=275) : m=5 ∧ d=4 ∧ r=271 := by omega

-- audit
#print axioms residual
#print axioms unit
#print axioms count
end Study536

namespace Study537

theorem same (a b c : Nat) (h : a+b+c+1=1) :
    a=0 ∧ b=0 ∧ c=0 := by omega
theorem cycle (n m : Nat) (a : n≥3) (b : n+m=5)
    (p : m=0 ∨ 3≤m) : n=5 ∧ m=0 := by omega
theorem sizes : 5+275+2970=3250 ∧ 2+55=57 ∧
    1+2+54=57 ∧ 5+52=57 ∧ 1+55=56 := by decide

-- audit
#print axioms same
#print axioms cycle
#print axioms sizes
end Study537

namespace Study538

theorem negative (d z : Int) (h : d≤ -1) :
    (265≤z → 855+11275+2035*d-44*z<0) ∧
    (530≤z → 4*855+2*11275+2*2035*d-44*z<0) := by
  constructor <;> intro <;> omega
theorem caps (c : Int) :
    (-470≤2890-44*c → c≤76) ∧ (-470≤855-44*c → c≤30) := by omega
theorem compress (m : Int) (p : 2*(46-m)*m≤(m+4)*(80-2*m)) :
    m≤16 := by
  simp only [Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_comm m 80, Int.mul_left_comm m 2] at p
  omega
theorem triple (m c : Int) (a : m≤16) (b : 90-m≤c) :
    3*470+6*(2890-44*c)<0 := by omega

-- audit
#print axioms negative
#print axioms caps
#print axioms compress
#print axioms triple
end Study538

namespace Study539

theorem translate (v b : Int) (e : b=224-v) :
    (v≤33 ∨ v=224) ↔ (191≤b ∨ b=0) := by omega
theorem narrow (b v : Int) (e : b=224-v) (p : b=0 ∨ 200≤b) :
    v=224 ∨ v≤24 := by omega
theorem lines (r m : Nat) (a : 45*r≤265) (b : 265≤55*r)
    (c : 54*m=2970*r) : r=5 ∧ m=275 := by omega
theorem orthogonal : 5*54=270 ∧ 2970-271=2699 ∧ 56-6=50 := by decide

-- audit
#print axioms translate
#print axioms narrow
#print axioms lines
#print axioms orthogonal
end Study539

namespace Study540

theorem group (n : Nat) (p : n=53 ∨ n≤1+1+1+1+1) :
    (6≤n ↔ n=53) := by omega
theorem matchings (m s : Nat) (a : 54*m=2970) (b : 54+s=m) :
    m=55 ∧ s=1 := by omega
theorem length (a : Nat) : (5*a=5 ↔ a=1) := by omega
theorem spectrum (u v : Int) (h : -4≤u) (g : u≤4) (p : v=54-u) :
    50≤v ∧ v≤58 := by omega

-- audit
#print axioms group
#print axioms matchings
#print axioms length
#print axioms spectrum
end Study540

namespace Joint

-- Positivity exclusions with all free overlap parameters retained.
theorem uniqueLine (m : Int) (c : Int)
    (b : 2*(46-m)*m≤(m+4)*(80-2*m))
    (d : 90-m≤c)
    (test : 3*470+6*(2890-44*c)≥0) : False := by
  have h := Study538.compress m b
  have j := Study538.triple m c h d
  omega

-- A point may contribute to more than one line. Aggregate all positive excesses.
def pos2 (u : Nat) := (u-8)*(u-8)
theorem superadd (u v : Nat) : pos2 u + pos2 v ≤ pos2 (u+v) := by
  have h : (u-8)+(v-8)≤u+v-8 := by omega
  have e := Nat.mul_le_mul h h
  have g : (u-8)*(u-8)+(v-8)*(v-8) ≤ ((u-8)+(v-8))*((u-8)+(v-8)) := by
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  exact Nat.le_trans g e
theorem outside (l : List Nat) : (l.map pos2).sum ≤ pos2 l.sum := by
  induction l with
  | nil => decide
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (superadd x l.sum)

theorem wholeLine (l : List Nat) (rows : List (List Nat)) (m : Nat)
    (a : ∀ x ∈ l, x≤54) (p : l.sum=5*m) (q : 191*m≤4*Study533.sq l)
    (c : Study533.total l = (rows.map (fun r => (r.map pos2).sum)).sum)
    (b : 16*(rows.map (fun r => pos2 r.sum)).sum ≤ 289*m)
    (i : 0<m) (j : m≤108) : 54 ∈ l := by
  have agg (t : List (List Nat)) :
      (t.map (fun r => (r.map pos2).sum)).sum ≤ (t.map (fun r => pos2 r.sum)).sum := by
    induction t with
    | nil => decide
    | cons r t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (outside r) ih
  have g := agg rows
  exact Study533.line l m a (by omega) p q i j

-- Matrix entries are evaluated by finite sums over three lists of intermediate vertices.
-- A point in the new pentagon, a line vertex, or an original far vertex.
inductive Vertex (C L F : Type) where
  | core : C → Vertex C L F
  | line : L → Vertex C L F
  | far : F → Vertex C L F

variable {C L F : Type}
def arc (c : C → C → Int) (p : C → L → Int) (t : L → L → Int)
    (n : F → L → Int) (a : F → F → Int) : Vertex C L F → Vertex C L F → Int
  | .core x, .core y => c x y
  | .core x, .line y => p x y
  | .line x, .core y => p y x
  | .line x, .line y => t x y
  | .line x, .far y => n y x
  | .far x, .line y => n x y
  | .far x, .far y => a x y
  | _, _ => 0

def dot {α : Type} (xs : List α) (f g : α → Int) :=
  (xs.map (fun i => f i * g i)).sum

theorem swap {α : Type} (xs : List α) (f g : α → Int) :
    dot xs f g = dot xs g f := by
  simp only [dot,Int.mul_comm]
theorem zero {α : Type} (xs : List α) (f : α → Int) :
    dot xs f (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold dot at *
    rw [List.map_cons,List.sum_cons,ih,Int.mul_zero,Int.add_zero]

variable (cs : List C) (ls : List L) (fs : List F)
  (c : C → C → Int) (p : C → L → Int) (t : L → L → Int)
  (n : F → L → Int) (a : F → F → Int)
def score (x y : Vertex C L F) : Int :=
  let G := arc c p t n a
  G x y + dot cs (fun i => G x (.core i)) (fun i => G y (.core i)) +
    dot ls (fun i => G x (.line i)) (fun i => G y (.line i)) +
    dot fs (fun i => G x (.far i)) (fun i => G y (.far i))

-- Pairwise Moore equation from the six principal and cross-block identities.
theorem assemble [DecidableEq C] [DecidableEq L] [DecidableEq F]
    (cc : ∀ x y, c x y + dot cs (c x) (c y) = if x=y then 2 else 1)
    (pp : ∀ x y, dot ls (p x) (p y) = if x=y then 55 else 0)
    (ll : ∀ x y, t x y + dot cs (fun i => p i x) (fun i => p i y) +
      dot ls (t x) (t y) + dot fs (fun i => n i x) (fun i => n i y) =
      if x=y then 57 else 1)
    (ff : ∀ x y, a x y + dot ls (n x) (n y) + dot fs (a x) (a y) =
      if x=y then 57 else 1)
    (cl : ∀ x y, p x y + dot cs (c x) (fun i => p i y) + dot ls (p x) (t y) = 1)
    (cf : ∀ x y, dot ls (p x) (n y) = 1)
    (lf : ∀ x y, n y x + dot ls (t x) (n y) + dot fs (fun i => n i x) (a y) = 1)
    (x y : Vertex C L F) :
    (x=y ∧ score cs ls fs c p t n a x y = 57) ∨
    (x≠y ∧ score cs ls fs c p t n a x y = 1) := by
  have lzero {α : Type} (s : List α) (f : α → Int) :
      dot s (fun _ => 0) f = 0 := by rw [swap,zero]
  cases x <;> cases y <;>
    simp only [score,arc,zero,lzero,Int.zero_add,Int.add_zero,
      Vertex.core.injEq,Vertex.line.injEq,Vertex.far.injEq,ne_eq]
  · rename_i x y
    rw [cc,pp]
    by_cases h : x=y <;> simp [h]
  · right; exact ⟨by simp,cl _ _⟩
  · right; exact ⟨by simp,cf _ _⟩
  · right; refine ⟨by simp,?_⟩
    rw [swap cs,swap ls]; exact cl _ _
  · rename_i x y
    rw [ll]
    by_cases h : x=y <;> simp [h]
  · right; exact ⟨by simp,lf _ _⟩
  · right; refine ⟨by simp,?_⟩
    rw [swap ls]; exact cf _ _
  · right; refine ⟨by simp,?_⟩
    rw [swap ls,swap fs]; exact lf _ _
  · rename_i x y
    rw [ff]
    by_cases h : x=y <;> simp [h]

#print axioms uniqueLine
#print axioms superadd
#print axioms outside
#print axioms wholeLine
#print axioms swap
#print axioms zero
#print axioms assemble
end Joint

