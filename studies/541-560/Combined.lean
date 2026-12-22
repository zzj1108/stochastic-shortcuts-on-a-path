import Std
namespace Study541

theorem repeated (x : Int) (p s : Int) (h : p*s=55) :
    54*x+x=p*(s*x) := by
  rw [← Int.mul_assoc,h]
  omega
theorem missing (l r : List Int) (x k p : Int)
    (h : (l++(x::r)).sum=p*k) : (l++r).sum+x=p*k := by
  have e (u v : List Int) : (u++v).sum=u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x u ih => simp [ih, Int.add_assoc]
  simp only [e,List.sum_cons] at *
  omega
theorem linear (l : List Int) (a b : Int) :
    (l.map (fun x => a+b*x)).sum = (l.length:Int)*a+b*l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul,Int.mul_add]
    omega

-- audit
#print axioms repeated
#print axioms missing
#print axioms linear
end Study541

namespace Study542

theorem fiber (s m n : Nat) (a : s=5 ∨ s=11) (b : m≤s) (c : n+m=s*s) :
    20≤n ∧ n≤121 := by
  rcases a with a|a <;> subst s <;> omega
theorem average (l : List Nat) (b : Nat) (h : l.sum < l.length*(b+1)) :
    ∃ x ∈ l, x≤b := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a≤b
    · exact ⟨a,by simp,ha⟩
    · simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at h
      obtain ⟨x,u,v⟩ := ih (by omega)
      exact ⟨x,by simp [u],v⟩
theorem room : 5<11*1 ∧ 11<5*3 ∧ 11-1>4*2 := by decide

-- audit
#print axioms fiber
#print axioms average
#print axioms room
end Study542

namespace Study543

theorem available (s m n touched : Nat)
    (a : (s=5 ∧ m=0) ∨ (s=11 ∧ m≤2))
    (b : s≤n+1) (c : touched≤4*m) : touched<n := by omega
theorem cancel (x y k : Int) (p : 5*(x-y)=11*k ∨ 11*(x-y)=5*k) :
    (x-y)%11=0 ∨ (x-y)%5=0 := by omega
theorem isolated (x y a b : Int) (s : x+a=b) (t : y+a=b) : x=y := by omega

-- audit
#print axioms available
#print axioms cancel
#print axioms isolated
end Study543

namespace Study544

theorem support (w : Nat) (p : w=2) (h : w=0 ∨ 4≤w) : False := by omega
theorem count (s p m : Nat) (h : s*p=55) (e : s*m=55) (a : 0<s) :
    m=p := Nat.eq_of_mul_eq_mul_left a (e.trans h.symm)
theorem five (a b c : Nat) (x : a+b+c≤5) (l : 0<a) (p : 0<b) (r : 0<c) :
    a≤3 ∧ b≤3 ∧ c≤3 := by omega

-- audit
#print axioms support
#print axioms count
#print axioms five
end Study544

namespace Study545

theorem dimensions (r : Nat) (p : r+1≥4) (q : r≤2) : False := by omega
def distinctImages (p a b : Nat) :=
  ((List.range p).map (fun x => (a*x*x+b*x)%p)).eraseDups.length=p
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem reflected : ∀ a b : Fin 11, 0<a.val →
    ¬distinctImages 11 a.val b.val := by
  unfold distinctImages
  decide
theorem reflectedFive : ∀ a b : Fin 5, 0<a.val →
    ¬distinctImages 5 a.val b.val := by
  unfold distinctImages
  decide

-- audit
#print axioms dimensions
#print axioms reflected
#print axioms reflectedFive
end Study545

namespace Study546

def fits (a b c : Nat) : Prop :=
  let u := [0,1,a,b,c]
  u.eraseDups.length=5 ∧
  (1+b)%5=((a+10-(1+c))*a+(1+c))%5 ∧
  (a+c)%5=((a+10-(1+c))*b+(1+c))%5 ∧
  b%5=((a+10-(1+c))*c+(1+c))%5
set_option maxRecDepth 10000 in
theorem unique : ∀ a b c : Fin 5, fits a.val b.val c.val →
    a.val=2 ∧ b.val=3 ∧ c.val=4 := by
  unfold fits
  decide
theorem exampleFits : fits 2 3 4 := by unfold fits; decide

-- audit
#print axioms unique
#print axioms exampleFits
end Study546

namespace Study547

theorem roots : 3^5%11=1 ∧ 4^5%11=1 ∧ 5^5%11=1 ∧ 9^5%11=1 ∧
    (7*7-2)%11=3 ∧ (3*3-2)%11=7 := by decide
def subgroup (n : Nat) := [1,3,4,5,9].contains n
theorem ratios : ∀ x : Fin 11, x.val≠0 →
    subgroup x.val ≠ subgroup (11-x.val) := by decide
theorem ways : 2*(2+(10-5))=14 ∧ 9*8*7=504 := by decide

-- audit
#print axioms roots
#print axioms ratios
#print axioms ways
end Study547

namespace Study548

theorem impossible (m p : Nat) (h : p=5 ∨ p=11) (t : p*p*m=55) : False := by
  rcases h with h|h <;> subst p <;> omega
theorem normalize (a b : Int) (u : a=0) (v : a+b=1) : a=0 ∧ b=1 := by omega
theorem restore (c d : Nat) (x : c+1=d+1) : c=d := by omega

-- audit
#print axioms impossible
#print axioms normalize
#print axioms restore
end Study548

namespace Study549

theorem full (n : Nat) (p : n%5=0) (q : n%11=0) (a : 0<n) (b : n≤55) : n=55 := by omega
theorem unique (a b : Int) (p : (a-b)%5=0) (q : (a-b)%11=0)
    (x : 0≤a) (y : a<55) (z : 0≤b) (w : b<55) : a=b := by omega
theorem rows : 55*54=2970 ∧ 55*55-2970=55 := by decide

-- audit
#print axioms full
#print axioms unique
#print axioms rows
end Study549

namespace Study550

theorem tuples : 6*504=3024 ∧ 6*14=84 ∧ 3024-84=2940 ∧ 84*36=3024 := by decide
theorem exampleFails (l m : Int) (a : m%11=5) (b : (l+m)%11=2) :
    (2*l+m)%11≠4 := by omega
theorem complement (a b s x : Int) (p : a+b=s-x) :
    b=s-x-a ∧ a=s-x-b := by omega

-- audit
#print axioms tuples
#print axioms exampleFails
#print axioms complement
end Study550

namespace Study551

theorem orders : ∀ x : Fin 11, 0<x.val → x.val≠10 →
    x.val=1 ∨ x.val^5%11=1 ∨ x.val^5%11=10 := by decide
theorem deficit (a b c : Nat) (p : a+b+c=5) (q : a≤1) :
    220≤55*(b+c) ∧ (55*50*(b+c)=11000 ∨ 55*50*(b+c)=13750) := by omega
theorem cycles : 5+10*5=55 ∧ 5+5*10=55 := by decide

-- audit
#print axioms orders
#print axioms deficit
#print axioms cycles
end Study551

namespace Study552

theorem signs : (28%2=0) ∧ (3+5)%2=0 ∧ (3+4)%2=1 := by decide
theorem support : 3*2+5*10=56 ∧ 3*2+2*5+4*10=56 ∧ 56-3*2=50 := by decide
theorem oddRoots (a b c : Nat) (p : a+b+c=5) (q : a=1) (h : b=0 ∨ b=2) :
    c=2 ∨ c=4 := by omega

-- audit
#print axioms signs
#print axioms support
#print axioms oddRoots
end Study552

namespace Study553

def swap (a b x : Fin 4) := if x=a then b else if x=b then a else x
def s := swap 0
theorem doubleSwap : ∀ x : Fin 4, s 1 (s 2 (s 3 (s 2 x))) =
    swap 0 1 (swap 2 3 x) := by decide
theorem unitStep (x : Int) (h : (3*x)%55=0) : x%55=0 := by omega
theorem triple : ∀ x : Fin 4, s 2 (s 1 (s 3 (s 2 x))) =
    swap 1 3 (swap 1 2 x) := by decide

-- audit
#print axioms doubleSwap
#print axioms unitStep
#print axioms triple
end Study553

namespace Study554

theorem residue (t m : Int) (a : (t*(1-m))%11=1) (e : 2*t=12 ∨ 2*t=56) :
    m%11=10 := by
  rcases e with e|e
  · have u : t=6 := by omega
    subst t
    omega
  · have u : t=28 := by omega
    subst t
    omega
theorem rest (n : Nat) (h : n=11 ∨ n=55) : (55/n-1)%2=0 := by
  rcases h with h|h <;> subst n <;> decide
theorem pair (a b : Nat) (p : a≠b) (q : a+b=56) : a≠28 := by omega

-- audit
#print axioms residue
#print axioms rest
#print axioms pair
end Study554

namespace Study555

theorem cost (x y : Nat) (p : x=0 ∨ 4≤x) (q : y=0 ∨ 4≤y)
    (r : x%2=0) (s : y%2=0) (z : 0<x+y)
    (a : x=0 → y≠4) (b : y=0 → x≠4) :
    6≤x+y ∧ (x+y=6 → (x=0 ∧ y=6) ∨ (x=6 ∧ y=0)) := by omega
theorem aggregate (l : List Nat) (h : ∀ x ∈ l, 6≤x) :
    6*l.length≤l.sum ∧ (l.sum=6*l.length → ∀ x ∈ l, x=6) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have p := h x (by simp)
    obtain ⟨a,b⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons]
    constructor
    · omega
    · intro t y hy
      rcases List.mem_cons.mp hy with e|e
      · omega
      · exact b (by omega) y e
theorem count : 55*50=2*1375 ∧ 1375*6=8250 := by decide

-- audit
#print axioms cost
#print axioms aggregate
#print axioms count
end Study555

namespace Study556

theorem eliminate (u v w i j k : Nat) (h : w=k)
    (p : 2*v+2*w=2*j+2*k) (q : v+3*u=i) :
    j=v ∧ i=j+3*u ∧ i+j+k=2*v+3*u+w := by omega
theorem nearBound (u v w i j k a : Nat) (h : w=k)
    (p : 2*v+2*w=2*j+2*k) (q : v+3*u=i)
    (s : 8250*a≤v) (t : w=2750*a) :
    19250*a≤i+j+k ∧ (i+j+k=19250*a → u=0 ∧ v=8250*a) := by omega

-- audit
#print axioms eliminate
#print axioms nearBound
end Study556

namespace Study557

theorem four (x y t : Nat) (p : x=0 ∨ 4≤x) (q : y=0 ∨ 4≤y)
    (h : 6≤x+y) (s : x-4+(y-4)≤t) :
    34≤5*(x+y)+2*t ∧ (5*(x+y)+2*t=34 ↔ x+y=6 ∧ t=2) := by omega
theorem sharp : (6:Nat)-4+(0-4)=2 ∧ 5*(6+0)+2*2=34 ∧
    (4:Nat)-4+(4-4)=0 := by decide
theorem price (B Y a : Nat) (p : 34*(1375*a)≤5*B+2*Y)
    (q : 8250*a≤B) : 71500*a≤8*B+2*Y := by omega

-- audit
#print axioms four
#print axioms sharp
#print axioms price
end Study557

namespace Study558

theorem localWeight (k b c : Nat) (p : b=0 ∨ 4≤b)
    (q : c≤2*k) (r : b=0 → c=0) : 4*c≤2*k*b := by
  rcases p with z|h
  · rw [r z]; simp
  · have t := Nat.mul_le_mul_left (2*k) h
    omega
theorem propagation (l x y z : Nat)
    (h : 4*(x+2*y+2*z)≤4*l+2*(x+y+z)) :
    x+3*y+3*z≤2*l := by omega

-- audit
#print axioms localWeight
#print axioms propagation
end Study558

namespace Study559

theorem endpoints (m l b : Nat) (p : 2*m=2*l) (q : 4*m≤b) :
    m=l ∧ 4*l≤b := by omega
theorem total (p g d : Nat) (u : p+g=266266000)
    (v : d+12*p=55*58094400) : d=12*g := by omega
theorem combine (g l x y z h b c : Nat)
    (u : 12*g=l+x+y+z+h+c) (v : x+3*y+3*z≤2*l)
    (w : b=z+h) (r : b≤x+y) (s : h≤5*55*54) :
    2*c+8*b+2*y≤24*g+44550 := by omega
theorem general (g c b y : Nat) (p : 4*c≤b)
    (q : 2*c+8*b+2*y≤24*g+44550) : 34*c≤24*g+44550 := by omega

-- audit
#print axioms endpoints
#print axioms total
#print axioms combine
#print axioms general
end Study559

namespace Study560

theorem weight (x y t f : Nat) (p : 4*f≤x+y)
    (q : f=1 → 6≤x+y ∧ 34≤5*(x+y)+2*t) :
    32*f+(if f=1 then 20 else 0)≤8*(x+y)+2*t := by
  split <;> omega
theorem localCount (a n : Nat) (h : a=4 ∨ a=5)
    (p : 2*n=110+55*(4*a+54*(5-a))) :
    (a=4 ∧ n=1980) ∨ (a=5 ∧ n=605) := by omega
theorem interval (a n P g b y : Nat) (h : a=4 ∨ a=5)
    (p : 2*n=110+55*(4*a+54*(5-a))) (q : n≤P)
    (r : P+g=266266000) (s : 32*(2750*a)+20*2750*(5-a)≤8*b+2*y)
    (z : 2*(2750*a)+8*b+2*y≤24*g+44550) :
    (a=4 ∧ 1980≤P ∧ P≤266249981 ∧ 16019≤g) ∨
    (a=5 ∧ 605≤P ∧ P≤266248377 ∧ 17623≤g) := by omega

-- audit
#print axioms weight
#print axioms localCount
#print axioms interval
end Study560

namespace Volume560
-- Direct enumeration with normalized u₀=0, u₁=1. The equations at 0,1
-- fix the additive constant and eigenvalue, and that at 2 fixes u₃.
def row (a c : Nat) :=
  let m := 1+c
  let e := (a+22-m)%11
  let b := (e*a+m+10)%11
  [0,1,a,b,c]
def candidates := (List.range 11).flatMap fun a =>
  (List.range 11).map fun c => row a c
def valid (v : List Nat) :=
  let a := v[2]!
  let b := v[3]!
  let c := v[4]!
  let m := 1+c
  let e := (a+22-m)%11
  v.eraseDups.length == 5 &&
  (1+b)%11 == (e*a+m)%11 && (a+c)%11 == (e*b+m)%11 &&
  b%11 == (e*c+m)%11
def active (v : List Nat) :=
  ((List.range 5).filter fun i =>
    (v[(i+3)%5]!+v[(i+2)%5]!)%11 != (2*v[i]!)%11).length
theorem forced (b e a m : Nat) (q : b<11) (h : (1+b)%11=(e*a+m)%11) :
    b=(e*a+m+10)%11 := by omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem census : ((candidates.filter valid).map active) =
    [4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 4, 4, 5] := by decide +kernel

-- Aggregation from raw support and parity constraints.
structure PairData where
  x : Nat
  y : Nat
  t : Nat
  f : Nat
  px : x=0 ∨ 4≤x
  py : y=0 ∨ 4≤y
  ex : x%2=0
  ey : y%2=0
  signX : x=0 → y≠4
  signY : y=0 → x≠4
  flag : 4*f≤x+y
  cap : x-4+(y-4)≤t
def bonus (q : PairData) : Nat := if q.f=1 then 1 else 0
def cost (q : PairData) := q.x+q.y
theorem onePair (q : PairData) :
    32*q.f+20*bonus q≤8*cost q+2*q.t := by
  have p := q.flag
  have w := Study560.weight q.x q.y q.t q.f p (by
    intro h
    have e := (Study555.cost q.x q.y q.px q.py q.ex q.ey (by omega) q.signX q.signY).1
    exact ⟨e,(Study557.four q.x q.y q.t q.px q.py e q.cap).1⟩)
  unfold bonus cost
  split <;> split at w <;> omega
theorem pairs (l : List PairData) :
    32*(l.map PairData.f).sum+20*(l.map bonus).sum ≤
    8*(l.map cost).sum+2*(l.map PairData.t).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have h := onePair q
    simp only [List.map_cons,List.sum_cons]
    omega
theorem joint (l : List PairData) (a n P g d L X Y Z H B₀ B₁ B₂ L₁ L₂ L₃ : Nat)
    (ha : a=4 ∨ a=5) (hn : 2*n=110+55*(4*a+54*(5-a))) (hnp : n≤P)
    (hp : P+g=266266000) (hd : d+12*P=55*58094400)
    (splitD : d=L+L₁+L₂+L₃) (x : X+Y=L₁) (z : Z+H=L₂) (cap : H≤5*55*54)
    (remote : 4*(X+2*Y+2*Z)≤4*L+2*(X+Y+Z))
    (core : B₂=L₃) (edge : 2*B₁+2*B₂=2*L₂+2*L₃) (point : B₁+3*B₀=L₁)
    (mix : L₃=2750*a) (flags : (l.map PairData.f).sum=L₃)
    (singles : 2750*(5-a)≤(l.map bonus).sum) (support : (l.map cost).sum=B₁)
    (far : (l.map PairData.t).sum≤Y) :
    (a=4 ∧ 1980≤P ∧ P≤266249981 ∧ 16019≤g) ∨
    (a=5 ∧ 605≤P ∧ P≤266248377 ∧ 17623≤g) := by
  have u := Study556.eliminate B₀ B₁ B₂ L₁ L₂ L₃ core edge point
  have v := Study558.propagation L X Y Z remote
  have w := Study559.total P g d hp hd
  have h := Study559.combine g L X Y Z H B₁ L₃ (by omega) v (by omega) (by omega) cap
  have i := pairs l
  exact Study560.interval a n P g B₁ Y ha hn hnp hp (by omega) (by omega)
#print axioms forced
#print axioms census
#print axioms onePair
#print axioms pairs
#print axioms joint
end Volume560

