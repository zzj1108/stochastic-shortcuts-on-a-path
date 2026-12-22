import Std
namespace Study461

theorem forced {α : Type} (R : α → α → Prop) (a x y z : α)
    (e : R a z) (f : R x z ∨ R y z) (tri : R a z → R x z → False) :
    R y z := f.resolve_left (tri e)
theorem counts (n d e t : Nat) (a : 2*n=3250*3192)
    (b : d+56=56*56) (c : 2*e=n*d) (f : 3*t=e) :
    n=5187000 ∧ d=3080 ∧ e=7987980000 ∧ t=2662660000 := by
  have u : d=3080 := by omega
  rw [u] at c
  omega
theorem zero (p c : Nat) (h : c=10*p) : c=0 ↔ p=0 := by omega

end Study461
namespace Study462

theorem same {α : Type} (R : α → α → Prop) (x y z r s : α)
    (u : ∀ p q, R x p → R z p → R x q → R z q → p=q)
    (a : R x r ∧ R y r) (b : R y r ∧ R z r) (c : R x s ∧ R z s) :
    r=s := u r s a.1 b.2 c.1 c.2
theorem edges : 57*1540=87780 ∧ 55*56=3080 ∧
    3250*87780*56=5187000*3080 := by decide
theorem allZero (L : List Nat) : L.sum=0 ↔ ∀ a ∈ L, a=0 := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

end Study462
namespace Study463

theorem unique {α : Type} {x y r s : α} (E : α → α → Prop)
    (u : ∀ a b, E x a → E y a → E x b → E y b → a=b)
    (a : E x r) (b : E y r) (c : E x s) (d : E y s) : r=s := u r s a b c d
theorem transfer (F G K T R : Int) (p : T=56*F+G-K)
    (z : R=T-55*F) : R=G+F-K := by omega
theorem count : 57*56/2 - 56 = 1540 ∧ 55*56=3080 := by decide

end Study463
namespace Study464

theorem counts (u v : Nat) (a : u+v=3249) (b : 57+7*u=8*v) :
    u=1729 ∧ v=1520 ∧ 1+2*(u+v)+5180501=5187000 := by omega
theorem plane (t : Int) (h : t=7 ∨ t= -8) :
    0 < 1596*(3191-t)-3136*t*t ∧ 55*t*(1-t)-110*t= -3080 ∧
    (55*t+(1-t)=379 ∨ 55*t+(1-t)= -431) := by
  rcases h with e|e <;> subst t <;> decide
theorem split : 5180501+6499=5187000 := by decide

end Study464
namespace Study465

theorem correction (b x y l : Int) (e : l=b+x+y) : l-(x+y)=b := by omega
theorem gram (t s : Int) (e : 55*t+s=0) (h : 55*s+57*s=0) : t=0 ∧ s=0 := by omega
theorem size : 3250*57=185250 ∧ 2*92625=185250 := by decide

end Study465
namespace Study466

theorem kernel (a b y : Int) (x : 55*a+y=0) (z : 55*b+y=0)
    (q : a+b+3134*y=0) : a=0 ∧ b=0 ∧ y=0 := by omega
theorem gap : 55*3134-2=172368 ∧ 56^2-2=3134 := by decide
theorem diagonal (a b c : Int) (h : a=0) (j : b=0) (l : c=0) :
    56*a+b-c=0 := by omega

end Study466
namespace Study467

theorem quadratic (s y : Int) :
    (s-y)-(2*y-114*s)=3*(s-y)+112*s ∧
    2*(2*y-114*s)-114*(s-y)=3*(2*y-114*s)+112*y := by omega
theorem reversal (a b y : Int) : (b-y)-(a-y)= -(a-b) := by omega
theorem sizes : 92625-3250+1=89376 ∧ 89376+2*89375=268126 ∧
    5180501-268126=4912375 ∧ 3^2+4*112=457 := by decide

end Study467
namespace Study468

theorem initial : (1+2*1729+2*1520+89376+2*89375 : Int)=274625 ∧
    (3080+1729*379-1520*431-89376+89375*3 : Int)=182000 ∧
    (3080^2+1729*(379^2+6160)+1520*(431^2+6160)+89376+89375*233 : Int)=581126000 := by decide
theorem multiplicities (x y z : Nat) (n : x+y+z=4912375)
    (t : 182000+49*x+64*z=56*y)
    (s : 581126000+2401*x+3136*y+4096*z=15975960000) :
    x=1402960 ∧ y=2446080 ∧ z=1063335 := by omega
theorem cube : (1743014000+1402960*49^3-2446080*56^3+1063335*64^3 : Int)=6*2662660000 := by decide

end Study468
namespace Study469

theorem pairUnique {α : Type} (P Q : α → Prop)
    (u : ∀ x y, P x → P y → x=y) (v : ∀ x y, Q x → Q y → x=y)
    (x y z : α) (a : P x ∨ Q x) (b : P y ∨ Q y) (c : P z ∨ Q z) :
    x=y ∨ y=z ∨ x=z := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> first
    | exact .inl (u _ _ a b)
    | exact .inl (v _ _ a b)
    | exact .inr (.inl (u _ _ b c))
    | exact .inr (.inl (v _ _ b c))
    | exact .inr (.inr (u _ _ a c))
    | exact .inr (.inr (v _ _ a c))
theorem detect (n : Nat) (a : n≤2 ∨ n+3=57) : 3≤n ↔ n=54 := by omega
theorem degree : 2*(3192-56-56)=6160 := by decide

end Study469
namespace Study470

theorem robust (x y : Nat) (a : x≤2 ∨ x=54) (b : y≤x+24) (c : x≤y+24) :
    28≤y ↔ x=54 := by omega
theorem twice (n : Nat) (a : n≤4 ∨ 3192≤n+2*112) : 5≤n ↔ 2968≤n := by omega
theorem meet (a b c : Bool) (x : a || b) (y : b || c) (z : c || a) :
    (a && b) || (b && c) || (c && a) := by
  cases a <;> cases b <;> cases c <;> simp_all

end Study470
namespace Study471

def role (d : Nat) (near : Bool) := if d=2 then 0 else if d=5 then 1 else if near then 2 else 3
theorem roles : role 2 false=0 ∧ role 5 true=1 ∧ role 3 true=2 ∧ role 3 false=3 := by decide
theorem exactCount (n p t : Nat) (a : n+t=2662660000) (b : t=10*p) :
    n+10*p=2662660000 ∧ (n=2662660000 ↔ p=0) := by omega
theorem short (x y z : Nat) (a : x+y=15) (b : y=3*z) (c : z=3) : x=6 := by omega

end Study471
namespace Study472

theorem capacity (u v a b : Nat) (x : 2*u+a=54) (y : 2*v+b=54) :
    u+v≤54 ∧ (u+v=54 ↔ a+b=0) := by omega
theorem gap (u v a b : Nat) (x : 2*u+a=54) (y : 2*v+b=54)
    (e : a=0 ∨ 3≤a) (f : b=0 ∨ 3≤b) :
    u+v=54 ∨ u+v≤52 := by omega
theorem vertices (k : Nat) (b : k≤54) : 6*k≤324 := by omega

end Study472
namespace Study473

theorem parity (a b c d e w : Nat)
    (h : (2*a+1)+(2*b+1)+(2*c+1)+(2*d+1)+(2*e+1)=2*w) : False := by omega
theorem pieces (a c q : Nat) (small : a≤c) (sheets : 4*c≤54+a)
    (room : q+3*a≤54) :
    c≤18 ∧ q+12*c≤216 ∧ (c=18 → q=0) := by omega
theorem globalBound (h t p i : Nat) (total : i+10*p=t) (maximal : i+54*h≤54*t) :
    54*h≤53*t+10*p := by omega
theorem sharp : 15*3+4+5=54 ∧ 9*6=54 := by decide

end Study473
namespace Study474

theorem edge (p u v l r : Nat) (x : u+l=56*1540) (y : v+r=56*1540)
    (a : l=2*p) (b : r=2*p) : u+v+4*p=172480 := by omega
theorem vertex (p s q : Nat) (a : s=3*p) (b : 2*q+4*s=57*172480) :
    q+6*p=4915680 := by omega
theorem balance (p k u v : Nat) (a : u+v=k) (b : v+4*p=k) : u=4*p := by omega
theorem aggregate (p s q : Nat) (a : s=15*p) (b : 6*q+4*s=92625*172480) :
    q+10*p=2662660000 := by omega

end Study474
namespace Study475

theorem path (r p q v : Int) (a : q=r+v) (b : v+p=1540) :
    3080-q=1540+p-r := by omega
theorem rowSum (s r p k : Int) (a : s=56*1540+k-r) (b : k=2*p) (c : s=4*p) :
    r=86240-2*p := by omega
theorem absolute (u v a : Nat) (h : a=u-v+(v-u)) : a≤u+v ∧ u≤a+v := by omega
theorem discrepancy (w z p e : Nat) (a : z=e+10*p)
    (b : w≤6*(z+e)) (c : 6*z≤w+6*e) : 60*p≤w ∧ w+60*p≤12*z := by omega

end Study475
namespace Study476

theorem support (s k p o i : Nat) (a : i+6=6*k+4*p+o)
    (b : i≤3*s) : 6*k+4*p≤3*s+6 := by omega
theorem rigid (s k p o i : Nat) (a : i+6=6*k+4*p+o)
    (b : i≤3*s) (c : s+2=2*k) : i=3*s ∧ p=0 ∧ o=0 := by omega
theorem opposite (a b c d e f k : Nat)
    (h : a+b+c=k ∧ b+c+d=k ∧ c+d+e=k ∧ d+e+f=k) :
    a=d ∧ b=e ∧ c=f := by omega
theorem full (s : Nat) (a : 6*54≤3*s+6) : 106≤s := by omega

end Study476
namespace Study477

theorem density (h a b x y z : Nat) (aa : a≤3) (bb : b≤3)
    (nonempty : 1≤h+a+b) (u : x≤h) (v : y≤a+b)
    (r : h=0 ∨ h=6 ∨ x<h) (s : a+b=0 ∨ a+b=6 ∨ y<a+b)
    (t : y≤2*a ∧ y≤2*b) (l : z≤h ∧ z≤2*a) :
    11*(x+y+z)+18≤18*(h+a+b) := by omega
theorem blocking (p r v e n : Nat) (a : v+12*p=12*9831360)
    (b : e+12*r=18*517440) (c : 2*r≤3*p)
    (d : 18*n+11*e≤18*v) : n≤112284480 := by omega
theorem packing (m n p : Nat) (a : n+10*p=2662660000) (b : n≤112284480*m) :
    2662660000≤10*p+112284480*m ∧ (m≤23 → 8011696≤p) := by omega

end Study477
namespace Study478

def nbr (u : Nat) : List Nat :=
  if u < 12 then [(u+11)%12,(u+1)%12,12+(u+11)%12,12+(u+8)%12,12+(u+4)%12]
  else [(u+1)%12,(u+4)%12,(u+8)%12]
def expand (L : List Nat) := (L ++ L.flatMap nbr).eraseDups
def reach (u : Nat) := expand (expand (expand [u]))
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
theorem diameter : (List.range 24).all (fun i => (reach 0).contains i && (reach 12).contains i) = true := by decide
def hits (t : Nat) := [1,4,8].all (fun i => [1,4,8].contains ((t+i)%12))
def mirror (t : Nat) := [1,4,8].all (fun i => [1,4,8].contains ((t+12-i)%12))
theorem asymmetry : (List.range 12).filter hits = [0] ∧ (List.range 12).filter mirror = [] := by decide

theorem twists (a b c : Nat) (r : a<3 ∧ b<3 ∧ c<3)
    (p : a≠b ∧ a≠c ∧ b≠c) (h : a≠0 ∧ b≠1 ∧ c≠2) :
    (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) := by omega

end Study478
namespace Study479

def traceN : Nat → Nat
  | 0 => 2
  | 1 => 2
  | n+2 => 2 * traceN (n+1) + traceN n
theorem orbitCount : traceN 12=39202 ∧
    traceN 12 + traceN 6 + 2*traceN 4 + 2*traceN 3 + 2*traceN 2 + 4*traceN 1 =
    12*3293 := by decide
theorem contacts (t a b u v : Nat) (x : a+2*b≤12) (y : a+b=t)
    (z : v+3*t=72) (h : u+2*v+3*t+96=24*57) :
    t≤12 ∧ u=1128+3*t ∧ u+v+t=1200+t ∧ (t=12 → b=0) := by omega
theorem cells (z x y d : Nat) (a : z+x+y+d=12) (h : y=d) :
    x+2*y≤12 := by omega

end Study479
namespace Study480

theorem excess (p z a b c e f g : Nat) (u : 10*p+e+f+g≤z)
    (x : a≤10*p+e) (y : b≤a+f) (v : c≤b+g) :
    a≤z ∧ b≤z ∧ c≤z := by omega
theorem four (p z a b c r : Nat) (h : r=10*p+a+b+c)
    (x : a≤540*p) (y : b≤54*a) (v : c≤54*b)
    (s : a≤z ∧ b≤z ∧ c≤z) :
    r≤1604350*p ∧ r≤29710*p+z ∧ r≤550*p+2*z ∧ r≤10*p+3*z := by omega
theorem injective (r p z : Nat) (x : r≤10*p+3*z) (y : z=10*p) : r≤40*p := by omega
theorem zeroCase (w m p r : Nat) (x : w+4*m+r=2662660000)
    (a : 10*p≤r) (b : r≤1604350*p) :
    (p=0 ↔ w+4*m=2662660000) := by omega

end Study480
namespace Joint

-- Count sources and incoming arcs above the first, directly from the indegrees.
def zeros : List Nat → Nat
  | [] => 0
  | 0::l => zeros l + 1
  | (_+1)::l => zeros l

def excess : List Nat → Nat
  | [] => 0
  | x::l => (x-1) + excess l

theorem ledger (l : List Nat) : l.sum + zeros l = l.length + excess l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;> simp only [List.sum_cons, List.length_cons, zeros, excess] <;> omega

-- l.sum is the number of marked starts.  m is an upper bound on a maximal packing.
-- The incidence and layer statements remain explicit hypotheses.
theorem simultaneous (l : List Nat) (p m w f a b c e g h : Nat)
    (size : l.length=2662660000)
    (terminal : l.sum+10*p=l.length)
    (pack : l.sum≤112284480*m)
    (partition : w+4*f+(10*p+a+b+c)=l.length)
    (room : e+g+h≤excess l)
    (first : a≤10*p+e ∧ a≤540*p)
    (second : b≤a+g ∧ b≤54*a)
    (third : c≤b+h ∧ c≤54*b) :
    (p=0 ↔ w+4*f=2662660000) ∧
    (p=0 → 24≤m) ∧
    (m≤23 → 8011696≤p) ∧
    2662660000≤w+4*f+10*p+3*zeros l ∧
    2662660000≤w+4*f+1604350*p := by
  have bal := ledger l
  have cap := Study480.excess p (zeros l) a b c e g h (by omega) first.1 second.1 third.1
  have limits := Study480.four p (zeros l) a b c (10*p+a+b+c) rfl first.2 second.2 third.2 cap
  have pk := Study477.packing m l.sum p (by omega) pack
  have equiv := Study480.zeroCase w f p (10*p+a+b+c) (by omega) (by omega) limits.1
  exact ⟨equiv, by omega, pk.2, by omega, by omega⟩

-- The path discrepancy cannot be supported by too few sources.
theorem sources (l : List Nat) (p d : Nat) (arcs : l.sum+10*p=l.length)
    (up : d≤6*(zeros l+excess l)) (lo : 6*zeros l≤d+6*excess l) :
    60*p≤d ∧ d+60*p≤12*zeros l := by
  have h := ledger l
  exact Study475.discrepancy d (zeros l) p (excess l) (by omega) up lo

#print axioms ledger
#print axioms simultaneous
#print axioms sources
end Joint

