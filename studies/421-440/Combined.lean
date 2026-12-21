import Std

namespace Study435

def required (a b c : Nat) : Nat :=
  4*((57+b)*(57-b)+b*(b-a)+c*b)+2*(1+a+b)+(a-1)*(a-2)+(b-1)*(b-2)

def pass (a b c : Nat) : Bool :=
  let n := 1229+8*c
  decide (n+2*a*b < 114+56*(a+b) ∨ 6*n+(57+b)*(56+b) < required a b c)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem finiteTest : ∀ b : Fin 24, ∀ a : Fin 24, a.val ≤ b.val →
    ∀ c : Fin 32, pass (a.val+1) (b.val+1) (c.val+1) = true := by decide

theorem expand (a b c n : Nat) (p : 1≤a) (q : a≤b) (r : b≤24)
    (s : 1≤c) (t : c≤32) (u : 114+56*(a+b) ≤ n+2*a*b)
    (v : required a b c ≤ 6*n+(57+b)*(56+b)) : 1230+8*c ≤ n := by
  have h := finiteTest ⟨b-1,by omega⟩ ⟨a-1,by omega⟩
    (by change a-1 ≤ b-1; omega) ⟨c-1,by omega⟩
  change pass (a-1+1) (b-1+1) (c-1+1) = true at h
  rw [Nat.sub_add_cancel p,Nat.sub_add_cancel (show 1≤b by omega),Nat.sub_add_cancel s] at h
  simp only [pass,decide_eq_true_eq] at h
  omega
theorem room (m n : Nat) (a : n≤1485) (b : 6500≤24*m+2*n) : 148≤m := by omega
end Study435

namespace Study436

theorem row (a b z : Nat) (h : a+b+z=7) (w : 2*a+3*b=18)
    (p : 1≤a) : a=3 ∧ z=0 := by omega
theorem degree (D s : Nat) (a : 18*s≤D) (b : D<72) : s≤3 := by omega
theorem bound (D Z m t : Nat) (a : 6≤m) (b : 18*m≤2*D+Z)
    (x : m=6 → D=36 ∧ Z=36 ∨ 72≤D)
    (y : m=7 → D=6*t) (c : m=7 → D<72 → D≤63)
    (d : m=7 → D=60 → 15≤Z) : 72≤D+Z := by
  by_cases u : m=6
  · have := x u
    omega
  by_cases v : m=7
  · have := y v
    by_cases w : D<72
    · have := c v w
      by_cases e : D=60
      · have := d v e
        omega
      · omega
    · omega
  · omega
end Study436

namespace Study437

theorem charge (E A B X Y : Nat)
    (a : 36*E≤A) (b : 72*E≤A+X) (c : 2*X≤3*Y) (d : Y≤B) :
    60*E≤A+B ∧ (A+B=60*E → A=36*E ∧ 2*X=3*Y ∧ Y=B) := by omega
theorem convert (E K E0 S g : Nat) (a : E≤E0+57*K)
    (b : 60*E0≤S) (c : S=30*g) : 2*E ≤ g+114*K := by omega
theorem ring (a b : Nat) (n : a+b=5) (x : 2≤b) :
    2*a≤3*b ∧ (2*a=3*b → b=2) := by omega
end Study437

namespace Study438

theorem point : ∀ x : Fin 58, let t:=x.val
    3*t ≤ t*t+2 ∧ 5*t ≤ t*t+6 ∧ 26+22*t ≤ 7*(t*t)+42 ∧
    (5≤t → 3*t+12 ≤ t*t+2 ∧ 5*t+6 ≤ t*t+6) := by decide
theorem first (n K a z L sq : Nat) (s : sq+2*a=K*K+56*K)
    (b : 3*(57*K)+2*z+12*L≤sq+2*n) :
    115*K+2*a+2*z+12*L ≤ 2*n+K*K := by omega
theorem second (n K a L sq : Nat) (s : sq+2*a=K*K+56*K)
    (b : 5*(57*K)+2*K+6*L ≤ sq+6*n+2*a)
    (c : 35*(57*K)+26*K+42*L ≤ 7*sq+42*n+26*a) :
    231*K+6*L≤6*n+K*K ∧ 1629*K+42*L ≤ 42*n+12*a+7*(K*K) := by omega
theorem subset (n : Nat) (h : 231*114 ≤ 6*n+114*114) : 2223 ≤ n := by omega
end Study438

namespace Study439

set_option maxHeartbeats 2000000 in
theorem numeric : ∀ k : Fin 117, let K:=k.val
    (K≤35 → K*K≤K+1190) ∧ (36≤K → K≤37 → K*K+2844≤115*K) ∧
    (39≤K → K≤57 → 7*(K*K)+16029≤684*K) ∧
    (58≤K → 7*(K*K)+48662≤1245*K) := by decide

theorem bound (K n a z L : Nat) (lo : 1≤K) (hi : K≤116)
    (base : 1230+8*min K 32 ≤ n) (pairs : 20*L+K ≤ K*K)
    (f : 115*K+2*a+2*z+12*L ≤ 2*n+K*K) (iso : K≤2*a+z)
    (s : 1629*K+42*L ≤ 42*n+12*a+7*(K*K)) :
    8000+64*K+2*L ≤ 7*n+2*a := by
  have h := numeric ⟨K,by omega⟩
  change (K≤35 → K*K≤K+1190) ∧ (36≤K → K≤37 → K*K+2844≤115*K) ∧
    (39≤K → K≤57 → 7*(K*K)+16029≤684*K) ∧ (58≤K → 7*(K*K)+48662≤1245*K) at h
  by_cases p : K≤35
  · have := h.1 p
    omega
  by_cases q : K≤37
  · have := h.2.1 (by omega) q
    omega
  by_cases r : K=38
  · subst K
    omega
  by_cases t : K≤57
  · have := h.2.2.1 (by omega) t
    omega
  · have := h.2.2.2 (by omega)
    omega
theorem boundary (n a z L : Nat) (h : 1486≤n) (f : 1463+a+z+6*L≤n)
    (i : 38≤2*a+z) (e : 7*n+2*a=8000+64*38+2*L) :
    n=1486 ∧ a=15 ∧ z=8 ∧ L=0 := by omega
end Study439

namespace Study440

theorem basic (K n L E g : Nat) (h : 7*n+50*K ≤ 2*E+2*L)
    (a : 5*L≤57*K) (b : 20*L+K≤K*K) (c : 24*E≤30*g)
    (d : 36*E≤30*g+684*K) :
    420*n+1632*K≤150*g ∧ 630*n+1089*K≤150*g+9*(K*K) := by omega
theorem large (K n g : Nat) (h : n=3250 ∨ 117≤K)
    (m : 117≤K → 2223≤n)
    (a : 420*n+1632*K≤150*g) (b : 630*n+1089*K≤150*g+9*(K*K)) :
    8012≤g := by
  rcases h with t|t
  · omega
  · have := m t
    by_cases u : K≤164
    · have q := Nat.mul_le_mul_left K u
      omega
    · omega
theorem strengthened (S0 S1 S2 Z0 Z1 Z2 E0 a : Nat)
    (h : 36*E0 ≤ S0) (w : 72*E0 ≤ S0+Z0)
    (c : 2*Z0+3*Z2 ≤ 3*Z1) (r : S2+Z1 ≤ S1+Z2) (b : 24*a≤S2) :
    60*E0+24*a ≤ S0+S1 := by omega

theorem small (K n a L E E0 g : Nat)
    (h : 7*n+50*K≤2*E+2*L)
    (b : K≠38 → 8012+64*K+2*L≤7*n+2*a)
    (x : K=38 → 1486≤n ∧ 1501+6*L≤a+n)
    (c : E+a=E0+57*K) (d : 60*E0+24*a≤30*g) : 8012≤g := by
  by_cases k : K=38
  · have := x k
    omega
  · have := b k
    omega
theorem threshold (P g K : Nat) (s : P+g=266266000)
    (h : 1≤K → 8012≤g) : (1≤K → P≤266257988) ∧ (266257989≤P → K=0) := by
  by_cases k : 1≤K
  · have := h k
    omega
  · omega
end Study440

namespace Assembly22

theorem noncritical (K n a z L : Nat) (lo : 1≤K) (hi : K≤116) (ne : K ≠ 38)
    (base : 1230+8*min K 32 ≤ n) (pairs : 20*L+K ≤ K*K)
    (f : 115*K+2*a+2*z+12*L ≤ 2*n+K*K) (iso : K≤2*a+z)
    (s : 1629*K+42*L ≤ 42*n+12*a+7*(K*K)) :
    8012+64*K+2*L ≤ 7*n+2*a := by
  have h := Study439.numeric ⟨K,by omega⟩
  change (K≤35 → K*K≤K+1190) ∧ (36≤K → K≤37 → K*K+2844≤115*K) ∧
    (39≤K → K≤57 → 7*(K*K)+16029≤684*K) ∧ (58≤K → 7*(K*K)+48662≤1245*K) at h
  by_cases p : K≤35
  · have := h.1 p
    omega
  by_cases q : K≤37
  · have := h.2.1 (by omega) q
    omega
  by_cases t : K≤57
  · have := h.2.2.1 (by omega) t
    omega
  · have := h.2.2.2 (by omega)
    omega

structure Region (K n : Nat) where
  x : Nat
  y : Nat
  xpos : 1≤x
  order : x≤y
  limit : y≤24
  grid : 114+56*(x+y)≤n+2*x*y
  moment : Study435.required x y (min K 32) ≤ 6*n+(57+y)*(56+y)

structure Counts (K n E L a g : Nat) where
  z : Nat
  sq : Nat
  E0 : Nat
  S0 : Nat
  S1 : Nat
  S2 : Nat
  Z0 : Nat
  Z1 : Nat
  Z2 : Nat
  region : n < 1230+8*min K 32 → Region K n
  moments : sq+2*a=K*K+56*K
  zeros : K ≤ 2*a+z
  first : 3*(57*K)+2*z+12*L ≤ sq+2*n
  second : 5*(57*K)+2*K+6*L ≤ sq+6*n+2*a
  weighted : 35*(57*K)+26*K+42*L ≤ 7*sq+42*n+26*a
  split : E+a=E0+57*K
  sum : S0+S1=30*g
  base : 36*E0 ≤ S0
  weight : 72*E0≤S0+Z0
  pent : 2*Z0+3*Z2≤3*Z1
  paid : S2+Z1≤S1+Z2
  both : 24*a≤S2

theorem joint (K n E L a g P : Nat)
    (balance : P+g=266266000)
    (degrees : 7*n+50*K ≤ 2*E+2*L) (slots : 5*L≤57*K)
    (pairs : 20*L+K≤K*K) (edges : 24*E≤30*g)
    (bonus : 36*E≤30*g+684*K)
    (subset : 117≤K → 231*114 ≤ 6*n+114*114)
    (data : 1≤K → K≤116 → n≠3250 → Counts K n E L a g) :
    (1≤K → 8012≤g) ∧ (1≤K → P≤266257988) ∧ (266257989≤P → K=0) := by
  have main : 1≤K → 8012≤g := by
    intro pos
    by_cases big : n=3250 ∨ 117≤K
    · obtain ⟨u,v⟩ := Study440.basic K n L E g degrees slots pairs edges bonus
      exact Study440.large K n g big (fun h => Study438.subset n (subset h)) u v
    have hi : K≤116 := by omega
    let d := data pos hi (by omega)
    have base : 1230+8*min K 32≤n := by
      by_cases h : n<1230+8*min K 32
      · let w := d.region h
        exact Study435.expand w.x w.y _ n w.xpos w.order w.limit
          (by change 1≤min K 32; omega) (by omega) w.grid w.moment
      · omega
    have f := Study438.first n K a d.z L d.sq d.moments d.first
    have s := (Study438.second n K a L d.sq d.moments d.second d.weighted).2
    have ch := Study440.strengthened d.S0 d.S1 d.S2 d.Z0 d.Z1 d.Z2 d.E0 a
      d.base d.weight d.pent d.paid d.both
    have zero := d.zeros
    have cost := d.sum
    refine Study440.small K n a L E d.E0 g degrees ?_ ?_ d.split (by omega)
    · intro ne
      exact noncritical K n a d.z L pos hi ne base pairs f zero s
    · intro k
      have kk : K*K=1444 := by rw [k]
      omega
  exact ⟨main, Study440.threshold P g K balance main⟩

#print axioms noncritical
#print axioms joint
end Assembly22
