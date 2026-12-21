import Std

namespace Study458

theorem receive (r z : Nat) (h : 20*z≤5*(6+4*r)) : z≤r+1 := by omega
theorem count (a k t l d : Nat) (n : a+t+l=55) (out : 7*k≤a+t+l+d)
    (size : a≤3*k) (low : l≤d) :
    7*k≤55+d ∧ (d=0 → t≥34) ∧ (d=5 → t≥26) ∧ (d=10 → t≥18) ∧
    (d=15 → t≥10) ∧ (d=20 → t≥5) := by omega
theorem slack (a k t l d : Nat) (n : a+t+l=55) (out : 7*k≤a+t+l+d)
    (size : a≤3*k) (low : l≤d) (div : d%5=0) : 25≤d+t := by
  obtain ⟨_,a1,a2,a3,a4,a5⟩ := count a k t l d n out size low
  omega
end Study458

namespace Study459

theorem cost (e h d y : Nat) (account : d+5*y=12*e) (cap : e≤d+h)
    (p : h=0 ∨ (e=53 ∧ h≤5) ∨ (e=52 ∧ h≤4) ∨ (e=51 ∧ h≤3) ∨
         (e=50 ∧ h≤2) ∨ (e=49 ∧ h≤1)) : 26*e+265*h≤53*d := by
  rcases p with t|t|t|t|t|t <;> omega
theorem cancel (S U A B T h : Nat) (x : 25*S≤A+T) (r : T≤5*h)
    (y : 26*U+265*h≤53*B) : 1325*S+26*U≤53*(A+B) := by omega
theorem global (P H S U D : Nat) (a : 55*S+U=12*P)
    (b : D+6300*H=144*P) (c : 1325*S+26*U≤53*D) :
    5775*H≤127*P := by omega
end Study459

namespace Study460

theorem quiet (a d : Nat) (h : 7*a≤55+d) (l : 55≤a+d) (v : d%5=0) :
    45≤d := by omega
theorem mass (U n g : Nat) (h : U≤53*n) (s : 2*n≤12*g) : U≤318*g := by omega
theorem bounds (P H S U Q D g : Nat)
    (tot : D+6300*H=144*P) (inc : 55*S+U=12*P)
    (sl : 1325*S+1060*Q+26*U≤53*D) (test : 3*S≤3*Q+5*U) (defect : U≤318*g) :
    1547070*H≤34021*P ∧ 11018700*H≤234684*P+18721614*g := by
  have a : 2915*D≥15900*P+105*U+58300*Q := by omega
  have b : 36*P≤165*Q+278*U := by omega
  have c : 14734*D≥6703*12*P := by omega
  have e : 11018700*H≤234684*P+58873*U := by omega
  omega
theorem cap (P H g : Nat) (bal : P+g=266266000)
    (x : 1547070*H≤34021*P) (y : 11018700*H≤234684*P+18721614*g) :
    H≤5852966 ∧ (H=5852966 → 266157612≤P ∧ P≤266157614) ∧
    (266257989≤P → H≤5684560) ∧ (5000000≤H → 227369860≤P) := by omega
theorem threshold (H : Nat) :
    (34021*266257988<1547070*H ↔ 5855174≤H) := by omega
end Study460

namespace Assembly23

structure Full where
  a : Nat
  k : Nat
  t : Nat
  l : Nat
  d : Nat
  q : Nat
  marks : Nat
  size : a+t+l=55
  receive : 7*k≤a+t+l+d
  classes : a≤3*k
  low : l≤d
  div : d%5=0
  alternative : (q=0 ∧ 3≤marks) ∨ (q=1 ∧ k=a ∧ t=0)

structure Partial where
  e : Nat
  h : Nat
  d : Nat
  y : Nat
  upper : e≤53
  slack : e≤d+h
  account : d+5*y=12*e
  types : h=0 ∨ (e=53 ∧ h≤5) ∨ (e=52 ∧ h≤4) ∨ (e=51 ∧ h≤3) ∨
          (e=50 ∧ h≤2) ∨ (e=49 ∧ h≤1)

def total {α : Type} (x : List α) (f : α → Nat) := (x.map f).sum

theorem fullSum (x : List Full) :
    25*x.length+20*total x Full.q ≤ total x Full.d+total x Full.t ∧
    3*x.length ≤ 3*total x Full.q + total x Full.marks := by
  induction x with
  | nil => simp [total]
  | cons z zs ih =>
    have w := Study458.slack z.a z.k z.t z.l z.d z.size z.receive z.classes z.low z.div
    have r : 25+20*z.q≤z.d+z.t ∧ 3≤3*z.q+z.marks := by
      rcases z.alternative with b|b
      · omega
      · have i := z.receive
        have j := z.size
        have s := z.low
        have h := Study460.quiet z.a z.d (by omega) (by omega) z.div
        omega
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem partialSum (x : List Partial) :
    26*total x Partial.e + 265*total x Partial.h ≤ 53*total x Partial.d ∧
    total x Partial.e ≤ 53*x.length := by
  induction x with
  | nil => simp [total]
  | cons z zs ih =>
    have r := Study459.cost z.e z.h z.d z.y z.account z.slack z.types
    have u := z.upper
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem joint (x : List Full) (y : List Partial) (P H g : Nat)
    (copies : 55*x.length + total y Partial.e = 12*P)
    (deficits : 2*y.length≤12*g)
    (slacks : total x Full.d + total y Partial.d + 6300*H = 144*P)
    (charge : total x Full.t ≤ 5*total y Partial.h)
    (tests : total x Full.marks ≤ 5*total y Partial.e)
    (mass : P+g=266266000) :
    1547070*H≤34021*P ∧ 11018700*H≤234684*P+18721614*g ∧
    H≤5852966 ∧ (H=5852966 → 266157612≤P ∧ P≤266157614) ∧
    (266257989≤P → H≤5684560) ∧ (5000000≤H → 227369860≤P) := by
  obtain ⟨s,m⟩ := fullSum x
  obtain ⟨a,b⟩ := partialSum y
  have u := Study460.mass _ _ _ b deficits
  obtain ⟨l,r⟩ := Study460.bounds P H x.length (total y Partial.e)
    (total x Full.q) (total x Full.d + total y Partial.d) g slacks copies
    (by omega) (by omega) u
  exact ⟨l,r,Study460.cap P H g mass l r⟩

#print axioms fullSum
#print axioms partialSum
#print axioms joint
end Assembly23
