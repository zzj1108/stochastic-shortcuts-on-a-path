import Std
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
