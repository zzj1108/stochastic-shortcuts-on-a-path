import Std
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
