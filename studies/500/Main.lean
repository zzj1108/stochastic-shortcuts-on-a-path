import Std
namespace Study500

theorem sandwich (p a b u : Nat) (t : 30*p=1540*a+u)
    (x : b≤u) (y : u≤1537*b) :
    1540*a+b≤30*p ∧ 30*p≤1540*a+1537*b := by omega
theorem largeCut (s : Nat) (a : 4≤s) (b : s≤1625) : 12756≤s*(3193-s) := by
  have h := Nat.mul_le_mul_left (s-4) (show 4≤3193-s by omega)
  have e : (s-4)*(3193-s)+4*(3193-s)=s*(3193-s) := by
    rw [←Nat.add_mul, Nat.sub_add_cancel a]
  omega
theorem smallCut (b : Nat) (h : 3*3247≤b+167 ∨ 3*3190+55*54/2≤b ∨
    2*3248+2*1596≤b+114) : 9574≤b := by omega
theorem extremes (a z b p : Nat) (t : a+z+b=5187000) (x : b=0)
    (y : 0<a → 0<z → 9574≤b) (l : 1540*a+b≤30*p) (u : 30*p≤1540*a+1537*b) :
    (a=0 ∧ p=0) ∨ (z=0 ∧ p=266266000) := by omega

-- audit
#print axioms sandwich
#print axioms largeCut
#print axioms smallCut
#print axioms extremes
end Study500
