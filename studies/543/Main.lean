import Std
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
