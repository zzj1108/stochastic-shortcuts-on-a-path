import Std
namespace Study518

theorem tree (n c s : Nat) (a : n≤10) (b : c+2≤2*n)
    (h : s+27*n≤10*n+27*c) : s≤316 := by omega
theorem linear (n : Nat) (a : n≤6) : 32*n≤316 := by omega
theorem at350 : 316*350^9+701^10 < 350^10+700^10+10*700^9 := by decide
theorem kernel (u : Int) (x : u=2*2+4*(-1)) : u=0 := by omega

-- audit
#print axioms tree
#print axioms linear
#print axioms at350
#print axioms kernel
end Study518
