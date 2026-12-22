import Std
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
