import Std
namespace Duality
theorem parityLattice (p n dim tr : Int) (a : dim=n) (b : dim≤p)
    (trace : tr=p-n) : tr≥0 := by omega
theorem formula (f g t D m a b : Int) (trK : 456+56*t=8*f+g)
    (trA : m=49-t+7*a-8*b) (trI : f=1+t+a+b)
    (count : m=2850-50*f-g+D) :
    15*b=49*f+48*t-2352-D := by omega
theorem impossible (f g t D m b : Int)
    (cases : (f=16 ∧ g=384) ∨ (f=0 ∧ g=400) ∨ (f=400 ∧ g=0) ∨
      (f=50 ∧ g=0 ∧ D≥98))
    (tK : 456+56*t=8*f+g) (bound : b≥0)
    (inc : m=2850-50*f-g+D) (pos : m≥0 ∧ D≥0)
    (p : 15*b=49*f+48*t-2352-D)
    (sparse : D*D≤f*f*(f-1)) : False := by
  have h : f=400 := by omega
  subst f
  have lo : D≥17150 := by omega
  have := Int.mul_le_mul_of_nonneg_left lo (show 0≤D by omega)
  omega
theorem fixedOrder (r : Nat) (sz : r*r+1=172 ∨ r*r+1=82) : r=9 := by
  by_cases a : 14≤r
  · have := Nat.mul_le_mul a a; omega
  have d : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
theorem roots (a b : Nat) (eq : a=b) (dim : a+b=81) : False := by omega
#print axioms parityLattice
#print axioms formula
#print axioms impossible
#print axioms fixedOrder
#print axioms roots
end Duality
