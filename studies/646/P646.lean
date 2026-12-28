import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S646
def floorDeg (s r : Nat) := 63 - r - (s-5)/(56-r)
def slope (s r : Nat) := r * floorDeg s r / (s-1)
def gapTest (s r : Nat) : Bool :=
  let b := floorDeg s r
  let k := slope s r
  decide (r*(r-4)+(s-1)*k*(k+1) < 2*k*r*b)

theorem certA : ∀ i : Fin 43, gapTest 60 (i.val+6) = true := by decide +kernel
theorem certB : ∀ i : Fin 37, gapTest 122 (i.val+6) = true := by decide +kernel

theorem integerGap (z : Int) : 0 ≤ z*(z-1) := by
  by_cases h : z ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem threeNeighbors (a b overlap : Nat)
    (x : a = 2) (y : b = 2) (h : overlap ≤ 1) :
    3 ≤ a+b-overlap := by omega

theorem incidence (hits cap low : Nat)
    (h : hits ≤ cap) (j : low ≤ hits) (g : cap < low) : False := by omega

theorem gap (s p : Nat) (hs : s ≥ 57)
    (a : s ≤ 60 → 18*s ≤ 10*p)
    (b : s ≤ 122 → 16*s ≤ 10*p)
    (c : 8*s ≤ 10*p) : p ≥ 98 := by omega
#print axioms certA
#print axioms certB
#print axioms integerGap
#print axioms threeNeighbors
#print axioms incidence
#print axioms gap
end S646
