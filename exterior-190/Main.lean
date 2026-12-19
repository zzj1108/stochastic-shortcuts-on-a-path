import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Exterior190
theorem cover (t u : Int) (h : u ≤ 8*t) (a : t ≤ 6) : u < 57 := by omega
theorem pairCover (u : Int) (h : u+1 ≤ 8*7) : 2 ≤ 57-u := by omega
theorem full (s : Int) (a : 0 < s) (b : s ≤ 7) (h : 7 ∣ s) :
    s = 7 := by omega
theorem crossSection (a b : Int) (ha : 0 ≤ a ∧ a < 7) (hb : 0 ≤ b ∧ b < 7)
    (h : 7 ∣ a-b) : a = b := by omega
#print axioms cover
#print axioms pairCover
#print axioms full
#print axioms crossSection
end Exterior190
