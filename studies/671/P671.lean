import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S671
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem obstruction (t : Nat) (cap : t ≤ 1139)
    (mix : 74*(45*3250-57*t)^2 ≤ 64*(3250-74)*(t*(3250-t))) :
    False := by
  have u := growth t 1139 cap (by decide)
  have p : 45*3250-57*1139 ≤ 45*3250-57*t := by omega
  have q := Nat.mul_le_mul p p
  simp only [Nat.pow_two] at mix
  omega
theorem peel (s removed : Nat) (bound : s ≤ 1065)
    (stop : 74 ≤ removed → 74*(45*3250-57*(s+74))^2 ≤
        64*(3250-74)*((s+74)*(3250-(s+74)))) :
    removed ≤ 73 ∧ s+removed ≤ 1138 := by
  by_cases b : 74 ≤ removed
  · exact (obstruction _ (by omega) (stop b)).elim
  · omega
theorem connected (a b : Nat) (ga : 170 ≤ a) (gb : 1056 ≤ b)
    (absence : 3249*a*b ≤ 64*(3250-a)*(3250-b)) : False := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 ga) gb
  have hi := Nat.mul_le_mul
    (show 64*(3250-a) ≤ 64*(3250-170) by omega)
    (show 3250-b ≤ 3250-1056 by omega)
  omega
#print axioms growth
#print axioms obstruction
#print axioms peel
#print axioms connected
end S671
