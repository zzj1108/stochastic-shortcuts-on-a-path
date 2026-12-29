import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S690
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem cutoff (t : Nat) (small : t ≤ 1227)
    (e : 186*(73*3250-115*t)^2 ≤ 225*3064*(t*(3250-t))) : False := by
  have a := growth t 1227 small (by decide)
  have b : 73*3250-115*1227 ≤ 73*3250-115*t := by omega
  have c := Nat.mul_le_mul b b
  rw [Nat.pow_two] at e
  omega
theorem endpoint (s j : Nat)
    (peel : s ≤ 1041 → ∃ x r : Nat,
      (186 ≤ x → 186*(73*3250-115*(s+186))^2 ≤
        225*3064*((s+186)*(3250-(s+186)))) ∧
        1227 ≤ r ∧ r ≤ s+x+j) : 1042 ≤ s+j := by
  by_cases a : s ≤ 1041
  · obtain ⟨x,r,u,v,w⟩ := peel a
    by_cases b : 186 ≤ x
    · exact (cutoff _ (by omega) (u b)).elim
    · omega
  · omega
theorem copies (s j P d : Nat)
    (a : 1042 ≤ s+j) (p : 4*(s+j) ≤ 10*P+4*d) :
    2084 ≤ 5*P+2*d ∧ (d=0 → 417 ≤ P) := by omega
#print axioms growth
#print axioms cutoff
#print axioms endpoint
#print axioms copies
end S690
