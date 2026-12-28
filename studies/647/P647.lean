import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S647
theorem noShortRow (k : Nat)
    (ks : k ≤ 57) (p : 57*k ≤ k*(k-1)) : k = 0 := by
  by_cases h : k = 0
  · exact h
  have a := Nat.mul_le_mul_left k (show k-1 ≤ 56 by omega)
  rw [Nat.mul_comm 57 k] at p
  omega

theorem rowSupport (k : Nat) (a : 0 < k) (b : k ≤ 57)
    (inside outside : Nat) (i : inside + outside = 57)
    (j : outside ≤ k-1) : 58-k ≤ inside := by omega

theorem block (s k u : Nat) (h : k * (58-k) ≤ s)
    (j : s+1 ≤ u) : k*(58-k)+1 ≤ u := by omega

theorem smallSupport : ∀ i : Fin 26,
    216 ≤ (2*i.val+4)*(58-(2*i.val+4)) := by decide +kernel

theorem largeRow (u k : Nat) (a : u ≤ 216) (b : k ≥ 4)
    (c : k % 2 = 0) (d : k*(58-k)+1 ≤ u) :
    54 ≤ k := by
  by_cases h : k ≥ 54
  · exact h
  let i : Fin 26 := ⟨(k-4)/2, by omega⟩
  have r : 2*i.val+4 = k := by dsimp [i]; omega
  have t := smallSupport i
  rw [r] at t
  omega

theorem pairCount (w u : Nat) (c : w = 112)
    (d : w+3 ≤ u) : 115 ≤ u := by omega

theorem zeroProduct (a b c : Bool) :
    ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by cases a <;> cases b <;> cases c <;> decide
#print axioms noShortRow
#print axioms rowSupport
#print axioms block
#print axioms smallSupport
#print axioms largeRow
#print axioms pairCount
#print axioms zeroProduct
end S647
