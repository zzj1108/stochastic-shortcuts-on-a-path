import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S642
theorem leaf (n : Nat) (h : n ≤ 3) (hp : n > 0)
    (he : n % 2 = 0) : n = 2 := by omega

theorem partners (a b c : Nat) (h : a + b = 2)
    (j : a + c = 2) (k : b + c = 2) : a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

theorem matchSizes (a b c d ab bc cd : Nat)
    (h : a = ab ∧ b = ab) (i : b = bc ∧ c = bc)
    (j : c = cd ∧ d = cd) : a = b ∧ b = c ∧ c = d := by omega

theorem structureAtFour (k t m leaves : Nat)
    (e : t = k + k + k + k) (f : m + k = t)
    (g : 2 * leaves = 2 * m) (h : 4 ≤ m) :
    2 ≤ k ∧ 8 ≤ t ∧ 6 ≤ m ∧ leaves = 3 * k := by omega

theorem incidence (d t : Nat) (minD : 4 ≤ d)
    (budget : 4 * d ≤ 3 * t) (even : t % 2 = 0)
    (low : d = 4 → ∃ k : Nat, t = 4 * k) :
    8 ≤ t := by
  by_cases h : d = 4
  · obtain ⟨k, hk⟩ := low h
    omega
  · omega

theorem global (s p : Nat) (hs : 57 ≤ s) (sum : 8 * s ≤ 10 * p) :
    46 ≤ p := by omega

theorem noTriangle {V : Type} (E : V → V → Prop)
    (girth : ∀ i j k, E i j → E j k → E k i → False)
    (v : Fin 3 → V) (a : E (v 0) (v 1)) (b : E (v 1) (v 2))
    (c : E (v 2) (v 0)) : False := girth _ _ _ a b c
#print axioms leaf
#print axioms partners
#print axioms matchSizes
#print axioms structureAtFour
#print axioms incidence
#print axioms global
#print axioms noTriangle
end S642
