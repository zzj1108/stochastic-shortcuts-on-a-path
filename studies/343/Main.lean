import Std
namespace Study343
theorem smallWord {F : Type} [OfNat F 0] (adj : (Fin 13 → F) → Fin 9 → F)
    (image : (Fin 9 → F) → Fin 13 → F) (size : (Fin 13 → F) → Nat)
    (orth : ∀ u, adj (image u) = fun _ => 0)
    (free : ∀ v, (adj v = fun _ => 0) → size v ≤ 5 → size v = 0)
    (u : Fin 9 → F) (hu : size (image u) ≠ 0) : 6 ≤ size (image u) := by
  by_cases h : size (image u) ≤ 5
  · exact False.elim (hu (free (image u) (orth u) h))
  · omega

theorem zeros (w z k : Nat) (len : w + z = 13) (even : w = 2*k)
    (lower : w = 0 ∨ w ≥ 6) :
    z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 7 ∨ z = 13 := by omega

theorem impossibleMoments (a b c d t : Nat)
    (m0 : a+b+c+d+1 = t)
    (m1 : 4*(a+3*b+5*c+7*d+13) = 13*t)
    (m2 : 16*(3*b+10*c+21*d+78) = 78*t)
    (m3 : 64*(b+10*c+35*d+286) = 286*t)
    (m4 : 256*(5*c+35*d+715) = 715*t)
    (m5 : 1024*(c+21*d+1287) = 1287*t) : False := by omega

theorem quotientStep (n r d : Nat) (a : r ≤ d) (b : 2*d ≤ r+n)
    (c : r = n ∨ r+1=n) : d=r := by omega


theorem surviving (b : Nat) (lo : 13 ≤ b) (hi : b ≤ 43)
    (modulo : b % 3 = 1) (small : b ≠ 13) (other : 56-b ≠ 13) :
    b = 16 ∨ b = 19 ∨ b = 22 ∨ b = 25 ∨ b = 28 ∨ b = 31 ∨
    b = 34 ∨ b = 37 ∨ b = 40 := by omega

theorem totals : 18+175+31396+59354=90943 ∧ 35169+3871=39040 := by decide
#print axioms smallWord
#print axioms zeros
#print axioms impossibleMoments
#print axioms quotientStep
#print axioms surviving
#print axioms totals
end Study343
