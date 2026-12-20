import Std
set_option autoImplicit false
namespace Balanced

theorem split (a b : Nat) (h : a+b=7) (mix : a>0 ∧ b>0) (order : a≤b) :
    (a=1 ∧ b=6) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=4) := by omega

theorem forced (a b rem : Nat) (h : a+b=7) (mix : a>0 ∧ b>0) (order : a≤b)
    (cnt : rem+2*a*b=28) : rem=16 ∨ rem=8 ∨ rem=4 := by
  rcases split a b h mix order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem blocks (a b c d : Nat) (size : a+b=7) (left : a+c=7) (right : b+d=7) :
    d=a ∧ c=b := by omega

theorem diagonal (bit m : Nat) (b : bit≤1) (s : 16≤bit+6*m) : m≥3 := by omega

theorem pair (e s : Nat) (l : 24≤e) (tot : e+s≤226+49)
    (allBig : 38*7≤s) : False := by omega

theorem global (P L : Nat) (p : P+L=400) (old : P=400 ∨ P≤174)
    (zero : L=226 → 57*32 ≤ 8*L) : P=400 ∨ P≤173 := by
  by_cases h : L=226
  · have := zero h;omega
  omega

#print axioms forced
#print axioms blocks
#print axioms diagonal
#print axioms pair
#print axioms global
end Balanced
