import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S650
theorem load (a b c d w : Nat) (slots : a+b+c+d+w ≤ 10)
    (one : a > 0 → w ≥ 6 ∧ a ≤ 2)
    (two : b > 0 → w ≥ 4)
    (three : c > 0 → w ≥ 2) :
    12*a + 6*b + 4*c + 3*d ≤ 36 := by
  by_cases h : a > 0
  · obtain ⟨x,y⟩ := one h
    omega
  by_cases j : b > 0
  · have := two j
    omega
  by_cases f : c > 0
  · have := three f
    omega
  omega

theorem remote (t lost k : Nat) (a : 0 < t)
    (b : lost ≤ 2*(t-1)) (c : 6 ≤ k+lost) :
    8 ≤ k+2*t := by omega

theorem tangent (z : Nat) (h : z ≤ 70) :
    4*z ≤ z*(z-1)+6 := by
  have p : ∀ i : Fin 71, 4*i.val ≤ i.val*(i.val-1)+6 := by decide +kernel
  exact p ⟨z, by omega⟩

theorem packing (u l : Nat) (h : u ≤ 1010)
    (j : 70*40 ≤ l) (k : 4*l ≤ 70*69+6*u) : False := by omega

theorem shortPack (u : Nat) (h : u ≤ 374)
    (a : 8*52 ≤ u+28) : False := by omega

theorem small : ∀ i : Fin 6, 400 ≤
    (2*i.val+8)*(58-(2*i.val+8)) := by decide +kernel

theorem endgame (p u w : Nat) (h : 260 ≤ u)
    (tot : u ≤ 10*p) (lim : u ≤ 312 → 4*u ≤ 10*p)
    (budget : 12*(u-w) ≤ 36*p) (a : 313 ≤ u → u ≤ 374 → w ≤ 7)
    (b : u ≤ 1010 → w ≤ 69) : 102 ≤ p := by omega
#print axioms load
#print axioms remote
#print axioms tangent
#print axioms packing
#print axioms shortPack
#print axioms small
#print axioms endgame
end S650
