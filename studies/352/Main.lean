import Std
namespace Study352

-- Bilinear forms over the binary field, evaluated on two fixed vectors.
theorem fixedVanish {V : Type} (A : V → V) (S D C : V → V → Bool)
    (latin : ∀ x y, C x y = (S (A x) y ^^ S x (A y) ^^ D x (A y) ^^
      D y (A x) ^^ D x y ^^ D y x))
    (x y : V) (hx : A (A x) = A x) (hy : A (A y) = A y) :
    C (A x) (A y) = false := by
  rw [latin, hx, hy]
  cases S (A x) (A y) <;> cases D (A x) (A y) <;> cases D (A y) (A x) <;> decide

theorem constantColumn {α : Type} (v : α → Bool)
    (pair : ∀ i j, (v i ^^ v j) = false) (i j : α) : v i = v j := by
  have h := pair i j
  cases a : v i <;> cases b : v j <;> simp_all

theorem triangleTest (s t u a b c : Bool) :
    ((s ^^ a ^^ b) ^^ (t ^^ b ^^ c) ^^ (u ^^ c ^^ a)) = (s ^^ t ^^ u) := by
  cases s <;> cases t <;> cases u <;> cases a <;> cases b <;> cases c <;> decide

theorem kernelWeight (w : Nat) (h : 57+1 ≤ w ∨ 3250 ≤ 57*w) :
    58 ≤ w := by omega

theorem rankThree (w : Nat) (h : 7*58 ≤ 4*w) : 102 ≤ w := by omega

theorem rankTwo (w a b c : Nat) (total : a+b+c ≤ w)
    (p : 58 ≤ a+b) (q : 58 ≤ b+c) (r : 58 ≤ c+a) :
    87 ≤ w ∧ 116 ≤ w+a ∧ a+58 ≤ w := by omega

theorem exceptional (m k x : Nat) (few : m ≤ 185)
    (avg : 3250*k ≤ 112*m)
    (bound : 3250*k + (58-2*k)*x ≤ 112*m) :
    k ≤ 6 ∧ x ≤ 357 := by
  have g : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at bound <;> omega

theorem ninePartners (x : Nat) (upper : x ≤ 357)
    (union : 9*44 ≤ x+36) : False := by omega

theorem highCount (m w h : Nat) (few : m ≤ 185)
    (deg : 2*w+14*h ≤ 2*m) (nonzero : 58 ≤ w) :
    h ≤ 18 ∧ (87 ≤ w → h ≤ 14) := by omega

theorem rankOneLarge (m w h : Nat) (few : m ≤ 185) (nw : 58 ≤ w)
    (cost : 8*(w-h)+16*(h-4) ≤ 2*m) : False := by omega

theorem rankOneHidden (m w h : Nat) (few : m ≤ 185) (nw : 58 ≤ w)
    (many : 17 ≤ h) (cost : 4*(w-h)+16*(h-2) ≤ 2*m) : False := by omega

theorem rankOnePair (w : Nat) (nw : 58 ≤ w) (star : w-2 ≤ 55) :
    False := by omega

theorem rankTwoWindow (m w p : Nat) (few : m ≤ 185)
    (partners : p ≤ 8) (cost : 2*(w-p) ≤ m) : w ≤ 100 := by omega

theorem degreeTwo (m w h : Nat) (few : m ≤ 185)
    (nh : h ≤ 8) (cost : 2*(w-h)+2*(116-w-h) ≤ m) : False := by omega

theorem classSizes (w h a : Nat) (nw : w ≤ 100) (nh : h ≤ 8)
    (lo : 116 ≤ w+a) (hi : a+58 ≤ w) :
    h < a ∧ a+h ≤ 50 := by omega

theorem starPropagation (outside : Nat) (small : outside ≤ 50)
    (mixed : Prop) (force : mixed → 56 ≤ outside) : ¬mixed := by
  intro m
  have := force m
  omega

theorem closedStar (wt : Nat) (near : wt ≤ 50+1)
    (distance : wt=0 ∨ 58 ≤ wt) : wt=0 := by omega

-- Both hub rows would have to equal the same closed star off the high set.
theorem distinctHubs {α : Type} (a b common : α → Bool) (light : α → Prop)
    (agreeA : ∀ i, light i → a i = common i)
    (agreeB : ∀ i, light i → b i = common i)
    (sep : ∃ i, light i ∧ a i ≠ b i) : False := by
  obtain ⟨i,li,h⟩ := sep
  exact h ((agreeA i li).trans (agreeB i li).symm)

#print axioms fixedVanish
#print axioms constantColumn
#print axioms triangleTest
#print axioms kernelWeight
#print axioms rankThree
#print axioms rankTwo
#print axioms exceptional
#print axioms ninePartners
#print axioms highCount
#print axioms rankOneLarge
#print axioms rankOneHidden
#print axioms rankOnePair
#print axioms rankTwoWindow
#print axioms degreeTwo
#print axioms classSizes
#print axioms starPropagation
#print axioms closedStar
#print axioms distinctHubs
end Study352

namespace Study352
theorem twoRootRows (s t : Bool) (even : (s ^^ t) = false) : s = t := by
  cases s <;> cases t <;> simp_all

set_option maxRecDepth 4000 in
theorem constantZero (b : Bool)
    (even : ((List.replicate 57 b).foldl Bool.xor false) = false) :
    b = false := by
  cases b
  · rfl
  · exact False.elim ((by decide : ¬ ((List.replicate 57 true).foldl Bool.xor false) = false) even)

theorem tripleCount (r n : Nat) (many : 3 ≤ r) (each : 55*r ≤ n) : 165 ≤ n := by omega
#print axioms twoRootRows
#print axioms constantZero
#print axioms tripleCount
end Study352
