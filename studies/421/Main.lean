import Std
namespace Study421

theorem twoColumns {X A : Type} (f : X → Nat → A)
    (h : ∀ x y i j, x ≠ y → i ≠ j → f x i = f y i → f x j ≠ f y j)
    (x y : X) (i j : Nat) (e : i ≠ j) (a : f x i = f y i) (b : f x j = f y j) : x = y := by
  by_cases n : x = y
  · exact n
  · exact False.elim (h x y i j n e a b)
theorem arraySize : 3250 - 5 - 5*55 = 55*54 ∧ 2970 + 55 = 55*55 := by decide
theorem degree (d : Nat) (h : 10 + 5*d + 5 = 275) : d = 52 ∧ d + 5 = 57 := by omega
theorem counts (a b : Nat) (x : 5*a=275) (y : b+1=a) : a=55 ∧ b=54 := by omega

-- audit
#print axioms twoColumns
#print axioms arraySize
#print axioms degree
#print axioms counts
end Study421
