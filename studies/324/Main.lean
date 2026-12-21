import Std
namespace Study324
theorem rigid (d : Int) (a b : Nat → Int)
 (ha : ∀ i, a i=0 ∨ a i=1) (hb : ∀ i, b i=0 ∨ b i=1)
 (he : ∀ i, a i-b i=d) (j : d≠0) :
 (∀ i, a i=1 ∧ b i=0) ∨ (∀ i, a i=0 ∧ b i=1) := by
 by_cases h : d>0
 · left; intro i; specialize ha i; specialize hb i; specialize he i; omega
 · right; intro i; specialize ha i; specialize hb i; specialize he i; omega
theorem degree (a b k : Int) (v : (a=1 ∧ b=0) ∨ (a=0 ∧ b=1))
 (e : k=54*a+b) (l : 2≤k) (h : k≤53) : False := by omega
#print axioms rigid
#print axioms degree
end Study324
