import Std
namespace Study360

theorem kernelSum {X Y : Type} (f g : X → Y) (zero : Y)
    (op : Y → Y → Y) (cancel : ∀ u v, op u v=zero ↔ u=v)
    (disjoint : ∀ x y, f x = g y → f x = zero)
    (x : X) : op (f x) (g x) = zero ↔ f x = zero ∧ g x = zero := by
  rw [cancel]
  constructor
  · intro e
    exact ⟨disjoint x x e,e.symm.trans (disjoint x x e)⟩
  · exact fun h => h.1.trans h.2.symm

theorem noTriple {X Y : Type} (f g k : X → Y) (op : Y → Y → Y)
    (sum : ∀ x, k x = op (f x) (g x))
    (direct : ∀ x, ∃ y, op (f y) (g y) = f x)
    (outside : ∃ x, ∀ y, k y ≠ f x) : False := by
  obtain ⟨x,h⟩ := outside
  obtain ⟨y,e⟩ := direct x
  exact h y ((sum y).trans e)

theorem fourRanks (a b c d : Nat) (ab : a+b=c+d)
    (ac : a+c=b+d) (ad : a+d=b+c) : a=b ∧ a=c ∧ a=d := by omega

theorem graphBlock (a b c : Bool)
    (ha : a ≠ false) (hb : b ≠ false) (hc : c ≠ false) :
    xor (xor a false) (xor b c) ≠ false := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem lower (d : Nat) (h : d>0) (e : d%2=0) (k : d≠2) : d≥4 := by omega

-- audit
#print axioms kernelSum
#print axioms noTriple
#print axioms fourRanks
#print axioms graphBlock
#print axioms lower
end Study360
