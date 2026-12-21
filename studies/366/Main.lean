import Std
namespace Study366

theorem split (d a b i j : Bool) (h : (a ^^ b ^^ d) = (i ^^ j)) :
    d = ((a ^^ j) ^^ (b ^^ i)) := by
  revert h
  cases d <;> cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem share (a b c y : Bool) (p : (a ^^ c)=y) (q : (b ^^ c)=y) : a=b := by
  revert p q
  cases a <;> cases b <;> cases c <;> cases y <;> decide

theorem column {V : Type} (edge : V → V → Prop) (a b c : V → Bool)
    (exist : ∀ j, ∃ k, edge k j) (eq : ∀ i k, a i=a k)
    (arc : ∀ k j, edge k j → (a k ^^ b j)=c j)
    (i j : V) : (a i ^^ b j)=c j := by
  obtain ⟨k,h⟩ := exist j
  rw [eq i k,arc k j h]

theorem dim (d r : Nat) (h : d+3250*56=1729*1520+r) :
    d=2446080+r := by omega

-- audit
#print axioms split
#print axioms share
#print axioms column
#print axioms dim
end Study366
