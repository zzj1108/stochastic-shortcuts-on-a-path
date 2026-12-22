import Std
namespace Study551

theorem orders : ∀ x : Fin 11, 0<x.val → x.val≠10 →
    x.val=1 ∨ x.val^5%11=1 ∨ x.val^5%11=10 := by decide
theorem deficit (a b c : Nat) (p : a+b+c=5) (q : a≤1) :
    220≤55*(b+c) ∧ (55*50*(b+c)=11000 ∨ 55*50*(b+c)=13750) := by omega
theorem cycles : 5+10*5=55 ∧ 5+5*10=55 := by decide

-- audit
#print axioms orders
#print axioms deficit
#print axioms cycles
end Study551
