import Std
namespace Study546

def fits (a b c : Nat) : Prop :=
  let u := [0,1,a,b,c]
  u.eraseDups.length=5 ∧
  (1+b)%5=((a+10-(1+c))*a+(1+c))%5 ∧
  (a+c)%5=((a+10-(1+c))*b+(1+c))%5 ∧
  b%5=((a+10-(1+c))*c+(1+c))%5
set_option maxRecDepth 10000 in
theorem unique : ∀ a b c : Fin 5, fits a.val b.val c.val →
    a.val=2 ∧ b.val=3 ∧ c.val=4 := by
  unfold fits
  decide
theorem exampleFits : fits 2 3 4 := by unfold fits; decide

-- audit
#print axioms unique
#print axioms exampleFits
end Study546
