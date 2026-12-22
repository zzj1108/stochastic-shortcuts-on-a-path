import Std
namespace Study553

def swap (a b x : Fin 4) := if x=a then b else if x=b then a else x
def s := swap 0
theorem doubleSwap : ∀ x : Fin 4, s 1 (s 2 (s 3 (s 2 x))) =
    swap 0 1 (swap 2 3 x) := by decide
theorem unitStep (x : Int) (h : (3*x)%55=0) : x%55=0 := by omega
theorem triple : ∀ x : Fin 4, s 2 (s 1 (s 3 (s 2 x))) =
    swap 1 3 (swap 1 2 x) := by decide

-- audit
#print axioms doubleSwap
#print axioms unitStep
#print axioms triple
end Study553
