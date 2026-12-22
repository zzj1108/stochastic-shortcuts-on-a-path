import Std
namespace Study519

def weighted (d : Nat) : Nat :=
  220*d^9+1287*d^8+3432*d^7+5005*d^6+4368*d^5+2380*d^4+816*d^3+171*d^2+20*d+1
theorem at226 : weighted 226 + 365569092235232827051 = 226^10 := by decide
theorem at225 : 225^10 ≤ weighted 225 := by decide
theorem small : 453^6 < 452^6+226^6 := by decide
theorem sign (u q v : Int) (x : q ≤ -347603700728035650405376)
    (y : u ≤ 347238131635800417578325) (z : v=q+u) : v<0 := by omega

-- audit
#print axioms at226
#print axioms at225
#print axioms small
#print axioms sign
end Study519
