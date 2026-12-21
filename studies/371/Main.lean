import Std
namespace Study371

theorem support (v e b : Nat) (a : 2*e≤3*b) (d : b+v≤e+2) :
   2*v≤b+4 := by omega

def choose (n : Nat) : Nat → Nat
| 0 => 1
| k+1 => choose n k * (n-k) / (k+1)

def moment (n : Nat) := n+15*n*(n-1)+90*choose n 3+
   choose 57 4*(480+360*(n-4))+7200*choose 57 5

theorem value : moment 29260=379928142969760 ∧
    3250*moment 29260 < 1036^6 := by decide

theorem interval (t : Nat) (p : 29260<2*t+1036) (q : 2*t<29260+1036) :
    14113≤t ∧ t≤15147 := by omega

theorem lower : 3250*14113=45867250 := by decide

-- audit
#print axioms support
#print axioms value
#print axioms interval
#print axioms lower
end Study371
