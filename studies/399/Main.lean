import Std
namespace Study399

def W : Nat := 11453686699343621362260831200000
def top : Nat := 3592378870984655303010089925
def raw (k : Nat) := 5535660953310418668534539600000*118^k+
    4532139545681748132121350183771*120^k+
    383278959940138814134463426304*370^k+
    999014861540331092167467900000*372^k+
    3592378870984655303010089925*760^k
theorem law : raw 0=W ∧ raw 2=W*29260 ∧ raw 4=W*2577864520 ∧
  raw 6=W*379928142969760 ∧ raw 8=W*78685531126358907520 ∧ W<3250*top := by decide +kernel

def a := 152288
def b := 1954810936
def mean := 19232123859562890816
theorem expansion : 78685531126358907520+(a*a+2*b)*2577864520+b*b=
    mean+2*a*379928142969760+2*a*b*29260 := by decide
theorem tail (y : Nat) (h : 762^2≤y) : 250677152200+a*y≤y*y+b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [a,b,Nat.add_mul,Nat.mul_add,Nat.reducePow]
  omega
theorem margin : 200*3250*mean < 199*250677152200^2 := by decide
theorem window (n : Nat) (u : 29260<2*n+762) (l : 2*n<29260+762) :
    14250≤n ∧ n≤15010 := by omega

-- audit
#print axioms law
#print axioms expansion
#print axioms tail
#print axioms margin
#print axioms window
end Study399
