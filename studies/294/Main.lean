import Std
namespace Orbits
theorem residue : (65*4)%7=1 ∧ (4*4-3*3)%7=0 ∧ 4%7≠0 ∧
    152%19=0 ∧ 325%19≠0 := by decide
theorem seven (a n h : Nat) (t : 7*a+15=57+7)
   (long : 7*(n+16)+2=3250) (diff : 2*(h+56)+2*a=n) :
   a=7 ∧ n=448 ∧ h=161 ∧ 3*h=483 := by omega
theorem nineteen (a n h : Nat) (t : 19*a=57)
   (long : 19*(n+3)+1=3250) (diff : 2*(h+21)+2*a=n) :
   a=3 ∧ n=168 ∧ h=60 ∧ 9*h=540 := by omega
#print axioms residue
#print axioms seven
#print axioms nineteen
end Orbits
