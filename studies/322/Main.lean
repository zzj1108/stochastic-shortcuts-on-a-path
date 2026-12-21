import Std
namespace Study322
theorem parity (b f d : Int) (e : 256=4*(56-b)+12*f+6*b-6*d) :
 b%3=1 ∧ (b=4 → d%2=0) ∧ (b=7 → d%2=1) := by omega
theorem collisions (a : Nat) (l : 21*2≤a) (u : a≤6) : False := by omega
theorem both (b : Nat) (u : b≤56) (e : b%3=1)
 (a : b≠1) (c : b≠4) (d : 56-b≠1) (f : 56-b≠4) :
 7≤b ∧ b≤49 := by omega
theorem pencil (u v : Nat) (a : 2*u+4*v=4) (b : 3*u+10*v=10) :
 u=0 ∧ v=1 := by omega
theorem fano (u v : Nat) (a : 2*u+4*v=14) (b : 3*u+10*v=21) :
 u=7 ∧ v=0 := by omega
theorem count (f i e q : Nat) (a : f+i+e=21) (b : 3*i+e+q=21) :
 f=q+2*i := by omega
#print axioms parity
#print axioms collisions
#print axioms both
#print axioms pencil
#print axioms fano
#print axioms count
end Study322
