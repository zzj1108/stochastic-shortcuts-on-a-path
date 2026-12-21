import Std
namespace Study452

theorem split (a b c : Nat) (h : 3*a+4*b+5*c=6) : a=2 ∧ b=0 ∧ c=0 := by omega
theorem rows (s t : Nat) (a : s+t=30) (b : s+2*t=40) : s=20 ∧ t=10 := by omega
theorem partners (one two : Nat) (a : one+two=20)
    (b : 2*10+one+2*two=2*20) : two=0 ∧ one=20 := by omega
theorem impossible (k : Nat) (a : 2*k=3*20) (b : k≤5*4) : False := by omega

-- audit
#print axioms split
#print axioms rows
#print axioms partners
#print axioms impossible
end Study452
