import Std
namespace Study527

theorem gap (q L base : Int) (n : 5≤q)
    (u : 16*(L-base)≤12*q-7) (v : 2*(L-base)≥4*q-9) : False := by omega
theorem parts (q a b : Nat) (n : 5≤q)
    (p : a+b=2*q-2) (u : a+1≤q) (v : b+1≤q) :
    a=q-1 ∧ b=q-1 := by omega
theorem size (q : Nat) : q^2+2*q+2=(q+1)^2+1 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega
theorem precision : 25183*125>7058*446 ∧ 25183=113*223-16 := by decide

-- audit
#print axioms gap
#print axioms parts
#print axioms size
#print axioms precision
end Study527
