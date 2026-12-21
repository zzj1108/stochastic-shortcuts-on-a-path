import Std
namespace Study430

theorem capacity (t m : Nat) (a : 20*t ≤ 5*m) (b : m%4=2) : 4*t+2 ≤ m := by omega
theorem localBound (B S M T Z n : Nat) (a : 4*B+6*S+M=2970)
    (b : T=6*S) (c : 4*T+2*Z ≤ M) (d : 55 ≤ Z+S)
    (e : B ≤ 605+S) (f : B=5*n) : 32*B≤19800 ∧ n≤123 := by omega
theorem whole (x : Nat) (a : 1260*x ≤ 58094400*123) : x≤5671120 := by omega
theorem pentagons : 50*21*6=5*1260 ∧ 3250*1596*56=5*58094400 := by decide

-- audit
#print axioms capacity
#print axioms localBound
#print axioms whole
#print axioms pentagons
end Study430
