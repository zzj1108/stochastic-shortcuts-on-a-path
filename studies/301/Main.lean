import Std
namespace Study301
theorem dimension (u v d : Nat) (a : u+v=57*d) (b : 7*u=8*v) :
 d%5=0 ∧ 5*u=152*d ∧ 5*v=133*d := by omega
theorem divisors : ((List.range 57).filter (fun b => 56%b==0 && b%5==1)) = [1,56] := by decide
theorem blocks (b : Nat) (h : b ∣ 56) (a : b%5=1) : b=1 ∨ b=56 := by
 have l := Nat.le_of_dvd (by decide : 0<56) h
 have m : b ∈ (List.range 57).filter (fun i => 56%i==0 && i%5==1) := by
  simp [Nat.mod_eq_zero_of_dvd h,a,show b<57 by omega]
 rw [divisors] at m
 simpa using m
#print axioms dimension
#print axioms divisors
#print axioms blocks
end Study301
