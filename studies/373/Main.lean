import Std
namespace Study373

theorem saturated (a : Nat) (u : a≤56) (l : 55+1≤a) : a=56 := by omega

theorem pair (b c : Nat) (e : b%2=0) (f : c%2=0) (g : b≤56) (h : c≤56)
    (u : 55≤b+c) (v : 55≤56-b+(56-c)) : b+c=56 := by omega

theorem balanced (a b c : Nat) (p : a+b=56) (q : a+c=56) (r : b+c=56) :
    a=28 ∧ b=28 ∧ c=28 := by omega

theorem dimension (d : Nat) (h : 2^d ∣ (56:Nat)) : d≤3 := by
  by_cases p : d≤3
  · exact p
  · have v : (2:Nat)^4 ∣ 2^d := Nat.pow_dvd_pow 2 (by omega)
    have bad : ¬ (2:Nat)^4 ∣ 56 := by decide
    exact (bad (Nat.dvd_trans v h)).elim

-- audit
#print axioms saturated
#print axioms pair
#print axioms balanced
#print axioms dimension
end Study373
