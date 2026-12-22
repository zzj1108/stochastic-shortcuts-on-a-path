import Std
namespace Study497

theorem cube (a b c d u l i : Int) (x : b=53*i+1-d-a)
    (y : c=53*a+54-b-(3-u-l-3*a)) :
    c=57*a+50-53*i+d+u+l := by omega
theorem identify (u c t : Nat) (x : (c=0 ∧ u=1) ∨ (c=1 ∧ u≤2))
    (y : t=51+u+c) : 52≤t ∧ t≤54 ∧ (t=54 ↔ c=1 ∧ u=2) := by omega
theorem twoRegular (x y : Nat) (h : x+2*y=2) :
    (x=2 ∧ y=0) ∨ (x=0 ∧ y=1) := by omega

-- audit
#print axioms cube
#print axioms identify
#print axioms twoRegular
end Study497
