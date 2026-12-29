import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S803
def bit (m i : Nat) := m/2^i%2
def boundary (m : Nat) := (if bit m 0=1 then 7 else 0) ^^^
    (if bit m 1=1 then 25 else 0) ^^^ (if bit m 2=1 then 42 else 0) ^^^
    (if bit m 3=1 then 52 else 0)
def weight (m : Nat) := bit m 0+bit m 1+bit m 2+bit m 3+bit m 4+bit m 5
def fee (q m : Nat) := weight m+weight (q ^^^ boundary m)
theorem complements : ∀ i : Fin 16,
    boundary i.val=boundary (15-i.val) ∧
    weight i.val+weight (15-i.val)=4 := by decide +kernel
theorem price : ∀ i : Fin 64, ∀ j : Fin 16,
    fee i.val j.val%2=weight i.val%2 ∧
    (2 < weight j.val → fee i.val (15-j.val)+2 ≤ fee i.val j.val) := by decide +kernel
#print axioms complements
#print axioms price
end S803
