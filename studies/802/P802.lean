import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S802
def mask (i : Fin 10) : Nat := [3,5,9,17,6,10,18,12,20,24][i.val]!
def meet (i j : Fin 10) := mask i &&& mask j
theorem star : ∀ i j : Fin 10, i ≠ j → meet i j ≠ 0 →
    meet i j = 1 ∨ meet i j = 2 ∨ meet i j = 4 ∨
      meet i j = 8 ∨ meet i j = 16 := by decide +kernel
theorem splitThree : ∀ i j k : Fin 10,
    i ≠ j → i ≠ k → j ≠ k → meet i j ≠ 0 → meet i k ≠ 0 → meet j k ≠ 0 →
    ((meet i j &&& mask k) = 0 ↔
      (List.finRange 10).any (fun a => meet a i == 0 && meet a j == 0 && meet a k == 0) = true) := by decide +kernel
#print axioms star
#print axioms splitThree
end S802
