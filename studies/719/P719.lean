import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S719
def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
theorem grid : ∀ w d : Fin 30, 0 < d.val → d.val < w.val →
    let g := 58-w.val
    870 < need g d.val ∨ (g+2)*(870-w.val*g) < 2*need g d.val := by
  decide +kernel
theorem vanish (w d R B : Nat) (size : w ≤ 29)
    (pos : 0 < d) (hi : d < w) (b : B ≤ 870)
    (cost : need (58-w) d ≤ R) (h : R ≤ B)
    (cap : 2*R ≤ (58-w+2)*(B-w*(58-w))) : False := by
  have x := grid ⟨w,by omega⟩ ⟨d,by omega⟩ pos hi
  dsimp only at x
  have a := Nat.mul_le_mul_left (58-w+2)
    (show B-w*(58-w) ≤ 870-w*(58-w) by omega)
  omega
#print axioms grid
#print axioms vanish
end S719
