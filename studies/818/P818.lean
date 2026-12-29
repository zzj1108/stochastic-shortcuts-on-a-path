import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S818
theorem grid : ∀ u : Fin 142, 102 ≤ u.val →
    u.val*u.val+8546 < 203*u.val := by decide +kernel
theorem heavy (u P m B h I Q t : Nat) (x : 102 ≤ u) (y : u ≤ P+m)
    (b : 29*u ≤ B) (p : B ≤ 30*P+m)
    (a : h+30*u ≤ 30*(P+m)+m) (c : 2*B ≤ I+2*h) (d : Q ≤ 10*u)
    (e : 116*u+I ≤ u*t+u*u+Q) (f : 78*t+1160 ≤ 20*(P+m)+m) :
    142 ≤ P+m := by
  by_cases w : P+m ≤ 141
  · have l : m ≤ 43 := by omega
    have k := Nat.mul_le_mul_left u (show t ≤ 21 by omega)
    rw [Nat.mul_comm u 21] at k
    have r := grid ⟨u, by omega⟩ x
    dsimp only at r
    omega
  · omega
#print axioms grid
#print axioms heavy
end S818
