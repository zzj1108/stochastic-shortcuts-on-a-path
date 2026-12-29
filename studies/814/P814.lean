import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S814
theorem close (b : Fin 10 → Prop)
    (a : b 0) (c : b 1) (d : b 2)
    (p : b 0 → b 1 → b 9) (q : b 0 → b 2 → b 8)
    (r : b 1 → b 2 → b 6) (s : b 8 → b 9 → b 0)
    (u : b 0 → b 6 → b 7)
    (v : b 1 → b 8 → b 5)
    (w : b 2 → b 9 → b 4)
    (x : b 4 → b 5 → b 3) :
    b 3 ∧ b 4 ∧ b 5 ∧ b 7 ∧ b 8 ∧ b 9 ∧ b 6 := by
  have h := p a c
  have k := q a d
  have y := r c d
  exact ⟨x (w d h) (v c k),w d h,v c k,u (s k h) y,k,h,y⟩
#print axioms close
end S814
