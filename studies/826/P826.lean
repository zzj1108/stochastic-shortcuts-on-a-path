import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S826
theorem reduce (R T w h l : Nat) (a : R ≤ 2588) (b : T=h+l)
    (u : 65*h ≤ 65*l+455*w+w*w) (v : T ≤ R)
    (p : T ≤ 2588 → 14*w ≤ R ∧ 120*l+840*w ≤ 10*R+50*h)
    (q : T ≤ 739 → 28*w ≤ R ∧ 120*l+610*w ≤ 10*R+24*h)
    (r : T ≤ 539 → 32*w ≤ R ∧ 120*l+540*w ≤ 10*R+9*h) :
    T ≤ 739 ∧ T ≤ 539 ∧ T ≤ 466 := by
  obtain ⟨_,p1⟩ := p (by omega)
  have x := Nat.mul_le_mul_right w (show w ≤ 184 by omega)
  have m : T ≤ 739 := by omega
  obtain ⟨_,p2⟩ := q m
  have y := Nat.mul_le_mul_right w (show w ≤ 92 by omega)
  have n : T ≤ 539 := by omega
  obtain ⟨_,p3⟩ := r n
  have z := Nat.mul_le_mul_right w (show w ≤ 80 by omega)
  omega
#print axioms reduce
end S826
