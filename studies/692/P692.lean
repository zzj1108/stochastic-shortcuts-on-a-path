import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S692
def kBudget (g L a t : Nat) := a < L ∧ L + a*L+(g-1-a)*(g-L) ≤ 2*t
theorem heavy (g L a t : Nat) (g0 : 2 ≤ g) (sa : a < g)
    (p : kBudget g L a t) (thin : 4*t < g*g) :
    g < 2*L ∧ g*(g-1) ≤ 2*t+(g-2)*L := by
  obtain ⟨q,r⟩ := p
  have e : g*(g-1) + g = g*g := by
    rw [← Nat.mul_succ]; congr 1; omega
  have u : (g-2)*L+2*L=g*L := by rw [← Nat.add_mul]; congr 1; omega
  by_cases h : 2*L ≤ g
  · have b := Nat.mul_le_mul_right (g-2*L) (show g-L ≤ g-1-a by omega)
    have z := congrArg (fun n : Nat => n*L) (show g=(a+1)+(g-1-a) by omega)
    simp only [Nat.add_mul,Nat.one_mul] at z
    rw [show g-L=L+(g-2*L) by omega, Nat.mul_add] at r
    have w := Nat.mul_le_mul_right (g-2*L) (show g ≤ 2*(g-L) by omega)
    rw [Nat.mul_sub, Nat.mul_left_comm g 2 L, Nat.mul_assoc] at w
    have y := Nat.mul_le_mul_left g h
    rw [Nat.mul_left_comm] at y
    omega
  · refine ⟨by omega, ?_⟩
    have b := Nat.mul_le_mul_left a (show g-L ≤ L by omega)
    have v := congrArg (fun n : Nat => n*(g-L)) (show g-1=a+(g-1-a) by omega)
    simp only [Nat.add_mul] at v
    have w := Nat.mul_le_mul_left (g-1) (show g ≤ L+(g-L) by omega)
    rw [Nat.mul_add,Nat.mul_comm _ g] at w
    have y : (g-1)*L+L=g*L := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
#print axioms heavy
end S692
