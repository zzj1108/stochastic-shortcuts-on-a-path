import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S709
def spend (g c : Nat) := if g < c then c else 0
theorem charge (g c : Nat) (_p : g ≤ c) :
    spend g c ≤ (g+1)*(c-g) := by
  unfold spend
  split
  · have b := Nat.mul_le_mul_left g (show 1 ≤ c-g by omega)
    rw [Nat.mul_one] at b
    rw [Nat.add_mul,Nat.one_mul]; omega
  · omega
theorem sums (g : Nat) (l : List Nat) (h : ∀ c ∈ l, g ≤ c) :
    (l.map (spend g)).sum ≤ (g+1)*(l.map (fun c => c-g)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have q := charge g a (h a (by simp))
    have k := ih (fun c v => h c (by simp [v]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega
#print axioms charge
#print axioms sums
end S709
