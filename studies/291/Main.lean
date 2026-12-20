import Std
namespace Grid
def legal (k r b : Nat) : Prop :=
  8≤k ∧ k≤12 ∧ 3≤r ∧ r≤8 ∧ 4≤b ∧ b≤8 ∧ r+b≤k ∧
  336≤b*(k-1)*(k-2) ∧ r*(8-b)≤2*(k-b) ∧ b*(8-r)≤2*(k-r)
instance (k r b : Nat) : Decidable (legal k r b) := by unfold legal; infer_instance
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem table : ∀ k : Fin 13, ∀ r b : Fin 9, legal k.val r.val b.val →
    k.val=12 ∧ ((r.val=4 ∧ b.val=4) ∨ (r.val=6 ∧ b.val=6)) := by
  decide +kernel
theorem common (shared : Nat) (hi : shared≤2)
    (points : 24≤8*shared+2*(8-shared)) : shared=2 := by omega
#print axioms table
#print axioms common
end Grid
