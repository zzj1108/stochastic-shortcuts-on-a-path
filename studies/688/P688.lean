import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S688
def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
def upper (s c k : Nat) :=
  3250*energy s c/(energy s c+(gap s c k)^2)
def choose (s : Nat) := if s ≤ 1833 then 7 else if s ≤ 1876 then 8
  else if s ≤ 2049 then 7 else 6
def budget (s k : Nat) :=
  min s (min ((4114-s)/k) (6*(2057-s)/(k-3)))
def valid (s : Nat) : Bool :=
  let k := choose s
  let c := upper s 0 k
  decide (6 ≤ k ∧ k ≤ 8 ∧ 0 < gap s c k ∧ 2*s+2*c ≤ 9750 ∧
    budget s k + upper s c k < 600)
theorem scan : ∀ i : Fin 2058, valid i.val = true := by decide +kernel
theorem tail (s b k j : Nat) (bnd : b ≤ 2057) (lo : 6 ≤ k)
    (support : j ≤ s) (degree : s+k*j ≤ 2*b)
    (surplus : j*(k-3) ≤ 6*(b-s)) : j ≤ budget s k := by
  unfold budget
  have a : j ≤ (4114-s)/k := by
    apply (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
    rw [Nat.mul_comm]
    omega
  have c : j ≤ 6*(2057-s)/(k-3) := by
    apply (Nat.le_div_iff_mul_le (show 0 < k-3 by omega)).mpr
    omega
  omega
theorem conclusion (s b : Nat) (inc : s ≤ b)
    (inputs : ∀ k : Nat, 6 ≤ k → k ≤ 8 →
      let c := upper s 0 k
      0 < gap s c k → 2*s+2*c ≤ 9750 →
      ∃ j, j ≤ s ∧ s+k*j ≤ 2*b ∧ j*(k-3) ≤ 6*(b-s) ∧
        600 ≤ j + upper s c k) : 2058 ≤ b := by
  apply Nat.le_of_not_gt
  intro bad
  have v : valid s = true := scan ⟨s,by omega⟩
  unfold valid at v
  obtain ⟨p,q,r,t,h⟩ := of_decide_eq_true v
  obtain ⟨j,x,y,z,m⟩ := inputs _ p q r t
  have e := tail s b _ j (by omega) p x y z
  exact (Nat.not_lt_of_le (Nat.le_trans m (Nat.add_le_add_right e _))) h
#print axioms scan
#print axioms tail
#print axioms conclusion
end S688
