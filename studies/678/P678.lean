import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S678
def productCost (d l : Nat) := (39-d)*(39-l)+l
def treeCost (d l : Nat) := d*(1+d*l)+d*(l-d)
theorem tree (s d l total : Nat)
    (a : 1+d*l ≤ s) (b : s*d + d*(l-d) ≤ total) :
    treeCost d l ≤ total := by
  unfold treeCost
  have h := Nat.mul_le_mul_left d a
  rw [Nat.mul_comm s d] at b
  have v : d*(l-d) ≤ d*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega
theorem comparison (d l g : Nat) (a : 39 ≤ g) :
    productCost d l ≤ (g-d)*(g-l)+l := by
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right a d)
    (Nat.sub_le_sub_right a l)) l
theorem scan : ∀ i j : Fin 18,
    let d := i.val+1
    let l := j.val+1
    l < d ∨ 726 ≤ productCost d l ∨ 726 ≤ treeCost d l := by decide +kernel
theorem impossible (d l total : Nat)
    (a : 1 ≤ d) (b : d ≤ l) (c : l ≤ 18)
    (p : productCost d l ≤ total) (t : treeCost d l ≤ total)
    (cap : total ≤ 720) : False := by
  have r := scan ⟨d-1,by omega⟩ ⟨l-1,by omega⟩
  change l-1+1 < d-1+1 ∨ 726 ≤ productCost (d-1+1) (l-1+1) ∨
    726 ≤ treeCost (d-1+1) (l-1+1) at r
  rw [Nat.sub_add_cancel a,Nat.sub_add_cancel (show 1 ≤ l by omega)] at r
  omega
theorem nextEven (b : Nat) (h : b%2=0) (x : 720 < b) : 722 ≤ b := by omega
#print axioms tree
#print axioms comparison
#print axioms scan
#print axioms impossible
#print axioms nextEven
end S678
