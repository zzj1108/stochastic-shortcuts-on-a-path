import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S677
def row (g t k : Nat) : Bool := decide (∀ i : Fin k,
  let l := i.val
  (2*l < g ∨ t < l*(g-l)) ∧
  ∀ j : Fin k, let d := j.val+1
    l < d ∨ 2*t < d*((3*g+1)/2-d+l) ∨ 2*t < (g-d)*(g-l)+l)
theorem floorShort (g t k L : Nat) (h : row g t k = true)
    (a : g ≤ 2*L) (b : L*(g-L) ≤ t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨L,u⟩).1
  change 2*L < g ∨ t < L*(g-L) at w
  omega
theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
    (a : 0 < d) (b : d ≤ l) (c : l ≤ L)
    (e : d*((3*g+1)/2-d+l) ≤ 2*t)
    (f : (g-d)*(g-l)+l ≤ 2*t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨l,by omega⟩).2 ⟨d-1,by omega⟩
  change l < d-1+1 ∨ 2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l) ∨
    2*t < (g-(d-1+1))*(g-l)+l at w
  rw [Nat.sub_add_cancel a] at w
  omega

def meets (t L : Nat) : Prop :=
  (39 ≤ 2*L ∧ L*(39-L) ≤ t) ∨
  ∃ d l : Nat, 0 < d ∧ d ≤ l ∧ l ≤ L ∧
    d*(59-d+l) ≤ 2*t ∧ (39-d)*(39-l)+l ≤ 2*t
theorem extract (t L k : Nat) (a : meets t L) (cap : Nat)
    (u : t ≤ cap) (h : row 39 cap k=true) : k ≤ L := by
  rcases a with ⟨x,y⟩ | ⟨d,l,x,y,z,p,q⟩
  · exact floorShort 39 cap k L h x (by omega)
  · apply floorLong 39 cap k d l L h x y z
    · change d*(59-d+l) ≤ 2*cap
      omega
    · omega
theorem at256 : row 39 256 25 = true := by decide +kernel
theorem at243 : row 39 243 26 = true := by decide +kernel
theorem at226 : row 39 226 27 = true := by decide +kernel
theorem at207 : row 39 207 28 = true := by decide +kernel
theorem at188 : row 39 188 30 = true := by decide +kernel
theorem at150 : row 39 150 32 = true := by decide +kernel
theorem at112 : row 39 112 34 = true := by decide +kernel
theorem at74 : row 39 74 37 = true := by decide +kernel
theorem finish (t L : Nat) (init : t ≤ 256)
    (edge : L ≤ t) (two : t+52+17*L ≤ 720)
    (allSteps : t+19*L ≤ 720) (a : meets t L) : False := by
  have h256 := extract t L 25 a 256 (by omega) at256
  have h243 := extract t L 26 a 243 (by omega) at243
  have h226 := extract t L 27 a 226 (by omega) at226
  have h207 := extract t L 28 a 207 (by omega) at207
  have h188 := extract t L 30 a 188 (by omega) at188
  have h150 := extract t L 32 a 150 (by omega) at150
  have h112 := extract t L 34 a 112 (by omega) at112
  have h74 := extract t L 37 a 74 (by omega) at74
  omega
#print axioms floorShort
#print axioms floorLong
#print axioms extract
#print axioms at256
#print axioms at243
#print axioms at226
#print axioms at207
#print axioms at188
#print axioms at150
#print axioms at112
#print axioms at74
#print axioms finish
end S677
