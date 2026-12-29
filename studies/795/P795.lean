import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S795
def test (t x k : Nat) : Prop :=
  let v := 2*t+x
  let G := 3250*(233-4*k)-115*v
  x ≤ 180 ∧ v ≤ 3250 ∧
    225*(3250-x)*(3250*(4*t+x)-v*v) < x*(G*G)
instance (t x k : Nat) : Decidable (test t x k) := by unfold test; infer_instance
def good (l t a b c d : Nat) : Prop :=
  t ≤ 1135 ∧ test t a 13 ∧ test t b 16 ∧ test t c 19 ∧ test t d 22 ∧
  4532 ≤ max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
instance (l t a b c d : Nat) : Decidable (good l t a b c d) := by
  unfold good
  infer_instance
theorem selectRow (s : Nat) (h : s < 1133) :
    ∃ l t a b c d, l ≤ s ∧ s ≤ t ∧ good l t a b c d := by
  by_cases p : s ≤ 1080
  · exact ⟨0,1080,61,78,105,152,by omega,p,by decide +kernel⟩
  by_cases q : s ≤ 1081
  · exact ⟨1081,1081,61,78,106,153,by omega,q,by decide +kernel⟩
  by_cases r : s ≤ 1084
  · exact ⟨1082,1084,61,79,106,154,by omega,r,by decide +kernel⟩
  by_cases u : s ≤ 1088
  · exact ⟨1085,1088,62,80,107,156,by omega,u,by decide +kernel⟩
  by_cases v : s ≤ 1095
  · exact ⟨1089,1095,62,81,109,159,by omega,v,by decide +kernel⟩
  by_cases w : s ≤ 1110
  · exact ⟨1096,1110,64,83,113,167,by omega,w,by decide +kernel⟩
  exact ⟨1111,1135,67,88,120,180,by omega,by omega,by decide +kernel⟩
#print axioms selectRow
end S795
