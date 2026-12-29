import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S794
theorem tailBound (s j x h R X : Nat) (a : x < X) (b : h ≤ j)
    (c : 1231 ≤ R) (d : R ≤ s+x+h) :
    max s (1232-X) ≤ s+j := by omega
theorem combine (s l a b c d i j k u : Nat) (p : l ≤ s)
    (A : max s (1232-a) ≤ s+i) (B : max s (1232-b) ≤ s+j)
    (C : max s (1232-c) ≤ s+k) (D : max s (1232-d) ≤ s+u) :
    max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
      ≤ 4*s+i+j+k+u := by
  have q (x : Nat) : max l x ≤ max s x := Nat.max_le.mpr
    ⟨Nat.le_trans p (Nat.le_max_left s x),Nat.le_max_right s x⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (q _) (q _)) (q _)) (q _))
      (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add A B) C) D) (by omega))
#print axioms tailBound
#print axioms combine
end S794
