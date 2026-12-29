import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S799
theorem odd (P B m J F : Nat) (p : 1208 ≤ B) (q : B ≤ 30*P+m)
    (r : 3*F=m+2*J) (e : F%2=0) :
    1208+2*J ≤ 30*P+3*F ∧
    (P=0 → 404 ≤ F ∧ (F=404 → 1208 ≤ m ∧ m ≤ 1212 ∧ J ≤ 2) ∧
      (1660 ≤ B → 554 ≤ F) ∧ (1858 ≤ B → 620 ≤ F)) := by omega
theorem even (P d m A C : Nat) (a : 4458+m ≤ 30*P+2*d)
    (b : 2*d+2*C ≤ 3*A+m) :
    4458+2*C ≤ 30*P+3*A ∧ (P=0 → 1486 ≤ A) ∧
    (P=0 → m=0 → A=1486 → C=0 ∧ d=2229) := by omega
#print axioms odd
#print axioms even
end S799
