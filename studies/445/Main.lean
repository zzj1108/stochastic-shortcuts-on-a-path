import Std
namespace Study445

theorem step : ∀ k : Fin 57, let m := k.val
    m*(m-1)/2=(m-1)+(m-1)*(m-2)/2 ∧
    (m*(m-1)/2=m-1 ↔ m≤2) := by decide
theorem combine (p z d c r : Nat) (a : p+1485+d=1540+z) (h : c=d+r) :
    p+c=55+z+r ∧ 55+z≤p+c := by omega
theorem total (P Z C : Nat) (h : 55*5187000+Z≤30*P+C) :
    285285000+Z≤30*P+C ∧ (C<285285000 → P>0) := by omega

-- audit
#print axioms step
#print axioms combine
#print axioms total
end Study445
