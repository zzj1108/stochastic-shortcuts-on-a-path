import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S666
def cost (l n : Nat) := n + if l = 0 then 0 else 1
theorem angle (l n e : Nat)
    (hand : l+2*n ≤ 2*e) : cost l n ≤ e := by
  unfold cost
  split <;> omega
theorem surcharge (l n e : Nat) (hand : l+2*n ≤ 2*e) :
    cost l n + (l-1)/2 ≤ e := by
  unfold cost
  split <;> omega
theorem sumBudget (a : List (Nat × Nat × Nat))
    (h : ∀ x ∈ a, x.1 + 2*x.2.1 ≤ 2*x.2.2) :
    (a.map (fun x => cost x.1 x.2.1 + (x.1-1)/2)).sum ≤
    (a.map (fun x => x.2.2)).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have e := surcharge _ _ _ (h x (by simp))
    have t := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons]
    omega
theorem incidence (s centers zeros extra b : Nat)
    (cover : s ≤ centers+zeros)
    (budget : centers+zeros+extra ≤ b) : s+extra ≤ b := by omega
theorem tight (s centers zeros extra b : Nat)
    (cover : s ≤ centers+zeros)
    (budget : centers+zeros+extra ≤ b) (equal : b=s) :
    extra=0 ∧ centers+zeros=s := by omega
#print axioms angle
#print axioms surcharge
#print axioms sumBudget
#print axioms incidence
#print axioms tight
end S666
