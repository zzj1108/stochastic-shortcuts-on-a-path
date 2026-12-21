import Std
namespace Study403

theorem skew (x y : Int) : x-y = -(y-x) := by omega
theorem star (x : Int) (L : List Int) (zero : ∀ v ∈ L, v=0)
    (balance : x+L.sum=0) : x=0 := by
  have u : L.sum=0 := by
    clear balance
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.sum_cons,zero a (by simp),ih (fun v h => zero v (by simp [h]))]
      rfl
  omega
theorem slice (b h t : Nat) (size : b+2*t=56) (non : h>0) (len : 3*h≤b) :
    4≤b ∧ b%2=0 ∧ (t+h)%2=(b/2+h)%2 ∧
    ((t+h)%2=0 → 6≤b ∧ (b=6 → h=1)) := by omega
theorem dimension : 55*54/2=1485 ∧ 1485*1485=2205225 := by decide

-- audit
#print axioms skew
#print axioms star
#print axioms slice
#print axioms dimension
end Study403
