import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S694
theorem appendSum (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp [ih, Nat.add_assoc]
def weight (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum
theorem flatten (f : Nat → Nat) (sets : List (List Nat)) (n : Nat)
    (p : ∀ s ∈ sets, n ≤ weight f s) : sets.length*n ≤ weight f sets.flatten := by
  induction sets with
  | nil => simp [weight]
  | cons a t ih =>
    have x := p a (by simp)
    have y := ih (fun s h => p s (by simp [h]))
    simp only [weight,List.flatten_cons,List.map_append,appendSum,
      List.length_cons,Nat.succ_mul] at x y ⊢
    omega
theorem layer (f : Nat → Nat) (s : List Nat) (d : Nat)
    (h : ∀ x ∈ s, d ≤ f x) : s.length*d ≤ weight f s := by
  induction s with
  | nil => simp [weight]
  | cons x t ih =>
    have a := h x (by simp)
    have b := ih (fun y m => h y (by simp [m]))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at b ⊢
    omega
theorem disjointBudget (f : Nat → Nat) (sets : List (List Nat))
    (core : List Nat) (a b c l total : Nat)
    (p : ∀ s ∈ sets, a ≤ weight f s) (q : ∀ x ∈ core, b ≤ f x)
    (r : c ≤ sets.length) (s : l ≤ core.length)
    (t : weight f (core ++ sets.flatten) ≤ total) :
    c*a+l*b ≤ total := by
  have u := Nat.le_trans (Nat.mul_le_mul_right a r) (flatten f sets a p)
  have v := Nat.le_trans (Nat.mul_le_mul_right b s) (layer f core b q)
  simp only [weight,List.map_append,appendSum] at u v t
  omega
theorem scan : ∀ d : Fin 27, 0 < d.val →
    870 ≤ 30*(31-d.val)+(1+d.val^2)*d.val := by decide +kernel
#print axioms appendSum
#print axioms flatten
#print axioms layer
#print axioms disjointBudget
#print axioms scan
end S694
