import Std
namespace Study533

def loss (h : Nat) := (54-h)*(h-8)^2
def total (l : List Nat) := (l.map loss).sum
def sq (l : List Nat) := (l.map (fun x => x*x)).sum
theorem small : ∀ i : Fin 54, 16*loss i.val≤289*108 →
    5*(i.val*i.val)≤40*i.val+loss i.val := by decide
theorem aggregate (l : List Nat) (a : ∀ x ∈ l, x<54)
    (b : 16*total l≤289*108) : 5*sq l≤40*l.sum+total l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have h : total (x::l) = loss x + total l := by simp [total]
    have g : sq (x::l) = x*x + sq l := by simp [sq]
    have t : 5*(x*x)≤40*x+loss x := small ⟨x,a x (by simp)⟩ (by change 16*loss x≤_; omega)
    have p := ih (fun y hy => a y (by simp [hy])) (by omega)
    rw [List.sum_cons]
    omega
theorem line (l : List Nat) (m : Nat) (a : ∀ x ∈ l, x≤54)
    (b : 16*total l≤289*m) (p : l.sum=5*m) (q : 191*m≤4*sq l)
    (i : 0<m) (j : m≤108) : 54 ∈ l := by
  by_cases h : 54 ∈ l
  · exact h
  · have t := aggregate l (by
      intro x hx
      have u := a x hx
      have v : x≠54 := by intro e; subst x; exact h hx
      omega) (by omega)
    omega

-- audit
#print axioms small
#print axioms aggregate
#print axioms line
end Study533
