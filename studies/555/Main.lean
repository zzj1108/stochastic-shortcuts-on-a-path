import Std
namespace Study555

theorem cost (x y : Nat) (p : x=0 ∨ 4≤x) (q : y=0 ∨ 4≤y)
    (r : x%2=0) (s : y%2=0) (z : 0<x+y)
    (a : x=0 → y≠4) (b : y=0 → x≠4) :
    6≤x+y ∧ (x+y=6 → (x=0 ∧ y=6) ∨ (x=6 ∧ y=0)) := by omega
theorem aggregate (l : List Nat) (h : ∀ x ∈ l, 6≤x) :
    6*l.length≤l.sum ∧ (l.sum=6*l.length → ∀ x ∈ l, x=6) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have p := h x (by simp)
    obtain ⟨a,b⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons]
    constructor
    · omega
    · intro t y hy
      rcases List.mem_cons.mp hy with e|e
      · omega
      · exact b (by omega) y e
theorem count : 55*50=2*1375 ∧ 1375*6=8250 := by decide

-- audit
#print axioms cost
#print axioms aggregate
#print axioms count
end Study555
