import Std
namespace Study520

theorem diag (s b c : Int) (a : 56≤s) (e : b=58-s) (p : b=2*c)
    (l : -1≤226*b) (h : b=0 → ∃ u : Int, 1≤u ∧ -5≤226*(2-4*u)) : b=2 ∧ s=56 := by
  by_cases x : b=0
  · obtain ⟨u,hu,hv⟩ := h x
    omega
  · omega
theorem term (x : Int) : 0 ≤ x*(x-1) := by
  by_cases p : x≤0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos p (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)
theorem binary (l : List Int) (h : (l.map (fun x => x*(x-1))).sum = 0) :
    ∀ x ∈ l, x=0 ∨ x=1 := by
  have nonneg (w : List Int) : 0 ≤ (w.map (fun x => x*(x-1))).sum := by
    induction w with
    | nil => decide
    | cons a w ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (term a) ih
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at h
    have n := nonneg l
    have m := term a
    have k : a*(a-1)=0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rcases Int.mul_eq_zero.mp k with h0|h1 <;> omega
    · exact ih (by omega) x hx
theorem rounding : 3192<3500^2 ∧ 229*25<4*38^2 ∧
    (76*3500+5)*226<5*3500^2 ∧ (76*5500+5)*350<5*5500^2 := by decide

-- audit
#print axioms diag
#print axioms term
#print axioms binary
#print axioms rounding
end Study520
