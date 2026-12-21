import Std
namespace Study361

theorem flip (q d : Nat) (h : q + 2*d ≤ q + 56) : d ≤ 28 := by omega

theorem surplus (d : Nat) (lo : 2 ≤ d) (hi : d ≤ 27) :
    26 ≤ (d-1)*(28-d) := by
  have e : ∀ x : Fin 26, 26 ≤ (x.val+1)*(26-x.val) := by decide
  have p := e ⟨d-2, by omega⟩
  simp only at p
  rw [show d-2+1=d-1 by omega, show 26-(d-2)=28-d by omega] at p
  exact p

theorem profile (k q h : Nat) (n : k≤57)
    (small : 1064*q ≤ 1513*k) (sum : 2*q = k+27*h)
    (cap : 28*h ≤ k-h + h*(h-1)) :
    h=0 ∨ (h=1 ∧ 29≤k) ∨ (h=2 ∧ 56≤k) := by
  have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases hh with e|e|e|e <;> subst h <;> simp_all <;> omega

theorem sharp (k q t excess : Nat) (pos : 1≤k) (n : k≤57)
    (localMin : 19*q ≤ t) (count : t+q=28*k+excess)
    (config : 26≤excess ∨ ∃ h, 2*q=k+27*h ∧ 28*h≤k-h+h*(h-1)) :
    1513*k ≤ 56*t ∧ (1513*k=56*t → k=56 ∧ q=55 ∧ t=1513 ∧ excess=0) := by
  by_cases s : 1064*q ≤ 1513*k
  · rcases config with e|⟨h,hs,hc⟩
    · omega
    · rcases profile k q h n s hs hc with p|p|p <;> omega
  · omega

theorem hubCuts : ∀ x : Fin 27, 2*(27+(x.val+2)) ≤ (x.val+2)*(55-x.val) ∧
    108 ≤ (x.val+2)*(55-x.val) := by decide

theorem witness : 55*55-2*28*27=1513 := by decide


theorem residue (k q t excess : Nat) (pos : 1≤k) (n : k≤57)
    (localMin : 19*q ≤ t) (count : t+q=28*k+excess)
    (config : 26≤excess ∨ ∃ h, 2*q=k+27*h ∧ 28*h≤k-h+h*(h-1))
    (tight : t=27*k+1) : k=2 ∨ k=29 ∨ k=56 := by
  rcases config with e|⟨h,hs,hc⟩
  · omega
  · have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
    rcases hh with e|e|e|e <;> subst h <;> simp_all <;> omega

-- audit
#print axioms flip
#print axioms surplus
#print axioms profile
#print axioms sharp
#print axioms hubCuts
#print axioms witness
#print axioms residue
end Study361
