import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S695
def evenUp (x : Nat) := 2*((x+1)/2)
theorem rounding (x y : Nat) (h : x ≤ y) (q : y%2=0) :
    evenUp x ≤ y := by unfold evenUp; omega
theorem blocks (xs : List Nat) (p : ∀ x ∈ xs, x%2 = 0) :
    xs.sum%2=0 := by
  induction xs with
  | nil => decide
  | cons a t ih =>
    have x := p a (by simp)
    have y := ih (fun j h => p j (by simp [h]))
    rw [List.sum_cons]
    omega
def need (d : Nat) := 29*evenUp (30-d)+(1+d^2)*evenUp d
theorem bound : ∀ d : Fin 28, 0 < d.val →
    822 ≤ need d.val ∧ (need d.val=822 → d.val=2 ∨ d.val=4) := by decide +kernel
theorem positive (B : Nat) (nz : 0 < B) (par : B%2=0)
    (cover : 0 < B → B ≤ 820 → ∃ d, 0 < d ∧ d ≤ 27 ∧ need d ≤ B) :
    822 ≤ B := by
  by_cases h : B ≤ 820
  · obtain ⟨d,p,q,r⟩ := cover nz h
    have x : 822 ≤ need d := (bound ⟨d,by omega⟩ p).1
    omega
  · omega
#print axioms rounding
#print axioms blocks
#print axioms bound
#print axioms positive
end S695
