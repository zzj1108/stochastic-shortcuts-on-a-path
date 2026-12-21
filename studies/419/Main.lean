import Std
namespace Study419

theorem budget (N L S sqInside inside outside paths : Nat)
    (a : N*N = N + sqInside + paths)
    (b : inside + outside = 57*N)
    (c : 2*outside + 2*N ≤ paths + 6500)
    (d : 49*N+15*S+2*inside ≤ sqInside + N + 13*L) :
    165*N + 15*S ≤ N*N + 6500 + 13*L := by omega

theorem charge (L S T : Nat) (a : 28*L ≤ 14*T) (b : T+7*L ≤ 9*S) : L ≤ S := by omega

theorem traceMod (k : Nat) (h : 29*k=48*48) : False := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem forbid (N : Nat) (a : 66 ≤ N) (b : N < 100) : N*N + 6500 < 165*N := by
  have aux : ∀ i : Fin 100, 66 ≤ i.val → i.val*i.val + 6500 < 165*i.val := by decide
  exact aux ⟨N,b⟩ a

theorem hundred (N L S : Nat) (a : 65 ≤ N)
    (b : 165*N + 15*S ≤ N*N + 6500 + 13*L) (c : N ≤ 100 → L ≤ S)
    (d : N = 65 → S = 0 → L = 0 → False) : 100 ≤ N := by
  by_cases h : N < 100
  · have u := c (by omega)
    by_cases k : N = 65
    · subst N
      exact False.elim (d rfl (by omega) (by omega))
    · have := forbid N (by omega) h
      omega
  · omega

theorem exterior (single double : Nat) (a : single+double=3150) (b : single+2*double=4900) :
    single=1400 ∧ double=1750 := by omega

-- audit
#print axioms budget
#print axioms charge
#print axioms traceMod
#print axioms forbid
#print axioms hundred
#print axioms exterior
end Study419
