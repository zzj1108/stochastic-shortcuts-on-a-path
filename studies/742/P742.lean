import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S742
def gap (s : Nat) := 145*3250-115*(2*s+151)
def mass (s : Nat) := 3250*(4*s+151)-(2*s+151)^2
abbrev impossible (s : Nat) := 151*(gap s)^2 ≤ 225*3099*mass s
theorem checkAll : ∀ i : Fin 1077, 0 < gap i.val ∧
    (2*i.val+151)^2 ≤ 3250*(4*i.val+151) ∧ ¬ impossible i.val := by
  decide +kernel
theorem cutoff (s : Nat) (small : s ≤ 1076) (h : impossible s) : False :=
  (checkAll ⟨s,by omega⟩).2.2 h
#print axioms checkAll
#print axioms cutoff
end S742
