import Std
namespace Study336
theorem total : 14+92+96+15822=16024 ∧ 2326560+323242=2649802 := by decide
theorem cutoff (r d : Nat) (a : 7≤r) (b : r≤d) (c : d≤6) : False := by omega
#print axioms total
#print axioms cutoff
end Study336
