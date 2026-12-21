import Std
namespace Study303
theorem tight (m rest : Nat) (h : m ≤ 7) (k : rest ≤ 7*6)
 (e : m + rest = 49) : m = 7 := by omega
theorem symbols (s : Nat) (e : 7*s=49) : s=7 := by omega
#print axioms tight
#print axioms symbols
end Study303
