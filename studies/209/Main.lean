import Std
set_option maxHeartbeats 60000000
set_option maxRecDepth 6000
namespace P209
def modsum (k : Nat) := ((List.range 7).map (fun x => x^k)).sum % 7
theorem powers : (List.range 6).all (fun k => modsum k == 0) = true := by decide +kernel
theorem units : (List.range 7).all (fun q => (List.range 7).all (fun m =>
    q == 0 || (2*q*m)%7 != 0 || m == 0)) = true := by decide +kernel
theorem cancel (q b a : Nat) (u : 0 < q) (v : q < 7) (w : b < 7)
    (z : a < 7) (f : (a+b)%7=0) (e : (2*q*b)%7=0) : a=0 ∧ b=0 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp units q (List.mem_range.mpr v))
    b (List.mem_range.mpr w)
  simp [e] at t
  omega
theorem minors (r s t u : Nat) : r*t*(s*u)=r*u*(s*t) := by
  ac_rfl
#print axioms powers
#print axioms units
#print axioms cancel
#print axioms minors
end P209
