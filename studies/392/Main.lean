import Std
namespace Study392

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 5000
def table : List Nat := [93,93,93,92,92,92,92,92,91,91,91,90,90,89,89,89,88,87,87,86,85,85,84,83,82,81,80,79,77,76,75,73,72,70,69,67,65,63,61,59,57,54,52,50,47,44,42,39,36,34,31,28,25,23,20,18,15,13,11,9,8,6,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def check (i : Nat) :=
  let N := 128
  let t := N^3-i^3
  let q := N^121
  let f := q+(N-i)*t^38*(46*(N^2-i^2)*N^4+8*t^2)
  decide (f^16 ≤ 2^(table[i]?.getD 0)*q^16)

theorem quadrature : (List.range 128).all check=true ∧ table.length=128 ∧
    table.sum=4034 := by decide +kernel
theorem bound : 63168*4034 < 124424*(128*16) := by decide
theorem entries : 48*47*56/2=63168 := by decide

-- audit
#print axioms quadrature
#print axioms bound
#print axioms entries
end Study392
