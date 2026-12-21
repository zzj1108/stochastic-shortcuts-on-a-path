import Std
namespace Study391

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 5000
def table : List Nat := [93,93,93,93,93,92,92,92,92,91,91,90,90,89,89,88,88,87,86,85,84,83,82,81,80,79,77,76,74,72,71,69,67,64,62,60,57,55,52,50,47,44,41,38,35,32,28,25,22,20,17,14,12,10,8,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def check (i : Nat) :=
  let N := 128
  let t := N^3-i^3
  let q := N^165
  let f := q+55*(N-i)*(N^2-i^2)*t^54
  decide (f^16 ≤ 2^(table[i]?.getD 0)*q^16)

theorem quadrature : (List.range 128).all check=true ∧ table.length=128 ∧
    table.sum=3685 := by decide +kernel
theorem bound : 89376*3685 < 160816*(128*16) := by decide
theorem entries : 57*56*56/2=89376 := by decide

-- audit
#print axioms quadrature
#print axioms bound
#print axioms entries
end Study391
