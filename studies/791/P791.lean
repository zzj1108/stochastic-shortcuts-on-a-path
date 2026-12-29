import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S791
def choose (s : Nat) := if s ≤ 1938 then 9 else if s ≤ 2049 then 7 else if s ≤ 2118 then 6 else 5
def budget (s k : Nat) := min s (min ((4456-s)/k) (4*(2228-s)/(k-3)))
def valid (s : Nat) : Bool :=
  let k := choose s
  let V := 64*s*(3250-s)
  let g := 3250*(57-k)-57*s
  let D := 3250*V/(V+g*g)
  let y := 604-budget s k
  let p := V+(56*3250+D)*D+2*(3250*(k-1)+s)*D
  let R := 3250*(56-k)-57*(s+D)
  let N := R*y+3250*604*(k-3)-3250*(4*(2228-s)+(k-4)*D)
  decide (4 ≤ k ∧ k ≤ 9 ∧ 0 < g ∧ 2*D ≤ 3250 ∧ 0 < y ∧
    0 < R ∧ 0 < N ∧ N ≤ y*R+y*R ∧ y*(3250-y)*p < N*N)
theorem scan : ∀ i : Fin 2229, valid i.val = true := by decide +kernel
#print axioms scan
end S791
