import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S668
def H (r : Int) := r^3 - 169*r + 3192/r
def disc (r : Int) :=
  let c := r*r-169
  let d := -(3192/r)
  r*r*c*c - 4*c^3 - 4*r^3*d - 27*d*d + 18*r*c*d
def small (r : Nat) := [1,2,3,4,6,7,12,14].contains r
theorem roots : ∀ j : Fin 57,
    let r := j.val+1
    (3192%r=0 ∧ (H r).natAbs ≤ 3136 ∧ H r % 2 = 0) ↔ small r=true := by
  decide +kernel
theorem types : ∀ j : Fin 57,
    let r := j.val+1
    small r=true → (disc r < 0 ↔ [1,2,3,14].contains r=true) := by
  decide +kernel
def check (b : Nat) : Bool :=
  let c := 3192/b
  decide (3192%b ≠ 0 ∨ ∀ i : Fin 60,
     (i.val*i.val ≠ 169+b+c ∨ 3136 < i.val*(c-b)) ∧ i.val*i.val+b+c ≠ 169)
theorem trialLimit (a : Nat) (h : a*a ≤ 169+56+3192) : a < 60 := by
  apply Nat.lt_of_not_ge
  intro h'
  have t := Nat.mul_le_mul h' h'
  omega
theorem noPairs : ∀ i : Fin 56, check (i.val+1) = true := by decide +kernel
theorem divisorBound (a b : Nat) (h : a*b=3192) (ord : a ≤ b) :
    a ≤ 56 := by
  have u := Nat.mul_le_mul_left a ord
  apply Nat.le_of_not_gt
  intro h'
  have p : 57 ≤ a := by omega
  have t := Nat.mul_le_mul p p
  omega
theorem signs (p n : Int) (t : p+n=3136) (h : 0 ≤ p) (k : 0 ≤ n) :
    -3136 ≤ p-n ∧ p-n ≤ 3136 ∧ (p-n)%2=0 := by omega
#print axioms roots
#print axioms types
#print axioms trialLimit
#print axioms noPairs
#print axioms divisorBound
#print axioms signs
end S668
