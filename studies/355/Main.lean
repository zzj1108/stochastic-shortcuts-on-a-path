import Std
namespace Study355
def budget : Nat → Nat → Nat → Nat
| 0, _, _ => 0
| n+1, k, r =>
  let t := r*(k-1)/k
  t + budget n (k-1) t

inductive Chain : Nat → Nat → Nat → Nat → Prop where
| done (k r) : Chain 0 k r 0
| step {n k r s cost tail : Nat} (avg : s ≤ r*(k-1)/k)
   (inc : cost ≤ s) (next : Chain n (k-1) s tail) :
   Chain (n+1) k r (cost+tail)

theorem divMono {a b : Nat} (h : a ≤ b) (k : Nat) : a/k ≤ b/k := by
  by_cases z : k=0
  · simp [z]
  exact (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr
      (Nat.le_trans (Nat.div_mul_le_self a k) h)

theorem greedy {n k r cost : Nat} (c : Chain n k r cost) :
    ∀ R, r ≤ R → cost ≤ budget n k R := by
  induction c with
  | done => intro R _; exact Nat.zero_le _
  | @step n k r s cost tail avg inc _ ih =>
    intro R hr
    have a := Nat.le_trans avg (divMono (Nat.mul_le_mul_right (k-1) hr) k)
    exact Nat.add_le_add (Nat.le_trans inc a) (ih _ a)
theorem bound (cost dim rank : Nat) (c : Chain 47 55 1562 cost)
    (d : dim ≤ 1617+1562+cost) (rn : rank+dim=89376) : 45170 ≤ rank := by
  have h := greedy c 1562 (Nat.le_refl _)
  have e : budget 47 55 1562 = 41027 := by decide
  rw [e] at h
  omega
theorem finalEight (m : Nat) (cap : m ≤ 56*(8*7/2))
    (gap : m=0 ∨ 1628 ≤ m) : m=0 := by omega
theorem constant {T : Type} (a b : T → Bool) (i j : T)
    (h : ∀ x y, x ≠ y → a x=b y) (k : T) (ik : i≠k) (jk : j≠k) :
    a i=a j := (h i k ik).trans (h j k jk).symm

-- audit
#print axioms divMono
#print axioms greedy
#print axioms bound
#print axioms finalEight
#print axioms constant
end Study355
