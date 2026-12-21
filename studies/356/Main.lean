import Std
namespace Study356
theorem fixed (m am ma ama : Bool) :
    ((am ^^ am ^^ ama) = (m ^^ am ^^ ma)) ↔
    (m ^^ am ^^ ma ^^ ama) = false := by
  cases m <;> cases am <;> cases ma <;> cases ama <;> decide

theorem switch (ij ik jk i j k : Bool) :
    ((ij ^^ i ^^ j) ^^ (ik ^^ i ^^ k) ^^ (jk ^^ j ^^ k)) = (ij ^^ ik ^^ jk) := by
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  cases ij <;> cases ik <;> cases jk <;> cases i <;> cases j <;> cases k <;> decide

theorem rooted {V : Type} (f : V → V → Bool) (r : V)
    (h : ∀ x, f r x=false) (s : ∀ x y, f x y=f y x)
    (x y : V) : (f x y ^^ f x r ^^ f y r) = f x y := by
  rw [s x r,s y r,h,h];simp

theorem cycle (a b c d e : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ e)=(a ^^ b ^^ c ^^ d ^^ e) := by
  simp only [Bool.xor_assoc]

-- Translation into an orthogonal pair of directions.
theorem turn (xy yz xz : Bool) (path : xz=(xy ^^ yz)) :
    (xy ^^ xz ^^ yz)=false := by
  rw [path]; cases xy <;> cases yz <;> decide

theorem anchor (rank sub : Nat) (r : rank ≤ 1728)
    (iso : 2*sub ≤ rank) (active : 2 ≤ sub) :
    4 ≤ rank ∧ sub ≤ 864 := by omega
theorem complement (r s t : Nat) (image : 1728 ≤ t)
    (sum : t ≤ r+s) : 864 ≤ r ∨ 864 ≤ s := by omega

-- audit
#print axioms fixed
#print axioms switch
#print axioms rooted
#print axioms cycle
#print axioms turn
#print axioms anchor
#print axioms complement
end Study356
