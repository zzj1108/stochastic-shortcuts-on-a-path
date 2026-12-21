import Std
namespace Study435

def required (a b c : Nat) : Nat :=
  4*((57+b)*(57-b)+b*(b-a)+c*b)+2*(1+a+b)+(a-1)*(a-2)+(b-1)*(b-2)

def pass (a b c : Nat) : Bool :=
  let n := 1229+8*c
  decide (n+2*a*b < 114+56*(a+b) ∨ 6*n+(57+b)*(56+b) < required a b c)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem finiteTest : ∀ b : Fin 24, ∀ a : Fin 24, a.val ≤ b.val →
    ∀ c : Fin 32, pass (a.val+1) (b.val+1) (c.val+1) = true := by decide

theorem expand (a b c n : Nat) (p : 1≤a) (q : a≤b) (r : b≤24)
    (s : 1≤c) (t : c≤32) (u : 114+56*(a+b) ≤ n+2*a*b)
    (v : required a b c ≤ 6*n+(57+b)*(56+b)) : 1230+8*c ≤ n := by
  have h := finiteTest ⟨b-1,by omega⟩ ⟨a-1,by omega⟩
    (by change a-1 ≤ b-1; omega) ⟨c-1,by omega⟩
  change pass (a-1+1) (b-1+1) (c-1+1) = true at h
  rw [Nat.sub_add_cancel p,Nat.sub_add_cancel (show 1≤b by omega),Nat.sub_add_cancel s] at h
  simp only [pass,decide_eq_true_eq] at h
  omega
theorem room (m n : Nat) (a : n≤1485) (b : 6500≤24*m+2*n) : 148≤m := by omega

-- audit
#print axioms finiteTest
#print axioms expand
#print axioms room
end Study435
