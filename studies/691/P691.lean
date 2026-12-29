import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S691
def off : List (Bool × Nat) → Nat
 | [] => 0
 | (b,_)::r => (if b then 0 else 1)+off r
def cost : List (Bool × Nat) → Nat
 | [] => 0
 | (_,v)::r => v+cost r
def ok (g k : Nat) (p : Bool × Nat) := if p.1 then g ≤ k+p.2 else k ≤ p.2
theorem charge (g k : Nat) (r : List (Bool × Nat))
    (a : ∀ p ∈ r, ok g k p) :
    off r ≤ r.length ∧ off r*k+(r.length-off r)*(g-k) ≤ cost r := by
  induction r with
  | nil => simp [off,cost]
  | cons x r ih =>
    have j := ih (fun p h => a p (by simp [h]))
    have b := a x (by simp)
    obtain ⟨f,v⟩ := x
    cases f <;> simp only [off,cost,ok,List.length_cons,Bool.false_eq_true,
      if_false,if_true,Nat.add_mul,Nat.one_mul] at b ⊢
    · rw [show r.length+1-(1+off r)=r.length-off r by omega]
      omega
    · rw [Nat.zero_add, show r.length+1-off r=r.length-off r+1 by omega, Nat.add_mul,
        Nat.one_mul]
      omega
theorem light (g k l a t : Nat) (s : a < g) (q : a < l)
    (p : 2*k ≤ g) (h : k+a*k+(g-1-a)*(g-k) ≤ 2*t) :
    g*k+(g-l)*(g-2*k) ≤ 2*t := by
  have m := Nat.mul_le_mul_right (g-2*k) (show g-l ≤ g-1-a by omega)
  have u : g=(a+1)+(g-1-a) := by omega
  have v : g-k=k+(g-2*k) := by omega
  rw [v,Nat.mul_add] at h
  have e := congrArg (fun n : Nat => n*k) u
  simp only [Nat.add_mul, Nat.one_mul] at e
  omega
#print axioms charge
#print axioms light
end S691
