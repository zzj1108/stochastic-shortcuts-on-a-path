import Std
namespace Study408

set_option exponentiation.threshold 2100
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def recU : Nat → Nat × Nat
  | 0 => (2,5)
  | j+1 => let (x,y) := recU j; (y,(5*y+61-x)%61)

def term (l : Nat) := ((recU (5*l)).1+59)%61
def bitSign (l : Nat) := if l%2=0 then 60 else 1

theorem factor : (21*22)%61=(3*48^1454*2^1245)%61 ∧ term 1=22 ∧
    21^30%61=60 := by decide

theorem table : ∀ l : Fin 56, 1≤l.val → (term l.val)^30%61=bitSign l.val := by
  decide +kernel

def prod (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x::xs => f x * prod f xs

theorem combine (L : List Nat) (valid : ∀ x ∈ L, 1≤x ∧ x<56) :
    (prod term L)^30%61=prod bitSign L%61 := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨a,b⟩ := valid x (by simp)
    have h : term x^30%61=bitSign x := table ⟨x,b⟩ a
    have j := ih (fun y hy => valid y (by simp [hy]))
    simp only [prod,Nat.mul_pow]
    rw [Nat.mul_mod,h,j]
    conv => rhs; rw [Nat.mul_mod]
    have z : bitSign x%61=bitSign x := by unfold bitSign; split <;> decide
    rw [z]


theorem parity (p c e a b : Nat) (i : a=e) (j : b+1=c)
    (cyc : (55-c)%2=e%2) (hi : c≤55) (h : p=(1+e)%2) :
    a%2=b%2 ∧ p=(1+b)%2 := by omega

-- audit
#print axioms factor
#print axioms table
#print axioms combine
#print axioms parity
end Study408
