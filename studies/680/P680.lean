import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S680
structure Table where
  p : Nat
  delta : Int
  e : Nat
  ledger : (p:Int)+delta+e=1540
def bad (x : Table) : Nat := if x.e=1540 then 0 else 1
def paid (x : Table) : Nat := if x.delta=0 then 0 else 1
def oddFix (x : Table) : Nat := if x.delta%2=0 then 0 else 1
def oddE (x : Table) : Nat := x.e%2
def loss (x : Table) := x.p+paid x-bad x
theorem entry (x : Table) : bad x + loss x = x.p + paid x ∧
    oddE x ≤ bad x ∧ oddE x ≤ x.p + oddFix x ∧
    (oddE x=0 → 2*bad x+oddFix x ≤ x.p+2*paid x) := by
  have e := x.ledger
  unfold loss oddE bad paid oddFix
  split <;> split <;> split <;> omega
def tot (s : List Table) (f : Table → Nat) := (s.map f).sum
theorem aggregate (s : List Table) :
    tot s bad + tot s loss = tot s Table.p + tot s paid ∧
    tot s oddE ≤ tot s bad ∧
    tot s oddE ≤ tot s Table.p + tot s oddFix ∧
    (tot s oddE=0 → 2*tot s bad+tot s oddFix ≤ tot s Table.p+2*tot s paid) := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih =>
    have h := entry x
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem synthesis (s : List Table) (P : Nat)
    (copyCount : tot s Table.p=30*P)
    (binary : tot s oddE ≠ 0 → 722 ≤ tot s oddE)
    (spectral : tot s oddE = 0 → 1066 ≤ tot s bad)
    (closure : tot s oddE = 0 → 3220 ≤ 10*P+8*tot s paid) :
    722 ≤ tot s bad ∧ 722+tot s loss ≤ 30*P+tot s paid ∧
    (722 ≤ 30*P+tot s oddFix ∨
      (2132+tot s oddFix ≤ 30*P+2*tot s paid ∧
        3220 ≤ 10*P+8*tot s paid)) := by
  have h := aggregate s
  by_cases a : tot s oddE=0
  · have b := spectral a
    have c := closure a
    omega
  · have b := binary a
    omega
theorem zeroCase (P d m : Nat)
    (branch : 722 ≤ 30*P+m ∨ 2132+m ≤ 30*P+2*d)
    (none : P=0) : 722 ≤ m ∨ 1066 ≤ d := by omega
#print axioms entry
#print axioms aggregate
#print axioms synthesis
#print axioms zeroCase
end S680
