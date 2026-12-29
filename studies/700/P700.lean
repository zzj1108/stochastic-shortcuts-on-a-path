import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S700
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
def Outcome (P d m b B loss : Nat) : Prop :=
  b+loss=30*P+d ∧ 822 ≤ b ∧ 822+loss ≤ 30*P+d ∧
  (B=0 → 2058 ≤ b ∧ 4116+m ≤ 30*P+2*d ∧ 2084 ≤ 5*P+2*d) ∧
  (0 < B → 822 ≤ B ∧ 822 ≤ 30*P+m ∧ (m ≤ 4 → 116 ≤ P+m))
theorem join (s : List Table) (P : Nat) (cp : tot s Table.p=30*P)
    (binary : 0 < tot s oddE → 822 ≤ tot s oddE)
    (spectral : tot s oddE=0 → 2058 ≤ tot s bad ∧ 2084 ≤ 5*P+2*tot s paid)
    (quiet : 0 < tot s oddE → tot s oddFix ≤ 4 → 116 ≤ P+tot s oddFix) :
    Outcome P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss) := by
  have h := aggregate s
  unfold Outcome
  omega
theorem consequences (P d m b B l : Nat) (res : Outcome P d m b B l) :
    (m=0 → d=0 → 116 ≤ P) ∧
    (m ≤ 821 → d ≤ 2057 → 0 < P) ∧
    (P=0 → 822 ≤ m ∨ 2058 ≤ d) ∧
    (m=0 → 2084 ≤ 5*P+2*d ∨ 116 ≤ P) := by
  unfold Outcome at res
  omega
theorem frontier (P d m b B l : Nat) (res : Outcome P d m b B l)
    (small : 30*P+d=822) 
    (nested : m ≤ d) (raw : B ≤ b ∧ B ≤ 30*P+m) :
    B=822 ∧ b=822 ∧ l=0 ∧ m=d ∧ P ≤ 27 ∧ 12 ≤ m := by
  unfold Outcome at res
  omega
#print axioms entry
#print axioms aggregate
#print axioms join
#print axioms consequences
#print axioms frontier
end S700
