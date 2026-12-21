import Std
namespace Study388

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def recU (x : Nat) : Nat → Nat × Nat
  | 0 => (2,x)
  | i+1 => let (a,b) := recU x i; (b,(x*b+59-a)%59)

def D (x n : Nat) := ((recU x (3*n)).1+57)%59
def witness : List (Nat × Nat) := [(4,0),(2,0),(2,0),(29,0),(15,4),(29,0),(20,0),(29,0),(12,4),(20,0),(10,0),(4,0),(8,3),(10,0),(29,0),(10,0),(7,2),(29,0),(29,0),(29,0),(10,0),(20,0),(20,0),(29,0),(29,0),(5,0),(10,0),(29,0),(20,0),(20,0),(20,0),(20,0),(9,2),(5,0),(10,0),(12,5),(8,3),(20,0),(20,0),(5,0),(16,7),(16,5),(23,9),(29,0),(5,0),(11,5),(5,0),(29,0),(4,0),(5,0),(20,0),(29,0),(8,3),(20,0),(14,4),(29,0),(6,2),(2,0),(2,0)]
def check (x : Nat) : Bool :=
  let (n,j) := witness[x]?.getD (0,0)
  if j=0 then decide (2≤n ∧ n≤52 ∧ D x n=0)
  else decide (2≤j ∧ j+2≤n ∧ n≤54 ∧ D x n=(D x j*D x (n-j))%59)

theorem all59 : ∀ x : Fin 59, check x.val=true := by decide +kernel

theorem split (n j : Nat) (a : 2≤j) (b : j+2≤n) (c : n≤54) :
    2≤j ∧ 2≤56-n ∧ 2≤n-j ∧ j+(n-j)+(56-n)=56 ∧ n+(56-n)=56 := by omega
theorem common (l : Nat) (a : 2≤l) (b : l≤52) :
    2≤l ∧ 2≤54-l ∧ l+2+(54-l)=56 ∧ l+(56-l)=56 := by omega

-- audit
#print axioms all59
#print axioms split
#print axioms common
end Study388
