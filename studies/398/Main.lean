import Std
namespace Study398

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def paths : Nat → Nat → Nat
  | 0,s => if s=0 then 1 else 0
  | j+1,s => s*paths j (s-1)+(29260-s)*paths j (s+1)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => choose n j * (n-j)/(j+1)

def E8 := 240*choose 57 6+70*choose 57 7+35*choose 57 8
def moment (j : Nat) := paths j 0+395010*paths j 4+41871060*paths j 6+E8*paths j 8

theorem bound (v e : Nat) (a : 2*e≤24) (b : v+7≤e+1) : v≤6 := by omega
theorem families : E8=85050590625 ∧ 7*20/2=70 ∧ 70/2=35 := by decide
theorem moments : moment 0=1 ∧ moment 2=29260 ∧ moment 4=2577864520 ∧
    moment 6=379928142969760 ∧ moment 8=78685531126358907520 := by decide +kernel

-- audit
#print axioms bound
#print axioms families
#print axioms moments
end Study398
