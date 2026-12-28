import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S635
theorem cone (a b c x y z : Bool) :
    (a ^^ x ^^ y) ^^ (b ^^ y ^^ z) ^^ (c ^^ z ^^ x) = (a ^^ b ^^ c) := by
 cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide
theorem residual (d w k : Bool) (a : d=w) (b : k=false) :
    (d ^^ w)=false ∧ (d ^^ k)=d := by
  subst d k
  cases w <;> decide
theorem forbidden (s : Nat) (a : s≤5) : s*58+s*57≤575 := by omega
def bad (k : Nat) := (3250^3+3250^4+3250^5)*575^k
theorem fixed : bad 24<3250^24 := by decide +kernel
theorem smaller : (3250^3)*336^10<6*3250^10 := by decide +kernel
theorem target : 92625-3250+1-1=89375 := by decide
theorem kernels : 5187000-3250+1-89375=5094376 := by decide
theorem parity : 56%2=0 ∧ 3192%2=0 ∧ 162%2=0 ∧ 5%2=1 := by decide
theorem star (v a b c : Int) (h : v=a+b+c) (x : b=2*a) (u : a=0) :
    v=c := by omega
theorem coverSize (q n : Nat) (l : q≤n*5) (h : n≤5187000) :
    q≤25935000 := by omega
#print axioms cone
#print axioms residual
#print axioms forbidden
#print axioms fixed
#print axioms smaller
#print axioms target
#print axioms kernels
#print axioms parity
#print axioms star
#print axioms coverSize
end S635
