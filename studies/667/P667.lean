import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S667
def normCost (n : Int) := 20933250 - 370500*n + 3250*n*n
def unitCost (n : Int) := 44354 - 676*n + 4*n*n
theorem evaluations :
    normCost 22 = 14355250 ∧ unitCost 22 = 31418 ∧
    125^2 < 169^2-4*3192 ∧ 169^2-4*3192 < 126^2 := by decide
theorem quartets (rank c : Nat) (a : rank+4*c=3250)
    (b : 31418*c ≤ 14355250) : 1426 ≤ rank := by omega
theorem paired (rank c : Nat) (a : rank+2*c=3250)
    (b : 15709*c ≤ 14355250) : 1424 ≤ rank := by omega
theorem skewEven (rank c : Nat) (a : rank+2*c=3250)
    (b : 15709*c ≤ 14355250) (even : c%2=0) :
    1426 ≤ rank := by omega
theorem contraction (c : Nat) (e : 31418*c ≤ 14355250) :
    c ≤ 456 := by omega
#print axioms evaluations
#print axioms quartets
#print axioms paired
#print axioms skewEven
#print axioms contraction
end S667
