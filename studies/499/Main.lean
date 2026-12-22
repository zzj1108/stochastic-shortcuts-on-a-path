import Std
namespace Study499

theorem gaps (t a b : Int) (l : 53≤t) (h : 53*53≤a) (k : b≥53^3) :
    -a-2*t-1 < -a-2*t ∧ -a-2*t < -a-t+1 ∧ -a-t+1 < -a+2 ∧ -a+2 < 0 ∧
    0<t+1 ∧ t+1<2*(t+1) ∧ 2*(t+1)<b+3*a+2*t := by omega
theorem tableCount (p : Int) :
    166320+(81620+p)+(3080-2*p)+p+(4242700-p)+(163240+2*p)+(1540-p)+83160 =
    4741660 := by omega
def levels (p : Nat) := 5 + (if 2*p<3080 then 1 else 0) +
    (if 0<p then 1 else 0) + (if p<1540 then 1 else 0)
theorem casesOf (p : Nat) (h : p≤1540) :
    (levels p=6 ↔ p=1540) ∧ (levels p=7 ↔ p=0) ∧
    (levels p=8 ↔ 0<p ∧ p<1540) := by
  unfold levels
  split <;> split <;> split <;> omega

-- audit
#print axioms gaps
#print axioms tableCount
#print axioms casesOf
end Study499
