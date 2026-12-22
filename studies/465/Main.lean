import Std
namespace Study465

theorem correction (b x y l : Int) (e : l=b+x+y) : l-(x+y)=b := by omega
theorem gram (t s : Int) (e : 55*t+s=0) (h : 55*s+57*s=0) : t=0 ∧ s=0 := by omega
theorem size : 3250*57=185250 ∧ 2*92625=185250 := by decide

-- audit
#print axioms correction
#print axioms gram
#print axioms size
end Study465
