import Std
namespace Study549

theorem full (n : Nat) (p : n%5=0) (q : n%11=0) (a : 0<n) (b : n≤55) : n=55 := by omega
theorem unique (a b : Int) (p : (a-b)%5=0) (q : (a-b)%11=0)
    (x : 0≤a) (y : a<55) (z : 0≤b) (w : b<55) : a=b := by omega
theorem rows : 55*54=2970 ∧ 55*55-2970=55 := by decide

-- audit
#print axioms full
#print axioms unique
#print axioms rows
end Study549
