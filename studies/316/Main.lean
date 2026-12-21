import Std
namespace Study316
theorem separate (a b c : Int) (p : a=49*41) (q : b=49*7)
 (h : 14391*a-62812*b ≤ 196*c) (u : c≤27776+3136) : False := by omega
#print axioms separate
end Study316
