import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S633
def far (v : Int) := 111+54*v-v*v
def gram (v : Int) := 3136+2*far v
theorem spec : gram 62=2366 ∧ gram 47=4016 ∧ gram (-2)=3134 ∧
    gram 112+2*92625=175616 := by decide +kernel
theorem multiplicity : 1+1729+1520+89375=92625 ∧
    175616+1729*2366+1520*4016+89375*3134=92625*3136 := by decide
theorem twoStep (i j a b : Int) (h : b=112*i+55*a+j) :
    1-i-a-j=1+111*i+54*a-b := by omega
theorem split (x y z s : Int) (p : 0≤x) (q : 0≤y) (r : 0≤z) (h : s=x+y+z) :
    2366*s≤2366*x+4016*y+3134*z ∧ 2366*x+4016*y+3134*z≤4016*s := by omega
theorem evenGram (x y : Int) : (3136*x+2*y)%2=0 := by omega
theorem doubleCount : 5187000*56=92625*3136 := by decide
theorem squareCount (r c : Int) (x : 2*c=r*(r-1)) :
    r*r=2*c+r := by
  rw [Int.mul_sub,Int.mul_one] at x
  omega
theorem spectralBudget (s t z : Int) (a : t≤4016*s) (b : 0≤z) :
    t≤4016*(s+z) := by omega
#print axioms spec
#print axioms multiplicity
#print axioms twoStep
#print axioms split
#print axioms evenGram
#print axioms doubleCount
#print axioms squareCount
#print axioms spectralBudget
end S633
