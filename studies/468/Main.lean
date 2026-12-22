import Std
namespace Study468

theorem initial : (1+2*1729+2*1520+89376+2*89375 : Int)=274625 ∧
    (3080+1729*379-1520*431-89376+89375*3 : Int)=182000 ∧
    (3080^2+1729*(379^2+6160)+1520*(431^2+6160)+89376+89375*233 : Int)=581126000 := by decide
theorem multiplicities (x y z : Nat) (n : x+y+z=4912375)
    (t : 182000+49*x+64*z=56*y)
    (s : 581126000+2401*x+3136*y+4096*z=15975960000) :
    x=1402960 ∧ y=2446080 ∧ z=1063335 := by omega
theorem cube : (1743014000+1402960*49^3-2446080*56^3+1063335*64^3 : Int)=6*2662660000 := by decide

-- audit
#print axioms initial
#print axioms multiplicities
#print axioms cube
end Study468
