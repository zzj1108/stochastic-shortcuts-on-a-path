import Std
namespace Study372

theorem base (a b c d : Bool) (h : (a ^^ b ^^ c ^^ d)=false) :
    (a ^^ b ^^ c)=d := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem independence (n : Nat) (h : n≤18) (covered : 56≤3*n) : False := by omega

theorem moment : 3249*379928142969760<1036^6 ∧
   29260+3249*14630=47562130 ∧ 0<3249*29260/4 := by decide

theorem high (t : Nat) (ev : t%2=0) (more : 29260+3249*14630<t) :
    47562132≤t := by omega

-- audit
#print axioms base
#print axioms independence
#print axioms moment
#print axioms high
end Study372
