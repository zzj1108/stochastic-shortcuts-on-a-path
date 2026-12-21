import Std
namespace Study389

def tri (a b c : Bool) := (a ^^ b) ^^ c
theorem face (a b c d e f : Bool) :
    tri (tri a b d) (tri a c e) (tri b c f) = tri d e f := by
  unfold tri
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem vote (x a b c : Nat) (h : (x+a+b+c)%2=0) : (a+b+c)%2=x%2 := by omega

theorem recover (good bad lost b c : Nat) (n : good+bad+lost=55)
    (flips : bad≤b) (erasures : lost≤c) (lim : 2*b+c<55) : bad<good := by omega

theorem sharp : 27+27+1=55 ∧ 56*55/2=1540 ∧ 57*56*55/6=29260 := by decide

-- audit
#print axioms face
#print axioms vote
#print axioms recover
#print axioms sharp
end Study389
