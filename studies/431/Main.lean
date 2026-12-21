import Std
namespace Study431

def sw (e a b : Bool) := e ^^ a ^^ b
theorem keep (x y z a b c : Bool) :
    sw x a b ^^ sw y b c ^^ sw z c a = (x ^^ y ^^ z) := by
  unfold sw
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide
theorem parent (x : Bool) : sw x false x = false := by cases x <;> decide
theorem gauge (a b c d e : Bool) :
    (a ^^ b) ^^ (b ^^ c) ^^ (c ^^ d) ^^ (d ^^ e) ^^ (e ^^ a) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem absorb (x y e : Bool) (h : (x ^^ y ^^ e)=false) :
    e=(x ^^ y) := by cases x <;> cases y <;> cases e <;> simp_all

-- audit
#print axioms keep
#print axioms parent
#print axioms gauge
#print axioms absorb
end Study431
