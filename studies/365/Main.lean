import Std
namespace Study365

theorem offDiagonal (am ma ama : Bool) (left : am=(am ^^ ama))
    (right : ma=(ama ^^ ma)) : ama=false := by
  revert left right; cases am <;> cases ma <;> cases ama <;> decide

theorem remainder (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
    a=(b ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem unique {V : Type} (add : V → V → V) (g t a : V → V)
    (readV : ∀ v m, t (add (g v) m)=v)
    (undo : ∀ z y, add z (add z y)=y)
    (v m : V) : let c := add (g v) m
                t c=v ∧ a (add (g (t c)) c)=a m := by
  dsimp only
  rw [readV,undo]
  exact ⟨rfl,rfl⟩

theorem restore {V : Type} (A tr : V → V) (add : V → V → V)
    (zero h : V) (lin : ∀ u v, A (add u v)=add (A u) (A v))
    (unit : ∀ u, add u zero=u) (fixed : A h=h) (kill : A (tr h)=zero) :
    A (add h (tr h))=h := by rw [lin,fixed,kill,unit]

-- audit
#print axioms offDiagonal
#print axioms remainder
#print axioms unique
#print axioms restore
end Study365
