import Std
namespace Study367

theorem wedge (a b c d t : Bool) :
    (((a && b) ^^ (c && d)) && t) =
    ((a && t && b) ^^ (c && t && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> decide

theorem sandwich (x : Bool) : (x ^^ x ^^ x)=x := by cases x <;> decide

theorem radical (r z q : Nat) (h : z+1=1729) (k : z+q=r) :
    z=1728 ∧ q=r-1728 := by omega

theorem image {E V : Type} (p : E → V) (a : V → V) (cut : V → E)
    (zero : V) (exactness : ∀ u, p (cut u)=zero ↔ ∃ b, a (p b)=u)
    (u : V) (h : p (cut u)=zero) : ∃ b, cut (a (p b))=cut u := by
  obtain ⟨b,r⟩ := (exactness u).mp h
  exact ⟨b,congrArg cut r⟩

-- audit
#print axioms wedge
#print axioms sandwich
#print axioms radical
#print axioms image
end Study367
