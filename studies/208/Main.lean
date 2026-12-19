import Std
set_option maxHeartbeats 60000000
set_option maxRecDepth 6000
namespace P208
theorem cut (full exits deficit : Nat) (h : full≤8)
    (a : 2*(8-full)≤exits) (b : 3≤full → 15≤deficit)
    (c : exits=2*deficit) :
    12≤exits ∧ (exits=12 → full=2) ∧ (3≤full → 30≤exits) := by omega
theorem broken {V I : Type} (adj : V → V → Prop) (row : V → I)
    (f : V → V) (hr : ∀ y, row (f y)=row y)
    (uniq : ∀ x y z, adj x y → adj x z → row y=row z → y=z)
    (x y : V) (e : adj x y) (fix : f x=x) (move : f y ≠ y) :
    ¬adj (f x) (f y) := by
  rw [fix]
  intro a
  exact move (uniq _ _ _ a e (hr _))
theorem rankOne : 7*7+14*7*6=637 := by decide
#print axioms cut
#print axioms broken
#print axioms rankOne
end P208
