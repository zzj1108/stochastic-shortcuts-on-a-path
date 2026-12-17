import Arms
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def matched15 (m : D) (a b c d : ℝ) :=
  (m a c≤0 ∧ m b d≤0) ∨ (m a d≤0 ∧ m b c≤0)

theorem Net.parallel (n : Net m) (hs : 0≤s) (lo : s≤b-a) (w : m a b≤s)
    (k : s≤d-c) (hi : d-c≤1) (h : matched15 m a b c d) :
    tile m a b c d≤crossCost (b-a) (d-c) s := by
  have bound (x A B : ℝ) (u : m x a≤A) (v : m x b≤B) (l : A-B≤s) (r : B-A≤s) :
      panel m c d x≤tent (d-c) A B := by
    rcases h with ⟨i,j⟩|⟨i,j⟩
    · exact n.tent_bound (show m x c≤A by linarith only [n.ps.tri x a c,u,i])
        (show m x d≤B by linarith only [n.ps.tri x b d,v,j]) (l.trans k) (r.trans k)
    · apply (n.tent_bound (show m x c≤B by linarith only [n.ps.tri x b c,v,j])
        (show m x d≤A by linarith only [n.ps.tri x a d,u,i]) (r.trans k) (l.trans k)).trans_eq
      unfold tent;ring
  let L:=b-a
  let Y:=d-c
  let W:=Y^2/4+Y*s/2-s^2/4
  let K:=Y^2/4+Y*L/2-L^2/4
  apply le_trans (b:=cubicInt L s Y W (-1) L K)
  · apply n.three hs lo w (n.panel_cont (by linarith) hi)
    · intro y _ _ h1 h2 _
      apply (bound y (y-a) (y-a+s) h1 h2 (by linarith) (by linarith)).trans_eq
      unfold tent W Y;ring
    · intro y _ _ h1 h2 g t
      apply (bound y (y-a) (b-y) h1 h2 g t).trans_eq
      unfold tent K L Y;ring
    · intro y _ _ h1 h2 _
      apply (bound y (b-y+s) (b-y) h1 h2 (by linarith) (by linarith)).trans_eq
      unfold tent W Y;ring
  · unfold cubicInt W K L Y crossCost;exact le_of_eq (by ring)
#print axioms Net.parallel
end
end LimitPath
