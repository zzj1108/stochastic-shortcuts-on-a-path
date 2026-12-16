import Rigid16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def Strict16 (w : Trio) :=
  w∈box 3 ∧ ∀ v : Trio, dist v w≤1/2000 → v≠w → energy w (1/4)<energy v (1/4)

theorem pinpoint16 (h : CoreBest16 a b c d) : Locate16 a b c d :=
  locate16 h.1 (h.2 _ _ _ _ center16)

theorem list16 (v : Trio) :
    layout16 (v 0).1 (v 2).1 (v 0).2 (v 2).2 (v 1).1 (v 1).2=v := by
  funext i
  have g : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases g with rfl|rfl|rfl <;> rfl

theorem local16 (h : CoreBest16 a b c d) : Strict16 (braid a b c d) := by
  refine ⟨(skew_bound (order16 h.1) (p:=0) le_rfl zero_le_one).1,?_⟩
  intro v d0 ne
  have l (i : Fin 3) := (dist_le_pi_dist v (braid a b c d) i).trans d0
  have u:=l 0
  have w:=l 1
  have t:=l 2
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,braid0] at u
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,braid1] at w
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,braid2] at t
  have lift {i j k : ℝ} (e : |i-j|≤1/2000) (f : |j-k|<1/1000000) : around16 k i := by
    unfold around16
    linarith only [e,f,abs_sub_le i j k]
  obtain ⟨e,f,g,r⟩:=margin16 (pinpoint16 h)
  have o : zone16 (v 0).1 (v 2).1 (v 0).2 (v 2).2 (v 1).1 (v 1).2:=
    ⟨⟨lift u.1 e,lift t.1 f,lift u.2 g,lift t.2 r⟩,lift w.1 e,lift w.2 r⟩
  by_contra! be
  have q:=rigid16 h o (by rw [list16];exact be)
  apply ne
  rw [← list16 v,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2]
  rfl
#print axioms local16
end
end LimitPath
