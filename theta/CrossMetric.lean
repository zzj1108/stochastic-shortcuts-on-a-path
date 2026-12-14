import HubMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d x y : ℝ}
structure Wide (a b c d : ℝ) : Prop where
  ha : 0≤a
  ab : a≤b
  bc : b≤c
  cd : c≤d
  hd : d≤1
  out : a+d=1
  inn : b+c=1
  gap : b-a≤c-b

theorem lone_cases (x y a c : ℝ) :
    onlyEdge (a,c) x y=base x y ∨ onlyEdge (a,c) x y=base x a+base c y ∨
    onlyEdge (a,c) x y=base x c+base a y := by
  simp only [onlyEdge,ins,add_zero]
  rcases min_choice (base x y) (min (base x a+base c y) (base x c+base a y)) with h|h
  · exact Or.inl h
  · rw [h];exact Or.inr (min_choice _ _)

theorem no_chain (w : Wide a b c d) (x y : ℝ) :
    min (onlyEdge (a,c) x y) (onlyEdge (b,d) x y)≤
      onlyEdge (a,c) x b+onlyEdge (a,c) d y := by
  let r:=min (onlyEdge (a,c) x y) (onlyEdge (b,d) x y)
  have h : r≤base x y:=(min_le_left ..).trans (keep ..)
  have i : r≤base x a+0+base c y:=(min_le_left ..).trans (via ..)
  have j : r≤base x c+0+base a y:=(min_le_left ..).trans (back ..)
  have k : r≤base x b+0+base d y:=(min_le_right ..).trans (via ..)
  have z : base c b≥base d c ∧ base d a≥base c b ∧ base a b=base d c := by
    unfold base
    obtain ⟨_,ab,bc,cd,_,p,q,g⟩:=w
    rw [abs_of_nonneg (sub_nonneg.mpr bc),abs_of_nonneg (sub_nonneg.mpr cd),
      abs_of_nonneg (by linarith : 0≤d-a),abs_of_nonpos (sub_nonpos.mpr ab)]
    exact ⟨by linarith,by linarith,by linarith⟩
  change r≤_
  have g:=initial.tri x b c
  rw [initial.sym b c] at g
  have f:=initial.tri c d y
  rw [initial.sym c d] at f
  rcases lone_cases x b a c with u|u|u <;> rcases lone_cases d y a c with v|v|v <;>
    rw [u,v] <;> linarith only [h,i,j,k,z,g,f,initial.tri x b a,initial.sym b a,
      initial.tri a d y,initial.sym a d,initial.tri x c y,initial.tri x a y,
      initial.pos a b,initial.pos c b,initial.pos d a,initial.pos d c]

theorem cross_eq_min (w : Wide a b c d) (x y : ℝ) :
    two (a,c) (b,d) x y=min (onlyEdge (a,c) x y) (onlyEdge (b,d) x y) := by
  apply le_antisymm
  · apply le_min (keep ..)
    change two (a,c) (b,d) x y≤_;rw [two_symm];exact keep ..
  change _≤min (onlyEdge (a,c) x y) _
  refine le_min (min_le_left ..) (le_min ?_ ?_)
  · rw [add_zero];exact no_chain w x y
  · have h:=no_chain w y x
    rw [(one_pseudo a c).sym y x,(one_pseudo b d).sym y x,
      (one_pseudo a c).sym y b,(one_pseudo a c).sym d x,add_comm] at h
    rw [add_zero];exact h
#print axioms cross_eq_min
end
end LimitPath
