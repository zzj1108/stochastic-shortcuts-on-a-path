import Windows
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Packed
noncomputable section

theorem sides {x : ℝ} (l : 9/4≤x) (h : x≤25/4) :
    (top west x ↔ x≤enter) ∧ (top east x ↔ leave≤x) := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoints
  obtain ⟨u,v,_⟩ := differences x
  have i : 0<66-4*(x+enter) := by linarith
  have j : 0<27+3*(x+leave) := by linarith
  have cover (w : P) (f : feasible w) (g : val core x≤val w x)
      (s : val shift x≤val core x) (t : val west x≤val w x) (m : val east x≤val w x) :
      top w x := by
    refine ⟨f,fun z k=>?_⟩
    rcases envelope k l h with y|y
    · exact y.le.trans g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at y
    rcases y with rfl|rfl|rfl|rfl
    · exact t
    · exact g
    · exact s.trans g
    · exact m
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro m
    by_contra! k
    linarith [mul_pos (sub_pos.mpr k) i,m.2 _ core_ok]
  · intro m
    have g : val core x≤val west x := by linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m) i.le]
    exact cover west west_ok g ((middle x).1.mpr (Or.inl (by linarith))) le_rfl
      (by linarith [mul_pos (show 0<leave-x by linarith) j])
  · intro m
    by_contra! k
    linarith [mul_pos (sub_pos.mpr k) j,m.2 _ core_ok]
  · intro m
    have g : val core x≤val east x := by linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m) j.le]
    exact cover east east_ok g ((middle x).1.mpr (Or.inr (by linarith)))
      (by linarith [mul_pos (show 0<x-enter by linarith) i]) le_rfl

theorem diagram {p : ℝ} (i : 0<p) (j : p<1) (l : 9/4≤odds p) (h : odds p≤25/4) (v : P) :
    optimal v p ↔ (v=west ∧ odds p≤enter) ∨
      (v=core ∧ enter≤odds p ∧ odds p≤leave ∧ (p≤9/11 ∨ 5/6≤p)) ∨
      (v=shift ∧ 9/11≤p ∧ p≤5/6) ∨ (v=east ∧ leave≤odds p) := by
  have w := (optimal_iff i j west).trans (sides l h).1
  have e := (optimal_iff i j east).trans (sides l h).2
  obtain ⟨a,b⟩ := windows i j
  constructor
  · intro u
    have t := (optimal_iff i j v).mp u
    have r := (envelope u.1 l h).resolve_left (not_lt.mpr (t.2 _ core_ok))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨rfl,w.mp u⟩
    · exact Or.inr (Or.inl ⟨rfl,a.mp u⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,b.mp u⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,e.mp u⟩))
  · rintro (⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩)
    · exact w.mpr k
    · exact a.mpr k
    · exact b.mpr k
    · exact e.mpr k

#print axioms diagram
end
end Packed
