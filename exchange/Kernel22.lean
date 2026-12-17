import Path
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

abbrev Vec := ℕ→ℤ
def dot (u v : Vec) : ℕ→ℤ
  | 0=>0
  | i+1=>dot u v i + u i*v i

theorem zeros (n k : ℕ) (le : n≤k) (v : Vec) :
    dot v (fun i=>if i=k then 1 else 0) n=0 := by
  induction n with
  | zero=>rfl
  | succ j ih=>rw [dot,ih (by omega),if_neg (by omega)];ring

def reduceRow (k : ℕ) (p v : Vec) : Vec := fun i => p k*v i-v k*p i
def extendVec (k : ℕ) (p u : Vec) : Vec := fun i=>
  if i=k then -(dot p u k) else p k*u i

theorem dot_reduce (n k : ℕ) (p u v : Vec) :
    dot (reduceRow k p v) u n=p k*dot v u n-v k*dot p u n := by
  induction n with
  | zero=>simp [dot]
  | succ j ih=>rw [dot,ih,dot,dot];unfold reduceRow;ring

theorem dot_init (n k : ℕ) (p u v : Vec) (h:n≤k) :
    dot v (extendVec k p u) n=p k*dot v u n := by
  induction n with
  | zero=>simp [dot]
  | succ j ih=>
    rw [dot,ih (by omega),dot]
    simp only [extendVec,if_neg (show j≠k by omega)]
    ring

theorem dot_step (k : ℕ) (p u v : Vec) :
    dot v (extendVec k p u) (k+1)=dot (reduceRow k p v) u k := by
  rw [dot,dot_init k k p u v le_rfl,dot_reduce]
  simp only [extendVec,if_true]
  ring

/-- Elementary elimination, avoiding any assumptions about generic positions. -/
theorem annihilate (m : ℕ) (rows : List Vec) (h : rows.length<m) :
    ∃ u : Vec, (∃ i<m, u i≠0) ∧ ∀ v∈rows, dot v u m=0 := by
  induction m generalizing rows with
  | zero => omega
  | succ k ih =>
    by_cases g : ∀ v∈rows, v k=0
    · refine ⟨fun i=>if i=k then 1 else 0,⟨k,by omega,by simp⟩,?_⟩
      intro v hv
      rw [dot,zeros k k le_rfl,g v hv];ring
    push_neg at g
    obtain ⟨p,hp,w⟩:=g
    obtain ⟨a,b,rfl⟩:=List.mem_iff_append.mp hp
    have o : ((a++b).map (reduceRow k p)).length<k := by
      simp only [List.length_map,List.length_append,List.length_cons] at *
      omega
    obtain ⟨u,⟨i,hi,t⟩,f⟩:=ih _ o
    refine ⟨extendVec k p u,⟨i,by omega,?_⟩,?_⟩
    · simp only [extendVec,if_neg hi.ne]
      exact mul_ne_zero w t
    intro v hv
    rw [dot_step]
    by_cases e:v=p
    · subst v
      rw [dot_reduce];ring
    apply f
    apply List.mem_map_of_mem
    simp only [List.mem_append,List.mem_cons,e,false_or] at hv
    exact List.mem_append.mpr hv

theorem peak (u : Vec) {m : ℕ} (h : 0<m) :
    ∃ i<m, ∀ j<m, |u j|≤|u i| := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk:k=0
    · subst k
      exact ⟨0,by omega,fun j hj=>by rw [show j=0 by omega]⟩
    obtain ⟨i,l,d⟩:=ih (by omega)
    by_cases p:|u k|≤|u i|
    · refine ⟨i,by omega,fun j hj=>?_⟩
      rcases Nat.lt_or_eq_of_le (show j≤k by omega) with e|rfl
      · exact d j e
      · exact p
    refine ⟨k,by omega,fun j hj=>?_⟩
    rcases Nat.lt_or_eq_of_le (show j≤k by omega) with e|rfl
    · exact (d j e).trans (le_of_not_ge p)
    · exact le_rfl

#print axioms annihilate
end Reentry.Exchange
