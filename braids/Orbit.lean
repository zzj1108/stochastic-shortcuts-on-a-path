import Projection
import StarCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {u v : Trio} {p : ℝ} {i j k : Fin 3}

def flipEdge (e : Edge) : Edge := (1-e.2,1-e.1)
def flipped (u : Trio) : Trio := fun i=>flipEdge (u i)
theorem flip_dist (u : Trio) (s : Labels) (x y : ℝ) :
    metric (flipped u) 0 s x y=metric u 0 s (1-x) (1-y) := by
  induction s generalizing x y with
  | nil =>
    simp only [metric,base,show 1-x-(1-y)=y-x by ring,abs_sub_comm y x]
  | cons i s ih =>
    simp only [metric,ins,flipped,flipEdge] at ih ⊢
    simp only [ih,sub_sub_cancel]
    rw [min_comm (metric u 0 s (1-x) (u i).2 + 0 + metric u 0 s (u i).1 (1-y))]

theorem flip_score (u : Trio) (s : Labels) : score (flipped u) s=score u s := by
  have h (x : ℝ) : unit (metric (flipped u) 0 s x)=unit (metric u 0 s (1-x)) := by
    rw [show metric (flipped u) 0 s x=_ from funext (flip_dist u s x)]
    exact reflect _
  unfold score area
  simp only [h]
  exact reflect (fun x=>unit (metric u 0 s x))

theorem energy_scores (u : Trio) (p : ℝ) : energy u p=mean p (List.finRange 3) (score u) := rfl
theorem flip_energy (u : Trio) (p : ℝ) : energy (flipped u) p=energy u p := by
  rw [energy_scores,energy_scores,show score (flipped u)=score u from funext (flip_score u)]

theorem flip_best (o : Best u p) : Best (flipped u) p := by
  refine ⟨mem_of_valid (fun i=>?_),fun v h=>by rw [flip_energy];exact o.2 v h⟩
  obtain ⟨a,b,c⟩:=valid_of_mem o.1 i
  exact ⟨by change 0≤1-(u i).2;linarith,by change 1-(u i).2≤1-(u i).1;linarith,
    by change 1-(u i).1≤1;linarith⟩

def Matching (v u : Trio) (i j k : Fin 3) := v 0=u i ∧ v 1=u j ∧ v 2=u k

theorem score_swap (u : Trio) (i j : Fin 3) : score u [i,j]=score u [j,i] := by
  apply same_open <;> intro l hl <;> refine ⟨l,?_,rfl⟩ <;> simp at hl ⊢ <;> tauto

theorem matched (h : Order3 i j k) (m : Matching v u i j k) :
    S v=S u ∧ T v=T u ∧ U v=U u := by
  obtain ⟨x,y,z⟩:=m
  have p {l r a b : Fin 3} (f : v l=u a) (g : v r=u b) : score v [l,r]=score u [a,b] := by
    change area (two (v r) (v l))=area (two (u b) (u a))
    rw [f,g]
  refine ⟨?_,?_,?_⟩
  · unfold S;rw [x,y,z]
    rcases perm3 h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring
  · unfold T;rw [p x y,p x z,p y z]
    rcases perm3 h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [score_swap u 2 0,score_swap u 2 1,score_swap u 1 0] <;> ring
  · apply same_open
    · intro l hl
      have all (a : Fin 3) : a∈([0,1,2]:Labels) := by simp;omega
      simp at hl
      rcases hl with rfl|rfl|rfl
      · exact ⟨i,all _,x⟩
      · exact ⟨j,all _,y⟩
      · exact ⟨k,all _,z⟩
    · intro l _
      rcases cover3 i j k l h with rfl|rfl|rfl
      · exact ⟨0,by simp,x.symm⟩
      · exact ⟨1,by simp,y.symm⟩
      · exact ⟨2,by simp,z.symm⟩

theorem matched_best (o : Best u p) (h : Order3 i j k) (m : Matching v u i j k) (a : v∈box 3) :
    Best v p := by
  obtain ⟨x,y,z⟩:=matched h m
  have q:=expansion v p
  rw [x,y,z,← expansion u p] at q
  exact ⟨a,fun w hw=>by rw [show energy v p=energy u p by linarith only [q]];exact o.2 w hw⟩
#print axioms flip_best
#print axioms matched_best
end
end LimitPath
