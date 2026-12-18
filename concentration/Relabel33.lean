import Rates33
import QuarterMain
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p q : Rate} {u w : Trio}
theorem distinct (σ : Label18) : Order3 (σ 0) (σ 1) (σ 2) := by simp [Order3]
theorem back {α : Type} (v : Fin 3 → α) (σ : Label18) : (v ∘ σ) ∘ σ.symm = v := by
  funext i;simp
theorem forth {α : Type} (v : Fin 3 → α) (σ : Label18) : (v ∘ σ.symm) ∘ σ = v := by
  funext i;simp
theorem perm_cost (u : Trio) (p : Rate) (σ : Label18) :
    cost (u ∘ σ) (p ∘ σ)=cost u p := by
  have m:Matching (u ∘ σ) u (σ 0) (σ 1) (σ 2):=⟨rfl,rfl,rfl⟩
  have c:= (matched (distinct σ) m).2.2
  have pair (i j : Fin 3) : score (u ∘ σ) [i,j]=score u [σ i,σ j] := rfl
  simp only [cost,expected,bill,data,c,pair,Function.comp_apply]
  rcases perm3 (distinct σ) with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩ <;>
    simp only [a,b,d,score_swap u 2 0,score_swap u 1 0,score_swap u 2 1] <;> ring

theorem flip_cost (u : Trio) (p : Rate) : cost (flipped u) p=cost u p := by
  have j (i : Fin 3) : single ((flipped u) i) = single (u i) := flip_score u [i]
  simp only [cost,expected,data,j,U,flip_score]

theorem Win.perm (h : Win u p) (σ : Label18) : Win (u ∘ σ) (p ∘ σ) := by
  refine ⟨valid18 h.1 (labels18.mpr ⟨σ,rfl⟩),fun v hv=>?_⟩
  have t:=h.2 (v ∘ σ.symm) (valid18 hv (labels18.mpr ⟨σ.symm,rfl⟩))
  rw [perm_cost,←forth v σ,perm_cost]
  exact t

theorem flip_mem (m : u∈box 3) : flipped u∈box 3 := by
  apply mem_of_valid
  intro i
  obtain ⟨a,b,c⟩:=valid_of_mem m i
  simp only [valid,flipped,flipEdge]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Win.flip (h : Win u p) : Win (flipped u) p :=
  ⟨flip_mem h.1,fun v hv=>by rw [flip_cost];exact h.2 v hv⟩

theorem win_rep (t : Bool × Label18) :
    Win (rep18 u t) p ↔ Win u (p ∘ t.2.symm) := by
  rcases t with ⟨b,σ⟩
  simp only [rep18]
  constructor
  · intro h
    have f : Win (u ∘ σ) p := by
      cases b
      · exact h
      · simpa only [reflectTwice18] using (show Win (flipped (u ∘ σ)) p from h).flip
    simpa only [back] using f.perm σ.symm
  · intro h
    have f:=h.perm σ
    rw [forth] at f
    cases b
    · exact f
    · exact f.flip

theorem extract_rep (m : Orbit18 u w) : ∃ t, rep18 u t=w := by
  rcases m with h|h
  · obtain ⟨σ,e⟩:=labels18.mp h
    exact ⟨(false,σ),e⟩
  · obtain ⟨σ,e⟩:=labels18.mp h
    exact ⟨(true,σ),(congrArg flipped e).trans (reflectTwice18 _)⟩

theorem sort_unique (h : Sorted p) (σ : Label18) (k : Sorted (p ∘ σ)) :
    p ∘ σ=p := by
  simp only [Sorted,Function.comp_apply] at h k
  funext i
  rcases perm3 (distinct σ) with ⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩ <;>
    rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    simp only [Function.comp_apply,a,b,d] at k ⊢ <;> linarith only [h,k]

#print axioms win_rep
#print axioms sort_unique
end Split33
end
end LimitPath
