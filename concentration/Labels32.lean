import Scores32
import Normalize
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

variable {u v : Trio} {d : ℝ} {i j k : Fin 3}

def marginal (u : Trio) (i j k : Fin 3) :=
  slope (single (u i)) (single (u j)) (single (u k))
    (score u [i,j]) (score u [i,k]) (score u [j,k]) (U u)

theorem marginal_swap (u : Trio) (i j k : Fin 3) :
    marginal u i j k = marginal u i k j := by
  unfold marginal slope
  rw [score_swap u j k]
  ring

def Uniform (u : Trio) (d : ℝ) : Prop :=
  ∀ i j k, Order3 i j k →
   -102818/10^6-d ≤ marginal u i j k ∧ marginal u i j k ≤ -102328/10^6+d

theorem all_labels (h : Bracket (data u) d) : Uniform u d := by
  intro i j k m
  rcases perm3 m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact h.1
  · rw [marginal_swap];exact h.1
  · unfold marginal; rw [score_swap u 1 0];exact h.2.1
  · rw [marginal_swap]; unfold marginal; rw [score_swap u 1 0];exact h.2.1
  · unfold marginal;rw [score_swap u 2 0,score_swap u 2 1];exact h.2.2
  · rw [marginal_swap]; unfold marginal;rw [score_swap u 2 0,score_swap u 2 1];exact h.2.2

theorem to_bracket (h : Uniform u d) : Bracket (data u) d := by
  have b:=h 1 0 2 (by unfold Order3; decide)
  have c:=h 2 0 1 (by unfold Order3; decide)
  unfold marginal at b c
  rw [score_swap u 1 0] at b
  rw [score_swap u 2 0,score_swap u 2 1] at c
  exact ⟨h 0 1 2 (by unfold Order3; decide),b,c⟩

theorem transfer (m : Order3 i j k) (f : Matching v u i j k)
    (h : Bracket (data v) d) : Bracket (data u) d := by
  have g:=matched m f
  obtain ⟨l,r,t⟩:=f
  have p {z w a b : Fin 3} (e : v z=u a) (s : v w=u b) : score v [z,w]=score u [a,b] := by
    change area (two (v w) (v z))=area (two (u b) (u a))
    rw [e,s]
  have a:=all_labels h
  apply to_bracket
  intro x y z o
  have q {α β γ : Fin 3} (l₀ : v α=u x) (l₁ : v β=u y) (l₂ : v γ=u z)
      (ord : Order3 α β γ) : -102818/10^6-d ≤ marginal u x y z ∧ marginal u x y z ≤ -102328/10^6+d := by
    have s:=a α β γ ord
    unfold marginal at s
    rw [l₀,l₁,l₂,p l₀ l₁,p l₀ l₂,p l₁ l₂,g.2.2] at s
    exact s
  rcases cover3 i j k x m with rfl|rfl|rfl <;>
    rcases cover3 _ _ _ y m with rfl|rfl|rfl <;>
    rcases cover3 _ _ _ z m with rfl|rfl|rfl <;>
    first | solve | exact q l r t (by unfold Order3; decide) | exact q l t r (by unfold Order3; decide)
                  | exact q r l t (by unfold Order3; decide) | exact q r t l (by unfold Order3; decide)
                  | exact q t r l (by unfold Order3; decide) | exact q t l r (by unfold Order3; decide)
          | solve | unfold Order3 at o; tauto

theorem flip_back (h : Bracket (data (flipped u)) d) : Bracket (data u) d := by
  have j (i : Fin 3) : single ((flipped u) i) = single (u i) := flip_score u [i]
  have w : data (flipped u) = data u := by simp only [data,j,U,flip_score]
  rwa [w] at h

theorem represented {a b c e : ℝ} (r : Represents u a b c e)
    (h : Bracket (data (triple a b c e)) d) : Bracket (data u) d := by
  obtain ⟨i,j,k,m,f|f⟩:=r
  · exact transfer m f h
  · exact flip_back (transfer m f h)

#print axioms represented
end Spread32
end
end LimitPath
