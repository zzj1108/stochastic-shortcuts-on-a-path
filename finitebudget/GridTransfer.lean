import GridShape
import Trials
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {p ε marg : ℝ} {m : D}

variable {n : ℕ} {v : Plan n 3} {w : Trial15}
def Spread15 (w : Trial15) :=
  0≤w.a ∧ w.d≤9/10 ∧ 1/20≤w.b-w.a ∧ 1/20≤w.c-w.b ∧ 1/20≤w.d-w.c

theorem improved_rounding (hn : 100≤n) (hp : Prob p) (o : Near v p ε) (t : Spread15 w) :
    energy (draw v) p≤energy w.plan p+(2+6*p)/(n:ℝ)+ε := by
  obtain ⟨a,b,c,d,e⟩:=t
  obtain ⟨z,h,k⟩:=rounded15 hn a b c d e
  have j:=move (draw z) w.plan hp
  have f:=grid_upper z (by omega) hp
  have g:=grid_lower v (by omega) hp
  norm_num only [Nat.cast_ofNat] at j f
  have r : 3*p*(2*dist (draw z) w.plan)≤3*p*(2*((1/2:ℝ)/n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by norm_num))
      (mul_nonneg (by norm_num) hp.1)
  have q : (2+6*p)/(n:ℝ)=1/(n:ℝ)+1/n+3*p*(1/n)+3*p*(2*((1/2:ℝ)/n)):=by ring
  linarith only [q,r,g,j,f,o.2 z h]

theorem not_vertex_hub15 (hn : 100≤n) (hp : Prob p) (o : Near v p ε) (t : Spread15 w)
    (s : ∀ u∈hubSet,energy w.plan p+marg<energy u p)
    (l : (2+6*p)/(n:ℝ)+ε≤marg) : ¬VertexHub v := by
  intro g
  linarith only [improved_rounding hn hp o t,l,s _ ⟨drawn o.1,drawn_hub g⟩]

theorem not_vertex_wide15 (hn : 100≤n) (hp : Prob p) (o : Near v p ε) (t : Spread15 w)
    (s : ∀ u∈wideSet,energy w.plan p+marg<energy u p)
    (l : (2+9*p)/(n:ℝ)+ε≤marg) : ¬VertexWide15 v := by
  intro g
  obtain ⟨u,h,j⟩:=centered15 g hp
  have q : (2+9*p)/(n:ℝ)=(2+6*p)/n+3*p*(2*((1/2:ℝ)/n)):=by ring
  linarith only [improved_rounding hn hp o t,l,s u h,j,q]
#print axioms improved_rounding
#print axioms not_vertex_hub15
#print axioms not_vertex_wide15
end
end LimitPath
