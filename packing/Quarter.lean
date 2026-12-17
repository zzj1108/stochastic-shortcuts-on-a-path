import QuarterHub
import Families
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section

theorem quarter_gap : ∃ w∈wideSet, ∀ u∈hubSet,energy w (1/4)+1/15000<energy u (1/4) := by
  have g : admissible (169827/1000000) (302852/1000000) := by norm_num [admissible]
  refine ⟨_,⟨_,_,g,rfl⟩,?_⟩
  intro u h
  obtain ⟨j,a,x,y,z,k,_,e⟩:=hub_cases h.1 h.2
  rw [e,(formula g (1/4)).2]
  have c : bQuarter (1/4) (1/4)+1/3750 < starC j (1/4) (1/4) a x y z := by
    cases j
    · exact lowerQuarterHub k
    · apply lt_trans _ (mixed_early k (by norm_num) (by norm_num))
      norm_num [bQuarter,braidC,symS,symT,symU,lineS,lineT,lineU,pairSum,charge,part,gain,treeC,gap3]
  unfold bQuarter at c
  linarith only [c]

theorem finite_quarter {n : ℕ} {v : Plan n 3} {ε : ℝ} (hn : 5≤n)
    (o : Near v (1/4) ε) (h : (47/4)/(n:ℝ)+ε≤1/15000) : ¬VertexHub v := by
  intro k
  obtain ⟨w,f,r⟩:=quarter_gap
  have t:=near_bound (r:=2) (by decide : 3≤2*2) hn
    (show Prob (1/4) from ⟨by norm_num,by norm_num⟩) o (wide_mem f)
  have l : (2+3*(1/4)*(4*2+5))/(n:ℝ)=(47/4)/n:=by ring
  norm_num at t l
  linarith only [t,l,h,r _ ⟨drawn o.1,drawn_hub k⟩]

theorem finite_quarter_exact {n : ℕ} {v : Plan n 3} (hn : 176250≤n)
    (o : Near v (1/4) 0) : ¬VertexHub v := by
  apply finite_quarter (by omega) o
  have g : (176250:ℝ)≤n:=by exact_mod_cast hn
  rw [add_zero,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  linarith
#print axioms quarter_gap
#print axioms finite_quarter
#print axioms finite_quarter_exact
end
end LimitPath
