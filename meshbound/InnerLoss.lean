import Exclusion
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p : ℝ} {u : Trio}

theorem simple_part (h : 0≤x) (k : x≤z) (t : z≤1) :
    -3/20≤part x z ∧ part x z≤0 := by
  have f:=part_cost h k t
  have s : single (x,z)≤area base+0:=area_le (edge_reg _) line_reg (c:=0)
    (fun u v=>by rw [add_zero];exact keep base 0 x z u v)
  have m : single anchor=area base-gain τ := by
    have b:=anchor_valid
    change single (anchor.1,anchor.2)=_
    rw [single_formula b.1 b.2.1 b.2.2]
    unfold anchor center gain;ring
  have r : gain τ≤3/20 := by
    have g:=tau_bounds
    have l : τ^3≤(3/5:ℝ)^3:=pow_le_pow_left₀ (by linarith) g.2 3
    unfold gain
    linarith only [l,sq_nonneg (τ-1/2)]
  constructor <;> linarith only [f,s,m,r,anchor_min (e:=(x,z)) ⟨h,k,t⟩]

theorem mixed_early (o : Ordered4 a x y z) (hp : 0≤p) (hq : p<19/50) :
    treeC p p (3/20)<starC true p p a x y z := by
  have c:=certLow true o
  obtain ⟨h,l,m,r,t⟩:=o
  have w:=(simple_part (h.trans l) (m.trans r) t).1
  have g:=(simple_part ((h.trans l).trans m) r t).2
  apply combine hp hq
  · have j : treeC 0 0 (3/20)≤ -37/100 :=by
      norm_num [treeC,lineS,lineT,lineU,charge,gap3,part,gain]
    simp only [starC,if_true] at c ⊢
    linarith only [j,c,w,g]
  · have j : treeC 0 (19/50) (3/20)≤ -333/1000 :=by
      norm_num [treeC,lineS,lineT,lineU,charge,gap3,part,gain]
    simp only [starC,if_true] at c ⊢
    linarith only [j,c,w,g]
  · apply le_trans _ c.le
    norm_num [treeC,lineS,lineT,lineU,charge,gap3,part,gain]

theorem not_mixed (hp : 0<p) (hq : p<19/50) (o : Ordered4 a x y z) (v : Best u p)
    (g : energy u p=area base+p*starC true p p a x y z) : False := by
  obtain ⟨w,h,k⟩:=tree_trial (b:=3/20) (by norm_num) (by norm_num) hp.le (by linarith)
  linarith only [g,k,v.2 w h,mul_lt_mul_of_pos_left (mixed_early o hp.le hq) hp]
#print axioms mixed_early
end
end LimitPath
