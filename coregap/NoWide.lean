import SkewDelta
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b p : ℝ} {m : D}

theorem corner_gap (hp : 0≤p) (hq : p≤1) :
    braidC p p (1/50) (1/3)<braidC p p 0 (1/3) := by
  apply sub_pos.mp
  apply polarized (F:=fun s t=>braidC s t 0 (1/3)-braidC s t (1/50) (1/3))
    (i:=symS 0 (1/3)-symS (1/50) (1/3))
    (j:=bj 0 (1/3)-bj (1/50) (1/3))
    (k:=bk 0 (1/3)-bk (1/50) (1/3)) hp hq zero_lt_one
  · intro s t
    rw [bform 0 (1/3) s t,bform (1/50) (1/3) s t];ring
  all_goals norm_num [braidC,symS,symT,symU,lineS,pairSum,lineU,part,gain,charge]

theorem no_wide (hp : 0<p) (hq : p<1) (o : admissible a b) : ¬Best (strip a b) p := by
  intro f
  have g:=optimal_of_best hp o f
  have l:=off_diagonal hp hq.le g
  have e : 0<skewLinear a b := by
    obtain ⟨u,_,v⟩:=o
    have t : 0≤1+a-3*b:=by linarith
    unfold skewLinear
    rcases u.eq_or_lt with z|z
    · subst a
      rcases t.eq_or_lt with q|q
      · have j : b=1/3:=by linarith
        subst b
        exact False.elim (not_le.mpr (corner_gap hp.le hq.le)
          (g.2 _ _ (by norm_num [admissible])))
      · positivity
    · positivity
  obtain ⟨t,_,_,w,h⟩:=escape o l e hp hq
  exact not_le.mpr h (f.2 _ (skew_bound w hp.le hq.le).1)

theorem outside_wide {v : Trio} (hp : 0<p) (hq : p<1) (h : Best v p) : v∉wideSet := by
  rintro ⟨x,y,o,rfl⟩
  exact no_wide hp hq o h

theorem strict_against_wide {v : Trio} (hp : 0<p) (hq : p<1) (h : Best v p)
    (o : admissible a b) : energy v p<energy (strip a b) p := by
  have k:=(formula o p).1
  apply lt_of_le_of_ne (h.2 _ k)
  intro e
  exact no_wide hp hq o ⟨k,fun u g=>e.ge.trans (h.2 u g)⟩

theorem tie_loses (t : SwitchAt p) : ¬HubAt p := by
  intro h
  obtain ⟨x,y,g,i,j,o,_⟩:=coexistence t h
  exact no_wide (by linarith [t.1,cut_order]) (by linarith [t.2.1,cut_order]) ⟨g.le,i.le,j.le⟩ o
#print axioms corner_gap
#print axioms no_wide
#print axioms strict_against_wide
#print axioms tie_loses
end
end LimitPath
