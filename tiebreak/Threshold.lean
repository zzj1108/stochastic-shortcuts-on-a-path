import Switch
import Start
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section

variable {p : ℝ}

def Tie (p : ℝ) := leads hubSet wideSet p ∧ leads wideSet hubSet p

def SwitchAt (t : ℝ) := lowCut<t ∧ t<highCut ∧ Tie t ∧
    (∀ p : ℝ, 0<p → p<t → dominates hubSet wideSet p) ∧
    (∀ p : ℝ, t<p → p<1 → dominates wideSet hubSet p)

theorem single_switch : ∃ t,SwitchAt t := by
  obtain ⟨t,x,y,h,b⟩:=exists_tie
  refine ⟨t,x,y,⟨h,b⟩,?_,?_⟩
  · intro p hp ht
    rcases le_total p (1/5) with a|a
    · exact small_dom hp a
    rcases le_total p lowCut with e|e
    · exact early_end a e
    exact dominates_of_not hub_compact hub_exists fun k=>no_reverse e ht y.le k h
  · intro p hp ht
    rcases le_total highCut p with a|a
    · exact exclude_upper a ht
    exact dominates_of_not wide_compact wide_exists fun k=>no_reverse x.le hp a b k

theorem unique_tie : ∃! p : ℝ, 0<p ∧ p<1 ∧ Tie p := by
  obtain ⟨t,x,y,h,l,r⟩:=single_switch
  refine ⟨t,⟨by linarith [cut_order],by linarith [cut_order],h⟩,?_⟩
  rintro p ⟨g,k,u,v⟩
  rcases lt_trichotomy p t with e|e|e
  · exact False.elim (excludes (l p g e) v)
  · exact e
  · exact False.elim (excludes (r p e k) u)

theorem excludes_global (e : dominates wideSet hubSet p) : ¬HubAt p := by
  rintro ⟨u,o,h⟩
  exact excludes e ⟨u,⟨o.1,h⟩,fun v g=>o.2 v (wide_mem g)⟩

theorem no_late_hub (hp : highCut≤p) (ht : p<1) : ¬HubAt p :=
  excludes_global (exclude_upper hp ht)

theorem last_bound : ∃ t r : ℝ, SwitchAt t ∧ 1/20000000≤r ∧ r≤t ∧ HubAt r ∧
    ∀ p : ℝ, r<p → p<1 → ¬HubAt p := by
  obtain ⟨t,k⟩:=single_switch
  obtain ⟨r,x,y,h,z⟩:=last_hub
  exact ⟨t,r,k,x,le_of_not_gt (fun j=>excludes_global (k.2.2.2.2 r j (by linarith)) h),h,z⟩
#print axioms single_switch
#print axioms unique_tie
#print axioms no_late_hub
#print axioms last_bound
end
end LimitPath
