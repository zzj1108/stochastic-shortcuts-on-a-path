import NoWide
import Comparisons15
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {u : Trio}

theorem threshold_order15 : 1/20000000<edge15 ∧ edge15<9/50 ∧
    9/50<lowCut ∧ lowCut<highCut ∧ highCut<1 := by
  norm_num [edge15,lowCut,highCut]

theorem early_beats_both (l : edge15≤p) (k : p≤9/50) :
    ∀ u∈hubSet ∪ wideSet,energy early15.plan p<energy u p := by
  have b:=first_bound l k
  have e : 0<p:=by linarith [threshold_order15]
  obtain ⟨v,g,h⟩:=small_dom e (by linarith)
  rintro u (w|w)
  · exact b u w
  · exact (b _ g).trans (h u w)

theorem strict_trial15 (l : edge15≤p) (k : p≤highCut) :
    ∃ v∈box 3, ∀ u∈hubSet ∪ wideSet,energy v p<energy u p := by
  rcases le_total p (9/50) with j|j
  · exact ⟨_,early15.valid,early_beats_both l j⟩
  refine ⟨_,mid15.valid,?_⟩
  intro w g
  linarith only [mid_bound j k w g,j]

theorem no_hub15 (l : edge15≤p) (k : p<1) : ¬HubAt p := by
  rcases le_total highCut p with j|j
  · exact no_late_hub j k
  obtain ⟨v,g,w⟩:=strict_trial15 l j
  rintro ⟨x,h,t⟩
  exact not_le.mpr (w x (Or.inl ⟨h.1,t⟩)) (h.2 _ g)

theorem after15 (l : edge15≤p) (k : p<1) (o : Best u p) :
    ¬HasHub u ∧ u∉wideSet ∧ ∀ v∈hubSet ∪ wideSet,energy u p<energy v p := by
  have h : 0<p:=by linarith [threshold_order15]
  refine ⟨fun t=>no_hub15 l k ⟨u,o,t⟩,outside_wide h k o,?_⟩
  rintro v (t|⟨a,b,g,rfl⟩)
  · apply lt_of_le_of_ne (o.2 _ t.1)
    intro e
    exact no_hub15 l k ⟨v,⟨t.1,fun w j=>e.ge.trans (o.2 w j)⟩,t.2⟩
  · exact strict_against_wide h k o g

theorem no_label_escape {v : Trio} {i j k : Fin 3} (hp : 0<p) (hq : p<1)
    (o : Best v p) (g : Order3 i j k) (h : Matching u v i j k) : u∉wideSet := by
  intro f
  apply outside_wide hp hq _ f
  exact ⟨wide_mem f,fun w r=>(perm_energy p g h).ge.trans (o.2 _ r)⟩

theorem at_old_switch (t : SwitchAt p) :
    ∀ v∈hubSet ∪ wideSet,energy mid15.plan p+11/1000000<energy v p := by
  intro v h
  have i:=t.1
  have k:=mid_bound (by linarith [threshold_order15] : 9/50≤p) t.2.1.le v h
  unfold lowCut at i
  linarith only [k,i]

theorem new_last_hub : ∃ r : ℝ, 1/20000000≤r ∧ r<edge15 ∧ HubAt r ∧
    ∀ q : ℝ, r<q → q<1 → ¬HubAt q := by
  obtain ⟨r,l,k,h,s⟩:=last_hub
  exact ⟨r,l,lt_of_not_ge (fun t=>no_hub15 t (by linarith) h),h,s⟩
#print axioms early_beats_both
#print axioms strict_trial15
#print axioms no_hub15
#print axioms after15
#print axioms no_label_escape
#print axioms at_old_switch
#print axioms new_last_hub
end
end LimitPath
