import Threshold
import InteriorB
import Quarter
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b p : ℝ}

theorem separate (j : a<b) (k : 3*b<1+a) : ¬HasHub (strip a b) := by
  rintro ⟨t,h⟩
  have f:=h 0
  have g:=h 2
  simp only [strip,braid0,braid2] at f g
  rcases f with f|f <;> rcases g with g|g <;> linarith

theorem coexistence (t : SwitchAt p) (h : HubAt p) :
    ∃ a b, 0<a ∧ a<b ∧ 3*b<1+a ∧ Best (strip a b) p ∧ ¬HasHub (strip a b) := by
  obtain ⟨u,o,k⟩:=h
  obtain ⟨v,⟨x,y,g,rfl⟩,s⟩:=t.2.2.1.2
  have r : Best (strip x y) p :=
    ⟨(formula g p).1,fun w e=>(s u ⟨o.1,k⟩).trans (o.2 w e)⟩
  have hp : 0<p:=by linarith [t.1,cut_order]
  obtain ⟨i,j,l⟩:=strict_braid hp (by linarith [t.2.1,cut_order]) (optimal_of_best hp g r)
  exact ⟨x,y,i,j,l,r,separate j l⟩

theorem before_switch (t : SwitchAt p) {q : ℝ} (hq : 0<q) (g : q<p)
    {v : Trio} (w : v∈wideSet) : ¬Best v q := by
  intro k
  exact excludes (t.2.2.2.1 q hq g) ⟨v,w,fun u h=>k.2 u h.1⟩

#print axioms formula
#print axioms single_switch
#print axioms unique_tie
#print axioms last_bound
#print axioms unique_braid
#print axioms strict_braid
#print axioms unequal
#print axioms finite_quarter_exact
#print axioms coexistence
#print axioms before_switch
end
end LimitPath
