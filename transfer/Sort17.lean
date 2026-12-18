import States
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
theorem listSix17 (p : List ℝ) (h : p.length=6) :
    ∃ a b c d e f : ℝ, p=[a,b,c,d,e,f] := by
  rcases p with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [List.length_cons] at h
  exact ⟨a,b,c,d,e,f,rfl⟩

theorem sortedSix17 {w : Trio} (v : w∈box 3) :
    ∃ a b c d e f : ℝ, 0≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤1 ∧
      ∀ i : Fin 3, (w i).1∈[a,b,c,d,e,f] ∧ (w i).2∈[a,b,c,d,e,f] := by
  let p := [(w 0).1,(w 0).2,(w 1).1,(w 1).2,(w 2).1,(w 2).2]
  let cmp := fun a b : ℝ=>decide (a≤b)
  have tr : ∀ a b c : ℝ, cmp a b=true → cmp b c=true → cmp a c=true:=by
    simp only [cmp,decide_eq_true_eq];exact fun _ _ _=>le_trans
  have tt : ∀ a b : ℝ, (cmp a b || cmp b a)=true:=by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq];exact le_total
  have o := List.sorted_mergeSort (le:=cmp) tr tt p
  have m : ∀ x, x∈p.mergeSort cmp ↔ x∈p := fun _=>List.mem_mergeSort
  obtain ⟨a,b,c,d,e,f,h⟩:=listSix17 (p.mergeSort cmp) (by rw [List.length_mergeSort];rfl)
  rw [h] at o m
  have va (x : ℝ) (hx : x∈[a,b,c,d,e,f]) : 0≤x ∧ x≤1 := by
    have z:=(m x).mp hx
    simp [p] at z
    have i:=valid_of_mem v 0
    have j:=valid_of_mem v 1
    have k:=valid_of_mem v 2
    unfold valid at *
    rcases z with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith
  simp only [List.pairwise_cons,cmp,decide_eq_true_eq] at o
  obtain ⟨ab,bc,cd,de,ef,_⟩:=o
  refine ⟨a,b,c,d,e,f,(va a (by simp)).1,ab b (by simp),bc c (by simp),cd d (by simp),
    de e (by simp),ef f (by simp),(va f (by simp)).2,?_⟩
  intro i
  rw [m,m]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [p]

#print axioms sortedSix17
end
end LimitPath
