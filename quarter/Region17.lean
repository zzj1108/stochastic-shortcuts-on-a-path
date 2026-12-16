import Compare17
import Interval17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {w : Trio} {p m : ℝ}

theorem score_bound17 (v : w∈box 3) (l : 0<p) (u : p<1)
    (h : energy w p≤energy last15.plan p + expense17 p*m) :
    S w≤ceiling17 (odds17 p)+m :=
  budget17 l u witness17.1 witness17.2.1 witness17.2.2 (double_open17 v) (all_open17 v) h

theorem shared17 (v : w∈box 3) (l : 0<p) (u : p≤2/5)
    (h : energy w p≤energy last15.plan p + expense17 p/20000) :
    (7/1000<width17 p ∧ ∀ i j, width17 p≤(w i).2-(w j).1) ∧
    (p≤1/4 → Centered17 w) := by
  rw [show expense17 p/20000=expense17 p*(1/20000) by ring] at h
  have z:=score_bound17 v l (by linarith) h
  exact ⟨broad17 v l u z,fun t=>centered17 v l t z⟩

theorem optimal17 (l : 0<p) (u : p≤2/5) (b : Best w p) :
    (7/1000<width17 p ∧ ∀ i j, width17 p≤(w i).2-(w j).1) ∧
    (p≤1/4 → Centered17 w) := by
  apply shared17 b.1 l u
  apply (b.2 _ last15.valid).trans
  unfold expense17
  exact le_add_of_nonneg_right (by positivity)

theorem extremal17 (w : Trio) : ∃ i j, (∀ k, (w i).2≤(w k).2) ∧ (∀ k, (w k).1≤(w j).1) := by
  obtain ⟨i,_,f⟩:=Finset.exists_min_image (Finset.univ : Finset (Fin 3))
    (fun k=>(w k).2) Finset.univ_nonempty
  obtain ⟨j,_,g⟩:=Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k=>(w k).1) Finset.univ_nonempty
  exact ⟨i,j,fun k=>f k (Finset.mem_univ _),fun k=>g k (Finset.mem_univ _)⟩

#print axioms shared17
#print axioms optimal17
end
end LimitPath
