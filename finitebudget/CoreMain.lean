import Orders17
import Grid17
import SplitMain
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
theorem radical17 : low17=21/25-14*Real.sqrt 14/75 := by
  have u:=Real.sq_sqrt (by norm_num : (0:ℝ)≤14)
  unfold low17 base17 alpha17
  linarith only [u,congrArg (fun x : ℝ=>x*Real.sqrt 14) u]

theorem two_minimum17 :
    (∀ e f : Edge, valid e → valid f → 21/25-14*Real.sqrt 14/75≤area (two e f)) ∧
    (∃ e f : Edge, valid e ∧ valid f ∧ area (two e f)=21/25-14*Real.sqrt 14/75) := by
  rw [← radical17]
  exact ⟨fun _ _ a b=>pair17 a b,⟨(alpha17/2,1/2),(1/2,1-alpha17/2),attain17⟩⟩

theorem quarter_lower17 {w : Trio} (v : w∈box 3) :
    24410484375/10^11 ≤ energy w (1/4) := by
  have f:=expansion w (1/4)
  unfold refCost at f
  rw [straight_area] at f
  have s : 3*(19526/10^5)≤S w:=by
    unfold S
    linarith only [one_num17 straight_area (valid_of_mem v 0),
      one_num17 straight_area (valid_of_mem v 1),one_num17 straight_area (valid_of_mem v 2)]
  linarith only [f,s,double_open17 v,all_open17 v]

theorem global_region17 :
    (∃ w : Trio, Best w (1/4)) ∧
    (∀ w : Trio, Best w (1/4) →
      24410484375/10^11 ≤ energy w (1/4) ∧ energy w (1/4) ≤ number16 ∧
      Centered17 w ∧ sixOrders17 w (19/100)) ∧
    (∀ (p : ℝ) (w : Trio), 0<p → p≤2/5 → Best w p → sixOrders17 w (7/1000)) ∧
    (∀ (n : ℕ) (v : Plan n 3), 600≤n → Near v (1/4) 0 →
      sixOrders17 (draw v) (4/1000) ∧ (1400≤n → sixOrders17 (draw v) (1/10)) ∧
      (55000≤n → sixOrders17 (draw v) (19/100)) ∧ (335000≤n → Centered17 (draw v))) := by
  refine ⟨best_exists 3 (1/4),?_,?_,?_⟩
  · intro w o
    have c:=(optimal17 (by norm_num) (by norm_num) o).2 le_rfl
    obtain ⟨a,b,d,f,q⟩:=core_exists16
    have v : braid a b d f∈box 3:=(local16 q).1
    exact ⟨quarter_lower17 o.1,(o.2 _ v).trans (bounds16 q).2,c,reduce17 (fun i j=>(c i j).2.2)⟩
  · intro p w l u h
    obtain ⟨a,b⟩:=(optimal17 l u h).1
    exact reduce17 (fun i j=>a.trans_le (b i j))
  · intro n v hn o
    have g:=grid_core17 hn o
    exact ⟨reduce17 (fun i j=>(g i j).1),fun h=>reduce17 (fun i j=>(g i j).2.1 h),
      fun h=>reduce17 (fun i j=>(g i j).2.2.1 h),(g 0 0).2.2.2⟩

#print axioms two_minimum17
#print axioms pair17
#print axioms attain17
#print axioms shared17
#print axioms active17
#print axioms quarter_core17
#print axioms grid_core17
#print axioms global_region17
end
end LimitPath
