import Region17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {w : Trio} {p : ℝ}

def sixOrders17 (w : Trio) (h : ℝ) :=
  ∃ i j k x y z : Fin 3, Order3 i j k ∧ Order3 x y z ∧
    (w i).1≤(w j).1 ∧ (w j).1≤(w k).1 ∧ h<(w x).2-(w k).1 ∧
    (w x).2≤(w y).2 ∧ (w y).2≤(w z).2

theorem reduce17 {h : ℝ} (q : ∀ i j, h<(w i).2-(w j).1) : sixOrders17 w h := by
  obtain ⟨i,j,k,o,a,b,_⟩:=sort_error 0 (fun l=>(w l).1)
  obtain ⟨x,y,z,t,c,d,_⟩:=sort_error 0 (fun l=>(w l).2)
  exact ⟨i,j,k,x,y,z,o,t,a,b,q x k,c,d⟩

theorem active17 (v : w∈box 3) (l : 0<p) (u : p≤2/5)
    (h : energy w p≤energy last15.plan p + expense17 p/20000) :
    sixOrders17 w (7/1000) ∧ (p≤1/4 → sixOrders17 w (19/100) ∧ Centered17 w) := by
  obtain ⟨⟨g,f⟩,t⟩:=shared17 v l u h
  exact ⟨reduce17 (fun i j=>g.trans_le (f i j)),
    fun k=>⟨reduce17 (fun i j=>(t k i j).2.2),t k⟩⟩

theorem quarter_core17 (b : Best w (1/4)) :
    ∃ a b : ℝ, 19/100<b-a ∧ a<499/1000 ∧ 501/1000<b ∧
      (∀ i, (w i).1≤a ∧ b≤(w i).2) ∧ (∃ i, a=(w i).1) ∧ (∃ j, b=(w j).2) := by
  obtain ⟨i,j,l,r⟩:=extremal17 w
  have f:=(optimal17 (by norm_num) (by norm_num) b).2 le_rfl
  exact ⟨(w j).1,(w i).2,(f i j).2.2,(f j j).1,(f i i).2.1,
    fun k=>⟨r k,l k⟩,⟨j,rfl⟩,⟨i,rfl⟩⟩

#print axioms active17
#print axioms quarter_core17
end
end LimitPath
