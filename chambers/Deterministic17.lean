import Data17
import CellsX17
import CellsN17
import Separate17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {a b c d : ℝ}

theorem cross_all17 (o : Order16 a b c d) : low17≤area (two (a,c) (b,d)) := by
  have t:=pair_cells o (y:=c) (z:=d) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  let s:=min (b-a) (min (c-b) (d-c))
  have p : s≤b-a:=min_le_left _ _
  have q : s≤c-b:=(min_le_right _ _).trans (min_le_left _ _)
  have r : s≤d-c:=(min_le_right _ _).trans (min_le_right _ _)
  have nn : 0≤s:=le_min (sub_nonneg.mpr ab) (le_min (sub_nonneg.mpr bc) (sub_nonneg.mpr cd))
  have v : |a-b|=s ∨ |c-b|=s ∨ |c-d|=s:=by
    rw [abs_sub_comm a b,abs_sub_comm c d,abs_of_nonneg (sub_nonneg.mpr ab),
      abs_of_nonneg (sub_nonneg.mpr bc),abs_of_nonneg (sub_nonneg.mpr cd)]
    rcases min_choice (b-a) (min (c-b) (d-c)) with e|e
    · exact Or.inl e.symm
    · exact Or.inr ((min_choice (c-b) (d-c)).imp (fun f=>(e.trans f).symm) (fun f=>(e.trans f).symm))
  obtain ⟨i,j,k,l,m,n⟩:=data17 (a:=a) (b:=b) (y:=c) (z:=d) (s:=s)
    (by linarith [neg_le_abs (a-b)]) (by linarith [neg_le_abs (a-d)])
    (q.trans (le_abs_self _)) (by linarith [neg_le_abs (c-d)]) v
  dsimp only at t
  rw [i,j,k,l,m,n,cellsX17 a b c d s nn] at t
  apply le_trans _ t.ge
  exact rawX_bound17 ha (by linarith) (sub_nonneg.mpr ab) (sub_nonneg.mpr bc)
    (sub_nonneg.mpr cd) (by ring) rfl

theorem nest_all17 (o : Order16 a b c d) : low17≤area (two (a,d) (b,c)) := by
  have t:=pair_cells o (y:=d) (z:=c) (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  let s:=min (b-a) (d-c)
  have p : s≤b-a:=min_le_left _ _
  have r : s≤d-c:=min_le_right _ _
  have nn : 0≤s:=le_min (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)
  have v : |a-b|=s ∨ |d-b|=s ∨ |d-c|=s:=by
    rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr ab),abs_of_nonneg (sub_nonneg.mpr cd)]
    exact (min_choice (b-a) (d-c)).imp Eq.symm (fun e=>Or.inr e.symm)
  obtain ⟨i,j,k,l,m,n⟩:=data17 (a:=a) (b:=b) (y:=d) (z:=c) (s:=s)
    (by linarith [neg_le_abs (a-b)]) (by linarith [neg_le_abs (a-c)])
    (by linarith [le_abs_self (d-b)]) (r.trans (le_abs_self _)) v
  have g : Pseudo (fourPair a b d c):=inserted (one_pseudo _ _) le_rfl _ _
  dsimp only at t
  rw [i,j,k,l,m,g.sym c d,n,cellsN17 a b c d s nn] at t
  apply le_trans _ t.ge
  exact rawN_bound17 ha (by linarith) (sub_nonneg.mpr ab) (sub_nonneg.mpr bc)
    (sub_nonneg.mpr cd) (by ring) rfl

theorem pair_side17 (v : valid (a,b)) (w : valid (c,d)) (k : a≤c) :
    low17≤area (two (a,b) (c,d)) := by
  simp only [valid] at v w
  obtain ⟨l,i,r⟩:=v
  obtain ⟨_,j,t⟩:=w
  rcases le_total b c with g|g
  · rw [separate17 i g j,straight_area]
    linarith only [separate_sum17 straight_area l i g j t]
  rcases le_total b d with u|u
  · exact cross_all17 ⟨l,k,g,u,t⟩
  · exact nest_all17 ⟨l,k,j,u,r⟩

theorem pair17 {e f : Edge} (v : valid e) (w : valid f) :
    low17≤area (two e f) := by
  obtain ⟨a,b⟩:=e
  obtain ⟨c,d⟩:=f
  rcases le_total a c with o|o
  · exact pair_side17 v w o
  · rw [show two (a,b) (c,d)=two (c,d) (a,b) from funext fun x=>funext (two_symm _ _ x)]
    exact pair_side17 w v o

theorem attain17 :
    let a:=alpha17/2
    valid (a,1/2) ∧ valid (1/2,1-a) ∧ area (two (a,1/2) (1/2,1-a))=low17 := by
  have l : 0≤alpha17/2:=by linarith [root17.2.1]
  have r : alpha17/2≤1/2:=by linarith [root17.2.2]
  have q : valid (alpha17/2,1/2):=⟨l,r,by norm_num⟩
  have v : valid (1/2,1-alpha17/2):=⟨by norm_num,by linarith,by linarith⟩
  refine ⟨q,v,?_⟩
  rw [separate17 r le_rfl (show (1:ℝ)/2≤1-alpha17/2 by linarith),
    single17 straight_area q,single17 straight_area v,straight_area]
  unfold tails17 gap17 low17 base17
  ring

#print axioms pair17
#print axioms attain17
end
end LimitPath
