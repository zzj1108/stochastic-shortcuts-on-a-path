import Intervals
import MarkHub
import MarkBraid
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section

variable {p q : ℝ}
theorem no_reverse (hp : lowCut≤p) (pq : p<q) (hq : q≤highCut)
    (b : leads wideSet hubSet p) (h : leads hubSet wideSet q) : False := by
  have ep : 0<p:=by linarith [cut_order]
  have eq : 0<q:=ep.trans pq
  obtain ⟨w,⟨c,d,g,rfl⟩,s⟩:=b
  obtain ⟨u,o,k⟩:=h
  obtain ⟨a,x,y,z,t,e⟩:=early_form eq (by linarith [cut_order]) o k
  have t0 : Ordered4 (20097487143/100000000000) (68466824089/100000000000)
      (78652335620/100000000000) (85856097976/100000000000) := by norm_num [Ordered4]
  have g0 : admissible (17307301117/100000000000) (29280389301/100000000000) :=
    by norm_num [admissible]
  have f : braidC p p c d≤fence p := by
    have l:=s _ (outer_hub t0)
    rw [(formula g p).2,outer_cost t0] at l
    apply le_trans _ (ref_upper hp (pq.le.trans hq)).1
    exact le_of_mul_le_mul_left (le_of_add_le_add_left l) ep
  have j : starC false q q a x y z≤fence q := by
    have l:=k _ ⟨_,_,g0,rfl⟩
    rw [e,(formula g0 q).2] at l
    apply le_trans _ (ref_upper (hp.trans pq.le) hq).2
    exact le_of_mul_le_mul_left (le_of_add_le_add_left l) eq
  have r:=s u o
  have l:=k _ ⟨_,_,g,rfl⟩
  rw [(formula g p).2,e] at r
  rw [e,(formula g q).2] at l
  have r1:=le_of_mul_le_mul_left (le_of_add_le_add_left r) ep
  have l1:=le_of_mul_le_mul_left (le_of_add_le_add_left l) eq
  have h1 : (rightMark-p)*(rightMark-q)≤1/5000000 := by
    refine (mul_le_mul (show rightMark-p≤rightMark-lowCut by linarith)
      (show rightMark-q≤rightMark-lowCut by linarith)
      (by linarith [cut_order]) (by linarith [cut_order])).trans ?_
    norm_num [rightMark,lowCut]
  have b1 : (p-leftMark)*(q-leftMark)≤1/5000000 := by
    refine (mul_le_mul (show p-leftMark≤highCut-leftMark by linarith)
      (show q-leftMark≤highCut-leftMark by linarith)
      (by linarith [cut_order]) (by linarith [cut_order])).trans ?_
    norm_num [highCut,leftMark]
  have up:=fence_up (F:=fun r=>starC false r r a x y z)
    (i:=starC false 0 0 a x y z) (j:=hj a x y z)
    (fun r=>by simpa only [show (r+r)/2=r by ring] using hform a x y z r r)
    (cap_h t) pq j (t:=rightMark) (by linarith [cut_order]) h1 (lowerMarkHub t)
  have down:=fence_down (F:=fun r=>braidC r r c d)
    (i:=symS c d) (j:=bj c d)
    (fun r=>by simpa only [show (r+r)/2=r by ring] using bform c d r r)
    (cap_b g) pq f (t:=leftMark) (by linarith [cut_order]) b1 (lowerMarkBraid g)
  dsimp only at up down
  linarith only [up,down,r1,l1]

theorem lead_of_dom {S T : Set Trio} (h : dominates S T p) : leads S T p := by
  obtain ⟨u,i,k⟩:=h
  exact ⟨u,i,fun v g=>(k v g).le⟩

theorem exists_tie : ∃ t,lowCut<t ∧ t<highCut ∧ leads hubSet wideSet t ∧ leads wideSet hubSet t := by
  have l:=early_end (p:=lowCut) (by linarith [cut_order]) le_rfl
  have r:=exclude_upper (p:=highCut) le_rfl (by linarith [cut_order])
  have a : lowCut≤highCut:=by linarith [cut_order]
  have h:=isPreconnected_closed_iff.1 (isPreconnected_Icc (a:=lowCut) (b:=highCut))
    _ _ (closed_race (T:=wideSet) hub_compact lowCut highCut)
    (closed_race (T:=hubSet) wide_compact lowCut highCut)
    (by
      intro x hx
      rcases either_leads x with t|t
      · exact Or.inl ⟨hx,t⟩
      · exact Or.inr ⟨hx,t⟩)
    ⟨lowCut,⟨le_rfl,a⟩,⟨le_rfl,a⟩,lead_of_dom l⟩
    ⟨highCut,⟨a,le_rfl⟩,⟨a,le_rfl⟩,lead_of_dom r⟩
  obtain ⟨x,⟨i,j⟩,⟨_,g⟩,⟨_,k⟩⟩:=h
  refine ⟨x,lt_of_le_of_ne i ?_,lt_of_le_of_ne j ?_,g,k⟩
  · rintro rfl
    exact excludes l k
  · rintro rfl
    exact excludes r g
#print axioms no_reverse
#print axioms exists_tie
end
end LimitPath
