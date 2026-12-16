import Bridge20
set_option autoImplicit false
set_option maxHeartbeats 15000000
namespace LimitPath
noncomputable section
variable {p r a b c : ℝ} {n : ℕ} {v z : Plan n 3}

theorem motion_rev20 (u w : Trio) : motion w u=motion u w := by
 have e : shift w u=shift u w := by
   funext i
   unfold shift
   rw [abs_sub_comm (u i).1,abs_sub_comm (w i).2]
 unfold motion
 rw [e]

theorem edge_sum20 (u w : Trio) :
 S u-S w ≤ motion u w ∧ T u-T w ≤ 2*motion u w ∧ U u-U w ≤ motion u w := by
 have h (i : Fin 3) : single (u i)-single (w i)≤delta (u i) (w i) := by
   have q:=compare_list u w [i]
   simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at q
   exact q
 have x:=compare_list u w [0,1]
 have y:=compare_list u w [0,2]
 have z:=compare_list u w [1,2]
 have e : shift u w = fun i=>delta (u i) (w i) := by
   funext i
   unfold shift delta
   rw [abs_sub_comm (w i).1]
 unfold T S U motion
 rw [e,show List.finRange 3=[0,1,2] from rfl]
 refine ⟨?_,?_,compare_list u w [0,1,2]⟩
 all_goals
   simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at x y z ⊢
   linarith only [x,y,z,h 0,h 1,h 2]

theorem lipschitz20 (u w : Trio) (hp : Prob p) (hr : Prob r) (l : p≤r) :
 curve (S u-S w) (T u-T w) (U u-U w) r - curve (S u-S w) (T u-T w) (U u-U w) p
 ≤ 4*(r-p)*motion u w := by
 obtain ⟨_,h,j⟩:=edge_sum20 u w
 have z:=edge_sum20 w u
 rw [motion_rev20] at z
 have H:=(sub_nonneg.mpr l)
 have L:=mul_nonneg H (show 0≤2-p-r by linarith [hp.2,hr.2])
 have R:=mul_nonneg H (add_nonneg hp.1 hr.1)
 unfold curve
 linarith only [mul_le_mul_of_nonneg_left z.1 L,mul_le_mul_of_nonneg_left j R,
    mul_le_mul_of_nonneg_left h L,mul_le_mul_of_nonneg_left z.2.1 R]

theorem quadratic20 {u w : Trio} (hp : Prob p) (hr : Prob r) (h : 0<p) (l : p≤r)
 (x : Best u p) (y : Best w r) (d : motion u w ≤ 7/4*(r-p)) :
 energy u r≤energy w r+r*(7*(r-p)^2) ∧ energy w p≤energy u p+p*(7*(r-p)^2) := by
 let f:=curve (S u-S w) (T u-T w) (U u-U w)
 have A : f p ≤ 0 := by
   apply le_of_mul_le_mul_left _ h
   unfold f
   rw [← profile,mul_zero]
   exact sub_nonpos.mpr (x.2 _ y.1)
 have B : 0 ≤ f r := by
   apply le_of_mul_le_mul_left _ (h.trans_le l)
   unfold f
   rw [← profile,mul_zero]
   exact sub_nonneg.mpr (y.2 _ x.1)
 have D : f r-f p ≤ 7*(r-p)^2 := by
   unfold f
   linarith only [lipschitz20 u w hp hr l,
     mul_le_mul_of_nonneg_left d (sub_nonneg.mpr l)]
 have e (t : ℝ) : energy u t-energy w t=t*f t:=profile u w t
 constructor
 · linarith only [e r,mul_le_mul_of_nonneg_left (show f r≤7*(r-p)^2 by linarith) hr.1]
 · linarith only [e p,mul_le_mul_of_nonneg_left (show -(7*(r-p)^2)≤f p by linarith) hp.1]

/-- Pointwise shape of any exact three-shortcut re-entry. -/
theorem peak20 (ha : 0<a) (i : a<b) (j : b<c)
 (h : Near v a 0) (k : Near v c 0) (w : Legal z) (wins : value z b < value v b) :
 0 < arch20 v z ∧
 value v b-value z b ≤ b*(b-a)*(c-b)*arch20 v z ∧
 value z a ≤ value v a+a*((c-a)^2*arch20 v z) ∧
 value z c ≤ value v c+c*((c-a)^2*arch20 v z) := by
 let f:=curve (one20 v-one20 z) (two20 v-two20 z) (all20 v-all20 z)
 have left (t : ℝ) (l : 0<t) (hw : Near v t 0) : f t≤0 := by
   apply le_of_mul_le_mul_left _ l
   unfold f
   rw [← poly20,mul_zero]
   linarith only [hw.2 z w]
 have A:=left a ha h
 have C:=left c ((ha.trans i).trans j) k
 have B : 0<f b := by
   apply lt_of_mul_lt_mul_left _ (ha.trans i).le
   unfold f
   rw [← poly20,mul_zero]
   exact sub_pos.mpr wins
 obtain ⟨g,x,y⟩:=shoulders20 i j A B C
 refine ⟨g,?_,?_,?_⟩
 · unfold arch20
   linarith only [poly20 v z b,mul_le_mul_of_nonneg_left (interpolation i j A C) (ha.trans i).le]
 · unfold arch20
   linarith only [poly20 v z a,mul_le_mul_of_nonneg_left x ha.le]
 · unfold arch20
   linarith only [poly20 v z c,mul_le_mul_of_nonneg_left y ((ha.trans i).trans j).le]

#print axioms quadratic20
#print axioms peak20
end
end LimitPath
