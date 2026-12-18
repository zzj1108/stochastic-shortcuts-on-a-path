import Polar
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p b u v : ℝ}
def marginC (u v : ℝ) := ((u+v)/2-u*v-3/8*(1-(u+v)/2))/400
def margin (p : ℝ) := p*(1-p)*(p-3/8)/400
theorem margin_eq (p : ℝ) : margin p=p*marginC p p := by unfold margin marginC;ring
theorem margin_pos (h : 19/50≤p) (t : p<1) : 0<margin p := by
  have a : 0<p:=by linarith
  have b : 0<p-3/8:=by linarith
  have c:=sub_pos.mpr t
  unfold margin;positivity
def adjusted (j : Bool) (a x y z b u v : ℝ) := starC j u v a x y z-(treeC u v b+marginC u v)

theorem interpolateGap {j : Bool} (lo : u≤p) (hi : p<v)
    (i : treeC u u b+marginC u u<starC j u u a x y z)
    (m : treeC u v b+marginC u v≤starC j u v a x y z)
    (t : treeC v v b+marginC v v≤starC j v v a x y z) :
    treeC p p b+marginC p p<starC j p p a x y z := by
  let F:=adjusted j a x y z b
  have e : (v-u)^2*F p p=(v-p)^2*F u u+2*(p-u)*(v-p)*F u v+(p-u)^2*F v v := by
    cases j <;> simp only [F,adjusted,starC,treeC,marginC,Bool.false_eq_true,if_false,if_true] <;> ring
  have h:=sub_nonneg.mpr lo
  have g:=sub_pos.mpr hi
  have f : 0<F u u:=sub_pos.mpr i
  have r : 0≤F u v:=sub_nonneg.mpr m
  have s : 0≤F v v:=sub_nonneg.mpr t
  have q : 0<(v-u)^2*F p p:=by rw [e];positivity
  exact sub_pos.mp (pos_of_mul_pos_right q (sq_nonneg _))
#print axioms interpolateGap

end
end LimitPath
