import Coefficients12
import Normalize
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open Filter Topology
abbrev Input5 := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Output4 := ℝ × ℝ × ℝ × ℝ

def input5 (p a x y z : ℝ) : Input5 := (p,(a-A)/p,(x-B)/p,(y-B)/p,(z-B)/p)
def output4 (p a x y z : ℝ) : Output4 :=
  ((a-A)/p^2,(x-(B-V*p))/p^2,(y-B)/p^2,(z-(B+V*p))/p^2)

def apply5 (f : ℝ→ℝ→ℝ→ℝ→ℝ→ℝ) (r : Input5) : ℝ :=
  f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
def predicted (r : Input5) : Output4 :=
  (apply5 correction r,sysB (apply5 correction r) (apply5 hX r),
    sysB (apply5 correction r) (apply5 hY r),sysB (apply5 correction r) (apply5 hZ r))

theorem predicted_cont : Continuous predicted := by
  have g : Continuous (apply5 correction) := by
    unfold apply5 correction sysA
    simp only [hA,hX,hY,hZ,qL,qR,sL,sR,mL,mR]
    fun_prop
  have y : Continuous (apply5 hY) := by unfold apply5 hY sR sL mR qL qR;fun_prop
  have x : Continuous (apply5 hX) := by unfold apply5 hX sL qL qR;fun_prop
  have z : Continuous (apply5 hZ) := by unfold apply5 hZ sR mR qR;fun_prop
  unfold predicted sysB
  fun_prop

theorem predicted_zero : predicted (0,0,-V,0,V) = (ca,cx,cy,cz) := by
  obtain ⟨a,x,y,z⟩:=coeff_exact
  unfold predicted apply5
  simp only [← a,← x,← y,← z]

theorem predicted_exact {p a x y z : ℝ} (hp : Tiny p) (o : Canonical p a x y z) :
    predicted (input5 p a x y z)=output4 p a x y z := by
  have m:=hp.1
  have h (x y : ℝ) : y+p*((x-y)/p)=x := by field_simp
  have c : Critical p (A+p*((a-A)/p)) (B+p*((x-B)/p)) (B+p*((y-B)/p)) (B+p*((z-B)/p)) := by
    simp only [h];exact stationary m o.inside o.best
  obtain ⟨a1,a2,a3,a4⟩:=second_identity m c
  unfold predicted input5 output4 apply5
  dsimp only
  rw [← a1,← a2,← a3,← a4]
  simp only [Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring_nf <;> simp

theorem coordinate_limit {p u : ℕ→ℝ} {c s : ℝ} (h : ∀ i, Tiny (p i))
    (l : Tendsto (fun i=>width (p i)/p i) atTop (𝓝 0))
    (t : ∀ i, |u i-(s+c*p i)| ≤ width (p i)) :
    Tendsto (fun i=>(u i-s)/p i) atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun i=>dist_nonneg) _ l
  intro i
  have q:=(h i).1
  rw [Real.dist_eq,div_sub' q.ne',abs_div,abs_of_pos q,div_le_div_iff_of_pos_right q]
  convert t i using 2;ring

theorem second_limits {p a x y z : ℕ→ℝ} (h : ∀ i, Tiny (p i)) (l : Tendsto p atTop (𝓝 0))
    (o : ∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) :
    Tendsto (fun i=>output4 (p i) (a i) (x i) (y i) (z i)) atTop (𝓝 (ca,cx,cy,cz)) := by
  have b:= (profile_limits (v:=fun i=>triple (a i) (x i) (y i) (z i))
    (fun i=>(h i).1) l (fun i=>(o i).best)).2.2
  have ma:=coordinate_limit (u:=a) (s:=A) (c:=0) h b (fun i=>by simpa using (o i).left)
  have mx:=coordinate_limit (u:=x) (s:=B) (c:=-V) h b
    (fun i=>by simpa [sub_eq_add_neg] using (o i).short)
  have my:=coordinate_limit (u:=y) (s:=B) (c:=0) h b (fun i=>by simpa using (o i).middle)
  have mz:=coordinate_limit (u:=z) (s:=B) (c:=V) h b (fun i=>(o i).long)
  have q : Tendsto (fun i=>input5 (p i) (a i) (x i) (y i) (z i)) atTop (𝓝 (0,0,-V,0,V)) :=
    l.prodMk_nhds (ma.prodMk_nhds (mx.prodMk_nhds (my.prodMk_nhds mz)))
  rw [← predicted_zero]
  exact (predicted_cont.continuousAt.tendsto.comp q).congr'
    (Eventually.of_forall fun i=>predicted_exact (h i) (o i))
#print axioms predicted_exact
#print axioms second_limits
end
end LimitPath
