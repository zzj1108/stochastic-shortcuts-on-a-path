import Mathlib.Analysis.Calculus.ContDiff.Operations
import ThirdMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def lift28 (p : ℝ) (v : Output4) : Input5 :=
  (p,p*v.1,-V+p*v.2.1,p*v.2.2.1,V+p*v.2.2.2)
def map28 (p : ℝ) (v : Output4) : Output4 := predicted (lift28 p v)

theorem fixed28 (hp : Tiny p) (h0 : Canonical p a x y z) :
    map28 p (output4 p a x y z)=output4 p a x y z := by
  have v0:=hp.1
  have e : lift28 p (output4 p a x y z)=input5 p a x y z := by
    simp only [lift28,output4,input5,Prod.mk.injEq]
    refine ⟨trivial,?_,?_,?_,?_⟩ <;> field_simp <;> ring
  rw [map28,e,predicted_exact hp h0]

theorem zero28 (v : Output4) : map28 0 v=(ca,cx,cy,cz) := by
  simpa only [map28,lift28,zero_mul,add_zero] using predicted_zero

theorem diff28 : Differentiable ℝ (fun u : ℝ × Output4 => map28 u.1 u.2) := by
  have g : Differentiable ℝ (apply5 correction) := by
    unfold apply5 correction sysA
    simp only [hA,hX,hY,hZ,qL,qR,sL,sR,mR,mL]
    fun_prop
  have b : Differentiable ℝ (apply5 hY) := by unfold apply5 hY sR sL mR qL qR;fun_prop
  have l : Differentiable ℝ (apply5 hX) := by unfold apply5 hX sL qL qR;fun_prop
  have r : Differentiable ℝ (apply5 hZ) := by unfold apply5 hZ sR mR qR;fun_prop
  have c : Differentiable ℝ predicted := by
    unfold predicted sysB
    fun_prop
  unfold map28 lift28
  fun_prop

theorem jacobian28 (v : Output4) :
    HasFDerivAt (fun w : Output4=>w-map28 0 w) (ContinuousLinearMap.id ℝ Output4) v := by
  simp only [zero28]
  simpa only [sub_zero] using
    (hasFDerivAt_id (𝕜:=ℝ) v).sub (hasFDerivAt_const (𝕜:=ℝ) (ca,cx,cy,cz) v)

#print axioms jacobian28
#print axioms fixed28
#print axioms diff28
end
end LimitPath
