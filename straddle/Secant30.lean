import Rows30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z b l m n ε : ℝ} {u v : Output4}

def free30 (p : ℝ) (u : Output4) : Output4 :=
  (u.1-ga p u.1 u.2.1 u.2.2.1 u.2.2.2/5,
   u.2.1-4*gx p u.1 u.2.1 u.2.2.1 u.2.2.2/7,
   u.2.2.1-2*gy p u.1 u.2.1 u.2.2.1 u.2.2.2/5,
   u.2.2.2-2*gz p u.1 u.2.1 u.2.2.1 u.2.2.2/5)

theorem fixed30 (hp : Range30 p) : free30 p (site30 p)=site30 p := by
  obtain ⟨ha,hx,hy,hz⟩:=critical30 hp
  unfold hub30 low30 mid30 high30 at *
  simp only [free30,ha,hx,hy,hz,mul_zero,zero_div,sub_zero]

theorem free_lip30 (hp : Range30 p) (hu : Block30 u) (hv : Block30 v) :
    dist30 (free30 p u) (free30 p v) ≤ 3/4*dist30 u v := by
  rcases u with ⟨a,x,y,z⟩
  rcases v with ⟨b,l,m,n⟩
  change Cell30 a x y z at hu
  change Cell30 b l m n at hv
  have r:=coef30 hp (middle30 hu hv)
  obtain ⟨ha,hx,hy,hz⟩:=near30.mp (le_refl (dist30 (a,x,y,z) (b,l,m,n)))
  rw [near30]
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ (stepA30 hp r ha hx hy hz)
    apply le_of_eq
    congr 1
    simp only [free30,ga,gl,gr,aa30,ax30,ay30,az30]
    ring
  · apply le_trans _ (stepX30 hp r ha hx hy hz)
    apply le_of_eq
    congr 1
    simp only [free30,gx,gl,gr,xx30,ax30,xy30,xz30]
    ring
  · apply le_trans _ (stepY30 hp r ha hx hy hz)
    apply le_of_eq
    congr 1
    simp only [free30,gy,gl,gr,yy30,ay30,xy30,yz30]
    ring
  · apply le_trans _ (stepZ30 hp r ha hx hy hz)
    apply le_of_eq
    congr 1
    simp only [free30,gz,gl,gr,zz30,az30,xz30,yz30]
    ring

#print axioms free_lip30
#print axioms fixed30
end
end LimitPath
