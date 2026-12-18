import Local33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p : Rate} {X : Site}
def left (v : Table) (q : ℝ) := (1-q)*(v.a-v.c)+q*(v.ab-v.bc)
def right (v : Table) (p : ℝ) := (1-p)*(v.c-v.b)+p*(v.ac-v.ab)

theorem reference :
    3/10000 ≤ left (data (wire refSite)) (1/4) ∧
    3/10000 ≤ right (data (wire refSite)) (1/4) := by
  change 3/10000 ≤ left (data (braid ax16 bx16 cx16 dx16)) (1/4) ∧
      3/10000 ≤ right (data (braid ax16 bx16 cx16 dx16)) (1/4)
  rw [w_formula (order16 center16)]
  norm_num [left,right,ax16,bx16,cx16,dx16,part,gain,tollIn]

theorem pos_swap {a b c d i j k l s : ℝ} (f : |s-1/4|≤eps)
    (h : 3/10000 ≤ (1-1/4)*(i-j)+1/4*(k-l))
    (u : InUnit i) (v : InUnit j) (w : InUnit k) (r : InUnit l)
    (x : |a-i|≤6*(1/10^6)) (y : |b-j|≤6*(1/10^6))
    (z : |c-k|≤6*(1/10^6)) (t : |d-l|≤6*(1/10^6)) :
    1/4000 ≤ (1-s)*(a-b)+s*(c-d) := by
  have pr : InUnit s:=by unfold eps at f; rw [abs_le] at f;exact ⟨by linarith,by linarith⟩
  have a₁:=avg_move (x:=a-b) (y:=c-d) (m:=12/10^6) (d:=1) pr f
    (show |i-j|≤1 by unfold InUnit at u v;rw [abs_le];constructor <;> linarith)
    (show |k-l|≤1 by unfold InUnit at w r;rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith only [abs_le.mp x, abs_le.mp y])
    (by rw [abs_le];constructor <;> linarith only [abs_le.mp z, abs_le.mp t])
  unfold avg eps at a₁
  linarith only [h,(abs_le.mp a₁).1]

theorem assignment_gaps (r : Tight X) (hp : Local p) :
    1/4000 ≤ left (data (wire X)) (p 1) ∧ 1/4000 ≤ right (data (wire X)) (p 0) := by
  obtain ⟨a,b,c,d,e,f,_⟩:=data_close (Within.wires r)
  obtain ⟨i,j,k,l,m,n,_⟩:=bounded straight_area (wire refSite)
  exact ⟨pos_swap (hp 1) reference.1 i k l n a c d f,pos_swap (hp 0) reference.2 k j m l c b e d⟩

theorem swap02 (u : Trio) (p : Rate) :
    cost u p-cost u (p ∘ Equiv.swap 0 2)=(p 0-p 2)*left (data u) (p 1) := by
  have q : Equiv.swap (0:Fin 3) 2 1=1:=by decide
  simp only [cost,expected,bill,left,Function.comp_apply,q,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring
theorem swap21 (u : Trio) (p : Rate) :
    cost u p-cost u (p ∘ Equiv.swap 2 1)=(p 2-p 1)*right (data u) (p 0) := by
  have q : Equiv.swap (2:Fin 3) 1 0=0:=by decide
  simp only [cost,expected,bill,right,Function.comp_apply,q,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

theorem Win.compare_swap {u : Trio} (w : Win u p) (σ : Label18) : cost u p ≤ cost u (p ∘ σ) := by
  have a:=w.perm σ
  have f:=a.2 u w.1
  rwa [perm_cost] at f

theorem assigned (hp : Local p) (r : Tight X) (w : Win (wire X) p) : Sorted p := by
  obtain ⟨a,b⟩:=assignment_gaps r hp
  constructor
  · have k:=sub_nonpos.mpr (w.compare_swap (Equiv.swap 0 2))
    rw [swap02] at k
    by_contra! h
    exact (not_lt.mpr k) (mul_pos (sub_pos.mpr h) (by linarith only [a]))
  · have k:=sub_nonpos.mpr (w.compare_swap (Equiv.swap 2 1))
    rw [swap21] at k
    by_contra! h
    exact (not_lt.mpr k) (mul_pos (sub_pos.mpr h) (by linarith only [b]))

#print axioms assigned
#print axioms assignment_gaps
end Split33
end
end LimitPath
