import Forced
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p q a x y z : ℝ} {u : Trio}

def Positioned (p a x y z : ℝ) := Interior a x y z ∧ Best (triple a x y z) p ∧
    sector a x y z ∧ 3/4<x ∧ z<4/5

theorem normalize_narrow (hp : Narrow p) (o : Best u p) (n : NearLeft u) :
    ∃ a x y z i j k,Order3 i j k ∧ Matching (triple a x y z) u i j k ∧ Positioned p a x y z := by
  have t:=left_forced hp o n
  have h:=hp.1
  have m:=hp.2
  have l : 1/3≤V := by unfold V;linarith [tau_bounds]
  obtain ⟨i,j,k,w,_,_,f,g,d⟩:=err_fit _ (by positivity) (strong_errors hp o n).1
  have e : (u i).2<(u j).2 ∧ (u j).2<(u k).2 := by
    simp only [spanV,dt,t,abs_le] at f g d
    constructor <;> linarith only [f,g,d,h,mul_le_mul_of_nonneg_right l h.le]
  have s : Matching (triple (u 0).1 (u i).2 (u j).2 (u k).2) u i j k :=
    ⟨Prod.ext (t i).symm rfl,Prod.ext (t j).symm rfl,Prod.ext (t k).symm rfl⟩
  have b:=abs_le.mp (rad_end ((hp.loc o).2 0)).1
  have c:=abs_le.mp (rad_end ((hp.loc o).2 i)).2
  have v:=abs_le.mp (rad_end ((hp.loc o).2 k)).2
  have r : 201/1000≤A:=by unfold A τ;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have u0:=basic
  have a1 : 1/5≤(u 0).1:=by linarith
  have a2 : (u 0).1≤1/4:=by linarith
  have x1 : 3/4<(u i).2:=by linarith
  have z1 : (u k).2<4/5:=by linarith
  have inside : Interior (u 0).1 (u i).2 (u j).2 (u k).2 :=
    ⟨by linarith,by linarith,e.1,e.2,by linarith⟩
  exact ⟨_,_,_,_,i,j,k,w,s,inside,matched_best o w s (triple_mem inside),
    ⟨a1,a2,x1.le,e.1.le,e.2.le,z1.le⟩,x1,z1⟩

theorem locate (hp : Narrow p) (o : Best u p) :
    ∃ a x y z, Represents u a x y z ∧ Positioned p a x y z := by
  rcases orient u with f|f
  · obtain ⟨a,x,y,z,i,j,k,w,s,t⟩:=normalize_narrow hp o f
    exact ⟨a,x,y,z,⟨i,j,k,w,Or.inl s⟩,t⟩
  · obtain ⟨a,x,y,z,i,j,k,w,s,t⟩:=normalize_narrow hp (flip_best o) f
    exact ⟨a,x,y,z,⟨i,j,k,w,Or.inr s⟩,t⟩

theorem orbit_low (hp : Narrow p) : ∃ a x y z, Positioned p a x y z ∧
    ∀ u : Trio, u∈box 3 → (Best u p ↔ Represents u a x y z) := by
  obtain ⟨w,o⟩:=best_exists 3 p
  obtain ⟨a,x,y,z,_,c⟩:=locate hp o
  refine ⟨a,x,y,z,c,?_⟩
  intro u h
  constructor
  · intro f
    obtain ⟨b,l,m,n,r,k⟩:=locate hp f
    obtain ⟨rfl,rfl,rfl,rfl⟩:=unique_critical hp.small c.2.2.1 k.2.2.1
      (stationary hp.1 c.1 c.2.1) (stationary hp.1 k.1 k.2.1)
    exact r
  · intro r
    exact ⟨h,fun v hv=>by rw [← r.energy_eq];exact c.2.1.2 v hv⟩
#print axioms locate
#print axioms orbit_low
end
end LimitPath
