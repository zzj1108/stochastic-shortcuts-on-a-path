import Proximity26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def proxy26 (p r : ℝ) :=
  min (energy (trialA26 (V*p) r) p) (energy (trialB26 (V*p) r) p)

theorem compare26 (hp : Tiny p) (z0 : 0≤r) (g : r≤V*p) (o : Opt26 u p r) :
    energy u p≤proxy26 p r ∧ proxy26 p r≤energy u p+501760000*p^5 ∧
    loss26 u p r≤2007040000*p^5 := by
  have le0 : ∀ v∈Cap24 r,energy u p≤energy v p:=by
    rcases o with o|⟨_,o⟩
    · exact o.2
    · exact fun v h0=>o.2 v h0.1
  have b0 : energy u p≤proxy26 p r:=
    le_min (le0 _ (feasible26 hp.small z0 g (Or.inl ⟨rfl,rfl,rfl⟩)))
      (le0 _ (feasible26 hp.small z0 g (Or.inr ⟨rfl,rfl,rfl⟩)))
  obtain ⟨d,hd,ds,e,k0,f0,f1⟩:=scale26 hp z0 g o
  obtain ⟨w0,j0,m0,n0,l0,h0,s0⟩:=turn26 p r u
  rw [←h0] at f0
  rw [←s0] at f1
  rw [←l0] at k0
  obtain ⟨v,i,j,k,x,y,z,ord,c0,m,s⟩:=near26 f0 j0 f1 k0
  obtain ⟨vr,vc,ve⟩:=close26 hp.small z0 g c0 ord m
  have wc : CloseTo w0 p := by
    apply close_mem hp.small
    intro i
    have t:=delta_tri (w0 i) (v i) anchor
    rw [delta_sym (w0 i) (v i)] at t
    change radius (w0 i)≤delta (v i) (w0 i)+radius (v i) at t
    linarith only [t,vr i,s i,ds,hp.1]
  have b1 : proxy26 p r≤energy v p := by
    rw [←same25 (v:=star26 x y z) (Or.inl ⟨i,j,k,ord,m⟩)]
    rcases c0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact min_le_left _ _
    · exact min_le_right _ _
  have t0:=energy_slide hp.small vc wc s
  rw [m0] at t0
  rw [←n0,loss26,←ve] at e
  unfold excess at e
  have q0 : proxy26 p r-energy u p≤22400*p^3*d-p*d^2/4:=by linarith only [b1,t0,e]
  refine ⟨b0,?_,?_⟩
  · linarith only [q0,mul_nonneg hp.1.le (sq_nonneg (d-44800*p^2))]
  · have f : p*d^2≤8028160000*p^5:=by
      linarith only [q0,b0,mul_nonneg hp.1.le (sq_nonneg (d-89600*p^2))]
    rw [←n0,loss26,←ve]
    unfold excess
    linarith only [f,e]

theorem proxy_bound26 (hp : Tiny p) (z0 : 0≤r) (g : r≤V*p) :
    0≤proxy26 p r-capValue24 p r ∧ proxy26 p r-capValue24 p r≤501760000*p^5 := by
  obtain ⟨u,o⟩:=cap_exists24 p z0
  rw [cap_val24 o]
  obtain ⟨f,h0,_⟩:=compare26 hp z0 g (Or.inl o)
  exact ⟨sub_nonneg.mpr f,by linarith only [h0]⟩

theorem free_bound26 (hp : Tiny p) :
    0≤proxy26 p (V*p)-bestValue24 p ∧ proxy26 p (V*p)-bestValue24 p≤501760000*p^5 := by
  obtain ⟨u,o⟩:=best_exists 3 p
  rw [best_val24 o]
  obtain ⟨f,h0,_⟩:=compare26 hp (mul_nonneg param.2.2.2.2.1.le hp.1.le) le_rfl (Or.inr ⟨rfl,o⟩)
  exact ⟨sub_nonneg.mpr f,by linarith only [h0]⟩

#print axioms free_bound26
#print axioms compare26
#print axioms proxy_bound26
end
end LimitPath
