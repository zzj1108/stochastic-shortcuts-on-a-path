import Resolution26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology

theorem turnOr26 (p r : ℝ) (u : Trio) :
    ∃ v, (v=u ∨ v=flipped u) ∧ NearLeft v ∧ energy v p=energy u p ∧ loss26 v p r=loss26 u p r ∧
      fees v=fees u ∧ spanV v=spanV u ∧
      |midV v 0+midV v 1+midV v 2|=|midV u 0+midV u 1+midV u 2| := by
  rcases orient u with l|l
  · exact ⟨u,Or.inl rfl,l,rfl,rfl,rfl,rfl,rfl⟩
  have f : spanV (flipped u)=spanV u:=by
    funext i
    simp only [spanV,dt,flipped,flipEdge];ring
  have m (i : Fin 3) : midV (flipped u) i= -midV u i:=by
    simp only [midV,dz,flipped,flipEdge];ring
  refine ⟨flipped u,Or.inr rfl,l,flip_energy _ _,?_,flip_fees _,f,?_⟩
  · rw [loss26,loss26,decompose,decompose,flip_fees,f]
    have e : err (V*p) (midV (flipped u))=err (V*p) (midV u) := by
      simp only [err,axis,m,neg_sub_neg,neg_sq]
      rw [abs_sub_comm (midV u 1) (midV u 0),abs_sub_comm (midV u 2) (midV u 0),
        abs_sub_comm (midV u 2) (midV u 1)]
    rw [e]
  · rw [m,m,m,←neg_add,←neg_add,abs_neg]


theorem selected26 (hp : Tiny p) (l : 0≤t) (mt : t≤1) (e0 : 501760064*p<V^2*(1-t))
    (o : BestCap24 u p (V*t*p)) :
    ∃ w v, (w=u ∨ w=flipped u) ∧ Acts25 (trialB26 (V*p) (V*t*p)) v ∧
      Steps v w (358400*p^2) := by
  let r:=V*t*p
  obtain ⟨z0,g,_,_⟩:=active26 hp.1.le l mt
  have b0:=(compare26 hp z0 g (Or.inl o)).1
  obtain ⟨d,hd,ds,e,k0,f0,f1⟩:=scale26 hp z0 g (Or.inl o)
  obtain ⟨w0,eq0,j0,m0,n0,l0,h0,s0⟩:=turnOr26 p r u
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

  have g0 : d≤89600*p^2:=by
    by_contra! a0
    have f : 0<d:=lt_of_le_of_lt (by positivity) a0
    linarith only [q0,b0,mul_lt_mul_of_pos_left a0 (mul_pos hp.1 f)]
  refine ⟨w0,v,eq0,?_,fun n=>(s n).trans (by linarith only [g0])⟩
  rcases c0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have da : energy (trialA26 (V*p) r) p=energy v p:=
      same25 (Or.inl ⟨i,j,k,ord,m⟩) p
    have db : energy u p≤energy (trialB26 (V*p) r) p:=b0.trans (min_le_right _ _)
    have a0:=estimates26 hp.small l mt
    have j1:=mul_lt_mul_of_pos_right (e0.trans_le (signs26 l mt).2) (pow_pos hp.1 4)
    have f:=mul_nonneg hp.1.le (sq_nonneg (d-44800*p^2))
    dsimp only [r] at da db
    exfalso
    linarith only [da,db,j1,t0,e,f,abs_le.mp a0.1,abs_le.mp a0.2]
  · exact ⟨i,j,k,ord,m⟩

#print axioms selected26
end
end LimitPath
