import Spokes23
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

def Better23 (u : Trio) (p : ℝ) : Prop :=
  ∃ v∈box 3, energy v p+p^3/1000≤energy u p

theorem compare23 (hp : 0<p) (hp' : p≤1)
    (s : a≤S u-S v) (t0 : b≤T u-T v) (f : c≤U u-U v)
    (d : p^2/1000≤(1-p)^2*a+p*(1-p)*b+p^2*c) :
    energy v p+p^3/1000≤energy u p := by
  have h:=sub_nonneg.mpr hp'
  linarith only [expansion u p,expansion v p,
    mul_le_mul_of_nonneg_left s (show 0≤p*(1-p)^2 by positivity),
    mul_le_mul_of_nonneg_left t0 (show 0≤p^2*(1-p) by positivity),
    mul_le_mul_of_nonneg_left f (show 0≤p^3 by positivity),
    mul_le_mul_of_nonneg_left d hp.le]

theorem split_budget23 (r : p≤1/2) (ht : t=p/50) :
    p^2/1000≤(1-p)^2*(-3*t^2)+p*(1-p)*(23/100*t-7*t^2)+p^2*(-2*t^2) := by
  rw [ht]
  linarith only [mul_nonneg (sq_nonneg p) (show 0≤1/2-p by linarith),
    mul_nonneg (sq_nonneg p) (sq_nonneg (p-1/4)),sq_nonneg p]

theorem twin_gap23 (e : area base=1/3) (hp : 0<p) (r : p≤1/2) (l : 0≤a)
    (m : a≤x) (n : x≤1) (k : a≤y) (w : y≤1) (h : S (triple a x x y)<62772/10^5) :
    Better23 (triple a x x y) p := by
  obtain ⟨s0,t0,u0⟩:=twin_states23 e l m n k w
  have j : 19526/10^5≤J23 a y := by
    have v : valid (a,y):=⟨l,k,w⟩
    exact (one_num17 e v).trans_eq (single17 e v)
  obtain ⟨sl,sr⟩:=free23 l m n (by linarith only [h,s0,j])
  let t:=p/50
  have z : 0≤t:=by unfold t;positivity
  have d : a≤x-t:=by unfold t;linarith
  have g : x+t≤1:=by unfold t;linarith
  obtain ⟨v,s1,t1,u1⟩:=star_states23 e l d (by linarith) (by linarith : a≤x+t) g k w
  have f:=H_avg23 l d g k w z
  refine ⟨_,v,compare23 hp (by linarith) ?_ ?_ ?_ (split_budget23 r (rfl : t=p/50))⟩
  · linarith only [s0,s1,J_avg23 (t:=t) m n]
  · linarith only [t0,t1,split_pair23 l sl n z,f]
  · linarith only [u0,u1,f,sq_nonneg t]

#print axioms compare23
#print axioms twin_gap23
end
end LimitPath
