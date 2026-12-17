import Sandwich26
import Remainder26
import Constants26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def model26 (p t : ℝ) := refCost p+p^3*(-W+G26 t)+p^4*(3*V^2-H26 t)

theorem estimates26 (hp : SmallP p) (l : 0≤t) (m : t≤1) :
    |energy (trialA26 (V*p) (V*t*p)) p-model26 p t-p^4*D26 t|≤32*p^5 ∧
    |energy (trialB26 (V*p) (V*t*p)) p-model26 p t|≤32*p^5 := by
  obtain ⟨z0,g,ca,cb⟩:=active26 hp.1.le l m
  have v:=param.2.2.2.2
  have b:=mul_le_of_le_one_right v.1.le m
  have e:=mul_nonneg v.1.le l
  have f : |low26 t|≤1:=by rw [low26,first24,abs_le];constructor <;>linarith
  have j0 : |mid26 t|≤1:=by rw [mid26,second24,abs_le];constructor <;>linarith
  have k0 : |V|≤1:=by rw [abs_of_pos v.1];exact v.2
  have a0:=poly26 hp z0 g ca
  have b0:=poly26 hp z0 g cb
  have c1 : trialA26 (V*p) (V*t*p)=star26 (p*low26 t) (p*mid26 t) (p*V) := by
    rw [trialA26,show p*low26 t=first24 (V*p) (V*t*p) by unfold low26 first24;ring,
      show p*mid26 t=second24 (V*p) (V*t*p) by unfold mid26 second24;ring,mul_comm p V]
  have c2 : trialB26 (V*p) (V*t*p)=star26 (p*(-V)) (p*(-mid26 t)) (p*(-low26 t)) := by
    rw [trialB26,show p*(-low26 t)= -first24 (V*p) (V*t*p) by unfold low26 first24;ring,
      show p*(-mid26 t)= -second24 (V*p) (V*t*p) by unfold mid26 second24;ring,mul_neg,mul_comm p V]
  rw [c1,c2,a0,b0,c3a26,c3b26,c4a26,c4b26,model26]
  have u0:=abs_le.mp (rest_bound26 hp f j0 k0)
  have u1:=abs_le.mp (rest_bound26 (x:=-V) (y:=-mid26 t) (z:=-low26 t) hp
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]))
  have q:=pow_nonneg hp.1.le 5
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [mul_le_mul_of_nonneg_left u0.1 q,mul_le_mul_of_nonneg_left u0.2 q,
      mul_le_mul_of_nonneg_left u1.1 q,mul_le_mul_of_nonneg_left u1.2 q]

theorem model_bound26 (hp : SmallP p) (l : 0≤t) (m : t≤1) :
    |proxy26 p (V*t*p)-model26 p t|≤32*p^5 := by
  have j0:=estimates26 hp l m
  have e:=mul_nonneg (pow_nonneg hp.1.le 4)
    ((mul_nonneg (sq_nonneg V) (sub_nonneg.mpr m)).trans (signs26 l m).2)
  rw [proxy26,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_min_iff]
    constructor <;> linarith only [e,abs_le.mp j0.1,abs_le.mp j0.2]
  · exact (sub_le_sub (min_le_right _ _) (le_refl _)).trans (abs_le.mp j0.2).2

theorem correction26 (hp : Tiny p) (l : 0≤t) (m : t≤1) :
    |capValue24 p (V*t*p)-bestValue24 p-G26 t*p^3+H26 t*p^4|≤501760064*p^5 := by
  obtain ⟨z0,g,_⟩:=active26 hp.1.le l m
  have b:=proxy_bound26 hp z0 g
  have a:=free_bound26 hp
  have h0:=abs_le.mp (model_bound26 hp.small l m)
  have h1:=abs_le.mp (model_bound26 hp.small (t:=1) zero_le_one le_rfl)
  simp only [mul_one,model26,show G26 1=0 by simp [G26],show H26 1=0 by simp [H26]] at h1
  unfold model26 at h0
  rw [abs_le]
  constructor <;> linarith only [a,b,h0,h1]

#print axioms estimates26
#print axioms correction26
end
end LimitPath
