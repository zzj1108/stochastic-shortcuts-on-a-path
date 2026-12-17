import Polynomial26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def G26 (t : ℝ) := W/4*(1-t)^2
def H26 (t : ℝ) := V^2*(1-t)*(τ+(23-5*τ)*(1+t)/28)
def D26 (t : ℝ) := V^2*(1-t)*((2+23*τ)/14+(18-3*τ)*t/28)
def low26 (t : ℝ) := first24 V (V*t)
def mid26 (t : ℝ) := second24 V (V*t)

theorem c3a26 (t : ℝ) : cubic26 (low26 t) (mid26 t) V= -W+G26 t := by
  unfold cubic26 L25 K25 low26 mid26 first24 second24 G26
  rw [constant_W]
  ring
theorem c3b26 (t : ℝ) : cubic26 (-V) (-mid26 t) (-low26 t)= -W+G26 t := by
  unfold cubic26 L25 K25 low26 mid26 first24 second24 G26
  rw [constant_W]
  ring
theorem c4b26 (t : ℝ) : quart26 (-V) (-mid26 t) (-low26 t)=3*V^2-H26 t := by
  unfold quart26 low26 mid26 first24 second24 H26 L25 D25 K25 I26 aa bb V
  ring
theorem c4a26 (t : ℝ) : quart26 (low26 t) (mid26 t) V=3*V^2-H26 t+D26 t := by
  unfold quart26 low26 mid26 first24 second24 H26 D26 L25 D25 K25 I26 aa bb V
  ring

theorem signs26 (l : 0≤t) (m : t≤1) :
    V^2*(1-t)≤H26 t ∧ V^2*(1-t)≤D26 t := by
  have a0:=tau_bounds
  have b0:=mul_nonneg (sq_nonneg V) (sub_nonneg.mpr m)
  unfold H26 D26
  constructor
  · apply le_mul_of_one_le_right b0
    linarith only [a0,mul_nonneg (show 0≤23-5*τ by linarith) l]
  · apply le_mul_of_one_le_right b0
    linarith only [a0,mul_nonneg (show 0≤18-3*τ by linarith) l]

theorem active26 (hp : 0≤p) (l : 0≤t) (m : t≤1) :
    0≤V*t*p ∧ V*t*p≤V*p ∧
    Center26 (V*p) (V*t*p) (p*low26 t) (p*mid26 t) (p*V) ∧
    Center26 (V*p) (V*t*p) (p*(-V)) (p*(-mid26 t)) (p*(-low26 t)) := by
  have z:=param.2.2.2.2.1
  refine ⟨by positivity,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right z.le m) hp,
    Or.inl ⟨?_,?_,?_⟩, Or.inr ⟨?_,?_,?_⟩⟩ <;>
    (try simp only [low26,mid26,first24,second24]) <;> ring

#print axioms c4a26
#print axioms c4b26
#print axioms signs26
end
end LimitPath
