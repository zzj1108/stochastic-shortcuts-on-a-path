import Shape17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
def cross17 (L i j s : ℝ) := base17 L+2*(1-L-s)*i^2+
  (1+3*L+s)*j^2/4+s*(L^2+(6-5*s)*L+11*s^2-7*s+1)/16
def nest17 (L i j s : ℝ) := base17 L+2*(1-L)*i^2+
  (1+3*L)*j^2/4+j*s*(5*L-1)/4+s*(16*L*(1-L)+(1-13*L)*s)/16

theorem cross_bound17 {L s : ℝ} (i j : ℝ) (h : 0≤L) (k : 0≤s)
    (w : L+3*s≤1) : low17 ≤ cross17 L i j s := by
  have r : L≤1:=by linarith
  have f:=curve17 r
  have g : -1/8 ≤ 11*s^2-7*s+1:=by nlinarith [sq_nonneg (22*s-7)]
  have u : 0≤2*(1-L-s)*i^2:=by
    have : 0≤1-L-s:=by linarith
    positivity
  have v : 0≤(1+3*L+s)*j^2/4:=by positivity
  have t : 0≤(6-5*s)*L:=mul_nonneg (by linarith) h
  unfold cross17
  by_cases d : 1/10≤L
  · have q : 0≤s*(L^2+(6-5*s)*L+11*s^2-7*s+1)/16:=by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg k
      linarith only [sq_nonneg L,g,d,mul_nonneg (show 0≤6-5*s-4 by linarith) h]
    linarith only [u,v,q,f,sq_nonneg (L-alpha17)]
  · have q : -s/128≤s*(L^2+(6-5*s)*L+11*s^2-7*s+1)/16:=by
      have q : -1/8≤L^2+(6-5*s)*L+11*s^2-7*s+1:=by linarith only [sq_nonneg L,g,t]
      linarith only [mul_le_mul_of_nonneg_left q k]
    have z : 1/25≤(L-alpha17)^2:=by
      have r : 1/5≤alpha17-L:=by linarith [root17.2.1]
      nlinarith [sq_nonneg (alpha17-L-1/5)]
    linarith only [z,w,h,u,v,q,f]

theorem nest_bound17 {L s : ℝ} (i j : ℝ) (h : 0≤L) (k : 0≤s)
    (w : L+s≤1) : low17 ≤ nest17 L i j s := by
  have r : L≤1:=by linarith
  have f : low17≤base17 L:=(le_add_of_nonneg_right (by positivity)).trans (curve17 r)
  have q : 0≤(1+3*L)*(1-L)-4*L*s:=by
    linarith only [sq_nonneg (1-L),mul_nonneg h (show 0≤1-L-s by linarith)]
  have id : 16*(1+3*L)*(nest17 L i j s-base17 L)=
      32*(1+3*L)*(1-L)*i^2 + (2*(1+3*L)*j+(5*L-1)*s)^2+
      16*L*s*((1+3*L)*(1-L)-4*L*s):=by unfold nest17;ring
  have g : 0≤1-L:=by linarith
  apply f.trans
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0<16*(1+3*L) by positivity)
  rw [id]
  positivity

#print axioms cross_bound17
#print axioms nest_bound17
end
end LimitPath
