import Metric30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

set_option linter.unusedVariables false in
section
def aa30 (p a x y z : ℝ) : ℝ := (1+(1-p)+(1-p)^2)*(2-4*a)
def xx30 (p a x y z : ℝ) : ℝ := (1-p)^2*(4*x-2)
def yy30 (p a x y z : ℝ) : ℝ := (1-p)*(4*y-2)
def zz30 (p a x y z : ℝ) : ℝ := 4*z-2
def ax30 (p a x y z : ℝ) : ℝ := 1-3*(x-a)/2
def ay30 (p a x y z : ℝ) : ℝ := (1-p)*(1-3*(y-a)/2)
def az30 (p a x y z : ℝ) : ℝ := (1-p)^2*(1-3*(z-a)/2)
def xy30 (p a x y z : ℝ) : ℝ := p*(1-3*(y-x)/2)
def xz30 (p a x y z : ℝ) : ℝ := p*(1-p)*(1-3*(z-x)/2)
def yz30 (p a x y z : ℝ) : ℝ := p*(1-3*(z-y)/2)
end

def Weights30 (p A B M N C E F I J K : ℝ) : Prop :=
  5/2≤A ∧
  A≤96/25 ∧
  B+C/2≥47/100 ∧
  B+11*p/5≤32/25 ∧
  78/100≤M ∧
  M≤32/25 ∧
  29/25≤N ∧
  N≤43/25 ∧
  0≤C ∧
  C≤38/100 ∧
  0≤E ∧
  E≤20/100 ∧
  -1/8≤F ∧
  |F|≤16/100 ∧
  0≤I ∧
  I≤11*p/10 ∧
  0≤J ∧
  J≤11*p/10 ∧
  0≤K ∧
  K≤11*p/10

theorem coef30 (hp : Range30 p) (h : Cell30 a x y z) :
    Weights30 p (aa30 p a x y z) (xx30 p a x y z) (yy30 p a x y z) (zz30 p a x y z) (ax30 p a x y z) (ay30 p a x y z) (az30 p a x y z) (xy30 p a x y z) (xz30 p a x y z) (yz30 p a x y z) := by
  obtain ⟨a0,a1,x0,x1,y0,y1,z0,z1⟩:=h
  obtain ⟨v,w⟩:=hp
  have q : 3/4≤1-p := by linarith
  have t : 1-p≤1 := by linarith
  have j : 9/16≤(1-p)^2 := by nlinarith [sq_nonneg (p-1/4)]
  have k : (1-p)^2 ≤ 1-7*p/4 := by nlinarith
  have zq : 0≤1-p:=by linarith
  have q2:=sq_nonneg (1-p)
  have upper {m n : ℝ} (i : 0≤m) (h : m≤1) (s : n≤11/10) : p*m*n≤11*p/10 := by
    linarith only [mul_le_mul_of_nonneg_left s (mul_nonneg v.le i),
      mul_le_mul_of_nonneg_left h v.le]
  unfold Weights30 aa30 xx30 yy30 zz30 ax30 ay30 az30 xy30 xz30 yz30
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith [mul_nonneg (show 0≤1+(1-p)+(1-p)^2-37/16 by linarith)
      (show 0≤2-4*a by linarith)]
  · linarith [mul_nonneg (show 0≤3-(1+(1-p)+(1-p)^2) by linarith)
      (show 0≤2-4*a by linarith)]
  · linarith [mul_le_mul_of_nonneg_right j (show 0≤4*x-2 by linarith)]
  · linarith [mul_le_mul_of_nonneg_left (show 4*x-2≤32/25 by linarith) q2]
  · linarith [mul_le_mul_of_nonneg_right q (show 0≤4*y-2 by linarith)]
  · linarith [mul_le_mul_of_nonneg_right t (show 0≤4*y-2 by linarith)]
  · linarith
  · linarith
  · linarith
  · linarith
  · exact mul_nonneg zq (by linarith)
  · linarith [mul_le_mul_of_nonneg_left (show 1-3*(y-a)/2≤1/5 by linarith) zq]
  · linarith [mul_le_mul_of_nonneg_left (show -1/8≤1-3*(z-a)/2 by linarith) q2]
  · rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left (show -1/8≤1-3*(z-a)/2 by linarith) q2,
      mul_le_mul_of_nonneg_left (show 1-3*(z-a)/2≤16/100 by linarith) q2]
  · exact mul_nonneg v.le (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left (show 1-3*(y-x)/2≤11/10 by linarith) v.le]
  · exact mul_nonneg (mul_nonneg v.le zq) (by linarith)
  · exact upper zq t (by linarith)
  · exact mul_nonneg v.le (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left (show 1-3*(z-y)/2≤11/10 by linarith) v.le]

#print axioms coef30
end
end LimitPath
