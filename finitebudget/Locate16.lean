import Taylor16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def ax16 : ℝ:=174770954648/10^12
def bx16 : ℝ:=281288827615/10^12
def cx16 : ℝ:=681191163258/10^12
def dx16 : ℝ:=832688881121/10^12
def Locate16 (a b c d : ℝ) := |a-ax16|<4/10^12 ∧ |b-bx16|<4/10^12 ∧
  |c-cx16|<4/10^12 ∧ |d-dx16|<4/10^12

theorem center16 : region16 ax16 bx16 cx16 dx16 := by
  norm_num [region16,around16,ax16,bx16,cx16,dx16,abs_le]

theorem tangent16 (i j k l : ℝ) :
    -(1/10^24)-norm16 i j k l/12 ≤ linear16 ax16 bx16 cx16 dx16 i j k l := by
  have h (t g : ℝ) : 0≤(t+6*g)^2:=sq_nonneg _
  unfold norm16 linear16 ax16 bx16 cx16 dx16
  linarith only [h i (-8720236034817/(64*10^24)),h j (1981549439031/(64*10^24)),
    h k (7509226834209/(64*10^24)),h l (12444312272121/(64*10^24))]

theorem norm_nn16 (i j k l : ℝ) : 0≤norm16 i j k l:=by unfold norm16;positivity
theorem locate16 (o : region16 a b c d)
    (h : quart16 a b c d≤quart16 ax16 bx16 cx16 dx16) : Locate16 a b c d := by
  have e:=strong16 center16 o
  have t:=tangent16 (a-ax16) (b-bx16) (c-cx16) (d-dx16)
  have v : norm16 (a-ax16) (b-bx16) (c-cx16) (d-dx16)≤12/10^24:=by linarith only [e,h,t]
  have g (x : ℝ) (j : x^2≤12/10^24) : |x|<4/10^12 := by
    by_contra! m
    nlinarith only [sq_abs x,j,pow_le_pow_left₀ (by norm_num) m 2]
  unfold norm16 at v
  unfold Locate16
  refine ⟨g _ ?_,g _ ?_,g _ ?_,g _ ?_⟩ <;>
    linarith only [v,sq_nonneg (a-ax16),sq_nonneg (b-bx16),sq_nonneg (c-cx16),sq_nonneg (d-dx16)]

theorem margin16 (o : Locate16 a b c d) :
    |a-174771/1000000|<1/1000000 ∧ |b-281289/1000000|<1/1000000 ∧
    |c-681191/1000000|<1/1000000 ∧ |d-832689/1000000|<1/1000000 := by
  simp only [Locate16,ax16,bx16,cx16,dx16,abs_lt] at *
  repeat' first | constructor | linarith
#print axioms locate16
end
end LimitPath
