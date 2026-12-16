import Energy16
import Fold16
set_option autoImplicit false
set_option maxHeartbeats 36000000
namespace LimitPath
noncomputable section
variable {a b c d i j k l : ℝ}

def norm16 (i j k l : ℝ) := i^2+j^2+k^2+l^2

def linear16 (a b c d i j k l : ℝ) :=
  (-501*a^2 + 90*a*b - 216*a*c - 72*a*d + 828*a - 45*b^2 - 18*b*c - 54*b*d + 60*b + 126*c^2 - 18*c*d - 144*c + 108*d^2 - 144*d)/192*i+
  (45*a^2 - 90*a*b - 18*a*c - 54*a*d + 60*a - 54*b^2 - 36*b*c - 198*b*d + 384*b + 18*c^2 + 18*c*d - 48*c + 81*d^2 - 108*d)/192*j+
  (-108*a^2 - 18*a*b + 252*a*c - 18*a*d - 144*a - 18*b^2 + 36*b*c + 18*b*d - 48*b + 135*c^2 - 126*c*d + 60*c + 63*d^2 - 84*d)/192*k+
  (-36*a^2 - 54*a*b - 18*a*c + 216*a*d - 144*a - 99*b^2 + 18*b*c + 162*b*d - 108*b - 63*c^2 + 126*c*d - 84*c + 420*d^2 - 336*d)/192*l

def form16 (a b c d i j k l : ℝ) :=
  (-1002*a + 90*b - 216*c - 72*d + 828)/192*i^2+
  (-90*a - 108*b - 36*c - 198*d + 384)/192*j^2+
  (252*a + 36*b + 270*c - 126*d + 60)/192*k^2+
  (216*a + 162*b + 126*c + 840*d - 336)/192*l^2+
  2*(90*a - 90*b - 18*c - 54*d + 60)/192*i*j+
  2*(-216*a - 18*b + 252*c - 18*d - 144)/192*i*k+
  2*(-72*a - 54*b - 18*c + 216*d - 144)/192*i*l+
  2*(-18*a - 36*b + 36*c + 18*d - 48)/192*j*k+
  2*(-54*a - 198*b + 18*c + 162*d - 108)/192*j*l+
  2*(-18*a + 18*b - 126*c + 126*d - 84)/192*k*l

theorem pos16 (o : region16 a b c d) (i j k l : ℝ) :
    norm16 i j k l/3 ≤ form16 a b c d i j k l := by
  simp only [region16,around16,abs_le] at o
  have w00:=mul_nonneg (show (0:ℝ)≤(-600*a - 36*b + 36*d + 268)/96 by linarith) (sq_nonneg (i))
  have w01:=mul_nonneg (show (0:ℝ)≤(-45*a + 45*b + 9*c + 27*d - 30)/96 by linarith) (sq_nonneg (i-j))
  have w02:=mul_nonneg (show (0:ℝ)≤(108*a + 9*b - 126*c + 9*d + 72)/96 by linarith) (sq_nonneg (i-k))
  have w03:=mul_nonneg (show (0:ℝ)≤(36*a + 27*b + 9*c - 108*d + 72)/96 by linarith) (sq_nonneg (i-l))
  have w11:=mul_nonneg (show (0:ℝ)≤(-36*a - 216*b - 36*d + 112)/96 by linarith) (sq_nonneg (j))
  have w12:=mul_nonneg (show (0:ℝ)≤(9*a + 18*b - 18*c - 9*d + 24)/96 by linarith) (sq_nonneg (j-k))
  have w13:=mul_nonneg (show (0:ℝ)≤(27*a + 99*b - 9*c - 81*d + 54)/96 by linarith) (sq_nonneg (j-l))
  have w22:=mul_nonneg (show (0:ℝ)≤(216*c - 140)/96 by linarith) (sq_nonneg (k))
  have w23:=mul_nonneg (show (0:ℝ)≤(9*a - 9*b + 63*c - 63*d + 42)/96 by linarith) (sq_nonneg (k-l))
  have w33:=mul_nonneg (show (0:ℝ)≤(36*a - 36*b + 672*d - 368)/96 by linarith) (sq_nonneg (l))
  unfold norm16 form16
  linarith only [w00,w01,w02,w03,w11,w12,w13,w22,w23,w33]
#print axioms pos16
end
end LimitPath
