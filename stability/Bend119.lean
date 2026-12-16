import Localize19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Bend119
def form (a b c d i j k l : ℝ) := (-26096*a + 2346*b - 5625*c - 1873*d + 21560)/5000*i^2 +
    (-2346*a - 2809*b - 937*c - 5156*d + 9998)/5000*j^2 +
    (6563*a + 937*b + 7030*c - 3282*d + 1564)/5000*k^2 +
    (5625*a + 4218*b + 3282*c + 21875*d - 8750)/5000*l^2 +
    2*((2346*a - 2346*b - 469*c - 1407*d + 1564)/5000)*i*j +
    2*((-5625*a - 469*b + 6563*c - 469*d - 3750)/5000)*i*k +
    2*((-1873*a - 1407*b - 469*c + 5625*d - 3750)/5000)*i*l +
    2*((-469*a - 937*b + 937*c + 469*d - 1250)/5000)*j*k +
    2*((-1407*a - 5156*b + 469*c + 4218*d - 2812)/5000)*j*l +
    2*((-469*a + 469*b - 3282*c + 3282*d - 2188)/5000)*k*l
theorem bound (g : region19 a b c d) (i j k l : ℝ) :
    norm16 i j k l/4≤form a b c d i j k l := by
 simp only [region19,near19,abs_le] at g
 have m0:=mul_nonneg (show (0:ℝ)≤(-26096*a + 2346*b - 5625*c - 1873*d + 18803)/5000 by linarith only [g]) (sq_nonneg i)
 have m01a:=mul_nonneg (show (0:ℝ)≤(4692*a - 4692*b - 938*c - 2814*d + 3679)/20000 by linarith only [g]) (sq_nonneg (i+j))
 have m01b:=mul_nonneg (show (0:ℝ)≤(-4692*a + 4692*b + 938*c + 2814*d - 2577)/20000 by linarith only [g]) (sq_nonneg (i-j))
 have m02a:=mul_nonneg (show (0:ℝ)≤(-5625*a - 469*b + 6563*c - 469*d - 2768)/10000 by linarith only [g]) (sq_nonneg (i+k))
 have m02b:=mul_nonneg (show (0:ℝ)≤(5625*a + 469*b - 6563*c + 469*d + 4732)/10000 by linarith only [g]) (sq_nonneg (i-k))
 have m03a:=mul_nonneg (show (0:ℝ)≤(-3746*a - 2814*b - 938*c + 11250*d - 7001)/20000 by linarith only [g]) (sq_nonneg (i+l))
 have m03b:=mul_nonneg (show (0:ℝ)≤(3746*a + 2814*b + 938*c - 11250*d + 7999)/20000 by linarith only [g]) (sq_nonneg (i-l))
 have m1:=mul_nonneg (show (0:ℝ)≤(-2346*a - 2809*b - 937*c - 5156*d + 7018)/5000 by linarith only [g]) (sq_nonneg j)
 have m12a:=mul_nonneg (show (0:ℝ)≤(-469*a - 937*b + 937*c + 469*d - 641)/10000 by linarith only [g]) (sq_nonneg (j+k))
 have m12b:=mul_nonneg (show (0:ℝ)≤(469*a + 937*b - 937*c - 469*d + 1859)/10000 by linarith only [g]) (sq_nonneg (j-k))
 have m13a:=mul_nonneg (show (0:ℝ)≤(-2814*a - 10312*b + 938*c + 8436*d - 3933)/20000 by linarith only [g]) (sq_nonneg (j+l))
 have m13b:=mul_nonneg (show (0:ℝ)≤(2814*a + 10312*b - 938*c - 8436*d + 7315)/20000 by linarith only [g]) (sq_nonneg (j-l))
 have m2:=mul_nonneg (show (0:ℝ)≤(13126*a + 1874*b + 14060*c - 6564*d - 6061)/10000 by linarith only [g]) (sq_nonneg k)
 have m23a:=mul_nonneg (show (0:ℝ)≤(-938*a + 938*b - 6564*c + 6564*d - 869)/20000 by linarith only [g]) (sq_nonneg (k+l))
 have m23b:=mul_nonneg (show (0:ℝ)≤(938*a - 938*b + 6564*c - 6564*d + 7883)/20000 by linarith only [g]) (sq_nonneg (k-l))
 have m3:=mul_nonneg (show (0:ℝ)≤(11250*a + 8436*b + 6564*c + 43750*d - 25697)/10000 by linarith only [g]) (sq_nonneg l)
 unfold norm16 form
 linarith

theorem gap {i j k l : ℝ} (h : region19 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) :
 norm16 (i-a) (j-b) (k-c) (l-d)/16 ≤
 mix19 (24/100) (26/100) (lineS a b c d+lineS i j k l-2*lineS ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2))
  (twoPart16 a b c d+twoPart16 i j k l-2*twoPart16 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) (lineU a b c d+lineU i j k l-2*lineU ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) := by
 have e:=bound h (i-a) (j-b) (k-c) (l-d)
 unfold form at e
 unfold mix19 lineS twoPart16 lineU part gain tollIn
 linarith only [e]
end Bend119

end
end LimitPath
