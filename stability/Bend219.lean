import Localize19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Bend219
def form (a b c d i j k l : ℝ) := (-26079*a + 2379*b - 5550*c - 1702*d + 21290)/5000*i^2 +
    (-2379*a - 2516*b - 988*c - 5069*d + 9852)/5000*j^2 +
    (6512*a + 988*b + 6845*c - 3393*d + 1786)/5000*k^2 +
    (5550*a + 4107*b + 3393*c + 21750*d - 8700)/5000*l^2 +
    2*((2379*a - 2379*b - 481*c - 1443*d + 1586)/5000)*i*j +
    2*((-5550*a - 481*b + 6512*c - 481*d - 3700)/5000)*i*k +
    2*((-1702*a - 1443*b - 481*c + 5550*d - 3700)/5000)*i*l +
    2*((-481*a - 988*b + 988*c + 481*d - 1300)/5000)*j*k +
    2*((-1443*a - 5069*b + 481*c + 4107*d - 2738)/5000)*j*l +
    2*((-481*a + 481*b - 3393*c + 3393*d - 2262)/5000)*k*l
theorem bound (g : region19 a b c d) (i j k l : ℝ) :
    norm16 i j k l/4≤form a b c d i j k l := by
 simp only [region19,near19,abs_le] at g
 have m0:=mul_nonneg (show (0:ℝ)≤(-26079*a + 2379*b - 5550*c - 1702*d + 18530)/5000 by linarith only [g]) (sq_nonneg i)
 have m01a:=mul_nonneg (show (0:ℝ)≤(2379*a - 2379*b - 481*c - 1443*d + 1883)/10000 by linarith only [g]) (sq_nonneg (i+j))
 have m01b:=mul_nonneg (show (0:ℝ)≤(-2379*a + 2379*b + 481*c + 1443*d - 1289)/10000 by linarith only [g]) (sq_nonneg (i-j))
 have m02a:=mul_nonneg (show (0:ℝ)≤(-11100*a - 962*b + 13024*c - 962*d - 5469)/20000 by linarith only [g]) (sq_nonneg (i+k))
 have m02b:=mul_nonneg (show (0:ℝ)≤(11100*a + 962*b - 13024*c + 962*d + 9331)/20000 by linarith only [g]) (sq_nonneg (i-k))
 have m03a:=mul_nonneg (show (0:ℝ)≤(-3404*a - 2886*b - 962*c + 11100*d - 6905)/20000 by linarith only [g]) (sq_nonneg (i+l))
 have m03b:=mul_nonneg (show (0:ℝ)≤(3404*a + 2886*b + 962*c - 11100*d + 7895)/20000 by linarith only [g]) (sq_nonneg (i-l))
 have m1:=mul_nonneg (show (0:ℝ)≤(-4758*a - 5032*b - 1976*c - 10138*d + 13673)/10000 by linarith only [g]) (sq_nonneg j)
 have m12a:=mul_nonneg (show (0:ℝ)≤(-481*a - 988*b + 988*c + 481*d - 667)/10000 by linarith only [g]) (sq_nonneg (j+k))
 have m12b:=mul_nonneg (show (0:ℝ)≤(481*a + 988*b - 988*c - 481*d + 1933)/10000 by linarith only [g]) (sq_nonneg (j-k))
 have m13a:=mul_nonneg (show (0:ℝ)≤(-2886*a - 10138*b + 962*c + 8214*d - 3805)/20000 by linarith only [g]) (sq_nonneg (j+l))
 have m13b:=mul_nonneg (show (0:ℝ)≤(2886*a + 10138*b - 962*c - 8214*d + 7147)/20000 by linarith only [g]) (sq_nonneg (j-l))
 have m2:=mul_nonneg (show (0:ℝ)≤(13024*a + 1976*b + 13690*c - 6786*d - 5751)/10000 by linarith only [g]) (sq_nonneg k)
 have m23a:=mul_nonneg (show (0:ℝ)≤(-481*a + 481*b - 3393*c + 3393*d - 449)/10000 by linarith only [g]) (sq_nonneg (k+l))
 have m23b:=mul_nonneg (show (0:ℝ)≤(481*a - 481*b + 3393*c - 3393*d + 4075)/10000 by linarith only [g]) (sq_nonneg (k-l))
 have m3:=mul_nonneg (show (0:ℝ)≤(5550*a + 4107*b + 3393*c + 21750*d - 12846)/5000 by linarith only [g]) (sq_nonneg l)
 unfold norm16 form
 linarith

theorem gap {i j k l : ℝ} (h : region19 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) :
 norm16 (i-a) (j-b) (k-c) (l-d)/16 ≤
 mix19 (26/100) (26/100) (lineS a b c d+lineS i j k l-2*lineS ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2))
  (twoPart16 a b c d+twoPart16 i j k l-2*twoPart16 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) (lineU a b c d+lineU i j k l-2*lineU ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) := by
 have e:=bound h (i-a) (j-b) (k-c) (l-d)
 unfold form at e
 unfold mix19 lineS twoPart16 lineU part gain tollIn
 linarith only [e]
end Bend219

end
end LimitPath
