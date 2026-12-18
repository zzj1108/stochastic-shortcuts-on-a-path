import Localize19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}
namespace Bend019
def form (a b c d i j k l : ℝ) := (-6526*a + 576*b - 1425*c - 513*d + 5460)/1250*i^2 +
    (-576*a - 779*b - 222*c - 1311*d + 2538)/1250*j^2 +
    (1653*a + 222*b + 1805*c - 792*d + 334)/1250*k^2 +
    (1425*a + 1083*b + 792*c + 5500*d - 2200)/1250*l^2 +
    2*((288*a - 288*b - 57*c - 171*d + 192)/625)*i*j +
    2*((-1425*a - 114*b + 1653*c - 114*d - 950)/1250)*i*k +
    2*((-513*a - 342*b - 114*c + 1425*d - 950)/1250)*i*l +
    2*((-57*a - 111*b + 111*c + 57*d - 150)/625)*j*k +
    2*((-342*a - 1311*b + 114*c + 1083*d - 722)/1250)*j*l +
    2*((-57*a + 57*b - 396*c + 396*d - 264)/625)*k*l
theorem bound (g : region19 a b c d) (i j k l : ℝ) :
    norm16 i j k l/4≤form a b c d i j k l := by
 simp only [region19,near19,abs_le] at g
 have m0:=mul_nonneg (show (0:ℝ)≤(-6526*a + 576*b - 1425*c - 513*d + 4771)/1250 by linarith only [g]) (sq_nonneg i)
 have m01a:=mul_nonneg (show (0:ℝ)≤(288*a - 288*b - 57*c - 171*d + 224)/1250 by linarith only [g]) (sq_nonneg (i+j))
 have m01b:=mul_nonneg (show (0:ℝ)≤(-288*a + 288*b + 57*c + 171*d - 160)/1250 by linarith only [g]) (sq_nonneg (i-j))
 have m02a:=mul_nonneg (show (0:ℝ)≤(-11400*a - 912*b + 13224*c - 912*d - 5603)/20000 by linarith only [g]) (sq_nonneg (i+k))
 have m02b:=mul_nonneg (show (0:ℝ)≤(11400*a + 912*b - 13224*c + 912*d + 9597)/20000 by linarith only [g]) (sq_nonneg (i-k))
 have m03a:=mul_nonneg (show (0:ℝ)≤(-4104*a - 2736*b - 912*c + 11400*d - 7097)/20000 by linarith only [g]) (sq_nonneg (i+l))
 have m03b:=mul_nonneg (show (0:ℝ)≤(4104*a + 2736*b + 912*c - 11400*d + 8103)/20000 by linarith only [g]) (sq_nonneg (i-l))
 have m1:=mul_nonneg (show (0:ℝ)≤(-2304*a - 3116*b - 888*c - 5244*d + 7205)/5000 by linarith only [g]) (sq_nonneg j)
 have m12a:=mul_nonneg (show (0:ℝ)≤(-912*a - 1776*b + 1776*c + 912*d - 1229)/20000 by linarith only [g]) (sq_nonneg (j+k))
 have m12b:=mul_nonneg (show (0:ℝ)≤(912*a + 1776*b - 1776*c - 912*d + 3571)/20000 by linarith only [g]) (sq_nonneg (j-k))
 have m13a:=mul_nonneg (show (0:ℝ)≤(-2736*a - 10488*b + 912*c + 8664*d - 4065)/20000 by linarith only [g]) (sq_nonneg (j+l))
 have m13b:=mul_nonneg (show (0:ℝ)≤(2736*a + 10488*b - 912*c - 8664*d + 7487)/20000 by linarith only [g]) (sq_nonneg (j-l))
 have m2:=mul_nonneg (show (0:ℝ)≤(13224*a + 1776*b + 14440*c - 6336*d - 6381)/10000 by linarith only [g]) (sq_nonneg k)
 have m23a:=mul_nonneg (show (0:ℝ)≤(-912*a + 912*b - 6336*c + 6336*d - 839)/20000 by linarith only [g]) (sq_nonneg (k+l))
 have m23b:=mul_nonneg (show (0:ℝ)≤(912*a - 912*b + 6336*c - 6336*d + 7609)/20000 by linarith only [g]) (sq_nonneg (k-l))
 have m3:=mul_nonneg (show (0:ℝ)≤(11400*a + 8664*b + 6336*c + 44000*d - 25699)/10000 by linarith only [g]) (sq_nonneg l)
 unfold norm16 form
 linarith

theorem gap {i j k l : ℝ} (h : region19 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) :
 norm16 (i-a) (j-b) (k-c) (l-d)/16 ≤
 mix19 (24/100) (24/100) (lineS a b c d+lineS i j k l-2*lineS ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2))
  (twoPart16 a b c d+twoPart16 i j k l-2*twoPart16 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) (lineU a b c d+lineU i j k l-2*lineU ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)) := by
 have e:=bound h (i-a) (j-b) (k-c) (l-d)
 unfold form at e
 unfold mix19 lineS twoPart16 lineU part gain tollIn
 linarith only [e]
end Bend019

end
end LimitPath
