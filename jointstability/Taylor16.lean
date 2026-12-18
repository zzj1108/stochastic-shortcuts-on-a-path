import Curvature16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

variable {i j k l : ℝ}
theorem combo16 (f : region16 a b c d) (g : region16 i j k l) :
    region16 ((2*a+i)/3) ((2*b+j)/3) ((2*c+k)/3) ((2*d+l)/3) := by
  simp only [region16,around16,abs_le] at *
  repeat' first | constructor | linarith

theorem mid16 (f : region16 a b c d) (g : region16 i j k l) :
    region16 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) := by
  simp only [region16,around16,abs_le] at *
  repeat' first | constructor | linarith

theorem taylor16 (a b c d i j k l : ℝ) :
    quart16 i j k l=quart16 a b c d+linear16 a b c d (i-a) (j-b) (k-c) (l-d)+
    form16 ((2*a+i)/3) ((2*b+j)/3) ((2*c+k)/3) ((2*d+l)/3) (i-a) (j-b) (k-c) (l-d)/2 := by
  unfold quart16 lineS twoPart16 lineU part gain tollIn linear16 form16
  ring

theorem strong16 (f : region16 a b c d) (g : region16 i j k l) :
    quart16 a b c d+linear16 a b c d (i-a) (j-b) (k-c) (l-d)+
      norm16 (i-a) (j-b) (k-c) (l-d)/6 ≤ quart16 i j k l := by
  rw [taylor16 a b c d i j k l]
  linarith only [pos16 (combo16 f g) (i-a) (j-b) (k-c) (l-d)]

theorem middle16 (f : region16 a b c d) (g : region16 i j k l) :
    2*quart16 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)+norm16 (i-a) (j-b) (k-c) (l-d)/12 ≤
      quart16 a b c d+quart16 i j k l := by
  have h:=mid16 f g
  have u:=strong16 h f
  have v:=strong16 h g
  have z (w x y t : ℝ) :
      linear16 w x y t (a-(a+i)/2) (b-(b+j)/2) (c-(c+k)/2) (d-(d+l)/2)+
      linear16 w x y t (i-(a+i)/2) (j-(b+j)/2) (k-(c+k)/2) (l-(d+l)/2)=0 := by
    unfold linear16
    ring
  unfold norm16 at *
  linarith only [u,v,z ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)]
#print axioms strong16
#print axioms middle16
end
end LimitPath
