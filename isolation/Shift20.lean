import StarCost
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Shift20
variable {a b c d p r : ℝ}
def tollIn (a c d s : ℝ) := (-12*a*c - 12*a*d + 24*a + 3*c^2 + 6*c*d - 3*c*s - 12*c - 9*d^2 + 3*d*s + 12*d + 9*s^2 - 6*s)/12
def lineS (a b c d : ℝ) := part a c+part a d+part b d
def lineU (a b c d : ℝ) := part a b+part b c+part c d
def prob16 (p : ℝ) := 6/25≤p ∧ p≤13/50
def mix19 (x y s t u : ℝ) := (1-x)*(1-y)*s+((x+y)/2-x*y)*t+x*y*u
def twoPart16 (a b c d : ℝ) :=
  2*part a c+2*part c d+(b-a)*tollIn a c d (b-a)+part a b+part b d
def q19 (p a b c d : ℝ) := mix19 p p (lineS a b c d) (twoPart16 a b c d) (lineU a b c d)
def near20 (z x : ℝ) := |x-z|≤1525/100000
def region20 (a b c d : ℝ) :=
 near20 (174771/1000000) a ∧ near20 (281289/1000000) b ∧
 near20 (681191/1000000) c ∧ near20 (832689/1000000) d ∧ b-a+14/1000≤d-c
theorem absProd19 {x y a b : ℝ} (u : |x|≤a) (v : |y|≤b) : |x*y|≤a*b := by
 rw [abs_mul]
 exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)

def rate0 (a b c d p : ℝ) := (110592*a^2*p - 73728*a^2 - 221184*a*b*p + 147456*a*b - 24576*a*c*p + 24576*a*c - 73728*a*d*p + 73728*a*d - 1728*a*p^2 + 148608*a*p - 98304*a + 172032*b^2*p - 233472*b^2 + 49152*b*c*p + 24576*b*c + 24576*b*d*p - 98304*b*d + 2688*b*p^2 - 200256*b*p + 247680*b - 24576*c^2*p - 12288*c^2 + 24576*c*d*p - 24576*c*d + 384*c*p^2 + 192*c*p + 49152*c - 36864*d^2*p + 73728*d^2 + 192*d*p^2 + 48384*d*p - 97152*d + 14*p^3 - 1555*p^2 + 1920*p - 2304)/3145728
theorem bound0 (g : region20 a b c d) (hp : prob16 p) :
  1/400 ≤ rate0 a b c d p := by
 obtain ⟨h0,h1,h2,h3,_⟩:=g
 unfold near20 at h0 h1 h2 h3
 have hP : |p-1/4|≤1/100 := by rw [abs_le];constructor <;> linarith [hp.1,hp.2]
 unfold rate0
 linarith only [abs_le.mp (absProd19 (absProd19 h0 h0) hP),
     abs_le.mp (absProd19 h0 h0),
     abs_le.mp (absProd19 (absProd19 h0 h1) hP),
     abs_le.mp (absProd19 h0 h1),
     abs_le.mp (absProd19 (absProd19 h0 h2) hP),
     abs_le.mp (absProd19 h0 h2),
     abs_le.mp (absProd19 (absProd19 h0 h3) hP),
     abs_le.mp (absProd19 h0 h3),
     abs_le.mp (absProd19 (absProd19 h0 hP) hP),
     abs_le.mp (absProd19 h0 hP),
     abs_le.mp h0,
     abs_le.mp (absProd19 (absProd19 h1 h1) hP),
     abs_le.mp (absProd19 h1 h1),
     abs_le.mp (absProd19 (absProd19 h1 h2) hP),
     abs_le.mp (absProd19 h1 h2),
     abs_le.mp (absProd19 (absProd19 h1 h3) hP),
     abs_le.mp (absProd19 h1 h3),
     abs_le.mp (absProd19 (absProd19 h1 hP) hP),
     abs_le.mp (absProd19 h1 hP),
     abs_le.mp h1,
     abs_le.mp (absProd19 (absProd19 h2 h2) hP),
     abs_le.mp (absProd19 h2 h2),
     abs_le.mp (absProd19 (absProd19 h2 h3) hP),
     abs_le.mp (absProd19 h2 h3),
     abs_le.mp (absProd19 (absProd19 h2 hP) hP),
     abs_le.mp (absProd19 h2 hP),
     abs_le.mp h2,
     abs_le.mp (absProd19 (absProd19 h3 h3) hP),
     abs_le.mp (absProd19 h3 h3),
     abs_le.mp (absProd19 (absProd19 h3 hP) hP),
     abs_le.mp (absProd19 h3 hP),
     abs_le.mp h3,
     abs_le.mp (absProd19 (absProd19 hP hP) hP),
     abs_le.mp (absProd19 hP hP),
     abs_le.mp hP]
def rate1 (a b c d p : ℝ) := (331776*a^2*p - 110592*a^2 - 663552*a*b*p + 221184*a*b - 73728*a*c*p + 49152*a*c - 221184*a*d*p + 147456*a*d - 5184*a*p^2 + 445824*a*p - 146304*a + 516096*b^2*p - 528384*b^2 + 147456*b*c*p + 122880*b*c + 73728*b*d*p - 270336*b*d + 8064*b*p^2 - 600768*b*p + 542784*b - 73728*c^2*p - 61440*c^2 + 73728*c*d*p - 49152*c*d + 1152*c*p^2 + 576*c*p + 147648*c - 110592*d^2*p + 184320*d^2 + 576*d*p^2 + 145152*d*p - 243072*d + 42*p^3 - 4679*p^2 + 5798*p - 4992)/9437184
theorem bound1 (g : region20 a b c d) (hp : prob16 p) :
  1/400 ≤ rate1 a b c d p := by
 obtain ⟨h0,h1,h2,h3,_⟩:=g
 unfold near20 at h0 h1 h2 h3
 have hP : |p-1/4|≤1/100 := by rw [abs_le];constructor <;> linarith [hp.1,hp.2]
 unfold rate1
 linarith only [abs_le.mp (absProd19 (absProd19 h0 h0) hP),
     abs_le.mp (absProd19 h0 h0),
     abs_le.mp (absProd19 (absProd19 h0 h1) hP),
     abs_le.mp (absProd19 h0 h1),
     abs_le.mp (absProd19 (absProd19 h0 h2) hP),
     abs_le.mp (absProd19 h0 h2),
     abs_le.mp (absProd19 (absProd19 h0 h3) hP),
     abs_le.mp (absProd19 h0 h3),
     abs_le.mp (absProd19 (absProd19 h0 hP) hP),
     abs_le.mp (absProd19 h0 hP),
     abs_le.mp h0,
     abs_le.mp (absProd19 (absProd19 h1 h1) hP),
     abs_le.mp (absProd19 h1 h1),
     abs_le.mp (absProd19 (absProd19 h1 h2) hP),
     abs_le.mp (absProd19 h1 h2),
     abs_le.mp (absProd19 (absProd19 h1 h3) hP),
     abs_le.mp (absProd19 h1 h3),
     abs_le.mp (absProd19 (absProd19 h1 hP) hP),
     abs_le.mp (absProd19 h1 hP),
     abs_le.mp h1,
     abs_le.mp (absProd19 (absProd19 h2 h2) hP),
     abs_le.mp (absProd19 h2 h2),
     abs_le.mp (absProd19 (absProd19 h2 h3) hP),
     abs_le.mp (absProd19 h2 h3),
     abs_le.mp (absProd19 (absProd19 h2 hP) hP),
     abs_le.mp (absProd19 h2 hP),
     abs_le.mp h2,
     abs_le.mp (absProd19 (absProd19 h3 h3) hP),
     abs_le.mp (absProd19 h3 h3),
     abs_le.mp (absProd19 (absProd19 h3 hP) hP),
     abs_le.mp (absProd19 h3 hP),
     abs_le.mp h3,
     abs_le.mp (absProd19 (absProd19 hP hP) hP),
     abs_le.mp (absProd19 hP hP),
     abs_le.mp hP]
def rate2 (a b c d p : ℝ) := (331776*a^2*p - 663552*a*b*p - 73728*a*c*p + 24576*a*c - 221184*a*d*p + 73728*a*d - 5184*a*p^2 + 445824*a*p + 576*a + 516096*b^2*p - 356352*b^2 + 147456*b*c*p + 172032*b*c + 73728*b*d*p - 245760*b*d + 8064*b*p^2 - 600768*b*p + 345216*b - 73728*c^2*p - 86016*c^2 + 73728*c*d*p - 24576*c*d + 1152*c*p^2 + 576*c*p + 148224*c - 110592*d^2*p + 147456*d^2 + 576*d*p^2 + 145152*d*p - 194496*d + 42*p^3 - 4693*p^2 + 5822*p - 4627)/9437184
theorem bound2 (g : region20 a b c d) (hp : prob16 p) :
  1/400 ≤ rate2 a b c d p := by
 obtain ⟨h0,h1,h2,h3,_⟩:=g
 unfold near20 at h0 h1 h2 h3
 have hP : |p-1/4|≤1/100 := by rw [abs_le];constructor <;> linarith [hp.1,hp.2]
 unfold rate2
 linarith only [abs_le.mp (absProd19 (absProd19 h0 h0) hP),
     abs_le.mp (absProd19 h0 h0),
     abs_le.mp (absProd19 (absProd19 h0 h1) hP),
     abs_le.mp (absProd19 h0 h1),
     abs_le.mp (absProd19 (absProd19 h0 h2) hP),
     abs_le.mp (absProd19 h0 h2),
     abs_le.mp (absProd19 (absProd19 h0 h3) hP),
     abs_le.mp (absProd19 h0 h3),
     abs_le.mp (absProd19 (absProd19 h0 hP) hP),
     abs_le.mp (absProd19 h0 hP),
     abs_le.mp h0,
     abs_le.mp (absProd19 (absProd19 h1 h1) hP),
     abs_le.mp (absProd19 h1 h1),
     abs_le.mp (absProd19 (absProd19 h1 h2) hP),
     abs_le.mp (absProd19 h1 h2),
     abs_le.mp (absProd19 (absProd19 h1 h3) hP),
     abs_le.mp (absProd19 h1 h3),
     abs_le.mp (absProd19 (absProd19 h1 hP) hP),
     abs_le.mp (absProd19 h1 hP),
     abs_le.mp h1,
     abs_le.mp (absProd19 (absProd19 h2 h2) hP),
     abs_le.mp (absProd19 h2 h2),
     abs_le.mp (absProd19 (absProd19 h2 h3) hP),
     abs_le.mp (absProd19 h2 h3),
     abs_le.mp (absProd19 (absProd19 h2 hP) hP),
     abs_le.mp (absProd19 h2 hP),
     abs_le.mp h2,
     abs_le.mp (absProd19 (absProd19 h3 h3) hP),
     abs_le.mp (absProd19 h3 h3),
     abs_le.mp (absProd19 (absProd19 h3 hP) hP),
     abs_le.mp (absProd19 h3 hP),
     abs_le.mp h3,
     abs_le.mp (absProd19 (absProd19 hP hP) hP),
     abs_le.mp (absProd19 hP hP),
     abs_le.mp hP]
def rate3 (a b c d p : ℝ) := (110592*a^2*p + 36864*a^2 - 221184*a*b*p - 73728*a*b - 24576*a*c*p - 73728*a*d*p - 1728*a*p^2 + 148608*a*p + 48576*a + 172032*b^2*p - 61440*b^2 + 49152*b*c*p + 73728*b*c + 24576*b*d*p - 73728*b*d + 2688*b*p^2 - 200256*b*p + 50112*b - 24576*c^2*p - 36864*c^2 + 24576*c*d*p + 384*c*p^2 + 192*c*p + 49728*c - 36864*d^2*p + 36864*d^2 + 192*d*p^2 + 48384*d*p - 48576*d + 14*p^3 - 1569*p^2 + 1944*p - 1925)/3145728
theorem bound3 (g : region20 a b c d) (hp : prob16 p) :
  1/400 ≤ rate3 a b c d p := by
 obtain ⟨h0,h1,h2,h3,_⟩:=g
 unfold near20 at h0 h1 h2 h3
 have hP : |p-1/4|≤1/100 := by rw [abs_le];constructor <;> linarith [hp.1,hp.2]
 unfold rate3
 linarith only [abs_le.mp (absProd19 (absProd19 h0 h0) hP),
     abs_le.mp (absProd19 h0 h0),
     abs_le.mp (absProd19 (absProd19 h0 h1) hP),
     abs_le.mp (absProd19 h0 h1),
     abs_le.mp (absProd19 (absProd19 h0 h2) hP),
     abs_le.mp (absProd19 h0 h2),
     abs_le.mp (absProd19 (absProd19 h0 h3) hP),
     abs_le.mp (absProd19 h0 h3),
     abs_le.mp (absProd19 (absProd19 h0 hP) hP),
     abs_le.mp (absProd19 h0 hP),
     abs_le.mp h0,
     abs_le.mp (absProd19 (absProd19 h1 h1) hP),
     abs_le.mp (absProd19 h1 h1),
     abs_le.mp (absProd19 (absProd19 h1 h2) hP),
     abs_le.mp (absProd19 h1 h2),
     abs_le.mp (absProd19 (absProd19 h1 h3) hP),
     abs_le.mp (absProd19 h1 h3),
     abs_le.mp (absProd19 (absProd19 h1 hP) hP),
     abs_le.mp (absProd19 h1 hP),
     abs_le.mp h1,
     abs_le.mp (absProd19 (absProd19 h2 h2) hP),
     abs_le.mp (absProd19 h2 h2),
     abs_le.mp (absProd19 (absProd19 h2 h3) hP),
     abs_le.mp (absProd19 h2 h3),
     abs_le.mp (absProd19 (absProd19 h2 hP) hP),
     abs_le.mp (absProd19 h2 hP),
     abs_le.mp h2,
     abs_le.mp (absProd19 (absProd19 h3 h3) hP),
     abs_le.mp (absProd19 h3 h3),
     abs_le.mp (absProd19 (absProd19 h3 hP) hP),
     abs_le.mp (absProd19 h3 hP),
     abs_le.mp h3,
     abs_le.mp (absProd19 (absProd19 hP hP) hP),
     abs_le.mp (absProd19 hP hP),
     abs_le.mp hP]

/-- Exact two-probability trade-off, with the second probability unrestricted in [0,1]. -/
theorem opposed (g : region20 a b c d) (hp : prob16 p) (hr : Prob r) :
 (r-p)^2/400 ≤
 (q19 p a b c d - q19 p a (b-(r-p)/64) c d)+
 (q19 r a b c d - q19 r a (b+(r-p)/64) c d) := by
 have n:=hr.1
 have m:=sub_nonneg.mpr hr.2
 let A := (1-r)^3*rate0 a b c d p+3*r*(1-r)^2*rate1 a b c d p+
          3*r^2*(1-r)*rate2 a b c d p+r^3*rate3 a b c d p
 have h : 1/400≤A := by
   dsimp only [A]
   linarith only [mul_le_mul_of_nonneg_left (bound0 g hp) (show 0≤(1-r)^3 by positivity),
      mul_le_mul_of_nonneg_left (bound1 g hp) (show 0≤r*(1-r)^2 by positivity),
      mul_le_mul_of_nonneg_left (bound2 g hp) (show 0≤r^2*(1-r) by positivity),
      mul_le_mul_of_nonneg_left (bound3 g hp) (show 0≤r^3 by positivity)]
 calc
  _ = (r-p)^2*(1/400) := by ring
  _ ≤ (r-p)^2*A := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  _ = _ := by
    unfold A rate0 rate1 rate2 rate3 q19 mix19 lineS lineU twoPart16 part gain tollIn
    ring
#print axioms opposed
end Shift20
end
end LimitPath
