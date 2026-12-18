import Edge16
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {a b c d e s p x y : ℝ}

def around16 (o x : ℝ) := |x-o|≤1/1000
def prob16 (p : ℝ) := 6/25≤p ∧ p≤13/50
theorem times16 {a b x y : ℝ} (i : around16 a x) (j : around16 b y) :
    |(x-a)*(y-b)|≤(1/1000)^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul i j (abs_nonneg _) (by norm_num)

def SOut16 (a _b _c _d e s : ℝ) := (15*a^2 + 18*a*e - 15*a*s - 36*a - 9*e^2 - 9*e*s + 12*e + 5*s^2 + 18*s)/12
def TOut16 (a b c d _e s : ℝ) := (15*a^2 + 18*a*b + 24*a*c + 24*a*d - 15*a*s - 84*a - 9*b^2 - 9*b*s + 12*b - 9*c^2 - 6*c*d - 15*c*s + 12*c - 9*d^2 - 9*d*s + 12*d + 10*s^2 + 36*s)/12
def UOut16 (a _b _c _d _e s : ℝ) := (24*a^2 - 24*a*s - 24*a + 5*s^2 + 18*s)/12

theorem factorOut16 (a b c d e p : ℝ) (hs : 0≤s) :
    panelGain16 p a b c d e (a-s)=s*((1-p)^2*SOut16 a b c d e s+
      p*(1-p)*TOut16 a b c d e s+p^2*UOut16 a b c d e s) := by
  unfold panelGain16 drift16 fold16
  have j : a-s≤a:=by linarith
  rw [min_eq_right j,max_eq_left j]
  rw [show (if a≤a-s then (a-s-a)*tollIn a c d (a-s-a) else (a-(a-s))*tollOut a c d (a-(a-s))) =
    s*tollOut a c d s by
      split
      · have g : s=0:=by linarith
        rw [g];ring
      · rw [show a-(a-s)=s by ring]]
  unfold part gain tollOut SOut16 TOut16 UOut16
  ring
def SIn16 (a _b _c _d e s : ℝ) := (-15*a^2 - 18*a*e - 15*a*s + 36*a + 9*e^2 - 9*e*s - 12*e - 5*s^2 + 18*s)/12
def TIn16 (a b c d _e s : ℝ) := (-15*a^2 - 18*a*b - 12*a*c - 12*a*d - 15*a*s + 60*a + 9*b^2 - 9*b*s - 12*b + 3*c^2 + 6*c*d - 3*c*s - 12*c - 9*d^2 + 3*d*s + 12*d + 4*s^2 + 12*s)/12
def UIn16 (a b _c _d _e s : ℝ) := (9*a^2 - 18*a*b + 9*a*s + 12*a + 9*b^2 - 9*b*s - 12*b + 12*s)/12

theorem factorIn16 (a b c d e p : ℝ) (hs : 0≤s) :
    panelGain16 p a b c d e (a+s)=s*((1-p)^2*SIn16 a b c d e s+
      p*(1-p)*TIn16 a b c d e s+p^2*UIn16 a b c d e s) := by
  unfold panelGain16 drift16 fold16
  have j : a≤a+s:=by linarith
  rw [if_pos j,min_eq_left j,max_eq_right j]
  unfold part gain tollIn SIn16 TIn16 UIn16
  ring
end
end LimitPath
