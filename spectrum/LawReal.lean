import LawData
import ScaleAnalysis
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PathLaw
def R := Real.sqrt 2
theorem rsq : R*R=2 := by
  rw [←sq]
  exact Real.sq_sqrt (by norm_num)
theorem rb : 7/5<R ∧ R<3/2 := by
  have rt : 0≤R := Real.sqrt_nonneg _
  constructor <;> nlinarith [rsq]

def readQ (x : Quad) : ℝ := x.1 + (x.2:ℝ)*R
theorem read_add (u v : Quad) : readQ (plus u v)=readQ u+readQ v := by
  simp [readQ,plus]; ring
theorem read_sub (u v : Quad) : readQ (sub u v)=readQ u-readQ v := by
  simp [readQ,sub,plus,neg]; ring
theorem read_scale (k : ℤ) (u : Quad) : readQ (sm k u)=(k:ℝ)*readQ u := by
  simp [readQ,sm]; ring
theorem read_mul (u v : Quad) : readQ (mul u v)=readQ u*readQ v := by
  simp [readQ,mul]
  linear_combination -(u.2:ℝ)*v.2 * rsq
theorem read_nn {u : Quad} (h : nn u=true) : 0≤readQ u := by
  rcases u with ⟨a,b⟩
  have eq : ((b:ℝ)*R)^2=2*(b:ℝ)*b := by
    rw [mul_pow,sq R,rsq];ring
  have rr : 0<R := by linarith [rb.1]
  simp only [nn] at h
  change 0≤(a:ℝ)+(b:ℝ)*R
  split at h <;> rename_i ha <;> split at h <;> rename_i hb
  · positivity
  · have ht : 2*(b:ℝ)*b ≤ (a:ℝ)*a := by exact_mod_cast of_decide_eq_true h
    have a0 : 0≤(a:ℝ) := by exact_mod_cast ha
    nlinarith [sq_nonneg ((b:ℝ)*R+a)]
  · have ht : (a:ℝ)*a ≤ 2*(b:ℝ)*b := by exact_mod_cast of_decide_eq_true h
    have b0 : 0≤(b:ℝ)*R := by positivity
    nlinarith [sq_nonneg ((b:ℝ)*R+a)]
  · contradiction

def D := 2*(R-1)
def U (p : ℤ) (z : Key) (t : ℝ) :=
  (z.m:ℝ)^2 + (z.a:ℝ)^2 + D*((z.b:ℝ)^2+(z.c:ℝ)^2) +
    2*(penalty p z:ℝ) - 2*(z.m:ℝ)*t
def G (z : Key) := (z.a:ℝ)+R*((z.b:ℝ)+max 0 (min (z.a:ℝ) (z.b:ℝ)-2))
def F (r : Branch) (t : ℝ) := readQ r.intercept + readQ r.slope*t/2
def W (r : Branch) (t : ℝ) := (3*R-4)*(2*F r t)
def L (r : Branch) := readQ r.left
def H (r : Branch) := readQ r.right
def loss (r : Branch) (z : Key) (t : ℝ) := U r.parity z t-U r.parity r.init t
def extra (r : Branch) (z : Key) := G z-G r.init
def diff (r : Branch) (z : Key) (t : ℝ) := loss r z t - W r t*extra r z

theorem read_cost (p : ℤ) (z : Key) (t : Quad) :
    readQ (cost p z t)=U p z (readQ t) := by
  rw [cost,read_sub,read_scale]
  simp [base,readQ,U,D]
  ring
theorem read_gain (z : Key) : readQ (gain z) = G z := by
  simp [readQ,gain,G,Int.cast_max,Int.cast_min]
  ring
theorem read_weight (r : Branch) (t : Quad) :
    readQ (weight r t)=W r (readQ t) := by
  rw [weight,read_mul,read_add,read_scale,read_mul]
  simp [readQ,W,F]
  ring
theorem read_gap (r : Branch) (z : Key) (t : Quad) :
    readQ (gap r z t)=loss r z (readQ t) := by
  rw [gap,read_sub,read_cost,read_cost]; rfl
theorem read_bonus (r : Branch) (z : Key) :
    readQ (bonus r z)=extra r z := by
  rw [bonus,read_sub,read_gain,read_gain]; rfl
theorem read_margin (r : Branch) (z : Key) (t : Quad) :
    readQ (margin r z t)=diff r z (readQ t) := by
  rw [margin,read_sub,read_gap,read_mul,read_weight,read_bonus]; rfl

end PathLaw
