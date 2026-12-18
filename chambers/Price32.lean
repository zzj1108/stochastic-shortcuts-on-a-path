import Metric
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

def P : ℝ := 163550351076339787979308972494 / 10^30
theorem P_ok : 16/100 ≤ P ∧ P ≤ 17/100 := by norm_num [P]

/-- Seven nonempty states. The empty path has cost 1/3. -/
structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ

def bill (v : Table) (p q r : ℝ) :=
  (1-p)*(1-q)*(1-r)/3 + p*(1-q)*(1-r)*v.a + (1-p)*q*(1-r)*v.b +
  (1-p)*(1-q)*r*v.c + p*q*(1-r)*v.ab + p*(1-q)*r*v.ac + (1-p)*q*r*v.bc + p*q*r*v.abc

def slope (a b c ab ac bc abc : ℝ) :=
  (1-P)*((1-P)*(a-1/3)+P*(ab-b)) + P*((1-P)*(ac-c)+P*(abc-bc))

def A (v : Table) := slope v.a v.b v.c v.ab v.ac v.bc v.abc
def B (v : Table) := slope v.b v.a v.c v.ab v.bc v.ac v.abc
def C (v : Table) := slope v.c v.a v.b v.ac v.bc v.ab v.abc

def mix (p a b c ab ac bc abc : ℝ) :=
  (1-p)*(ab-a-b+1/3) + p*(abc-ac-bc+c)

def basePrice (v : Table) := bill v P P P
def lin (v : Table) (x y z : ℝ) := A v*x+B v*y+C v*z
def residue (v : Table) (x y z : ℝ) := bill v (P+x) (P+y) (P+z) - basePrice v - lin v x y z

theorem expand (v : Table) (x y z : ℝ) :
    residue v x y z =
      x*y*mix (P+z) v.a v.b v.c v.ab v.ac v.bc v.abc +
      x*z*mix P v.a v.c v.b v.ac v.ab v.bc v.abc +
      y*z*mix P v.b v.c v.a v.bc v.ab v.ac v.abc := by
  unfold residue basePrice bill lin A B C slope mix
  ring

def InUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def Bounded (v : Table) :=
  InUnit v.a ∧ InUnit v.b ∧ InUnit v.c ∧ InUnit v.ab ∧ InUnit v.ac ∧ InUnit v.bc ∧ InUnit v.abc

variable {p a b c ab ac bc abc x y z t : ℝ} {v : Table}

theorem convex_abs {u w k : ℝ} (h : InUnit p) (hu : |u| ≤ k) (hw : |w| ≤ k) :
    |(1-p)*u+p*w| ≤ k := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg h.1]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left hw h.1]

theorem p_unit : InUnit P := ⟨by linarith [P_ok],by linarith [P_ok]⟩

theorem mix_bound (hp : InUnit p) (ha : InUnit a) (hb : InUnit b) (hc : InUnit c)
    (hd : InUnit ab) (he : InUnit ac) (hf : InUnit bc) (hg : InUnit abc) :
    |mix p a b c ab ac bc abc| ≤ 2 := by
  unfold InUnit at *
  exact convex_abs hp (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)

theorem slope_bound (ha : InUnit a) (hb : InUnit b) (hc : InUnit c)
    (hd : InUnit ab) (he : InUnit ac) (hf : InUnit bc) (hg : InUnit abc) :
    |slope a b c ab ac bc abc| ≤ 1 := by
  unfold InUnit at *
  unfold slope
  apply convex_abs p_unit <;> apply convex_abs p_unit <;> rw [abs_le] <;> constructor <;> linarith

structure Band (x y z t : ℝ) : Prop where
  left : x ≤ 0
  right : 0 ≤ y
  lo : x ≤ z
  hi : z ≤ y
  spread : y-x=t
  small : t ≤ 1/10^10

theorem Band.bounds (h : Band x y z t) : 0 ≤ t ∧ |x| ≤ t ∧ |y| ≤ t ∧ |z| ≤ t := by
  obtain ⟨l,r,f,g,e,_⟩:=h
  simp only [abs_le]
  exact ⟨by linarith,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Band.valid (h : Band x y z t) : InUnit (P+x) ∧ InUnit (P+y) ∧ InUnit (P+z) := by
  have q:=h.bounds
  simp only [abs_le] at q
  unfold InUnit
  exact ⟨⟨by linarith [P_ok,h.small],by linarith [P_ok,h.small]⟩,
    ⟨by linarith [P_ok,h.small],by linarith [P_ok,h.small]⟩,
    by linarith [P_ok,h.small],by linarith [P_ok,h.small]⟩

theorem prod_bound {u w k : ℝ} (hu : |u| ≤ t) (hw : |w| ≤ t) (hk : |k| ≤ 2) :
    |u*w*k| ≤ 2*t^2 := by
  rw [abs_mul,abs_mul,show 2*t^2=t*t*2 by ring]
  exact mul_le_mul (mul_le_mul hu hw (abs_nonneg _) ((abs_nonneg _).trans hu)) hk
    (abs_nonneg _) (mul_self_nonneg _)

theorem three {u w k e : ℝ} (hu : |u|≤e) (hw : |w|≤e) (hk : |k|≤e) : |u+w+k|≤3*e := by
  linarith only [abs_add_le (u+w) k,abs_add_le u w,hu,hw,hk]

theorem residue_bound (h : Band x y z t) (o : Bounded v) : |residue v x y z| ≤ 6*t^2 := by
  obtain ⟨a₁,b₁,c₁,d,e,f,g⟩:=o
  obtain ⟨_,i,j,k⟩:=h.bounds
  rw [expand,show 6*t^2=3*(2*t^2) by ring]
  exact three (prod_bound i j (mix_bound h.valid.2.2 a₁ b₁ c₁ d e f g))
    (prod_bound i k (mix_bound p_unit a₁ c₁ b₁ e d f g))
    (prod_bound j k (mix_bound p_unit b₁ c₁ a₁ f d e g))

theorem once {r : ℝ} (hr : |r|≤1) (hx : |x|≤t) : |r*x|≤t := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hx

theorem lin_bound (h : Band x y z t) (o : Bounded v) : |lin v x y z| ≤ 3*t := by
  obtain ⟨a₁,b₁,c₁,d,e,f,g⟩:=o
  obtain ⟨_,i,j,k⟩:=h.bounds
  exact three (once (slope_bound a₁ b₁ c₁ d e f g) i)
    (once (slope_bound b₁ a₁ c₁ d f e g) j)
    (once (slope_bound c₁ a₁ b₁ e f d g) k)

#print axioms residue_bound
#print axioms lin_bound
end Spread32
end
end LimitPath
