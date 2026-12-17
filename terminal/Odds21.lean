import Path
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
namespace Reentry.Terminal
variable {v w : Profile} {x y z : ℝ} {P : Profile → Prop}

def prob (x : ℝ) := x/(1+x)
def score (v : Profile) (x : ℝ) := (v.s:ℝ)+v.t*x+v.u*x^2
def Win (P : Profile → Prop) (v : Profile) (x : ℝ) :=
  P v ∧ ∀ w, P w → score w x ≤ score v x
def Return (v w : Profile) (x y z : ℝ) :=
  0<x ∧ x<y ∧ y<z ∧ score w x≤score v x ∧ score v y<score w y ∧ score w z≤score v z

theorem unit (h : 0<x) : 0<prob x ∧ prob x<1 := by
  unfold prob
  exact ⟨by positivity,(div_lt_one (by positivity : 0<1+x)).mpr (by linarith)⟩

theorem invert {p : ℝ} (a : 0<p) (b : p<1) :
    0<p/(1-p) ∧ prob (p/(1-p))=p := by
  have h:=sub_pos.mpr b
  refine ⟨by positivity,?_⟩
  unfold prob
  have k : 0<1+p/(1-p) := by positivity
  apply (div_eq_iff k.ne').2
  field_simp

theorem increasing (h : 0<x) (l : x<y) : prob x<prob y := by
  have k:=h.trans l
  unfold prob
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem factor (v : Profile) (h : 0<x) :
    v.gain (prob x)=x/(1+x)^3*score v x := by
  unfold Profile.gain prob score
  field_simp
  ring

theorem win_iff (h : 0<x) : Win P v x ↔ Best P v (prob x) := by
  unfold Win Best
  have c : 0<x/(1+x)^3 := by positivity
  simp only [factor _ h]
  constructor
  · exact fun a=> ⟨a.1,fun w hw=>mul_le_mul_of_nonneg_left (a.2 w hw) c.le⟩
  · exact fun a=> ⟨a.1,fun w hw=>le_of_mul_le_mul_left (a.2 w hw) c⟩

def A (v w : Profile) : ℤ := (v.s:ℤ)-w.s
def B (v w : Profile) : ℤ := (w.t:ℤ)-v.t
def C (v w : Profile) : ℤ := (v.u:ℤ)-w.u
def gap (v w : Profile) (t : ℝ) := (A v w:ℝ)-B v w*t+C v w*t^2
theorem diff (v w : Profile) (t : ℝ) :
    gap v w t = score v t-score w t := by
  simp only [gap,score,A,B,C,Int.cast_sub,Int.cast_natCast]
  ring

theorem convex_gap (r : Return v w x y z) :
    1≤C v w ∧ ∀ t : ℝ, t≤x → 0≤gap v w t ∧
      (t<x → 0<gap v w t) ∧ 0<(B v w:ℝ)-2*C v w*t := by
  obtain ⟨_,i,j,l,m,n⟩:=r
  have f:0≤gap v w x := by rw [diff];exact sub_nonneg.mpr l
  have g:gap v w y<0 := by rw [diff];exact sub_neg.mpr m
  have h:0≤gap v w z := by rw [diff];exact sub_nonneg.mpr n
  have left : (C v w:ℝ)*(x+y)<B v w := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr i.le)
    unfold gap at f g
    linarith only [f,g]
  have right : (B v w:ℝ)<C v w*(y+z) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr j.le)
    unfold gap at g h
    linarith only [g,h]
  have c : 0<(C v w:ℝ) := by
    by_contra! bad
    linarith only [left,right,mul_nonpos_of_nonpos_of_nonneg bad
      (sub_nonneg.mpr (i.trans j).le)]
  have ci : 0<C v w := by exact_mod_cast c
  refine ⟨by omega,?_⟩
  intro t ht
  have d : 0<(B v w:ℝ)-C v w*(x+t) := by
    linarith only [left,mul_nonneg c.le (sub_nonneg.mpr (ht.trans i.le))]
  unfold gap at f ⊢
  refine ⟨?_,fun strict => ?_,?_⟩
  · linarith only [f,mul_nonneg (sub_nonneg.mpr ht) d.le]
  · linarith only [f,mul_pos (sub_pos.mpr strict) d]
  · linarith only [d,mul_nonneg c.le (sub_nonneg.mpr ht)]

def localA (v w : Profile) (k : ℕ) : ℤ := A v w-B v w*k+C v w*k^2
def localB (v w : Profile) (k : ℕ) : ℤ := B v w-2*C v w*k

theorem shift (v w : Profile) (k : ℕ) (t : ℝ) :
    gap v w t = (localA v w k:ℝ)-localB v w k*(t-k)+C v w*(t-k)^2 := by
  simp only [gap,localA,localB,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat]
  ring

theorem integer_test {k : ℕ} (r : Return v w x y z) (a : (k:ℝ)≤x) :
    1≤C v w ∧ 0≤localA v w k ∧ 1≤localB v w k ∧
    ((k:ℝ)<x → 1≤localA v w k ∧ 3≤localB v w k) := by
  obtain ⟨c,f⟩:=convex_gap r
  obtain ⟨q,t,u⟩:=f k a
  rw [shift,sub_self] at q t
  simp only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,add_zero] at q t
  have d:0<(localB v w k:ℝ):=by
    simpa only [localB,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using u
  have e:0<localB v w k:=by exact_mod_cast d
  refine ⟨c,by exact_mod_cast q,by omega,fun l=>?_⟩
  have j:0<localA v w k:=by exact_mod_cast t l
  have i:1≤localA v w k:=by omega
  refine ⟨i,?_⟩
  by_contra! b
  have h:gap v w y<0:=by rw [diff];exact sub_neg.mpr r.2.2.2.2.1
  rw [shift] at h
  have bb:(localB v w k:ℝ)≤2:=by exact_mod_cast (show localB v w k≤2 by omega)
  have cc:(1:ℝ)≤C v w:=by exact_mod_cast c
  have ii:(1:ℝ)≤localA v w k:=by exact_mod_cast i
  linarith only [h,ii,sq_nonneg (y-k-1),
    mul_le_mul_of_nonneg_right bb (sub_nonneg.mpr (a.trans r.2.1.le)),
    mul_le_mul_of_nonneg_right cc (sq_nonneg (y-k))]

theorem cost_floor {k : ℕ} (r : Return v w x y z) (a : (k:ℝ)≤x) :
    (k:ℤ)*(k+1) ≤ A v w ∧ ((k:ℝ)<x → (k:ℤ)^2+3*k+1 ≤ A v w) := by
  obtain ⟨c,u,b,d⟩:=integer_test r a
  have n:=Int.natCast_nonneg k
  have g:=mul_le_mul_of_nonneg_right c (sq_nonneg (k:ℤ))
  constructor
  · unfold localA at u
    unfold localB at b
    linarith only [u,g,mul_le_mul_of_nonneg_right b n]
  · intro t
    obtain ⟨u',b'⟩:=d t
    unfold localA at u'
    unfold localB at b'
    linarith only [u',g,mul_le_mul_of_nonneg_right b' n]

#print axioms win_iff
#print axioms integer_test
#print axioms cost_floor
end Reentry.Terminal
