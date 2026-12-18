import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z b d u v p : ℝ}

theorem polarized {F : ℝ→ℝ→ℝ} {i j k : ℝ} (lo : u≤p) (hi : p≤v) (h : u<v)
    (g : ∀ s t, F s t=i+(s+t)/2*j+s*t*k)
    (l : 0<F u u) (m : 0<F u v) (r : 0<F v v) : 0<F p p := by
  have e : (v-u)^2*F p p=(v-p)^2*F u u+2*(p-u)*(v-p)*F u v+(p-u)^2*F v v := by
    rw [g,g,g,g];ring
  have t:=sub_nonneg.mpr lo
  have w:=sub_nonneg.mpr hi
  have s : 0<(v-u)^2*F p p:=by
    rw [e]
    rcases lo.eq_or_lt with f|f
    · have q : 0<v-p:=by linarith
      positivity
    · have q:=sub_pos.mpr f
      positivity
  exact pos_of_mul_pos_right s (sq_nonneg _)

def hj (a x y z : ℝ) := -part a y-2*part a z+part x y+part x z+part y z
def hk (a x _y z : ℝ) := part a z-part x z
def bj (a b : ℝ) := symT a b-2*symS a b
def bk (a b : ℝ) := symS a b-symT a b+symU a b

theorem hform (a x y z s t : ℝ) :
    starC false s t a x y z=starC false 0 0 a x y z+(s+t)/2*hj a x y z+s*t*hk a x y z := by
  simp only [starC,Bool.false_eq_true,if_false,hj,hk];ring
theorem bform (a b s t : ℝ) :
    braidC s t a b=symS a b+(s+t)/2*bj a b+s*t*bk a b := by
  unfold braidC bj bk;ring

theorem below_h (lo : u≤p) (hi : p≤v) (h : u<v)
    (l : braidC u u b d<starC false u u a x y z)
    (m : braidC u v b d<starC false u v a x y z)
    (r : braidC v v b d<starC false v v a x y z) :
    braidC p p b d<starC false p p a x y z := by
  apply sub_pos.mp
  apply polarized (F:=fun s t=>starC false s t a x y z-braidC s t b d)
    (i:=starC false 0 0 a x y z-symS b d) (j:=hj a x y z-bj b d) (k:=hk a x y z-bk b d)
    lo hi h _ (sub_pos.mpr l) (sub_pos.mpr m) (sub_pos.mpr r)
  intro s t
  dsimp only
  rw [hform a x y z s t,bform];ring

theorem below_b (lo : u≤p) (hi : p≤v) (h : u<v)
    (l : starC false u u a x y z<braidC u u b d)
    (m : starC false u v a x y z<braidC u v b d)
    (r : starC false v v a x y z<braidC v v b d) :
    starC false p p a x y z<braidC p p b d := by
  apply sub_pos.mp
  apply polarized (F:=fun s t=>braidC s t b d-starC false s t a x y z)
    (i:=symS b d-starC false 0 0 a x y z) (j:=bj b d-hj a x y z) (k:=bk b d-hk a x y z)
    lo hi h _ (sub_pos.mpr l) (sub_pos.mpr m) (sub_pos.mpr r)
  intro s t
  dsimp only
  rw [hform a x y z s t,bform];ring

theorem cap_h (o : Ordered4 a x y z) : hk a x y z≤1 := by
  obtain ⟨h,i,j,k,l⟩:=o
  unfold hk;linarith only [simple_part h ((i.trans j).trans k) l,simple_part (h.trans i) (j.trans k) l]

theorem cap_b (o : admissible a b) : bk a b≤1 := by
  obtain ⟨h,i,j⟩:=o
  have t : b≤1/2:=by linarith
  have c:=h.trans i
  have d : a≤1/2:=i.trans t
  have f:=pow_le_pow_left₀ h d 3
  have g:=pow_le_pow_left₀ c t 2
  have w:=mul_le_mul d t c (by norm_num)
  have s:=mul_le_mul d g (sq_nonneg _) (by norm_num)
  unfold bk symS symT symU lineS pairSum lineU part gain charge
  linarith only [f,g,w,s,h,c,mul_nonneg (sq_nonneg a) c,sq_nonneg a,
    show 0≤b^3 by positivity]
#print axioms cap_b
end
end LimitPath
