import Witness19
import Blend19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

def near19 (z x : ℝ) := |x-z|≤15/1000
def region19 (a b c d : ℝ) :=
 near19 (174771/1000000) a ∧ near19 (281289/1000000) b ∧
 near19 (681191/1000000) c ∧ near19 (832689/1000000) d ∧ b-a+14/1000≤d-c
def zone19 (a b c d x y : ℝ) := region19 a b c d ∧
 |x-a|≤54/10000 ∧ |y-d|≤54/10000
def Inside19 (w : Trio) := ∃ i j k : Fin 3, Order3 i j k ∧ ∃ a b c d x y : ℝ,
 zone19 a b c d x y ∧ Matching (layout16 a b c d x y) w i j k
theorem order19 {a b c d : ℝ} (g : region19 a b c d) : shortLeft a b c d := by
 simp only [region19,near19,abs_le] at g
 unfold shortLeft Ordered4
 repeat' first | constructor | linarith
theorem strict19 {a b c d : ℝ} (g : region19 a b c d) :
 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c := by
 simp only [region19,near19,abs_le] at g
 repeat' first | constructor | linarith

namespace Audit18
variable {a b c d e f p : ℝ} {v : V} {w : Trio} {s t : Cub} {x y k : ℤ} {bad : Bool}
theorem pay19 (g : p7.val v=1) (h : 0≤(aim19 s t x y k bad).val v)
 (hs : s.val v=12*S w) (ht : t.val v=12*T w) (hu : fuseC.val v≤12*U w)
 (hx : 0≤(x:ℝ)) (hy : 0≤(y:ℝ)) :
 (k:ℝ)+(fee19 bad).val v ≤ price19 x y w := by
 simp only [aim19,Cub.val,hs,ht,g] at h
 push_cast at h
 unfold price19 mix19
 linarith only [h,mul_le_mul_of_nonneg_left hu (mul_nonneg hx hy)]

theorem exclusion19 (g : p7.val v=1) (hp : prob16 p) (hw : Best w p)
 (h : limit19 w ((fee19 true).val v)) : False := by
 have q:=cap19 hp hw h
 norm_num [fee19,Cub.val,g] at q

theorem close19 {l m n : ℝ} (co : Coords (vec a b c d e f l m n) a b c d e f)
 (hp : prob16 p) (hw : Best w p)
 (h : limit19 w ((fee19 false).val (vec a b c d e f l m n))) :
 6*penaltyR a b c d e f+250000000000*((b-a)+(f-e))≤1350000000 := by
 have q:=cap19 hp hw h
 change (Cub.add (.sc 6 penalty) (.sc 250000000000 spreadC19)).val (vec a b c d e f l m n) ≤ 1350000000 at q
 simp only [Cub.val,spreadC19,Lin.val,penV co,co.2.2.2.2.2.2] at q
 push_cast at q
 rw [show vec a b c d e f l m n 1=b-a from rfl,
     show vec a b c d e f l m n 5=f-e from rfl] at q
 linarith only [q]

theorem patch19 {i j x0 y0 : ℝ}
 (g : 6*penaltyR i a b c d j+250000000000*(|x0-a|+|y0-d|)≤1350000000) :
 zone19 a b c d x0 y0 := by
 unfold penaltyR at g
 have nn : 0≤(1000000*i-174771)^2+(1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2+(1000000*j-832689)^2 := by positivity
 have hx := abs_nonneg (x0-a)
 have hy := abs_nonneg (y0-d)
 have m : (1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2≤225000000 := by
   linarith only [g,hx,hy,sq_nonneg (1000000*i-174771),sq_nonneg (1000000*j-832689)]
 have step (z r : ℝ) (p : (1000000*z-r)^2≤225000000) : near19 (r/1000000) z := by
   have u : |1000000*z-r|≤15000 := by
     rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤15000),sq_abs]
     linarith only [p]
   rw [near19,abs_le]
   rw [abs_le] at u
   constructor <;> linarith only [u]
 refine ⟨⟨step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_,?_⟩,by linarith only [nn,g,hy],by linarith only [nn,g,hx]⟩
 all_goals linarith only [m,sq_nonneg (1000000*a-174771),sq_nonneg (1000000*b-281289),
   sq_nonneg (1000000*c-681191),sq_nonneg (1000000*d-832689),
   sq_nonneg (1000000*a-174771+7500),sq_nonneg (1000000*b-281289-7500),
   sq_nonneg (1000000*c-681191-7500),sq_nonneg (1000000*d-832689+7500)]
end Audit18
end
end LimitPath
