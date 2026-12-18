import RateLIn
import RateLOut
import RateRIn
import RateROut
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

variable {p : ℝ}
def region16 (a b c d : ℝ) :=
  around16 (174771/1000000) a ∧ around16 (281289/1000000) b ∧
  around16 (681191/1000000) c ∧ around16 (832689/1000000) d
def zone16 (a b c d x y : ℝ) :=
  region16 a b c d ∧ around16 (174771/1000000) x ∧ around16 (832689/1000000) y

theorem gap16 {o : ℝ} (u : around16 o x) (v : around16 o y) (h : y≤x) :
    around16 (1/1000) (x-y) := by
  unfold around16 at *
  rw [abs_le] at *
  constructor <;> linarith

theorem order16 (g : region16 a b c d) : shortLeft a b c d := by
  simp only [region16,around16,abs_le] at g
  unfold shortLeft Ordered4
  constructor <;> repeat' first | constructor | linarith

theorem saves16 (hp : prob16 p) (j : zone16 a b c d x y) :
    energy (braid a b c d) p+3*p/1000*(|x-a|+|y-d|)≤energy (layout16 a b c d x y) p := by
  have i:=j
  obtain ⟨⟨ha,hb,hc,hd⟩,hx,hy⟩:=i
  have l : (3/1000)*|x-a|≤panelGain16 p a b c y y x := by
    rcases le_total a x with f|f
    · have e:=rateLIn hp ha hb hc hy hy (gap16 hx ha f)
      rw [show a+(x-a)=x by ring] at e
      rwa [abs_of_nonneg (sub_nonneg.mpr f)]
    · have e:=rateLOut hp ha hb hc hy hy (gap16 ha hx f)
      rw [show a-(a-x)=x by ring] at e
      rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr f)]
  have r : (3/1000)*|y-d|≤panelGain16 p (1-d) (1-c) (1-b) (1-x) (1-a) (1-y) := by
    have ref {u v z : ℝ} (w : around16 u z) (k : v=1-u) : around16 v (1-z) := by
      rw [k];unfold around16
      rw [show 1-z-(1-u)=u-z by ring,abs_sub_comm]
      exact w
    have a1:=ref hd (v:=167311/1000000) (by norm_num)
    have b1:=ref hc (v:=318809/1000000) (by norm_num)
    have c1:=ref hb (v:=718711/1000000) (by norm_num)
    have d1:=ref hx (v:=825229/1000000) (by norm_num)
    have e1:=ref ha (v:=825229/1000000) (by norm_num)
    rcases le_total d y with f|f
    · have e:=rateROut hp a1 b1 c1 d1 e1 (gap16 hy hd f)
      rw [show 1-d-(y-d)=1-y by ring] at e
      rwa [abs_of_nonneg (sub_nonneg.mpr f)]
    · have e:=rateRIn hp a1 b1 c1 d1 e1 (gap16 hd hy f)
      rw [show 1-d+(d-y)=1-y by ring] at e
      rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr f)]
  have g : 0≤p:=by linarith [hp.1]
  simp only [zone16,region16,around16,abs_le] at j
  have f:=collapse16 (a:=a) (b:=b) (c:=c) (d:=d) (x:=x) (y:=y) p g
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by unfold safe16;repeat' first | constructor | linarith)
    (by unfold safe16;repeat' first | constructor | linarith)
  change energy (layout16 a b c d a d) p+_≤_
  linarith only [f,mul_le_mul_of_nonneg_left (add_le_add l r) g]

theorem force16 (hp : prob16 p) (j : zone16 a b c d x y)
    (g : energy (layout16 a b c d x y) p≤energy (braid a b c d) p) :
    x=a ∧ y=d := by
  have h:=saves16 hp j
  have z : 0<3*p/1000:=by linarith [hp.1]
  have k : |x-a|+|y-d|≤0:=le_of_mul_le_mul_left (by rw [mul_zero];linarith) z
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (y-d)])),
    sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (x-a)]))⟩
#print axioms saves16
#print axioms force16
end
end LimitPath
