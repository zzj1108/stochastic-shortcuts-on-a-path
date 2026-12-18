import TubeRates34
import Localize19
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33

variable {p : ℝ} {w : Trio}
theorem cap34 {m : ℝ} (hp : prob16 p) (hw : Almost w p) (h : limit19 w m) : m≤1400000000 := by
 obtain ⟨g0,g1,g2,h2,h3,h4⟩:=trials19
 obtain ⟨i,j,k,r,s⟩:=h
 have cmp (v : Trial15) (a b : ℝ) (l : a/100≤p) (u : p≤b/100) (o : a<b)
    (x : m-1350000000≤price19 a a w-price19 a a v.plan)
    (y : m-1350000000≤price19 a b w-price19 a b v.plan)
    (z : m-1350000000≤price19 b b w-price19 b b v.plan) : m≤1400000000 := by
   let f := (192*10^12:ℝ)
   have t : m-1350000000 ≤ mix19 p p (f*(S w-S v.plan)) (f*(T w-T v.plan)) (f*(U w-U v.plan)) := by
     apply controls19 l u (by linarith)
     all_goals unfold price19 at x y z; unfold mix19 at x y z ⊢; dsimp only [f]; linarith only [x,y,z]
   have zero : curve (S w-S v.plan) (T w-T v.plan) (U w-U v.plan) p ≤ 1/4000000 := by
     apply le_of_mul_le_mul_left _ (show 0<p by linarith [hp.1])
     rw [← profile]
     have e:=hw.2 _ v.valid
     unfold radius at e
     linarith only [e,hp.1]
   unfold curve at zero
   unfold mix19 at t
   dsimp only [f] at t
   linarith only [zero,t]
 rcases le_total p (25/100) with a|a
 · apply cmp lo19 24 25 (by linarith [hp.1]) a (by norm_num) <;> linarith only [i,j,k,g0,g1,g2]
 · apply cmp hi19 25 26 a (by linarith [hp.2]) (by norm_num) <;> linarith only [k,r,s,h2,h3,h4]

#print axioms cap34

end Tube34
end
end LimitPath
namespace LimitPath
noncomputable section

def near34 (z x : ℝ) := |x-z|≤153/10000
def region34 (a b c d : ℝ) :=
 near34 (174771/1000000) a ∧ near34 (281289/1000000) b ∧
 near34 (681191/1000000) c ∧ near34 (832689/1000000) d ∧ b-a+14/1000≤d-c
def zone34 (a b c d x y : ℝ) := region34 a b c d ∧
 |x-a|≤56/10000 ∧ |y-d|≤56/10000
def Inside34 (w : Trio) := ∃ i j k : Fin 3, Order3 i j k ∧ ∃ a b c d x y : ℝ,
 zone34 a b c d x y ∧ Matching (layout16 a b c d x y) w i j k
theorem order34 {a b c d : ℝ} (g : region34 a b c d) : shortLeft a b c d := by
 simp only [region34,near34,abs_le] at g
 unfold shortLeft Ordered4
 repeat' first | constructor | linarith
namespace Audit18
open Tube34
variable {a b c d e f p : ℝ} {v : V} {w : Trio}
theorem exclusion34 (g : p7.val v=1) (hp : prob16 p) (hw : Almost w p)
 (h : limit19 w ((fee19 true).val v)) : False := by
 have q:=cap34 hp hw h
 norm_num [fee19,Cub.val,g] at q

theorem close34 {l m n : ℝ} (co : Coords (vec a b c d e f l m n) a b c d e f)
 (hp : prob16 p) (hw : Almost w p)
 (h : limit19 w ((fee19 false).val (vec a b c d e f l m n))) :
 6*penaltyR a b c d e f+250000000000*((b-a)+(f-e))≤1400000000 := by
 have q:=cap34 hp hw h
 change (Cub.add (.sc 6 penalty) (.sc 250000000000 spreadC19)).val (vec a b c d e f l m n) ≤ 1400000000 at q
 simp only [Cub.val,spreadC19,Lin.val,penV co,co.2.2.2.2.2.2] at q
 push_cast at q
 rw [show vec a b c d e f l m n 1=b-a from rfl,
     show vec a b c d e f l m n 5=f-e from rfl] at q
 linarith only [q]

theorem patch34 {i j x0 y0 : ℝ}
 (g : 6*penaltyR i a b c d j+250000000000*(|x0-a|+|y0-d|)≤1400000000) :
 zone34 a b c d x0 y0 := by
 unfold penaltyR at g
 have nn : 0≤(1000000*i-174771)^2+(1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2+(1000000*j-832689)^2 := by positivity
 have hx := abs_nonneg (x0-a)
 have hy := abs_nonneg (y0-d)
 have m : (1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2≤234090000 := by
   linarith only [g,hx,hy,sq_nonneg (1000000*i-174771),sq_nonneg (1000000*j-832689)]
 have step (z r : ℝ) (p : (1000000*z-r)^2≤234090000) : near34 (r/1000000) z := by
   have u : |1000000*z-r|≤15300 := by
     rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤15300),sq_abs]
     linarith only [p]
   rw [near34,abs_le]
   rw [abs_le] at u
   constructor <;> linarith only [u]
 refine ⟨⟨step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_,?_⟩,by linarith only [nn,g,hy],by linarith only [nn,g,hx]⟩
 all_goals linarith only [m,sq_nonneg (1000000*a-174771),sq_nonneg (1000000*b-281289),
   sq_nonneg (1000000*c-681191),sq_nonneg (1000000*d-832689),
   sq_nonneg (1000000*a-174771+7650),sq_nonneg (1000000*b-281289-7650),
   sq_nonneg (1000000*c-681191-7650),sq_nonneg (1000000*d-832689+7650)]
end Audit18
end
end LimitPath
