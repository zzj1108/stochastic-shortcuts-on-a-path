import Bridge18
import Fold16
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
variable {v : V} {a b c d e f : ℝ} {s t : Cub} {w : Trio} {k : ℤ}
def cutoff : ℝ := 2499918307/10000000000
def penaltyR (a b c d e f : ℝ) :=
 (1000000*a-174771)^2+(1000000*b-174771)^2+(1000000*c-281289)^2+
 (1000000*d-681191)^2+(1000000*e-832689)^2+(1000000*f-832689)^2
theorem penV (o : Coords v a b c d e f) : penalty.val v=penaltyR a b c d e f := by
 obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=o
 simp only [penalty,distC,Cub.val,dfV,Lin.val,h1,h2,h3,h4,h5,h6,h7,penaltyR]
 push_cast
 ring
theorem budget (o : Coords v a b c d e f) (h : 0≤(goalC s t k).val v)
 (hs : s.val v=12*S w) (ht : t.val v=12*T w) (hu : fuseC.val v≤12*U w) :
 penaltyR a b c d e f ≤ 2000000000000*768*(energy w (1/4)-1/4)+k := by
 have g := o.2.2.2.2.2.2
 simp only [goalC,Cub.val,hs,ht,penV o,g] at h
 push_cast at h
 have z := expansion w (1/4)
 unfold refCost at z
 rw [straight_area] at z
 linarith only [z,h,hu]
theorem away (h : penaltyR a b c d e f ≤ 2000000000000*768*(energy w (1/4)-1/4)+
    ((-87451100000:ℤ):ℝ)) (q : energy w (1/4)≤cutoff) : False := by
 unfold cutoff at q
 unfold penaltyR at h
 push_cast at h
 linarith only [h,q,sq_nonneg (1000000*a-174771),sq_nonneg (1000000*b-174771),
  sq_nonneg (1000000*c-281289),sq_nonneg (1000000*d-681191),
  sq_nonneg (1000000*e-832689),sq_nonneg (1000000*f-832689)]
theorem narrow (h : penaltyR a b c d e f ≤ 2000000000000*768*(energy w (1/4)-1/4)+
    ((12548900000:ℤ):ℝ)) (q : energy w (1/4)≤cutoff) :
 around16 (174771/1000000) a ∧ around16 (174771/1000000) b ∧
 around16 (281289/1000000) c ∧ around16 (681191/1000000) d ∧
 around16 (832689/1000000) e ∧ around16 (832689/1000000) f := by
 unfold cutoff at q
 unfold penaltyR at h
 push_cast at h
 have step (x n : ℝ) (p : (1000000*x-n)^2 ≤ 1000000) : around16 (n/1000000) x := by
   have g : |1000000*x-n| ≤ 1000 := by
     rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1000),sq_abs]
     linarith only [p]
   rw [around16,abs_le]
   rw [abs_le] at g
   constructor <;> linarith only [g]
 refine ⟨step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_⟩ <;>
  linarith only [h,q,sq_nonneg (1000000*a-174771),sq_nonneg (1000000*b-174771),
    sq_nonneg (1000000*c-281289),sq_nonneg (1000000*d-681191),
    sq_nonneg (1000000*e-832689),sq_nonneg (1000000*f-832689)]
def Inside (w : Trio) := ∃ i j k : Fin 3, Order3 i j k ∧ ∃ a b c d x y : ℝ,
 zone16 a b c d x y ∧ Matching (layout16 a b c d x y) w i j k

theorem vanishX {x y z s : Lin} (r : ℤ)
 (h : s.val v=min (x.val v) (min (y.val v) (z.val v))) :
 (Cub.tri (df x s) (df z s) (.sc r (df y s))).val v=0 := by
 simp only [Cub.val,Lin.val,dfV]
 rcases min_choice (x.val v) (min (y.val v) (z.val v)) with e|e
 · simp [h.trans e]
 · rcases min_choice (y.val v) (z.val v) with f|f <;> simp [h.trans (e.trans f)]
theorem vanishN {x z s : Lin} (r : Lin) (h : s.val v=min (x.val v) (z.val v)) :
 (Cub.tri (df x s) (df z s) r).val v=0 := by
 simp only [Cub.val,dfV]
 rcases min_choice (x.val v) (z.val v) with e|e <;> simp [h.trans e]
end Audit18
end
end LimitPath
