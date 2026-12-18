import Variation
import SingleMove
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {e f g j : Edge} {u v : Trio} {p d : ℝ}

def CloseTo (u : Trio) (p : ℝ) := u∈box 3 ∧ ∀ i, radius (u i)≤4*p
def Steps (u v : Trio) (d : ℝ) := ∀ i, delta (u i) (v i) ≤ d

theorem pair_terms (hp : SmallP p) (w : Slide e f g j (4*p) d) :
    |p^2*(1-p)*(unit (row e f)-unit (row g j))-p^2*(mainPair e f-mainPair g j)|≤1800*p^3*d := by
  have t : unit (diffRow e f g j)=unit (row e f)-unit (row g j) := by
    rw [show diffRow e f g j=_ from funext (diff_row e f g j)]
    exact intervalIntegral.integral_sub ((row_continuous e f).intervalIntegrable _ _)
      ((row_continuous g j).intervalIntegrable _ _)
  have q : |unit (diffRow e f g j)|≤4*d := by
    have k:=iv_abs (by norm_num : (0:ℝ)≤1) (diff_regular e f g j) (fun x _ _=>w.rows x)
    simpa only [sub_zero,one_mul] using k
  rw [← t,abs_le]
  have a:=hp.1
  have b:=w.nn
  have z:=abs_le.mp (pair_slide w)
  have s:=abs_le.mp q
  constructor <;>linarith only [mul_le_mul_of_nonneg_left z.1 (sq_nonneg p),
    mul_le_mul_of_nonneg_left z.2 (sq_nonneg p),
    mul_le_mul_of_nonneg_left s.1 (by positivity : 0≤p^3),
    mul_le_mul_of_nonneg_left s.2 (by positivity : 0≤p^3),show 0≤p^3*d by positivity]

theorem all_slide (h : Steps u v d) : U u-U v≤3*d := by
  have t := compare_list u v [0,1,2]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at t
  unfold U
  linarith only [t,h 0,h 1,h 2]

theorem energy_slide (hp : SmallP p) (a : CloseTo u p) (b : CloseTo v p) (h : Steps u v d) :
    energy u p-energy v p ≤ approx u p-approx v p + 5600*p^3*d := by
  have t (i : Fin 3) := (abs_le.mp (one_slide hp (valid_of_mem a.1 i) (valid_of_mem b.1 i)
    (a.2 i) (b.2 i) (h i))).2
  have s:=hp.1
  have l:0≤d:=(delta_nn _ _).trans (h 0)
  have z (i j : Fin 3) := (abs_le.mp (pair_terms hp (show Slide (u i) (u j) (v i) (v j) (4*p) d from
    ⟨⟨by positivity,by linarith [hp.2],rad_end (a.2 i),rad_end (a.2 j)⟩,
     ⟨by positivity,by linarith [hp.2],rad_end (b.2 i),rad_end (b.2 j)⟩,h i,h j⟩))).1
  simp only [pair_link] at z
  have x:=expansion u p
  have y:=expansion v p
  unfold S T at x y
  unfold approx
  linarith only [x,y,t 0,t 1,t 2,z 0 1,z 0 2,z 1 2,
    mul_le_mul_of_nonneg_left (all_slide h) (by positivity : 0≤p^3),show 0≤p^3*d by positivity]

theorem compare_excess (hp : SmallP p) (a : CloseTo u p) (b : CloseTo v p) (h : Steps u v d)
    (o : Best u p) : excess u p ≤ excess v p + 5600*p^3*d := by
  have y:Steps v u d:=fun i=>by rw [delta_sym];exact h i
  unfold excess
  linarith only [o.2 v b.1,energy_slide hp b a y]
#print axioms energy_slide
#print axioms compare_excess
end
end LimitPath
