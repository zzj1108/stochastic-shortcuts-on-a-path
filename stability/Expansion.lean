import Coeffs
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {e f : Edge} {u : Trio}

def SmallP (p : ℝ) := 0<p ∧ p≤1/1000
def Localized (u : Trio) (p : ℝ) := u∈box 3 ∧ ∀ i,radius (u i)≤60*p
def quadCost (e : Edge) := aa*(dt e)^2 + bb*(dz e)^2
def approx (u : Trio) (p : ℝ) := p*(quadCost (u 0)+quadCost (u 1)+quadCost (u 2))-
  p^2*(mainPair (u 0) (u 1)+mainPair (u 0) (u 2)+mainPair (u 1) (u 2))

theorem localized_opt (hp : SmallP p) (hu : Best u p) : Localized u p := by
  have h := R_nn u
  have z : R u≤60*p := by
    have s := (spread hp.1 (by linarith [hp.2]) hu).2.2
    have j : 4/5≤(1-p)^2 := by nlinarith [hp.2]
    linarith [mul_le_mul_of_nonneg_right j h]
  refine ⟨hu.1,?_⟩
  intro i
  have x:=rad_nn (u 0)
  have y:=rad_nn (u 1)
  have w:=rad_nn (u 2)
  unfold R at z
  have t : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases t with rfl|rfl|rfl <;> linarith

theorem rad_eq (e : Edge) : radius e=max |dt e| |dz e| := rad_shape _ _
theorem rad_end {r : ℝ} (h : radius e≤r) : NearEnd e r := by
  change |e.1-A|+|e.2-B|≤r at h
  exact ⟨by linarith [abs_nonneg (e.2-B)],by linarith [abs_nonneg (e.1-A)]⟩

theorem single_dev (he : valid e) :
    single e-single anchor=quadCost e-(dt e)^3/12+dt e*(dz e)^2/2 := by
  obtain ⟨a,b⟩:=e
  rw [gap_formula he]
  unfold quadCost aa bb dt dz
  ring

theorem small_single (hp : SmallP p) (he : valid e) (h : radius e≤60*p) :
    |p*(1-p)*(single e-single anchor)-p*quadCost e|≤140000*p^4 := by
  have m:=hp.1
  have l : 0≤1-p := by linarith [hp.2]
  have x:=max_le_iff.mp ((rad_eq e) ▸ h : max |dt e| |dz e|≤60*p)
  have d : (dt e)^2≤(60*p)^2 := by nlinarith [x.1,sq_abs (dt e),abs_nonneg (dt e)]
  have z : (dz e)^2≤(60*p)^2 := by nlinarith [x.2,sq_abs (dz e),abs_nonneg (dz e)]
  obtain ⟨a,b,c,g,_⟩:=param
  have q : |quadCost e|≤2*(60*p)^2 := by
    unfold quadCost
    have ha : 0≤aa := by linarith
    have hb : 0≤bb := by linarith
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_of_le_one_left (sq_nonneg (dt e)) b,mul_le_of_le_one_left (sq_nonneg (dz e)) g]
  have t : |(dt e)^3|≤(60*p)^3 := by
    rw [← pow_abs];exact pow_le_pow_left₀ (abs_nonneg _) x.1 _
  have u : |dt e*(dz e)^2|≤(60*p)^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (dz e))]
    exact (mul_le_mul x.1 z (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [single_dev he,show p*(1-p)*(quadCost e-(dt e)^3/12+dt e*(dz e)^2/2)-p*quadCost e=
      -(p^2*quadCost e)-p*(1-p)/12*(dt e)^3+p*(1-p)/2*(dt e*(dz e)^2) by ring]
  have j:=mul_le_mul_of_nonneg_left q (sq_nonneg p)
  have k:=mul_le_mul_of_nonneg_left t (by positivity : 0≤p*(1-p)/12)
  have y:=mul_le_mul_of_nonneg_left u (by positivity : 0≤p*(1-p)/2)
  have a1 := abs_sub (-(p^2*quadCost e)) (p*(1-p)/12*(dt e)^3)
  rw [abs_neg,abs_mul,abs_mul (p*(1-p)/12),abs_of_nonneg (sq_nonneg p),
      abs_of_nonneg (by positivity : 0≤p*(1-p)/12)] at a1
  apply (abs_add_le _ _).trans
  rw [abs_mul (p*(1-p)/2),abs_of_nonneg (by positivity : 0≤p*(1-p)/2)]
  linarith only [a1,j,k,y,show 0≤p^5 by positivity,show 0≤p^4 by positivity]

theorem small_pair (hp : SmallP p) (h : radius e≤60*p) (g : radius f≤60*p) :
    |p^2*(1-p)*unit (row e f)-p^2*mainPair e f|≤1160000*p^4 := by
  have a:=hp.1
  have w : Window e f (60*p) := ⟨by positivity,by linarith [hp.2],rad_end h,rad_end g⟩
  have t := iv_abs (by norm_num : (0:ℝ)≤1) (row_continuous e f)
    (fun x _ _=>row_small w x)
  have q : |unit (row e f)|≤4*(60*p) := by simpa only [sub_zero,one_mul] using t
  rw [show p^2*(1-p)*unit (row e f)-p^2*mainPair e f=
    p^2*(unit (row e f)-mainPair e f)-p^3*unit (row e f) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (p^3),abs_of_nonneg (sq_nonneg p),abs_of_nonneg (by positivity : 0≤p^3)]
  linarith only [mul_le_mul_of_nonneg_left (pair_error w) (sq_nonneg p),
    mul_le_mul_of_nonneg_left q (by positivity : 0≤p^3),show 0≤p^4 by positivity]

theorem U_bound (h : Localized u p) : |U u-single anchor|≤180*p := by
  have a : R u≤180*p := by unfold R;linarith only [h.2 0,h.2 1,h.2 2]
  have t := compare_list u (fun _=>anchor) [0,1,2]
  rw [same_score] at t
  change U u-single anchor ≤ total (fun j=>radius (u j)) [0,1,2] at t
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at t
  have k : U u - single anchor ≤ R u := by unfold R;linarith only [t]
  rw [abs_le]
  exact ⟨by linarith only [a,(at_center u).2],k.trans a⟩

theorem pair_link (u : Trio) (i j : Fin 3) :
    unit (row (u i) (u j))=(single (u i)+single (u j))/2-score u [i,j] := by
  rw [saving]
  unfold score
  change _ = _ - area (two (u j) (u i))
  rw [show two (u i) (u j)=two (u j) (u i) from funext fun x=>funext (two_symm _ _ x)]

theorem scaled_error (hp : SmallP p) (h : Localized u p) :
    |energy u p-refCost p-approx u p|≤4000000*p^4 := by
  have t (i : Fin 3) := abs_le.mp (small_single hp (valid_of_mem h.1 i) (h.2 i))
  have z (i j : Fin 3) := abs_le.mp (small_pair hp (h.2 i) (h.2 j))
  simp only [pair_link] at z
  have g := hp.1
  have v := abs_le.mp (U_bound h)
  have a := mul_le_mul_of_nonneg_left v.1 (by positivity : 0≤p^3)
  have b := mul_le_mul_of_nonneg_left v.2 (by positivity : 0≤p^3)
  rw [expansion,abs_le]
  unfold approx S T
  constructor <;> linarith only [a,b,t 0,t 1,t 2,z 0 1,z 0 2,z 1 2,show 0≤p^4 by positivity]
#print axioms scaled_error
end
end LimitPath
