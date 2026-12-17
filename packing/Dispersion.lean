import States
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section

def R (u : Trio) := radius (u 0)+radius (u 1)+radius (u 2)
def diam (u : Trio) := max (delta (u 0) (u 1)) (max (delta (u 0) (u 2)) (delta (u 1) (u 2)))

theorem rad_nn (e : Edge) : 0≤radius e := delta_nn _ _
theorem R_nn (u : Trio) : 0≤R u :=
  add_nonneg (add_nonneg (rad_nn _) (rad_nn _)) (rad_nn _)
theorem diam_le (u : Trio) : diam u≤R u := by
  have q (i j : Fin 3) : delta (u i) (u j)≤radius (u i)+radius (u j) := by
    unfold radius;rw [delta_sym (u j) anchor];exact delta_tri _ _ _
  unfold diam R
  rw [max_le_iff,max_le_iff]
  exact ⟨by linarith [q 0 1,rad_nn (u 2)],by linarith [q 0 2,rad_nn (u 1)],
    by linarith [q 1 2,rad_nn (u 0)]⟩

theorem singles {u : Trio} (h : u∈box 3) : R u^2/24 ≤ S u-3*single anchor := by
  unfold S R
  linarith only [coercive (valid_of_mem h 0),coercive (valid_of_mem h 1),
    coercive (valid_of_mem h 2),sq_nonneg (radius (u 0)-radius (u 1)),
    sq_nonneg (radius (u 0)-radius (u 2)),sq_nonneg (radius (u 1)-radius (u 2))]

theorem same_score (e : Edge) (i : Fin 3) (l : Labels) :
    score (fun _=>e) (i::l) = single e := by
  apply le_antisymm (cheaper (i:=i) (by simp))
  have h : ∀ x y, onlyEdge e x y ≤ metric (fun _ : Fin 3=>e) 0 (i::l) x y + 0 := by
    intro x y
    rw [add_zero]
    exact maximal _ _ (inserted initial le_rfl _ _) (keep _ _ _ _) (fun _ _=>toll initial _ _ _) x y
  simpa only [add_zero] using area_le (edge_reg e) (regular _ _ le_rfl) h

theorem compare_state (u : Trio) (i : Fin 3) (l : Labels) {e : Edge} (he : valid e) :
    single anchor ≤ score u (i::l) + total (fun j=>delta (u j) e) (i::l) := by
  have h : shift (fun _=>e) u = fun j=>delta (u j) e := by
    funext j;unfold shift delta;rw [abs_sub_comm e.2]
  rw [← h]
  have t := area_le (regular (fun _=>e) (i::l) le_rfl) (regular u (i::l) le_rfl)
    (state_shift _ _ (i::l) le_rfl)
  exact (anchor_min he).trans ((same_score e i l).symm.le.trans t)

theorem at_center (u : Trio) :
    3*single anchor-T u ≤ 2*R u ∧ single anchor-U u ≤ R u := by
  have h (i : Fin 3) (l : Labels) := compare_state u i l anchor_valid
  have a := h 0 [1]
  have b := h 0 [2]
  have c := h 1 [2]
  have d := h 0 [1,2]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at a b c d
  unfold R T U radius
  constructor <;> linarith only [a,b,c,d]

theorem at_label {u : Trio} (hu : u∈box 3) :
    3*single anchor-T u ≤ 3*diam u ∧ single anchor-U u ≤ 2*diam u := by
  have h (i : Fin 3) (l : Labels) := compare_state u i l (valid_of_mem hu i)
  have t (e : Edge) : delta e e=0 := by simp [delta]
  have a := h 0 [1]
  have b := h 0 [2]
  have c := h 1 [2]
  have d := h 0 [1,2]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,t,zero_add] at a b c d
  have g : delta (u 0) (u 1)≤diam u ∧ delta (u 0) (u 2)≤diam u ∧ delta (u 1) (u 2)≤diam u :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  rw [delta_sym (u 0) (u 1),delta_sym (u 0) (u 2),delta_sym (u 1) (u 2)] at g
  unfold T U
  constructor <;> linarith only [g,a,b,c,d]

theorem repeated (p : ℝ) : energy (fun _ : Fin 3=>anchor) p=refCost p := by
  have h := expansion (fun _ : Fin 3=>anchor) p
  simp only [S,T,U,same_score] at h
  linarith only [h]

theorem lower_cost {u : Trio} (hu : u∈box 3) {p : ℝ} (hp : Prob p) :
    p*(1-p)^2*(R u^2/24) - p^2*(2-p)*R u ≤ energy u p-refCost p ∧
    -(p^2*(3-p)*diam u) ≤ energy u p-refCost p := by
  have x := hp.1
  have y := sub_nonneg.mpr hp.2
  have a := mul_le_mul_of_nonneg_left (singles hu) (by positivity : 0≤p*(1-p)^2)
  have t := mul_le_mul_of_nonneg_left (at_center u).1 (by positivity : 0≤p^2*(1-p))
  have z := mul_le_mul_of_nonneg_left (at_center u).2 (by positivity : 0≤p^3)
  have t' := mul_le_mul_of_nonneg_left (at_label hu).1 (by positivity : 0≤p^2*(1-p))
  have z' := mul_le_mul_of_nonneg_left (at_label hu).2 (by positivity : 0≤p^3)
  constructor
  · linarith only [a,t,z,expansion u p]
  · linarith only [a,t',z',expansion u p,show 0≤p*(1-p)^2*(R u^2/24) by positivity]

theorem bounds {u : Trio} {p : ℝ} (h : 0<p) (g : p≤1) (hu : Best u p) :
    9*p ≤ 2000*(3-p)*diam u ∧ (1-p)^2*R u < 24*p*(2-p) := by
  have a := advantage ⟨h.le,g⟩ hu
  obtain ⟨x,y⟩ := lower_cost hu.1 ⟨h.le,g⟩
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0<p^2)
    linarith only [a,y]
  · by_contra! j
    have r := mul_le_mul_of_nonneg_right j (mul_nonneg h.le (R_nn u))
    linarith only [r,x,a,show 0<p^3 by positivity]

theorem spread {u : Trio} {p : ℝ} (h : 0<p) (g : p≤1) (hu : Best u p) :
    3*p/2000 ≤ diam u ∧ diam u≤R u ∧ (1-p)^2*R u < 48*p := by
  obtain ⟨a,b⟩ := bounds h g hu
  have x : 0≤diam u := (delta_nn (u 0) (u 1)).trans (le_max_left _ _)
  exact ⟨by linarith [mul_nonneg h.le x],diam_le u,by linarith [sq_nonneg p]⟩
#print axioms repeated
#print axioms lower_cost
#print axioms bounds
#print axioms spread
end
end LimitPath
