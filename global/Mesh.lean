import Sampling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry

def gridPoint (D i : ℕ) : ℝ := (i:ℝ)/D
def goodGrid (F : Profile → Prop) (v : Profile) (x z : ℝ) (D : ℕ) :=
  ∀ i : ℕ, i≤D → x<gridPoint D i → gridPoint D i<z → Best F v (gridPoint D i)
def hole (F : Profile → Prop) (v : Profile) (x z : ℝ) :=
  ∃ y : ℝ, x<y ∧ y<z ∧ ¬Best F v y

variable {F : Profile → Prop} {H D : ℕ} {v : Profile} {x z : ℝ}
theorem mesh_test (a : ∀ w, F w → Profile.allowed H w) (hp : 1≤H) (hd : 3*H-2≤D)
    (l : 0<x) (u : z<1) (s : Best F v x) (t : Best F v z) :
    hole F v x z ↔ ¬goodGrid F v x z D := by
  constructor
  · rintro ⟨y,h,k,loss⟩ check
    have d : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
    have size : 3*(H:ℝ)-2≤D := by
      have a' : 3*H≤D+2 := by omega
      linarith only [show 3*(H:ℝ)≤D+2 by exact_mod_cast a']
    let i := ⌊y*D⌋₊
    have left : (i:ℝ)≤y*D := Nat.floor_le (mul_pos (l.trans h) d).le
    have right : y*D<(i:ℝ)+1 := Nat.lt_floor_add_one _
    have within : i<D := by
      have t' : (i:ℝ)<D := left.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right (k.trans u) d])
      exact_mod_cast t'
    have dl : gridPoint D i ≤ y := (div_le_iff₀ d).mpr left
    have dr : y < gridPoint D (i+1) := (lt_div_iff₀ d).mpr (by push_cast;exact right)
    let leftEnd := max x (gridPoint D i)
    let rightEnd := min z (gridPoint D (i+1))
    have bx : Best F v leftEnd := by
      rcases lt_or_ge x (gridPoint D i) with q|q
      · rw [show leftEnd=gridPoint D i from max_eq_right q.le]
        exact check i within.le q (dl.trans_lt k)
      · rw [show leftEnd=x from max_eq_left q];exact s
    have bz : Best F v rightEnd := by
      rcases lt_or_ge (gridPoint D (i+1)) z with q|q
      · rw [show rightEnd=gridPoint D (i+1) from min_eq_right q.le]
        exact check (i+1) within (h.trans dr) q
      · rw [show rightEnd=z from min_eq_left q];exact t
    have hl : leftEnd<y := lt_of_le_of_ne (max_le h.le dl) (fun e=>loss (e ▸ bx))
    have hr : y<rightEnd := lt_min k dr
    have p : 0<leftEnd := l.trans_le (le_max_left _ _)
    have q : rightEnd<1 := lt_of_le_of_lt (min_le_left _ _) u
    have bad : ¬∀ w, F w → w.gain y ≤ v.gain y := fun j=>loss ⟨s.1,j⟩
    push_neg at bad
    obtain ⟨w,b,m⟩ := bad
    have wide := strict_width (a _ s.1) (a _ b) p hl hr q (bx.2 _ b) m (bz.2 _ b)
    have short : rightEnd-leftEnd≤1/(D:ℝ) := by
      have bound : rightEnd-leftEnd≤gridPoint D (i+1)-gridPoint D i :=
        sub_le_sub (min_le_right _ _) (le_max_right _ _)
      unfold gridPoint at bound
      rw [←sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at bound
      exact bound
    have r := (mul_le_mul_of_nonneg_right size (sub_nonneg.mpr (hl.trans hr).le)).trans
      (mul_le_mul_of_nonneg_left short d.le)
    rw [mul_one_div,div_self d.ne'] at r
    exact not_le.mpr wide r
  · intro h
    unfold goodGrid at h
    push_neg at h
    obtain ⟨i,_,m,n,w⟩ := h
    exact ⟨_,m,n,w⟩

theorem path_mesh {n : ℕ} (hn : 4≤n) (hd : 3*Path.capacity n-2≤D)
    (l : 0<x) (u : z<1) (s : Best (Path.feasible n) v x) (t : Best (Path.feasible n) v z) :
    hole (Path.feasible n) v x z ↔ ¬goodGrid (Path.feasible n) v x z D := by
  apply mesh_test Path.valid _ hd l u s t
  nlinarith only [Path.cubic n,hn,Nat.mul_le_mul_left (n^2) hn]

#print axioms mesh_test
#print axioms path_mesh
end Reentry
