import SmallLaw
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Finset
namespace PathLaw
theorem cut_loss {a b s c e : ℝ} (he : 0≤e)
    (good : 1/2≤s ∨ s≤ -1/2 ∨ s=0 ∧ (c≤0 ∨ e<c)) :
    cut a b s c≤cut (a+e) (b-e) s (c-e)+3*e := by
  unfold cut
  rcases good with p|p|⟨p,q⟩
  · have v : 0<s := by linarith
    rw [if_pos v,if_pos v]
    have u : c/s≤(c-e)/s+2*e := by
      rw [div_le_iff₀ v,add_mul,div_mul_cancel₀ _ v.ne']
      nlinarith
    have g : min b (c/s)≤min (b-e) ((c-e)/s)+2*e := by
      rcases min_choice (b-e) ((c-e)/s) with h|h <;> rw [h] <;>
        linarith [min_le_left b (c/s),min_le_right b (c/s)]
    apply max_le <;> linarith [le_max_left 0 (min (b-e) ((c-e)/s)-(a+e)),
      le_max_right 0 (min (b-e) ((c-e)/s)-(a+e))]
  · have v : s<0 := by linarith
    simp only [if_neg (not_lt.mpr v.le),if_pos v]
    have u : (c-e)/s≤c/s+2*e := by
      rw [div_le_iff_of_neg v,add_mul,div_mul_cancel₀ _ v.ne]
      nlinarith
    have g : max (a+e) ((c-e)/s)≤max a (c/s)+2*e := by
      apply max_le <;> linarith [le_max_left a (c/s),le_max_right a (c/s)]
    apply max_le <;> linarith [le_max_left 0 (b-e-max (a+e) ((c-e)/s)),
      le_max_right 0 (b-e-max (a+e) ((c-e)/s))]
  · subst s
    simp only [lt_self_iff_false,if_false]
    rcases q with h|h
    · rw [if_neg (not_lt.mpr h),if_neg (by linarith : ¬0<c-e)];linarith
    rw [if_pos (by linarith : 0<c),if_pos (by linarith : 0<c-e)]
    apply max_le <;> linarith [le_max_left 0 (b-e-(a+e)),le_max_right 0 (b-e-(a+e))]

theorem slopes {o : Bool} {r : Branch} (h : r∈rows o) :
    1/2≤gradient r ∨ gradient r≤ -1/2 ∨ gradient r=0 ∧ offset r=atom := by
  cases o
  · simp only [rows,Bool.false_eq_true,if_false,evenRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · left;norm_num [gradient,e0,readQ];linarith [rb.1]
    · right;left;norm_num [gradient,e1,readQ];linarith [rb.1]
    · left;norm_num [gradient,e2,readQ];linarith [rb.1]
    · left;norm_num [gradient,e3,readQ];linarith [rb.1]
  · simp only [rows,if_true,oddRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · right;right;norm_num [gradient,offset,readQ,o0,atom]
    · left;norm_num [gradient,o1,readQ];linarith [rb.1]
    · right;right;norm_num [gradient,offset,readQ,o2,atom]

theorem mass_loss {o : Bool} {r : Branch} (h : r∈rows o) {e y d : ℝ}
    (he : 0≤e) (hu : e≤1) (hy : y≤R) (hd : d=1 ∨ d= -1) :
    mass r d y 0≤mass r d y e+2*e := by
  have a : 1/2≤d*gradient r ∨ d*gradient r≤ -1/2 ∨
      d*gradient r=0 ∧ (d*(y-offset r)≤0 ∨ e<d*(y-offset r)) := by
    rcases slopes h with l|l|⟨l,q⟩
    · rcases hd with rfl|rfl
      · left;linarith
      · right;left;linarith
    · rcases hd with rfl|rfl
      · right;left;linarith
      · left;linarith
    · right;right;rw [l,mul_zero,q,atom]
      refine ⟨rfl,?_⟩
      rcases hd with rfl|rfl
      · left;linarith [rb.1]
      · right;linarith [rb.1]
  simp only [mass,add_zero,sub_zero]
  linarith only [he,cut_loss (a:=L r) (b:=H r) he a]

theorem trimmed_error {r : Branch} {e : ℝ} (hl : 0≤L r) (hh : H r≤2)
    (he : 0≤e) (d y u : ℝ) (n k : ℕ) (hn : n≤2^k) :
    |(∑ i ∈ range n, ind (inside r d y e (phase u i))) - n*mass r d y e|≤64*k+8 := by
  have eq : mass r d y e=max 0 (upper r d y e-lower r d y e)/2 := by
    rw [mass,cut_eq];rfl
  rw [eq]
  by_cases h : lower r d y e<upper r d y e
  · have a := belongs (r:=r) (dir:=d) (y:=y) (e:=e) (t:=lower r d y e) ⟨le_rfl,h⟩
    have b : upper r d y e≤H r-e := by
      by_contra! g
      have l : inside r d y e (H r-e) := ⟨a.2.1.le,g⟩
      exact (lt_irrefl _) (belongs l).2.1
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    exact zone_discrepancy k n hn u _ _ (by linarith [a.1]) h.le (by linarith)
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    have eq0 (i : ℕ) : ind (inside r d y e (phase u i))=0 := by
      apply if_neg
      intro hh
      exact h (lt_of_le_of_lt hh.1 hh.2)
    simp only [eq0,sum_const_zero,zero_div,mul_zero,sub_zero,abs_zero]
    positivity
end PathLaw
