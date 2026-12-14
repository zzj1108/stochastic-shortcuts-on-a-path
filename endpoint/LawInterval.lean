import LawReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PathLaw
structure Verified (r : Branch) (t : ℝ) : Prop where
  phase : 0≤t ∧ t≤2
  coeff : 0≤W r t ∧ W r t≤3
  width : L r < H r
  first : ok r.init
  second : ok r.rival
  higher : 1/3 ≤ extra r r.rival
  meet : diff r r.rival t=0

theorem ends {r : Branch} {t : Quad} (h : endpoint r t = true) :
    (0≤readQ t ∧ readQ t≤2) ∧ (0≤W r (readQ t) ∧ W r (readQ t)≤3) ∧
    diff r r.rival (readQ t)=0 := by
  simp only [endpoint, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  refine ⟨⟨read_nn a,?_⟩,⟨?_,?_⟩,?_⟩
  · have hh := read_nn b
    rw [read_sub,show readQ (2,0)=2 by simp [readQ]] at hh
    linarith
  · rw [←read_weight];exact read_nn c
  · have hh := read_nn d
    rw [read_sub,read_weight,show readQ (3,0)=3 by simp [readQ]] at hh
    linarith
  · rw [←read_margin,e]
    simp [readQ]

theorem wt_aff (r : Branch) (a b t : ℝ) :
    (b-a)*W r t=(b-t)*W r a+(t-a)*W r b := by unfold W F;ring
theorem loss_aff (r : Branch) (z : Key) (a b t : ℝ) :
    (b-a)*loss r z t=(b-t)*loss r z a+(t-a)*loss r z b := by unfold loss U;ring
theorem diff_aff (r : Branch) (z : Key) (a b t : ℝ) :
    (b-a)*diff r z t=(b-t)*diff r z a+(t-a)*diff r z b := by
  unfold diff
  rw [mul_sub,loss_aff,←mul_assoc,wt_aff]
  ring

theorem branch_valid {r : Branch} {t : ℝ} (hr : r∈table)
    (hl : L r≤t) (hu : t≤H r) : Verified r t := by
  have h := List.all_eq_true.mp headers r hr
  simp only [header,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨l,w⟩,x⟩,y⟩,hi,hs⟩ := h
  have lp : (0≤L r ∧ L r≤2) ∧ (0≤W r (L r) ∧ W r (L r)≤3) ∧
      diff r r.rival (L r)=0 := ends l
  have rp : (0≤H r ∧ H r≤2) ∧ (0≤W r (H r) ∧ W r (H r)≤3) ∧
      diff r r.rival (H r)=0 := ends w
  have xx := read_nn x
  have yy := read_nn y
  rw [read_sub,read_scale,read_sub,show readQ (1,0)=1 by simp [readQ]] at xx
  rw [read_sub,read_scale,read_bonus,show readQ (1,0)=1 by simp [readQ]] at yy
  norm_num at xx yy
  have width : L r < H r := by unfold L H; linarith
  have h0 := sub_nonneg.mpr hu
  have h1 := sub_nonneg.mpr hl
  have hw := wt_aff r (L r) (H r) t
  refine ⟨⟨lp.1.1.trans hl,hu.trans rp.1.2⟩,⟨?_,?_⟩,width,hi,hs,by linarith,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr width)
    rw [hw]
    exact add_nonneg (mul_nonneg h0 lp.2.1.1) (mul_nonneg h1 rp.2.1.1)
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr width)
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_left lp.2.1.2 h0,mul_le_mul_of_nonneg_left rp.2.1.2 h1]
  · have q := diff_aff r r.rival (L r) (H r) t
    rw [lp.2.2,rp.2.2,mul_zero,mul_zero,add_zero] at q
    exact (mul_eq_zero.mp q).resolve_left (sub_pos.mpr width).ne'

def slack (r : Branch) (t : ℝ) := min (t-L r) (H r-t)
def Good (r : Branch) (z : Key) (t : ℝ) :=
  0≤diff r z t ∧ 0≤loss r z t ∧ (z ≠ r.init → slack r t≤loss r z t)

theorem small_good {r : Branch} {t : ℝ} (hr : r∈table)
    (hl : L r≤t) (hu : t≤H r)
    {z : Key} (ha : audit r z = true) : Good r z t := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨al,ar⟩,bl⟩,br⟩,g⟩ := ha
  have h₁ := read_nn al
  have h₂ := read_nn ar
  have h₃ := read_nn bl
  have h₄ := read_nn br
  rw [read_gap] at h₁ h₂
  rw [read_margin] at h₃ h₄
  have w := sub_pos.mpr (branch_valid hr hl hu).width
  have l := sub_nonneg.mpr hl
  have u := sub_nonneg.mpr hu
  refine ⟨?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ w
    rw [diff_aff]
    exact add_nonneg (mul_nonneg u h₃) (mul_nonneg l h₄)
  · apply nonneg_of_mul_nonneg_right _ w
    rw [loss_aff]
    exact add_nonneg (mul_nonneg u h₁) (mul_nonneg l h₂)
  · intro ne
    have q := read_nn (g.resolve_left ne)
    rw [read_sub,read_add,read_gap,read_gap,read_sub] at q
    apply le_of_mul_le_mul_left _ w
    rw [loss_aff]
    have cmp : H r-L r ≤ loss r z (L r)+loss r z (H r) := sub_nonneg.mp q
    rw [mul_comm (H r-L r)]
    refine (mul_le_mul_of_nonneg_left cmp (le_min l u)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) h₁)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) h₂)
end PathLaw
