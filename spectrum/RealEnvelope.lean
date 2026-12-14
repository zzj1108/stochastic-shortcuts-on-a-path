import Orders
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Shortcuts.Spectrum

/-- The real expected saving, after division by a positive probability. -/
def line (s : Profile) (x : ℝ) := (1-x)*s.solo + x*s.joint

theorem real_transition {n : ℕ} {p : ℝ} (hp : Threshold n p) :
    0<p ∧ p<1 ∧ ∃ a b, Initial n a ∧ Feasible n b ∧
    (∀ s, Feasible n s → ∀ x : ℝ, 0≤x → x≤p → line s x ≤ line a x) ∧
    line a p = line b p ∧ (∀ x : ℝ, p<x → line a x < line b x) := by
  obtain ⟨a,b,L,H,c,eq⟩ := hp
  have hl : 0<(L:ℝ) := by exact_mod_cast c.positive.1
  have hh : 0<(H:ℝ) := by exact_mod_cast c.positive.2
  have pd : 0<(L:ℝ)+H := by positivity
  have he := (eq_div_iff pd.ne').mp eq
  have pp : 0<p := by rw [eq]; positivity
  have diff (x : ℝ) : line b x - line a x = x*((L:ℝ)+H)-L := by
    unfold line
    rw [c.soloDiff,c.jointDiff]
    push_cast
    ring
  refine ⟨pp,?_,a,b,cert_initial c,c.attainB,?_,?_,?_⟩
  · rw [eq,div_lt_iff₀ pd]
    linarith
  · rintro s ⟨e,f,v,rfl⟩ x hx hxp
    obtain ⟨solo,env⟩ := c.envelope e f v
    let s := profile e f
    have e₀ : (s.solo:ℝ)≤a.solo := by exact_mod_cast solo
    have e₁ : (H:ℝ)*s.solo+(L:ℝ)*s.joint ≤ (H:ℝ)*a.solo+(L:ℝ)*a.joint := by
      unfold score at env
      exact_mod_cast env
    have u : 0≤(L:ℝ)-x*((L:ℝ)+H) := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hxp pd.le).trans_eq he)
    change line s x ≤ line a x
    apply le_of_mul_le_mul_left _ hl
    unfold line
    linarith only [mul_le_mul_of_nonneg_left e₀ u,mul_le_mul_of_nonneg_left e₁ hx]
  · linarith only [he,diff p]
  · intro x hx
    linarith only [he,diff x,mul_lt_mul_of_pos_right hx pd]

theorem threshold_unique {n : ℕ} {p q : ℝ} (hp : Threshold n p) (hq : Threshold n q) : p=q := by
  have cmp {u v : ℝ} (hu : Threshold n u) (hv : Threshold n v) : v≤u := by
    obtain ⟨pu,_,a,b,ia,fb,_,_,later⟩ := real_transition hu
    obtain ⟨_,_,s,_,is,_,opts,_,_⟩ := real_transition hv
    by_contra! huv
    have h₃ := opts b fb v (pu.trans huv).le le_rfl
    have ht := ia.top s is.attained
    have ht' := is.top a ia.attained
    have es := Nat.le_antisymm ht ht'
    have et := Nat.le_antisymm (ia.tie s is.attained es) (is.tie a ia.attained es.symm)
    have same : line s v = line a v := by unfold line; rw [es,et]
    exact (not_lt_of_ge (h₃.trans_eq same)) (later v huv)
  exact le_antisymm (cmp hq hp) (cmp hp hq)

#print axioms real_transition
#print axioms threshold_unique
end Shortcuts.Spectrum
