import LawEnvelope
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PathLaw
def key (i u j v : ℤ) : Key := ⟨i+j,|i-j|,|u-v|,|u+v|⟩

theorem key_ok {i u j v : ℤ} (hi : i%2=u%2) (hj : j%2=v%2)
    (ne : i≠j ∨ u≠v) : ok (key i u j v) := by
  dsimp [ok,key]
  simp only [abs_eq_max_neg]
  omega

def solo (p i u : ℤ) (x : ℝ) :=
  ((i:ℝ)-x)^2+D*(u:ℝ)^2 + if i%2=p then (1:ℝ) else 0
theorem key_cost {p : ℤ} (hp : p=0 ∨ p=1) (i u j v : ℤ) (x : ℝ) :
    U p (key i u j v) (2*x) =
      2*(solo p i u x + solo p j v x) - 4*x^2 := by
  have h : penalty p (key i u j v)=(if i%2=p then 1 else 0)+(if j%2=p then 1 else 0) := by
    dsimp [penalty,key]
    simp only [abs_eq_max_neg]
    split_ifs <;> omega
  unfold U
  rw [h]
  dsimp [key,solo]
  push_cast
  simp only [sq_abs]
  split_ifs <;> norm_num <;> ring

theorem key_gain (i u j v : ℤ) :
    G (key i u j v) =
    |(i:ℝ)-j|+R*(|(u:ℝ)-v|+max 0 (min |(i:ℝ)-j| |(u:ℝ)-v| -2)) := by
  simp [G,key]

/-- All integer offsets, including both orientations and arbitrarily large deviations. -/
theorem first_envelope {r : Branch} {x : ℝ} (hr : r∈table) (hl : L r<2*x) (hu : 2*x<H r) :
    let t := 2*x
    Verified r t ∧ 0<W r t ∧
    ∀ (i u j v : ℤ), i%2=u%2 → j%2=v%2 → (i≠j ∨ u≠v) →
      let z := key i u j v
      (z≠r.init → slack r t ≤ loss r z t) ∧
      (∀ y, 0≤y → y≤F r t → 2*(3*R-4)*y*extra r z ≤ loss r z t) ∧
      (∀ y, F r t<y → loss r r.rival t < 2*(3*R-4)*y*extra r r.rival) := by
  let t := 2*x
  have br := branch_valid hr hl.le hu.le
  have sr : 0<slack r t := lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
  have pp : 0<3*R-4 := by linarith [rb.1]
  have ep : 0<extra r r.rival := by linarith [br.higher]
  have meet : loss r r.rival t = W r t * extra r r.rival := sub_eq_zero.mp br.meet
  have good := global hr hl.le hu.le r.rival br.second
  have ne : r.rival≠r.init := by
    intro eq
    rw [eq,extra,sub_self] at ep
    exact lt_irrefl _ ep
  have wp : 0<W r t := by
    have lower : 0<loss r r.rival t := lt_of_lt_of_le sr (good.2.2 ne)
    rw [meet] at lower
    exact pos_of_mul_pos_left lower ep.le
  refine ⟨br,wp,?_⟩
  intro i u j v hi hj hd
  let z := key i u j v
  have gz : Good r z t := global hr hl.le hu.le z (key_ok hi hj hd)
  refine ⟨gz.2.2,?_,?_⟩
  · intro y hy hfy
    by_cases h : 0≤extra r z
    · have q : W r t*extra r z≤loss r z t := sub_nonneg.mp gz.1
      apply le_trans _ q
      apply mul_le_mul_of_nonneg_right _ h
      unfold W
      linarith only [mul_le_mul_of_nonneg_left hfy pp.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans gz.2.1
  · intro y hy
    rw [meet]
    apply mul_lt_mul_of_pos_right _ ep
    unfold W
    linarith only [mul_lt_mul_of_pos_left hy pp]

#print axioms first_envelope
end PathLaw
