import OppositeMain

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Shortcuts.Horizon.Split
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c j k x y : V}

theorem weight_sum (w : V → ℕ) (h : Moore G 57) (rt : s.Rooted r) :
    ∑ a ∈ s.active r, ∑ c ∈ s.broken r a, w c =
    ∑ a ∈ s.active r, s.degF r a * w a := by
  have eq (a : V) (_ha : a ∈ s.active r) :
      (s.active r).filter (fun c => c ∈ s.broken r a) = s.broken r a := by
    ext c
    exact mem_filter.trans (and_iff_right_of_imp (s.neighbor_active h rt))
  have f (a : V) (ha : a ∈ s.active r) :
      (∑ c ∈ s.broken r a, w c) =
      ∑ c ∈ s.active r, if a ∈ s.broken r c then w c else 0 := by
    rw [←eq a ha,sum_filter]
    apply sum_congr rfl
    intro c hc
    simp only [s.reverse_edge (s.active_sub r ha) (s.active_sub r hc)]
  rw [sum_congr rfl f,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [←sum_filter,eq a ha,sum_const,smul_eq_mul]
  rfl


theorem cover72 (h : Moore G 57) (rt : s.Rooted r) (m : ℕ)
    (mn : ∀ a ∈ s.active r, m ≤ s.degF r a) :
    54 ≤ ((s.active r).card-3)*m ∨
    (s.active r).card*m*(m+1) ≤ (2*m+1)*s.pairs r := by
  by_cases c : 54 ≤ ((s.active r).card-3)*m
  · exact Or.inl c
  right
  let w := fun a => if m < s.degF r a then 1 else (0:ℕ)
  have upper (a : V) (ha : a ∈ s.active r) :
      m*(m+1)+s.degF r a*w a ≤ (m+1)*s.degF r a := by
    dsimp [w]
    split
    · next p => nlinarith
    · have := mn a ha
      nlinarith
  have step (a : V) (ha : a ∈ s.active r) :
      s.degF r a ≤ s.degF r a*w a + ∑ j ∈ s.broken r a, w j := by
    have e (j : V) (hj : j ∈ s.broken r a) : 1 ≤ w a + w j := by
      have t := s.edge_choice h rt ha hj
      dsimp [w,degF]
      by_cases u : m < (s.broken r a).card
      · rw [if_pos u]; omega
      by_cases v : m < (s.broken r j).card
      · rw [if_pos v]; omega
      exact False.elim (c (t.elim
        (fun l => l.trans (Nat.mul_le_mul_left _ (le_of_not_gt u)))
        (fun l => l.trans (Nat.mul_le_mul_left _ (le_of_not_gt v)))))
    simpa [sum_add_distrib,smul_eq_mul,degF] using sum_le_sum e
  have l := sum_le_sum step
  have u := sum_le_sum upper
  have dd : ∑ a ∈ s.active r, s.degF r a = 2*s.pairs r := s.double_count h rt
  rw [sum_add_distrib,s.weight_sum w h rt,dd] at l
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,dd] at u
  nlinarith
theorem minimum72 (h : Moore G 57) (rt : s.Rooted r) :
    ∃ m : ℕ, 1 ≤ m ∧ (54 ≤ ((s.active r).card-3)*m ∨ (s.active r).card*m*(m+1) ≤ (2*m+1)*s.pairs r) ∧ 55+2*m ≤ 2*s.pairs r ∧
      (s.active r).card * m ≤ 2*s.pairs r ∧ 56 ≤ m * ((s.active r).card-1) ∧
      (∀ q : ℕ, (57-(s.active r).card)*s.d + (m-1)*((2*q+1)*s.d) ≤
        (m-1)*(s.d*s.d+b*q*(q+1))) := by
  have low := s.ten h rt
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) (fun i => (s.broken r i).card)
    (card_pos.mp (by omega))
  have pos := (s.degree_rule h rt hx).1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (s.broken r x).card from pos)
  have endp := s.endpoint70 h rt hx hc
  rw [s.double_count h rt] at endp
  have other := mn c (s.neighbor_active h rt hc)
  refine ⟨_,pos,s.cover72 h rt _ mn,by omega,?_,s.degree_product h rt hx,s.averaged_degree h rt hx⟩
  rw [←s.double_count h rt,ordered]
  simpa using (sum_le_sum (s := s.active r) (f := fun _ => (s.broken r x).card)
    (g:=fun i=>(s.broken r i).card) mn)


theorem bound2 (h : Moore G 57) (rt : s.Rooted r) (hb : b=2) : 34 ≤ s.pairs r := by
  subst b
  have sz := s.sized
  have full := s.full_support h rt
  have ten := s.ten h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  obtain ⟨m,pos,cv,edge,total,prod,bd⟩ := s.minimum72 h rt
  by_contra! p
  have lt : m ≤ 6 := by omega
  have lim := bd 14
  rw [show s.d=28 by omega] at lim
  interval_cases m <;> norm_num at total prod lim cv <;> omega

theorem bound4 (h : Moore G 57) (rt : s.Rooted r) (hb : b=4) : 36 ≤ s.pairs r := by
  subst b
  have sz := s.sized
  have full := s.full_support h rt
  have ten := s.ten h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  obtain ⟨m,pos,cv,edge,total,prod,bd⟩ := s.minimum72 h rt
  by_contra! p
  have lt : m ≤ 8 := by omega
  have lim := bd 3
  rw [show s.d=14 by omega] at lim
  interval_cases m <;> norm_num at total prod lim cv <;> omega

theorem bound72 (h : Moore G 57) (rt : s.Rooted r) :
    34 ≤ s.pairs r ∧ (4 ≤ b → 36 ≤ s.pairs r) := by
  have bd := s.bounds70 h rt
  have t := s.sized
  have lo := s.lo
  have a := s.bound2 h rt
  have c := s.bound4 h rt
  by_cases z : b=3 ∨ b=5 ∨ b=6
  · rcases z with z|z|z <;> subst b <;> omega
  omega

#print axioms cover72
#print axioms bound72
end
end Shortcuts.Horizon.Split
