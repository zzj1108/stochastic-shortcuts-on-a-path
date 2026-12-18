import SaturationMain

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Shortcuts.Horizon.Split
open Matrix Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c x y : V}

/-- Multiplication on both sides by adjacency acts as multiplication by -56. -/
theorem sandwich70 (h : Moore G 57) :
    G.adjQ * (s.D * G.adjQ) = (-56 : ℚ) • s.D := by
  have t := congrArg (fun M : Matrix V V ℚ => G.adjQ * M) (s.anticommute h)
  dsimp only at t
  rw [Matrix.mul_add,h.on_zero_sum _ (s.zero_sum_D h),mul_neg] at t
  ext i j
  have u := congrArg (fun M : Matrix V V ℚ => M i j) t
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.neg_apply] at u ⊢
  linarith only [u]

theorem magnitude70 (h : Moore G 57) (rt : s.Rooted r) (ne : s.D x y ≠ 0) :
    |s.D x y| = (b:ℚ) := by
  obtain ⟨i,hi,xi⟩ := s.first h rt ne
  have ny : s.D y x ≠ 0 := by rw [s.flip]; exact neg_ne_zero.mpr ne
  obtain ⟨j,hj,yj⟩ := s.first h rt ny
  have hi' := s.active_sub r hi
  have hj' := s.active_sub r hj
  have ij : i ≠ j := by
    rintro rfl
    have p := (s.failure_witness h rt ne).2.2.1
    rw [rt x,h.fiber_eq hi' xi] at p
    exact p yj
  obtain ⟨u,⟨ui,uy⟩,_⟩ := h.mate hj' hi' ij.symm yj
  obtain ⟨v,⟨vj,vx⟩,_⟩ := h.mate hi' hj' ij xi
  unfold D at ne ⊢
  rw [s.mate_formula h rt hi' hj' ij xi yj ui uy vj vx] at ne ⊢
  split_ifs at ne ⊢ <;> simp [abs_of_nonneg (Nat.cast_nonneg b : (0:ℚ) ≤ b)] at ne ⊢

/-- A two-sided sum indexed by the active branch partners, omitting the two
endpoint branches on their respective sides. -/
theorem partner_expansion70 (h : Moore G 57) (rt : s.Rooted r)
    (hc : c ∈ s.active r) (ha : a ∈ s.active r)
    (hx : x ∈ branch G r c) (hy : y ∈ branch G r a) :
    (∑ i ∈ (s.active r).erase c, ∑ j ∈ (s.active r).erase a,
      s.D (partnerIn G r x i) (partnerIn G r y j)) = -56 * s.D x y := by
  have outer (u : V) (ne : (s.D * G.adjQ) u y ≠ 0) :
      ∃ i ∈ s.active r, u ∈ branch G r i := by
    by_contra miss
    have z (w : V) : s.D u w = 0 := by
      by_contra nz
      exact miss (s.first h rt nz)
    exact ne (by simp [Matrix.mul_apply,z])
  have inner (u : V) :
      (s.D * G.adjQ) u y = ∑ j ∈ (s.active r).erase a, s.D u (partnerIn G r y j) := by
    have idx := h.partner_sum (s.active_sub r) ha hy (fun v => s.D u v)
      (fun v ne => s.first h rt (x:=v) (y:=u) (by rw [s.flip]; exact neg_ne_zero.mpr ne))
    change (s.D * G.adjQ).transpose y u = _
    rw [Matrix.transpose_mul,G.adj_symm,G.mul_row]
    exact idx
  have eq := congrArg (fun M : Matrix V V ℚ => M x y) (s.sandwich70 h)
  dsimp only at eq
  rw [G.mul_row,h.partner_sum (s.active_sub r) hc hx (fun u => (s.D * G.adjQ) u y) outer,
      Matrix.smul_apply,smul_eq_mul] at eq
  simp_rw [inner] at eq
  exact eq

/-- The number of oriented failures remaining after omitting row c and column a. -/
def remainder70 (r c a : V) : ℕ :=
  ∑ i ∈ (s.active r).erase c, ∑ j ∈ (s.active r).erase a,
    if j ∈ s.broken r i then 1 else 0

theorem erased_count70 (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ s.active r) (hac : c ∈ s.broken r a) :
    s.remainder70 r c a + (s.broken r a).card + (s.broken r c).card = s.ordered r + 1 := by
  let F (i j : V) : ℕ := if j ∈ s.broken r i then 1 else 0
  have hc := (mem_erase.mp (s.strict_sub h rt a hac)).2
  have row (i : V) : (∑ j ∈ s.active r,F i j) = (s.broken r i).card := by
    have e : (s.active r).filter (fun j => j ∈ s.broken r i) = s.broken r i := by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp fun p =>
        (mem_erase.mp (s.strict_sub h rt i p)).2)
    unfold F
    rw [← sum_filter,e]
    simp
  have col : (∑ i ∈ s.active r,F i a) = (s.broken r a).card := by
    rw [← row a]
    apply sum_congr rfl
    intro i hi
    simp only [F,s.reverse_edge (s.active_sub r hi) (s.active_sub r ha)]
  have one : F c a = 1 := if_pos
    ((s.reverse_edge (s.active_sub r ha) (s.active_sub r hc)).mp hac)
  have cut (i : V) (_ : i ∈ (s.active r).erase c) :
      (∑ j ∈ (s.active r).erase a,F i j) + F i a = (s.broken r i).card :=
    (sum_erase_add _ _ ha).trans (row i)
  have split := sum_congr rfl cut
  rw [sum_add_distrib] at split
  rw [← sum_erase_add _ _ hc,one] at col
  unfold ordered
  rw [← sum_erase_add _ _ hc]
  change (∑ i ∈ (s.active r).erase c, ∑ j ∈ (s.active r).erase a,F i j) + _ + _ = _
  omega

/-- Each ordered pair of surviving branch indices contributes at most b in
absolute value, and a compatible pair contributes zero. -/
theorem remaining_bound70 (h : Moore G 57) (rt : s.Rooted r)
    (hc : c ∈ s.active r) (ha : a ∈ s.active r)
    (hx : x ∈ branch G r c) (hy : y ∈ branch G r a) (ne : s.D x y ≠ 0) :
    56 ≤ s.remainder70 r c a := by
  let M (i j : V) := s.D (partnerIn G r x i) (partnerIn G r y j)
  let F (i j : V) : ℕ := if j ∈ s.broken r i then 1 else 0
  have bd (i : V) (hi : i ∈ (s.active r).erase c) (j : V) (hj : j ∈ (s.active r).erase a) :
      |M i j| ≤ (F i j:ℚ) * b := by
    by_cases z : M i j = 0
    · rw [z,abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨ic,ip⟩ := mem_erase.mp hi
    obtain ⟨ja,jp⟩ := mem_erase.mp hj
    have ir := s.active_sub r ip
    have jr := s.active_sub r jp
    have xi := (h.partner_spec (s.active_sub r hc) ir ic.symm hx).1
    have yj := (h.partner_spec (s.active_sub r ha) jr ja.symm hy).1
    have edge : j ∈ s.broken r i :=
      mem_filter.mpr ⟨jr,_,xi,_,yj,by rw [s.flip]; exact neg_ne_zero.mpr z⟩
    have m : |M i j| = (b:ℚ) := s.magnitude70 h rt z
    rw [m,show F i j = 1 from if_pos edge,Nat.cast_one,one_mul]
  have bnd : (56:ℚ)*b ≤ (s.remainder70 r c a:ℚ)*b := by
    calc
      _ = |∑ i ∈ (s.active r).erase c, ∑ j ∈ (s.active r).erase a, M i j| := by
        unfold M
        rw [s.partner_expansion70 h rt hc ha hx hy,abs_mul,s.magnitude70 h rt ne]
        norm_num
      _ ≤ ∑ i ∈ (s.active r).erase c, |∑ j ∈ (s.active r).erase a, M i j| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (s.active r).erase c, ∑ j ∈ (s.active r).erase a,(F i j:ℚ) * b := by
        apply sum_le_sum
        intro i hi
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (bd i hi))
      _ = _ := by simp only [remainder70,F,Nat.cast_sum,sum_mul]
  have positive_b : (0:ℚ) < b := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide) s.lo)
  exact_mod_cast (le_of_mul_le_mul_right bnd positive_b)

/-- The sum of endpoint degrees of any failed matching costs 55 more
oriented failures in the entire mismatch graph. -/
theorem endpoint70 (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ s.active r) (hac : c ∈ s.broken r a) :
    55 + (s.broken r a).card + (s.broken r c).card ≤ s.ordered r := by
  have hc := (mem_erase.mp (s.strict_sub h rt a hac)).2
  obtain ⟨_,y,hy,x,hx,ne⟩ := mem_filter.mp hac
  have bound := s.remaining_bound70 h rt hc ha hx hy ne
  have count := s.erased_count70 h rt ha hac
  omega

#print axioms sandwich70
#print axioms magnitude70
#print axioms partner_expansion70
#print axioms erased_count70
#print axioms remaining_bound70
#print axioms endpoint70
end
end Shortcuts.Horizon.Split
