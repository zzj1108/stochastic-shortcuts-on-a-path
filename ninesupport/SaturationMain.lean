import AverageMain

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Matrix Finset
noncomputable section
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Net V} {r a c x y : V}
variable {S : Finset V}

/-- Only used between distinct branches, where the partner exists uniquely. -/
def partnerIn (G : Net V) (r x c : V) : V :=
  if p : ∃ z, z ∈ branch G r c ∧ z ∈ G.N x then Classical.choose p else x

theorem Moore.partner_spec (h : Moore G 57) (ha : a ∈ G.N r)
    (hc : c ∈ G.N r) (ac : a ≠ c) (hx : x ∈ branch G r a) :
    partnerIn G r x c ∈ branch G r c ∧ partnerIn G r x c ∈ G.N x := by
  have p := (h.mate ha hc ac hx).exists
  rw [partnerIn,dif_pos p]
  exact Classical.choose_spec p

theorem Moore.partner_sum (h : Moore G 57) (hs : S ⊆ G.N r)
    (ha : a ∈ S) (hx : x ∈ branch G r a) (f : V → ℚ)
    (supp : ∀ z, f z ≠ 0 → ∃ i ∈ S, z ∈ branch G r i) :
    (∑ z ∈ G.N x, f z) = ∑ i ∈ S.erase a, f (partnerIn G r x i) := by
  have spec (i : V) (hi : i ∈ S.erase a) :=
    h.partner_spec (hs ha) (hs (mem_erase.mp hi).2) (mem_erase.mp hi).1.symm hx
  have inj : Set.InjOn (partnerIn G r x) (↑(S.erase a) : Set V) := by
    intro i hi j hj eq
    exact h.parent_eq (hs (mem_erase.mp hi).2) (hs (mem_erase.mp hj).2)
      (eq ▸ (spec i hi).1) (spec j hj).1
  have sub : (S.erase a).image (partnerIn G r x) ⊆ G.N x := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (spec i hi).2
  rw [← sum_image inj]
  symm
  apply sum_subset sub
  intro z hz out
  by_contra nz
  obtain ⟨i,hi,zi⟩ := supp z nz
  have ne : i ≠ a := by rintro rfl; exact h.branch_free hx zi hz
  have t := mem_erase.mpr ⟨ne,hi⟩
  exact out (mem_image.mpr ⟨i,t,(h.mate (hs ha) (hs hi) ne.symm hx).unique
    (spec i t) ⟨zi,hz⟩⟩)

variable [Fintype V]

/-- At equality every edge inside the selected branches reverses the sign,
even in a component that misses all global maxima. -/
theorem Moore.sign_reversal (h : Moore G 57) (hs : S ⊆ G.N r) (sz : S.card = 9)
    (f : V → ℚ) (supp : ∀ z, f z ≠ 0 → ∃ i ∈ S, z ∈ branch G r i)
    (eig : ∀ z, (∑ w ∈ G.N z, f w) = -8 * f z)
    (ha : a ∈ S) (hc : c ∈ S) (hx : x ∈ branch G r a) (hy : y ∈ branch G r c)
    (xy : y ∈ G.N x) : f y = -f x := by
  by_contra fail
  let bad (u : V) := ∃ i ∈ S, u ∈ branch G r i ∧
    ∃ j ∈ S, ∃ v ∈ branch G r j, v ∈ G.N u ∧ f v ≠ -f u
  have nb : (univ.filter bad).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ x,a,ha,hx,c,hc,y,hy,xy,fail⟩⟩
  obtain ⟨u,hu,maxi⟩ := exists_max_image _ (fun z => |f z|) nb
  obtain ⟨i,hi,ui,j,hj,v,vj,vu,neq⟩ := (mem_filter.mp hu).2
  have ji : j ≠ i := by rintro rfl; exact h.branch_free ui vj vu
  let g (l : V) := f (partnerIn G r u l)
  have eq : (∑ l ∈ S.erase i, g l) = ∑ _l ∈ S.erase i, -f u := by
    unfold g
    rw [← h.partner_sum hs hi ui f supp,eig]
    simp [card_erase_of_mem hi,sz]
  have bound (l : V) (hl : l ∈ S.erase i) : |g l| ≤ |f u| := by
    obtain ⟨li,ls⟩ := mem_erase.mp hl
    obtain ⟨wl,wu⟩ := h.partner_spec (hs hi) (hs ls) li.symm ui
    by_cases ok : g l = -f u
    · rw [ok,abs_neg]
    have flip : f u ≠ -f (partnerIn G r u l) := fun e => ok (neg_eq_iff_eq_neg.mp e.symm)
    exact maxi _ (mem_filter.mpr ⟨mem_univ _,l,ls,wl,i,hi,u,ui,G.sym wu,flip⟩)
  have all_eq : ∀ l ∈ S.erase i, g l = -f u := by
    rcases le_total (f u) 0 with m | m
    · refine (sum_eq_sum_iff_of_le (s := S.erase i) (f := g)
        (g := fun _ => -f u) ?_).mp eq
      intro l hl
      simpa only [abs_of_nonpos m] using (abs_le.mp (bound l hl)).2
    · have t := (sum_eq_sum_iff_of_le (s := S.erase i) (g := g)
        (f := fun _ => -f u) (fun l hl => by
          simpa only [abs_of_nonneg m] using (abs_le.mp (bound l hl)).1)).mp eq.symm
      exact fun l hl => (t l hl).symm
  have ev := (h.mate (hs hi) (hs hj) ji.symm ui).unique
    (h.partner_spec (hs hi) (hs hj) ji.symm ui) ⟨vj,vu⟩
  exact neq (by rw [← ev]; exact all_eq j (mem_erase.mpr ⟨ji,hj⟩))

namespace Split
variable {b : ℕ} (s : Split G b)

def K := G.adjQ*s.D - (7:ℚ) • s.D

theorem K_transpose (h : Moore G 57) : s.K.transpose = s.K + (15:ℚ) • s.D := by
  rw [K,Matrix.transpose_sub,Matrix.transpose_mul,s.skew,G.adj_symm,
      Matrix.transpose_smul,s.skew,neg_mul,smul_neg]
  ext i j
  have t := congrArg (fun M : Matrix V V ℚ => M i j) (s.anticommute h)
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
    smul_eq_mul] at t ⊢
  linarith only [t]

theorem K_left (h : Moore G 57) : G.adjQ*s.K = (-8:ℚ) • s.K := by
  rw [K,Matrix.mul_sub,h.on_zero_sum _ (s.zero_sum_D h),Matrix.mul_smul]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  ring

theorem K_right (h : Moore G 57) : G.adjQ*s.K.transpose = (7:ℚ) • s.K.transpose := by
  rw [s.K_transpose h,Matrix.mul_add,s.K_left h,Matrix.mul_smul]
  ext i j
  simp only [K,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply]
  ring

theorem K_row_support (h : Moore G 57) (rt : s.Rooted r) (ne : s.K x y ≠ 0) :
    ∃ a ∈ s.active r, x ∈ branch G r a := by
  by_contra absent
  have zero (j : V) : s.D x j = 0 := by
    by_contra nz
    exact absent (s.first h rt nz)
  exact ne (by simp [K,s.row_zero h zero,zero])

theorem K_col_support (h : Moore G 57) (rt : s.Rooted r) (ne : s.K x y ≠ 0) :
    ∃ a ∈ s.active r, y ∈ branch G r a := by
  by_contra absent
  have d : s.D y x = 0 := by by_contra nz; exact absent (s.first h rt nz)
  have k : s.K y x = 0 := by by_contra nz; exact absent (s.K_row_support h rt nz)
  apply ne
  change s.K.transpose y x = 0
  rw [s.K_transpose h]
  simp [d,k]

theorem K_same (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r a) : s.K y x = s.K x y := by
  have d : s.D x y = 0 := by
    by_contra nz
    have out := (s.failure_witness h rt nz).2.2.1
    rw [rt x,h.fiber_eq (s.active_sub r ha) hx] at out
    exact out hy
  change s.K.transpose x y = _
  rw [s.K_transpose h]
  simp [d]

theorem K_reverse (h : Moore G 57) (rt : s.Rooted r) (sz : (s.active r).card = 9)
    (ha : a ∈ s.active r) (hc : c ∈ s.active r)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r c)
    (xy : y ∈ G.N x) (w : V) : s.K y w = -s.K x w := by
  apply h.sign_reversal (s.active_sub r) sz (fun t => s.K t w)
    (fun _ ne => s.K_row_support h rt ne) _ ha hc hx hy xy
  intro z
  rw [← G.mul_row,s.K_left h,Matrix.smul_apply,smul_eq_mul]

theorem K_sum (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r)
    (hx : x ∈ branch G r a) (y : V) :
    (∑ i ∈ (s.active r).erase a, s.K y (partnerIn G r x i)) = 7 * s.K y x := by
  rw [← h.partner_sum (s.active_sub r) ha hx (fun z => s.K y z)
    (fun _ ne => s.K_col_support h rt ne)]
  change (∑ z ∈ G.N x, s.K.transpose z y) = _
  rw [← G.mul_row,s.K_right h,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]

theorem K_exception (h : Moore G 57) (rt : s.Rooted r) (sz : (s.active r).card = 9)
    (ha : a ∈ s.active r) (hc : c ∈ s.active r) (ac : a ≠ c)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r c) :
    s.K y (partnerIn G r x c) = -s.K x y := by
  obtain ⟨p,q⟩ := h.partner_spec (s.active_sub r ha) (s.active_sub r hc) ac hx
  rw [s.K_same h rt hc p hy]
  exact s.K_reverse h rt sz ha hc hx p q y

/-- Comparing the two row sums leaves exactly one exceptional term in each. -/
theorem K_cross (h : Moore G 57) (rt : s.Rooted r) (sz : (s.active r).card = 9)
    (ha : a ∈ s.active r) (hc : c ∈ s.active r) (ac : a ≠ c)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r c) : s.K y x = s.K x y := by
  have e := s.K_sum h rt ha hx y
  have f := s.K_sum h rt hc hy x
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨ac.symm,hc⟩),
    s.K_exception h rt sz ha hc ac hx hy] at e
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨ac,ha⟩),
    s.K_exception h rt sz hc ha ac.symm hy hx] at f
  have eq : (∑ i ∈ ((s.active r).erase a).erase c, s.K y (partnerIn G r x i)) =
      ∑ i ∈ ((s.active r).erase c).erase a, s.K x (partnerIn G r y i) := by
    apply sum_congr (by ext i; simp only [mem_erase]; tauto)
    intro i hi
    obtain ⟨ia,t⟩ := mem_erase.mp hi
    obtain ⟨ic,act⟩ := mem_erase.mp t
    obtain ⟨p,q⟩ := h.partner_spec (s.active_sub r ha) (s.active_sub r act) ia.symm hx
    have k := s.K_exception h rt sz hc act ic.symm hy p
    rw [s.K_reverse h rt sz ha act hx p q] at k
    exact neg_inj.mp k.symm
  linarith only [e,f,eq]

/-- The noncommuting rooted split must have at least ten active branches. -/
theorem ten (h : Moore G 57) (rt : s.Rooted r) : 10 ≤ (s.active r).card := by
  by_contra small
  have sz : (s.active r).card = 9 := by have := s.nine h rt; omega
  apply s.no_commute h
  apply sub_eq_zero.mp
  change s.D = 0
  ext x y
  rw [Matrix.zero_apply]
  by_contra ne
  obtain ⟨a,ha,hx⟩ := s.first h rt ne
  have ny : s.D y x ≠ 0 := by rw [s.flip]; exact neg_ne_zero.mpr ne
  obtain ⟨c,hc,hy⟩ := s.first h rt ny
  have eq : s.K y x = s.K x y := by
    by_cases ac : a = c
    · subst c; exact s.K_same h rt ha hx hy
    · exact s.K_cross h rt sz ha hc ac hx hy
  have t := congrArg (fun M : Matrix V V ℚ => M x y) (s.K_transpose h)
  simp only [Matrix.transpose_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at t
  exact ne (by linarith only [eq,t])

/-- Three improvements from replacing nine by ten in the degree count. -/
theorem more_pairs (h : Moore G 57) (rt : s.Rooted r) :
    25 ≤ s.pairs r ∧ (4 ≤ b → 29 ≤ s.pairs r) ∧
    (b = 4 → (s.active r).card < 57 → 30 ≤ s.pairs r) := by
  have lo := s.ten h rt
  let g := fun i => (s.broken r i).card
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) g (card_pos.mp (by omega))
  have total : (s.active r).card * g x ≤ 2 * s.pairs r := by
    rw [← s.double_count h rt,ordered]
    simpa using (sum_le_sum (s := s.active r) (f := fun _ => g x) (g := g) mn)
  have pos : 1 ≤ g x := (s.degree_rule h rt hx).1
  have bound (q : ℕ) : (57-(s.active r).card)*s.d + (g x-1)*((2*q+1)*s.d) ≤
      (g x-1)*(s.d*s.d+b*q*(q+1)) := s.averaged_degree h rt hx q
  have size := s.sized
  have base := s.unordered_bound h rt
  by_cases big : 7 ≤ b
  · have t := base.2.2.2.2 big
    omega
  have cases24 : b = 2 ∨ b = 4 := by
    have div (u v : ℕ) (lo : 2 ≤ u) (hi : ¬ 7 ≤ u) (p : u*v=56) : u=2 ∨ u=4 := by
      interval_cases u <;> omega
    exact div b s.d s.lo big size
  rcases cases24 with rfl|rfl
  · have p := bound 14
    rw [show s.d = 28 by omega] at p
    by_cases large : 5 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card large
      omega
    have : g x ≤ 4 := by omega
    interval_cases g x <;> norm_num at total p <;> omega
  · have p := bound 3
    rw [show s.d = 14 by omega] at p
    by_cases large : 6 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card large
      omega
    have : g x ≤ 5 := by omega
    interval_cases g x <;> norm_num at total p <;> omega

theorem ten_rooted (h : Moore G 57) (T : Refinement G r b) :
    let p := of_root h T
    10 ≤ (p.active r).card ∧ 25 ≤ p.pairs r ∧ (4 ≤ b → 29 ≤ p.pairs r) ∧
    (b = 4 → (p.active r).card < 57 → 30 ≤ p.pairs r) :=
  ⟨(of_root h T).ten h (rooted_of_root h T),(of_root h T).more_pairs h (rooted_of_root h T)⟩

#print axioms Moore.partner_spec
#print axioms Moore.partner_sum
#print axioms Moore.sign_reversal
#print axioms K_transpose
#print axioms K_left
#print axioms K_right
#print axioms K_row_support
#print axioms K_col_support
#print axioms K_same
#print axioms K_reverse
#print axioms K_sum
#print axioms K_exception
#print axioms K_cross
#print axioms ten
#print axioms more_pairs
#print axioms ten_rooted
end Split
end
end Shortcuts.Horizon
