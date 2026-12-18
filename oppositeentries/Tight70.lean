import EnergyMain
import Endpoint70
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Shortcuts.Horizon
open Matrix Finset
variable {V : Type} [DecidableEq V] {G : Net V}
variable {r x y a c i : V} {b : ℕ}
noncomputable section
open scoped Classical

theorem Moore.closed70 (h : Moore G 57) {T S : Finset V}
    (hs : S ⊆ G.N r) (ht : T ⊆ S)
    (f F : V → ℚ)
    (sup : ∀ z, f z ≠ 0 → ∃ i ∈ T, z ∈ branch G r i)
    (close : ∀ z, F z = (∑ w ∈ G.N z, f w) + f z)
    (mx : ∀ z, |f z| ≤ (b : ℚ))
    (i : V) (hi : i ∈ S) (z : V) (hz : z ∈ branch G r i) :
    |F z| ≤ T.card * (b:ℚ) := by
    have p : (0:ℚ) ≤ b := Nat.cast_nonneg _
    have u := h.partner_sum hs hi hz f fun w nw => by
      obtain ⟨l,r1,r2⟩ := sup w nw
      exact ⟨l,ht r1,r2⟩
    have keep : ∑ l ∈ T.erase i, f (partnerIn G r z l) =
        ∑ l ∈ S.erase i, f (partnerIn G r z l) := by
      apply sum_subset (erase_subset_erase _ ht)
      intro l hl out
      obtain ⟨ne,ls⟩ := mem_erase.mp hl
      by_contra e
      obtain ⟨d,q,t⟩ := sup _ e
      have ld := h.parent_eq (hs ls) (hs (ht q)) (h.partner_spec (hs hi) (hs ls) ne.symm hz).1 t
      exact out (mem_erase.mpr ⟨ne,ld.symm ▸ q⟩)
    rw [close,u,← keep]
    have bd : |∑ l ∈ T.erase i, f (partnerIn G r z l)| ≤ ((T.erase i).card:ℚ) * (b:ℚ) := by
      calc
        _ ≤ ∑ l ∈ T.erase i, |f (partnerIn G r z l)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ T.erase i, (b:ℚ) := sum_le_sum fun _ _ => mx _
        _ = _ := by simp
    by_cases inside : i ∈ T
    · have e := card_erase_add_one inside
      have k : ((T.erase i).card:ℚ) + 1 = T.card := by exact_mod_cast e
      apply (abs_add_le _ _).trans
      apply (add_le_add bd (mx z)).trans
      rw [← k,add_mul,one_mul]
    · have q : f z = 0 := by
        by_contra ne
        obtain ⟨l,lt,hl⟩ := sup _ ne
        exact inside ((h.parent_eq (hs hi) (hs (ht lt)) hz hl).symm ▸ lt)
      rw [q,add_zero]
      exact bd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset i T)) p)


namespace Split
variable [Fintype V] (s : Split G b)

theorem abs70 (h : Moore G 57) (rt : s.Rooted r) (x y : V) : |s.D x y| ≤ (b:ℚ) := by
  by_cases ne : s.D x y ≠ 0
  · exact (s.magnitude70 h rt ne).le
  · simp [not_ne_iff.mp ne]

theorem row70 (h : Moore G 57) (rt : s.Rooted r) (_ha : a ∈ s.active r)
    (hy : y ∈ branch G r a) (hi : i ∈ s.active r) (hx : x ∈ branch G r i) :
    |(s.D*G.adjQ) x y| ≤ (s.broken r a).card * (b:ℚ) := by
  have neg : (s.D*G.adjQ) x y = -((G.adjQ*s.D) x y + s.D x y) := by
    have u := congrArg (fun M : Matrix V V ℚ => M x y) (s.anticommute h)
    simp only [Matrix.add_apply,Matrix.neg_apply] at u
    linarith
  rw [neg,abs_neg]
  apply h.closed70 (s.active_sub r) ((s.strict_sub h rt a).trans (erase_subset _ _))
    (fun z => s.D z y) (fun z => (G.adjQ*s.D) z y + s.D z y) _ _
    (fun z => s.abs70 h rt z y) i hi x hx
  · intro z nz
    obtain ⟨j,hj,hz⟩ := s.first h rt nz
    exact ⟨j,mem_filter.mpr ⟨s.active_sub r hj,y,hy,z,hz,nz⟩,hz⟩
  · intro z
    rw [← G.mul_row]

theorem row_cut70 (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ s.broken r i) (hy : y ∈ branch G r a) (hx : x ∈ branch G r i) :
    |(s.D*G.adjQ) x y| ≤ (((s.broken r i).card-1:ℕ):ℚ) * (b:ℚ) := by
  have supp (w : V) (n : s.D x w ≠ 0) : ∃ j ∈ s.broken r i, w ∈ branch G r j := by
    have t : s.D w x ≠ 0 := by rw [s.flip]; exact neg_ne_zero.mpr n
    obtain ⟨j,hj,hw⟩ := s.first h rt t
    exact ⟨j,mem_filter.mpr ⟨s.active_sub r hj,x,hx,w,hw,t⟩,hw⟩
  have q := h.partner_sum (show s.broken r i ⊆ G.N r from filter_subset _ _) ha hy
    (fun w => s.D x w) supp
  change |(s.D*G.adjQ).transpose y x| ≤ _
  rw [Matrix.transpose_mul,G.adj_symm,G.mul_row]
  simp only [Matrix.transpose_apply,q]
  calc
    _ ≤ ∑ j ∈ (s.broken r i).erase a, |s.D x (partnerIn G r y j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ (s.broken r i).erase a, (b:ℚ) := sum_le_sum fun _ _ => s.abs70 h rt _ _
    _ = _ := by simp [card_erase_of_mem ha]

theorem high70 (h : Moore G 57) (rt : s.Rooted r)
    (sz : (s.active r).card = 15) (ha : a ∈ s.active r)
    (ga : (s.broken r a).card = 4) (hit : i ∈ s.broken r a) :
    5 ≤ (s.broken r i).card := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((s.broken r a).erase i).card by
    rw [card_erase_of_mem hit,ga];decide)
  obtain ⟨ci,ca⟩ := mem_erase.mp hc
  obtain ⟨_,y,hy,x,hx,nz⟩ := mem_filter.mp ca
  have act := (mem_erase.mp (s.strict_sub h rt a ca)).2
  have hi := (mem_erase.mp (s.strict_sub h rt a hit)).2
  let M (j : V) := (s.D*G.adjQ) (partnerIn G r x j) y
  have supp (z : V) (n : (s.D*G.adjQ) z y ≠ 0) :
      ∃ j ∈ s.active r, z ∈ branch G r j := by
    by_contra bad
    have zero (w : V) : s.D z w = 0 := by
      by_contra ne
      exact bad (s.first h rt ne)
    exact n (by simp [Matrix.mul_apply,zero])
  have eq : (∑ j ∈ (s.active r).erase c, M j) = -56 * s.D x y := by
    unfold M
    rw [← h.partner_sum (s.active_sub r) act hx _ supp,← G.mul_row,s.sandwich70 h,
        Matrix.smul_apply,smul_eq_mul]
  have bd (j : V) (hj : j ∈ (s.active r).erase c) : |M j| ≤ 4 * (b:ℚ) := by
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have t := s.row70 h rt ha hy m
      (h.partner_spec (s.active_sub r act) (s.active_sub r m) ne.symm hx).1
    rw [ga] at t
    exact_mod_cast t
  have total : (∑ j ∈ (s.active r).erase c, |M j|) =
      ∑ _j ∈ (s.active r).erase c, 4*(b:ℚ) := by
    apply le_antisymm (sum_le_sum bd)
    apply le_trans _ (abs_sum_le_sum_abs _ _)
    rw [eq,abs_mul,s.magnitude70 h rt nz]
    norm_num [card_erase_of_mem act,sz]
    linarith
  have sat := (sum_eq_sum_iff_of_le bd).mp total i (mem_erase.mpr ⟨ci.symm,hi⟩)
  have rev := (s.reverse_edge (s.active_sub r ha) (s.active_sub r hi)).mp hit
  have lim : |M i| ≤ (((s.broken r i).card-1:ℕ):ℚ) * (b:ℚ) :=
    s.row_cut70 h rt rev hy (h.partner_spec (s.active_sub r act) (s.active_sub r hi) ci hx).1
  rw [sat] at lim
  have pos : (0:ℚ) < b := by exact_mod_cast (show 0 < b by have := s.lo; omega)
  have : 4 ≤ (s.broken r i).card-1 := by exact_mod_cast le_of_mul_le_mul_right lim pos
  omega

theorem tight70 (h : Moore G 57) (rt : s.Rooted r) (sz : (s.active r).card = 15) :
    33 ≤ s.pairs r := by
  by_contra! small
  have total : (∑ i ∈ s.active r, (s.broken r i).card) ≤ 64 := by
    change s.ordered r ≤ 64
    rw [s.double_count h rt]
    omega
  let H := (s.active r).filter fun i => 5 ≤ (s.broken r i).card
  have min4 (i : V) (hi : i ∈ s.active r) : 4 ≤ (s.broken r i).card := by
    have t := s.degree_product h rt hi
    rw [sz] at t
    omega
  have cap : H.card ≤ 4 := by
    have le : (∑ i ∈ s.active r, (4 + if 5 ≤ (s.broken r i).card then 1 else 0 : ℕ)) ≤ 64 := by
      apply le_trans _ total
      apply sum_le_sum
      intro i hi
      have := min4 i hi
      split_ifs <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,sz,sum_boole,Nat.cast_id] at le
    unfold H
    omega
  have many : 11 ≤ (s.active r \ H).card := by
    rw [card_sdiff (show H ⊆ s.active r from filter_subset _ _),sz]
    omega
  have low (a : V) (ha : a ∈ s.active r \ H) : (s.broken r a).card = 4 ∧ s.broken r a = H := by
    obtain ⟨act,out⟩ := mem_sdiff.mp ha
    have ga : (s.broken r a).card = 4 := by
      have := min4 a act
      by_contra n
      exact out (mem_filter.mpr ⟨act,by omega⟩)
    refine ⟨ga,eq_of_subset_of_card_le ?_ (by omega)⟩
    intro i hi
    exact mem_filter.mpr ⟨(mem_erase.mp (s.strict_sub h rt a hi)).2,s.high70 h rt sz act ga hi⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (s.active r \ H).card by omega)
  obtain ⟨ga,eq⟩ := low a ha
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s.broken r a).card by omega)
  have act := (mem_erase.mp (s.strict_sub h rt a hi)).2
  have sub : s.active r \ H ⊆ s.broken r i := by
    intro j hj
    apply (s.reverse_edge (s.active_sub r (mem_sdiff.mp hj).1) (s.active_sub r act)).mp
    rw [(low j hj).2,← eq]
    exact hi
  have le := card_le_card sub
  have e := s.endpoint70 h rt (mem_sdiff.mp ha).1 hi
  rw [s.double_count h rt] at e
  omega

#print axioms Moore.closed70
#print axioms abs70
#print axioms row70
#print axioms row_cut70
#print axioms high70
#print axioms tight70
end Split
end
end Shortcuts.Horizon
