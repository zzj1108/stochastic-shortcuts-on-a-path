import SaturationMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Matrix Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V}
variable {r x y a c : V} {b : ℕ}
noncomputable section
open scoped Classical

/-- A column f supported on T, whose closed neighborhood sum vanishes
off S, satisfies a product bound. S may include branches outside T. -/
theorem Moore.support_product (h : Moore G 57) {T S : Finset V}
    (hs : S ⊆ G.N r) (ht : T ⊆ S)
    (f F : V → ℚ) (non : ∃ z, f z ≠ 0)
    (sup : ∀ z, f z ≠ 0 → ∃ i ∈ T, z ∈ branch G r i)
    (supF : ∀ z, F z ≠ 0 → ∃ i ∈ S, z ∈ branch G r i)
    (close : ∀ z, F z = (∑ w ∈ G.N z, f w) + f z)
    (walk : ∀ z, (∑ w ∈ G.N z, F w) = 56 * f z) :
    56 ≤ T.card * (S.card-1) := by
  obtain ⟨v,nz⟩ := non
  obtain ⟨x,_,mx⟩ := exists_max_image univ (fun x => |f x|) ⟨v,mem_univ _⟩
  have p : 0 < |f x| := (abs_pos.mpr nz).trans_le (mx v (mem_univ v))
  obtain ⟨j,m,hx⟩ := sup x (abs_pos.mp p)
  have bound (i : V) (hi : i ∈ S) (z : V) (hz : z ∈ branch G r i) :
      |F z| ≤ T.card * |f x| := by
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
    have bd : |∑ l ∈ T.erase i, f (partnerIn G r z l)| ≤ ((T.erase i).card:ℚ) * |f x| := by
      calc
        _ ≤ ∑ l ∈ T.erase i, |f (partnerIn G r z l)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ T.erase i, |f x| := sum_le_sum fun _ _ => mx _ (mem_univ _)
        _ = _ := by simp
    by_cases inside : i ∈ T
    · have e := card_erase_add_one inside
      have k : ((T.erase i).card:ℚ) + 1 = T.card := by exact_mod_cast e
      apply (abs_add_le _ _).trans
      apply (add_le_add bd (mx z (mem_univ z))).trans
      rw [← k,add_mul,one_mul]
    · have q : f z = 0 := by
        by_contra ne
        obtain ⟨l,lt,hl⟩ := sup _ ne
        exact inside ((h.parent_eq (hs hi) (hs (ht lt)) hz hl).symm ▸ lt)
      rw [q,add_zero]
      exact bd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset i T)) p.le)
  have eq := (h.partner_sum hs (ht m) hx F supF).symm.trans (walk x)
  have z : 56 * |f x| ≤ (T.card:ℚ) * ((S.card-1:ℕ):ℚ) * |f x| := by
    calc
      _ = |∑ i ∈ S.erase j, F (partnerIn G r x i)| := by rw [eq,abs_mul];norm_num
      _ ≤ ∑ i ∈ S.erase j, |F (partnerIn G r x i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S.erase j, (T.card:ℚ) * |f x| := by
        apply sum_le_sum
        intro i hi
        obtain ⟨ne,t⟩ := mem_erase.mp hi
        exact bound i t _ (h.partner_spec (hs (ht m)) (hs t) ne.symm hx).1
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem (ht m)];ring
  exact_mod_cast le_of_mul_le_mul_right z p

namespace Split
variable (s : Split G b)
def visible (r y : V) := (G.N r).filter fun a => ∃ z ∈ branch G r a, s.D z y ≠ 0

theorem visible_product (h : Moore G 57) (rt : s.Rooted r)
    (t : ∃ z, s.D z y ≠ 0) :
    56 ≤ (s.visible r y).card * ((s.active r).card-1) := by
  have sub : s.visible r y ⊆ s.active r := by
    intro i m
    obtain ⟨p,x,q,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,x,q,y,n⟩
  let M := G.adjQ*s.D + s.D
  refine h.support_product (s.active_sub r) sub (fun z => s.D z y) (fun z => M z y) t ?_ ?_ ?_ ?_
  · intro z nz
    obtain ⟨i,h1,h2⟩ := s.first h rt nz
    exact ⟨i,mem_filter.mpr ⟨s.active_sub r h1,z,h2,nz⟩,h2⟩
  · intro z nz
    by_contra bad
    have zero (w : V) : s.D z w = 0 := by
      by_contra ne
      exact bad (s.first h rt ne)
    exact nz (by simp [M,zero,s.row_zero h zero])
  · intro z
    rw [←G.mul_row]
    rfl
  · intro z
    have e : G.adjQ*M = (56:ℚ) • s.D := by
      unfold M
      rw [Matrix.mul_add,h.on_zero_sum _ (s.zero_sum_D h),sub_add_cancel]
    rw [←G.mul_row,e,Matrix.smul_apply,smul_eq_mul]

theorem degree_product (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r) :
    56 ≤ (s.broken r a).card * ((s.active r).card-1) := by
  obtain ⟨_,y,hy,x,ne⟩ := mem_filter.mp ha
  have sub : s.visible r y ⊆ s.broken r a := by
    intro i m
    obtain ⟨p,z,q,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,y,hy,z,q,n⟩
  have e := s.visible_product h rt (y:=y) ⟨x,by rw [s.flip];exact neg_ne_zero.mpr ne⟩
  exact le_trans e (Nat.mul_le_mul_right _ (card_le_card sub))

theorem degree_floor (h : Moore G 57) (rt : s.Rooted r) :
    29 ≤ s.pairs r ∧ ((s.active r).card < 57 →
      30 ≤ s.pairs r ∧ (4 ≤ b → 33 ≤ s.pairs r) ∧
      (7 ≤ b → 40 ≤ s.pairs r) ∧ (8 ≤ b → 45 ≤ s.pairs r) ∧
      (14 ≤ b → 54 ≤ s.pairs r) ∧ (28 ≤ b → 56 ≤ s.pairs r)) := by
  have low := s.ten h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  let g := fun i => (s.broken r i).card
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) g (card_pos.mp (by omega))
  have total : (s.active r).card * g x ≤ 2 * s.pairs r := by
    rw [← s.double_count h rt,ordered]
    simpa using (sum_le_sum (s := s.active r) (f := fun _ => g x) (g := g) mn)
  have pro : 56 ≤ g x * ((s.active r).card-1) := s.degree_product h rt hx
  have pos : 1 ≤ g x := (s.degree_rule h rt hx).1
  constructor
  · rw [Nat.mul_sub,Nat.mul_one,mul_comm] at pro
    omega
  intro hi
  obtain ⟨a,ha,na⟩ : ∃ a ∈ G.N r, a ∉ s.active r := by
    by_contra! bad
    have le := card_le_card (show G.N r ⊆ s.active r from bad)
    rw [h.deg] at le
    omega
  have good : s.broken r a = ∅ := by
    ext c
    simp
    intro hc
    obtain ⟨_,y,hy,z,_,bad⟩ := mem_filter.mp hc
    exact na (mem_filter.mpr ⟨ha,y,hy,z,by rw [s.flip];exact neg_ne_zero.mpr bad⟩)
  have old := s.anchored_bound h rt ha good
  have seven := s.improved h rt
  have q : 7 ≤ b → 40 ≤ s.pairs r := by omega
  refine ⟨?_,?_,q,old.2⟩
  · by_cases u : 6 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card u
      omega
    have loc : 57-(s.active r).card ≤ (g x-1)*(s.d-1) := (s.degree_rule h rt hx).2.2
    have lim : s.d ≤ 28 := by
      have := s.sized
      have := Nat.mul_le_mul_right s.d s.lo
      omega
    have : g x ≤ 5 := by omega
    interval_cases g x <;> norm_num at pro total loc <;> omega
  · intro hb
    by_cases z : 7 ≤ b
    · omega
    have k : b = 4 := by
      have t (u v : ℕ) (s1 : 4 ≤ u) (s2 : ¬ 7 ≤ u) (s3 : u*v=56) : u=4 := by
        interval_cases u <;> omega
      exact t b _ hb z s.sized
    have bd : (57-(s.active r).card)*s.d + (g x-1)*((2*3+1)*s.d) ≤
        (g x-1)*(s.d*s.d+b*3*(3+1)) := s.averaged_degree h rt hx 3
    subst b
    have := s.sized
    rw [show s.d=14 by omega] at bd
    by_cases u : 7 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card u
      omega
    have : g x ≤ 6 := by omega
    interval_cases g x <;> norm_num at pro total bd <;> omega

#print axioms Moore.support_product
#print axioms visible_product
#print axioms degree_product
#print axioms degree_floor
end Split
end
end Shortcuts.Horizon
