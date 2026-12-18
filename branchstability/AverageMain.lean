import Column61

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Shortcuts.Horizon
open Finset

variable {V : Type} [DecidableEq V] {G : Net V} {r : V}
variable {S T : Finset V} {a z : V} {f : V → ℚ}

/-- Each branch outside S forces a different negative vertex outside the
branch of a fixed positive vertex. -/
theorem Moore.localized (h : Moore G 57) (hs : S ⊆ G.N r) (ht : T ⊆ S)
    (supp : ∀ x, f x ≠ 0 → ∃ a ∈ T, x ∈ branch G r a)
    (bal : ∀ a ∈ G.N r, a ∉ S → ∀ x ∈ branch G r a, (∑ z ∈ G.N x, f z) = 0)
    (ha : a ∈ T) (za : z ∈ branch G r a) (hz : 0 < f z) :
    57 - S.card ≤ ∑ c ∈ T.erase a, ((branch G r c).filter (fun x => f x < 0)).card := by
  have ar := hs (ht ha)
  let good := G.N r \ S
  let negs (c : V) := (branch G r c).filter (fun w => f w < 0)
  let pool := (T.erase a).biUnion negs
  have pick (b : ↥good) :
      ∃ w : ↥pool, ∃ x ∈ branch G r b.val, x ∈ G.N z ∧ x ∈ G.N w.val ∧ f w.val < 0 := by
    obtain ⟨br,bs⟩ := mem_sdiff.mp b.property
    have ab : a ≠ b.val := fun eq => bs (eq ▸ ht ha)
    obtain ⟨x,⟨xb,xz⟩,_⟩ := h.mate ar br ab za
    have need : ∃ w ∈ G.N x, f w < 0 := by
      by_contra! nonneg
      have le := single_le_sum nonneg (G.sym xz)
      rw [bal _ br bs _ xb] at le
      exact (not_le_of_gt hz) le
    obtain ⟨w,wx,fw⟩ := need
    obtain ⟨c,hc,wc⟩ := supp w fw.ne
    have ca : c ≠ a := by
      rintro rfl
      have wz := (h.mate br ar ab.symm xb).unique ⟨wc,wx⟩ ⟨za,G.sym xz⟩
      exact (lt_asymm fw (wz.symm ▸ hz))
    have mem : w ∈ pool :=
      mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ca,hc⟩,mem_filter.mpr ⟨wc,fw⟩⟩
    exact ⟨⟨w,mem⟩,x,xb,xz,G.sym wx,fw⟩
  choose w hw using pick
  have inj : Function.Injective w := by
    intro b c eq
    obtain ⟨x,xb,xz,xw,fw⟩ := hw b
    obtain ⟨y,yc,yz,yw,_⟩ := hw c
    rw [←eq] at yw
    have zw : z ≠ (w b).val := by
      intro same
      rw [←same] at fw
      exact lt_asymm fw hz
    have xy := h.only zw xz xw yz yw
    exact Subtype.ext (h.parent_eq (mem_sdiff.mp b.property).1 (mem_sdiff.mp c.property).1
      (xy ▸ xb) yc)
  calc
    57 - S.card = good.card := by rw [card_sdiff hs,h.deg]
    _ ≤ pool.card := card_le_card_of_injective inj
    _ ≤ ∑ c ∈ T.erase a, (negs c).card := card_biUnion_le

#print axioms Moore.localized
end Shortcuts.Horizon
namespace Shortcuts.Horizon.Split
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {G : Net V} {b : ℕ} (s : Split G b)
variable {r a : V}
theorem averaged_degree (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r)
    (q : ℕ) :
    (57-(s.active r).card)*s.d + ((s.broken r a).card-1)*((2*q+1)*s.d) ≤
      ((s.broken r a).card-1)*(s.d*s.d+b*q*(q+1)) := by
  have ar := s.active_sub r ha
  have mp := (s.strict_sub h rt a).trans (erase_subset _ _)
  obtain ⟨c,m⟩ := card_pos.mp (show 0 < (s.broken r a).card from (s.degree_rule h rt ha).1)
  obtain ⟨hc,y,hy,x,hx,k⟩ := mem_filter.mp m
  have ac := (mem_erase.mp (s.strict_sub h rt a m)).1.symm
  have yy : y ∈ s.B y := by rw [rt,h.fiber_eq ar hy];exact hy
  have p (w : V) (hw : w ∈ s.C y) :
      57-(s.active r).card ≤ ∑ i ∈ (s.broken r a).erase c, s.loss r i w := by
    obtain ⟨z,hz,t⟩ := s.pos_each h rt ar hc ac hy hx k w hw
    have wa := s.sub y hw
    rw [rt,h.fiber_eq ar hy] at wa
    apply h.localized (s.active_sub r) mp (f:=fun x=>s.D x w) _ _ m hz t
    · intro u hu
      obtain ⟨j,zj,v⟩ := s.first h rt hu
      exact ⟨j,mem_filter.mpr ⟨s.active_sub r zj,w,wa,u,v,hu⟩,v⟩
    · intro j hj out u hu
      have zero (l : V) : s.D u l = 0 := by
        by_contra n
        exact out (mem_filter.mpr ⟨hj,u,hu,l,n⟩)
      rw [← G.mul_row]
      exact s.row_zero h zero w
  have u := sum_le_sum (s:=s.C y) p
  rw [sum_const,smul_eq_mul,s.C_card yy,mul_comm,sum_comm] at u
  have edge (i : V) (hi : i ∈ (s.broken r a).erase c) :
      (∑ w ∈ s.C y, s.loss r i w) + (2*q+1)*s.d ≤ s.d*s.d + b*q*(q+1) := by
    have v := (mem_erase.mp hi).2
    exact s.loss_sum h rt ar (s.active_sub r (mp v)) (mem_erase.mp (s.strict_sub h rt a v)).1.symm hy q
  have j := sum_le_sum (s:=(s.broken r a).erase c) edge
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_erase_of_mem m] at j
  exact (Nat.add_le_add_right u _).trans j

theorem improved (h : Moore G 57) (rt : s.Rooted r) :
    23 ≤ s.pairs r ∧ (4 ≤ b → 27 ≤ s.pairs r) ∧
    (b=7 → 10 ≤ (s.active r).card ∧ ((s.active r).card < 57 → 40 ≤ s.pairs r)) := by
  have low := s.nine h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  let g := fun i => (s.broken r i).card
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) g (card_pos.mp (by omega))
  have total : (s.active r).card * g x ≤ 2 * s.pairs r := by
    rw [← s.double_count h rt,ordered]
    simpa using (sum_le_sum (s := s.active r) (f := fun _ => g x) (g := g) mn)
  have bound (q : ℕ) : (57-(s.active r).card)*s.d + (g x-1)*((2*q+1)*s.d) ≤
      (g x-1)*(s.d*s.d+b*q*(q+1)) := s.averaged_degree h rt hx q
  have sz := s.sized
  have pos : 1 ≤ g x := (s.degree_rule h rt hx).1
  have lt : g x < (s.active r).card := (s.degree_rule h rt hx).2.1
  have base := s.unordered_bound h rt
  by_cases big : 8 ≤ b
  · omega
  have lo := s.lo
  have list : b=2 ∨ b=4 ∨ b=7 := by
    have test (u v : ℕ) (s1 : 2 ≤ u) (s2 : ¬ 8 ≤ u) (s3 : u*v=56) : u=2 ∨ u=4 ∨ u=7 := by
      interval_cases u <;> omega
    exact test b s.d lo big sz
  rcases list with rfl|rfl|rfl
  · have p := bound 14
    rw [show s.d=28 by omega] at p
    by_cases u : 5 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card u
      omega
    have : g x ≤ 4 := by omega
    interval_cases g x <;> norm_num at p total <;> omega
  · have p := bound 3
    rw [show s.d=14 by omega] at p
    by_cases u : 6 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card u
      omega
    have : g x ≤ 5 := by omega
    interval_cases g x <;> norm_num at p total <;> omega
  · have p := bound 1
    rw [show s.d=8 by omega] at p
    by_cases u : 9 ≤ g x
    · have := Nat.mul_le_mul_left (s.active r).card u
      omega
    have : g x ≤ 8 := by omega
    interval_cases g x <;> norm_num at p total <;> omega

#print axioms averaged_degree
#print axioms improved
end Shortcuts.Horizon.Split
