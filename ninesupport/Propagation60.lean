import ParityMain

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Shortcuts.Horizon
open Finset

variable {V : Type} [DecidableEq V] {G : Net V} {r : V}
variable {S T : Finset V} {d : ℕ} {f : V → ℚ}

/-- Each branch outside S forces a different negative vertex outside the
branch of a fixed positive vertex. -/
theorem Moore.propagation (h : Moore G 57) (hs : S ⊆ G.N r) (ht : T ⊆ S)
    (supp : ∀ x, f x ≠ 0 → ∃ a ∈ T, x ∈ branch G r a)
    (bal : ∀ a ∈ G.N r, a ∉ S → ∀ x ∈ branch G r a, (∑ z ∈ G.N x, f z) = 0)
    (pos : ∃ z, 0 < f z)
    (cap : ∀ a ∈ T, ((branch G r a).filter (fun x => f x < 0)).card ≤ d) :
    57 - S.card ≤ (T.card - 1)*d := by
  obtain ⟨z,hz⟩ := pos
  obtain ⟨a,ha,za⟩ := supp z hz.ne'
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
    _ ≤ ∑ _c ∈ T.erase a, d := sum_le_sum fun c i => cap c (mem_erase.mp i).2
    _ = (T.card-1)*d := by simp [card_erase_of_mem ha]

#print axioms Moore.propagation
end Shortcuts.Horizon
