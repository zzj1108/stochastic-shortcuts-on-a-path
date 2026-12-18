import ParityMain

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Split
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ} (s : Split G b)
variable {x y u v r a c : V}

theorem mate_formula (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (n : a ≠ c)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r c)
    (hu : u ∈ branch G r a) (eu : u ∈ G.N y)
    (hv : v ∈ branch G r c) (ev : v ∈ G.N x) :
    (G.adjQ*s.P - s.P*G.adjQ) x y =
      (if v ∈ s.C y then (b:ℚ) else 0) - (if u ∈ s.C x then (b:ℚ) else 0) := by
  have p : u ∈ s.B x := by rw [rt x,h.fiber_eq ha hx]; exact hu
  have q : v ∈ s.B y := by rw [rt y,h.fiber_eq hc hy]; exact hv
  rw [Matrix.sub_apply,s.PA_entry,G.mul_row,G.mul_row]
  change s.rowAction x y - s.rowAction y x = _
  rw [s.row_mate h rt ha hc n hx hy hv ev,
    s.row_mate h rt hc ha (Ne.symm n) hy hx hu eu,s.symm v y,s.symm u x,
    s.entry,s.entry,if_pos p,if_pos q]
  ring

theorem failure_witness (h : Moore G 57) (rt : s.Rooted r)
    (ne : (G.adjQ*s.P - s.P*G.adjQ) x y ≠ 0) :
    x ∈ s.B x ∧ y ∈ s.B y ∧ y ∉ s.B x ∧
    ∃ u ∈ s.B x, ∃ v ∈ s.B y, v ∈ G.N x ∧ u ∈ G.N y ∧ ¬(u ∈ s.C x ↔ v ∈ s.C y) := by
  have t : (G.adjQ*s.P) x y ≠ (G.adjQ*s.P) y x := by
    rw [Matrix.sub_apply,s.PA_entry,sub_ne_zero] at ne
    exact ne
  have px : x ∈ s.B x := by
    apply Classical.byContradiction; intro j
    exact t ((s.boundary h rt (.inl j)).trans (s.boundary h rt (.inr j)).symm)
  have py : y ∈ s.B y := by
    apply Classical.byContradiction; intro j
    exact t ((s.boundary h rt (.inr j)).trans (s.boundary h rt (.inl j)).symm)
  have sep : y ∉ s.B x := fun j => t ((s.same_zero j).trans
    (s.same_zero ((s.B_symm x y).mp j)).symm)
  refine ⟨px,py,sep,?_⟩
  rw [rt x] at px
  rw [rt y] at py
  obtain ⟨a,ha,hx,_⟩ := mem_fiber.mp px
  obtain ⟨c,hc,hy,_⟩ := mem_fiber.mp py
  have ac : a ≠ c := by
    rintro rfl
    rw [rt x,h.fiber_eq ha hx] at sep
    exact sep hy
  obtain ⟨v,⟨hv,ev⟩,_⟩ := h.mate ha hc ac hx
  obtain ⟨u,⟨hu,eu⟩,_⟩ := h.mate hc ha ac.symm hy
  have p : u ∈ s.B x := by rw [rt x,h.fiber_eq ha hx]; exact hu
  have q : v ∈ s.B y := by rw [rt y,h.fiber_eq hc hy]; exact hv
  refine ⟨u,p,v,q,ev,eu,?_⟩
  intro e
  rw [s.mate_formula h rt ha hc ac hx hy hu eu hv ev] at ne
  exact ne (by simp only [e,sub_self])

theorem sign_bound (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ G.N r) (y : V) :
    ((branch G r a).filter (fun x => (G.adjQ*s.P - s.P*G.adjQ) x y < 0)).card ≤ s.d-1 ∧
    ((branch G r a).filter (fun x => 0 < (G.adjQ*s.P - s.P*G.adjQ) x y)).card ≤ s.d-1 := by
  by_cases py : y ∈ s.B y
  case neg =>
    have z (x : V) : (G.adjQ*s.P - s.P*G.adjQ) x y = 0 := by
      rw [Matrix.sub_apply,s.PA_entry,s.boundary h rt (.inr py),s.boundary h rt (.inl py),sub_self]
    simp [z]
  have yy := py
  rw [rt y] at py
  obtain ⟨c,hc,hy,_⟩ := mem_fiber.mp py
  by_cases n : a = c
  · subst c
    have z (x : V) (i : x ∈ branch G r a) : (G.adjQ*s.P - s.P*G.adjQ) x y = 0 := by
      have p : x ∈ s.B y := by rw [rt y,h.fiber_eq ha hy]; exact i
      rw [Matrix.sub_apply,s.PA_entry,s.same_zero p,s.same_zero ((s.B_symm x y).mpr p),sub_self]
    constructor
    · have e : (branch G r a).filter (fun x => (G.adjQ*s.P - s.P*G.adjQ) x y < 0) = ∅ := by
        ext x; simp only [mem_filter,not_mem_empty,iff_false]; rintro ⟨i,t⟩
        rw [z _ i] at t; exact lt_irrefl _ t
      rw [e,card_empty];exact Nat.zero_le _
    · have e : (branch G r a).filter (fun x => 0 < (G.adjQ*s.P - s.P*G.adjQ) x y) = ∅ := by
        ext x; simp only [mem_filter,not_mem_empty,iff_false]; rintro ⟨i,t⟩
        rw [z _ i] at t; exact lt_irrefl _ t
      rw [e,card_empty];exact Nat.zero_le _
  obtain ⟨u,⟨hu,eu⟩,_⟩ := h.mate hc ha (Ne.symm n) hy
  have uu : u ∈ s.B u := by rw [rt u,h.fiber_eq ha hu];exact hu
  have mates (x : V) : ∃ v, x ∈ branch G r a → v ∈ branch G r c ∧ v ∈ G.N x := by
    by_cases i : x ∈ branch G r a
    · obtain ⟨v,t,_⟩ := h.mate ha hc n i
      exact ⟨v,fun _ => t⟩
    · exact ⟨y,fun t => (i t).elim⟩
  choose f hf using mates
  have eq (x : V) (i : x ∈ branch G r a) := s.mate_formula h rt ha hc n i hy hu eu
    (hf x i).1 (hf x i).2
  have zero : (G.adjQ*s.P - s.P*G.adjQ) u y = 0 := by
    rw [s.mate_formula h rt ha hc n hu hy hu eu hy (G.sym eu),if_pos (s.C_self yy),
      if_pos (s.C_self uu),sub_self]
  have pos : 0 ≤ (b:ℚ) := Nat.cast_nonneg b
  constructor
  · have card : ((s.C u).erase u).card = s.d-1 := by rw [card_erase_of_mem (s.C_self uu),s.C_card uu]
    rw [←card]
    apply card_le_card
    intro x p
    obtain ⟨i,t⟩ := mem_filter.mp p
    refine mem_erase.mpr ⟨by rintro rfl; rw [zero] at t; exact lt_irrefl _ t,?_⟩
    apply (s.C_symm x u).mp
    apply Classical.byContradiction; intro j
    rw [eq x i,if_neg j] at t
    split_ifs at t <;> linarith
  · have card : ((s.C y).erase y).card = s.d-1 := by rw [card_erase_of_mem (s.C_self yy),s.C_card yy]
    rw [←card]
    apply card_le_card_of_injOn f
    · intro x p
      obtain ⟨i,t⟩ := mem_filter.mp p
      have j : f x ≠ y := by
        intro e
        have a1 : y ∈ G.N x := e ▸ (hf x i).2
        have a2 := (h.mate hc ha (Ne.symm n) hy).unique ⟨i,G.sym a1⟩ ⟨hu,eu⟩
        rw [a2,zero] at t;exact lt_irrefl _ t
      refine mem_erase.mpr ⟨j,?_⟩
      apply Classical.byContradiction; intro bad
      rw [eq x i,if_neg bad] at t
      split_ifs at t <;> linarith
    · intro x p z q e
      have i := (mem_filter.mp p).1
      have j := (mem_filter.mp q).1
      have t : f x ∈ G.N z := e.symm ▸ (hf z j).2
      exact (h.mate hc ha (Ne.symm n) (hf x i).1).unique ⟨i,G.sym (hf x i).2⟩ ⟨j,G.sym t⟩

#print axioms mate_formula
#print axioms failure_witness
#print axioms sign_bound
end Shortcuts.Horizon.Split
