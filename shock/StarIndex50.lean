import Incidence50
set_option autoImplicit false
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {E : Finset (V × V)}

/-- Label each undirected edge once, using a temporary numbering of vertices. -/
theorem Net.orientation [Fintype V] (G : Net V) :
    ∃ E : Finset (V × V), Clean G E ∧
      ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E := by
  let idx := Fintype.equivFin V
  let E := univ.filter fun e : V × V => e.2 ∈ G.N e.1 ∧ idx e.1 < idx e.2
  have mem (x y : V) : (x,y) ∈ E ↔ y ∈ G.N x ∧ idx x < idx y := by simp [E]
  refine ⟨E, ?_, ?_⟩
  · rintro ⟨x,y⟩ p
    obtain ⟨xy, lt⟩ := (mem x y).mp p
    exact ⟨xy, fun rev => (not_lt_of_ge lt.le) ((mem y x).mp rev).2⟩
  · intro x y xy
    rcases lt_trichotomy (idx x) (idx y) with lt | eq | gt
    · exact .inl ((mem x y).mpr ⟨xy, lt⟩)
    · exact (G.loop y (idx.injective eq ▸ xy)).elim
    · exact .inr ((mem y x).mpr ⟨G.sym xy, gt⟩)

/-- At degree at least two, some edge at x avoids any given other vertex. -/
theorem Moore.ends_injective (h : Moore G k) (hk : 2 ≤ k)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) :
    Function.Injective (ends E) := by
  intro x y eq
  obtain ⟨z, xz, zy⟩ := exists_ne_of_one_lt_card
    (show 1 < (G.N x).card by rw [h.deg]; exact hk) y
  rcases full x z xz with p | p
  · have t : (x,z) ∈ ends E x := mem_filter.mpr ⟨p, .inl rfl⟩
    rw [eq] at t
    exact (mem_filter.mp t).2.resolve_right zy
  · have t : (z,x) ∈ ends E x := mem_filter.mpr ⟨p, .inr rfl⟩
    rw [eq] at t
    exact (mem_filter.mp t).2.resolve_left zy

theorem Clean.ends_card (c : Clean G E) (h : Moore G k)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) (x : V) :
    (ends E x).card = k := by
  have empty : (live G E).N x = ∅ := by
    apply subset_empty.mp
    intro y p
    obtain ⟨xy, no, rev⟩ := (live_iff G E x y).mp p
    exact ((full x y xy).elim no rev).elim
  rw [← c.incidence h, deficit, empty, card_empty, Nat.sub_zero]

/-- With all edges indexed, stars of cardinality k are precisely the vertex labels. -/
theorem Clean.ends_iff (c : Clean G E) (h : Moore G k)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) (S : Finset (V × V)) :
    (∃ x, S = ends E x) ↔ S ⊆ E ∧ S.card = k ∧ star S := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨filter_subset _ _, c.ends_card h full x, x, fun _ p => (mem_filter.mp p).2⟩
  · rintro ⟨sub, size, x, touch⟩
    refine ⟨x, eq_of_subset_of_card_le ?_ ?_⟩
    · exact fun e pe => mem_filter.mpr ⟨sub pe, touch e pe⟩
    · rw [size, c.ends_card h full]

/-- Intersection of distinct vertex labels recovers adjacency. -/
theorem Clean.adj_iff (c : Clean G E)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) (x y : V) :
    y ∈ G.N x ↔ x ≠ y ∧ ∃ e ∈ ends E x, e ∈ ends E y := by
  constructor
  · intro xy
    refine ⟨by rintro rfl; exact G.loop x xy, ?_⟩
    rcases full x y xy with p | p
    · exact ⟨(x,y), mem_filter.mpr ⟨p, .inl rfl⟩, mem_filter.mpr ⟨p, .inr rfl⟩⟩
    · exact ⟨(y,x), mem_filter.mpr ⟨p, .inr rfl⟩, mem_filter.mpr ⟨p, .inl rfl⟩⟩
  · rintro ⟨ne, e, ex, ey⟩
    exact c.adj (mem_filter.mp ex).1 (mem_filter.mp ex).2 (mem_filter.mp ey).2 ne

#print axioms Net.orientation
#print axioms Moore.ends_injective
#print axioms Clean.ends_card
#print axioms Clean.ends_iff
#print axioms Clean.adj_iff
end Shortcuts.Horizon
