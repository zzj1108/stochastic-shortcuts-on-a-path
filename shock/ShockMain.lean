import Extremes50
import StarIndex50

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Shortcuts.Horizon
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {G : Net V} {k : ℕ}
variable {E S : Finset (V × V)} {e f : V × V}

omit [DecidableEq V] [Fintype V] [Nonempty V] in
theorem Clean.restrict (c : Clean G E) (sub : S ⊆ E) : Clean G S :=
  fun a p => ⟨(c a (sub p)).1,fun q => (c a (sub p)).2 (sub q)⟩

/-- An ordered distance increase of 8k+2 identifies incident edge labels. -/
theorem Clean.probe (c : Clean G E) (h : Moore G k) (hk : 3 ≤ k)
    (p : e ∈ E) (q : f ∈ E) (n : e ≠ f) :
    increase G {e,f} = 8*k+2 ↔ touches f e.1 ∨ touches f e.2 := by
  have sub : ({e,f} : Finset (V × V)) ⊆ E := insert_subset p (singleton_subset_iff.mpr q)
  have size : ({e,f} : Finset (V × V)).card = 2 := by simp [n]
  have a := ((c.restrict sub).extrema h (size.trans_lt hk)).2.2.1
  rw [size,show low k 2 = 8*k+2 by unfold low; omega] at a
  rw [a]
  constructor
  · rintro ⟨x,t⟩
    have b := t f (by simp)
    rcases t e (by simp) with i|i
    · exact .inl (i.symm ▸ b)
    · exact .inr (i.symm ▸ b)
  · rintro (b|b)
    · refine ⟨e.1,?_⟩
      simp [b,show touches e e.1 from .inl rfl]
    · refine ⟨e.2,?_⟩
      simp [b,show touches e e.2 from .inr rfl]

/-- Input to the reconstruction consists of edge labels and their paired responses. -/
def quiet (G : Net V) (k : ℕ) (S : Finset (V × V)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → increase G {e,f} = 8*k+2

theorem Clean.quiet_iff (c : Clean G S) (h : Moore G k) (hk : 3 ≤ k) :
    quiet G k S ↔ star S := by
  rw [← c.square_star h, (c.square h).2]
  constructor
  · intro a e p f q
    by_cases n : e = f
    · subst f; exact .inl (.inl rfl)
    exact (c.probe h hk p q n).mp (a e p f q n)
  · intro a e p f q n
    exact (c.probe h hk p q n).mpr (a e p f q)

/-- Vertex labels are exactly the quiet k-sets. Adjacency is intersection
of different labels. No failed set of size k is tested. -/
theorem Clean.reconstruct (c : Clean G E) (h : Moore G k) (hk : 3 ≤ k)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) :
    Function.Injective (ends E) ∧
    (∀ S, (∃ x, S = ends E x) ↔ S ⊆ E ∧ S.card = k ∧ quiet G k S) ∧
    (∀ x y, y ∈ G.N x ↔ x ≠ y ∧ ∃ e ∈ ends E x, e ∈ ends E y) := by
  refine ⟨h.ends_injective (by omega) full,?_,c.adj_iff full⟩
  intro S
  rw [c.ends_iff h full S]
  exact and_congr_right fun s => and_congr_right fun _ => ((c.restrict s).quiet_iff h hk).symm

/-- Closed neighborhood of a label in the graph read from paired responses. -/
def partners (G : Net V) (k : ℕ) (E : Finset (V × V)) (e : V × V) :=
  E.filter fun f => e = f ∨ increase G {e,f} = 8*k+2

theorem Clean.partner_iff (c : Clean G E) (h : Moore G k) (hk : 3 ≤ k)
    (p : e ∈ E) (q : f ∈ E) :
    f ∈ partners G k E e ↔ touches f e.1 ∨ touches f e.2 := by
  by_cases n : e = f
  · subst f
    simp [partners,p,touches]
  simp [partners,q,n,c.probe h hk p q n]

/-- Compute the full label of the common vertex by intersecting two rows. -/
theorem Clean.intersect_rows (c : Clean G E) (h : Moore G k) (hk : 3 ≤ k)
    {x : V} (p : e ∈ E) (q : f ∈ E) (n : e ≠ f) (a : touches e x) (b : touches f x) :
    partners G k E e ∩ partners G k E f = ends E x := by
  ext g
  by_cases j : g ∈ E
  · rw [mem_inter,c.partner_iff h hk p j,c.partner_iff h hk q j,ends,mem_filter]
    refine ⟨fun t => ⟨j,?_⟩,?_⟩
    · by_contra u
      obtain ⟨y,ey,gy,ay⟩ := c.meets_star p a u t.1
      obtain ⟨z,fz,gz,az⟩ := c.meets_star q b u t.2
      have ne : x ≠ y := fun eq => u (eq.symm ▸ gy)
      have r : y ≠ z := by
        rintro rfl
        exact n (c.same_edge p q ne a ey b fz)
      exact h.triangle (c.adj j gy gz r) (G.sym ay) (G.sym az)
    · rintro ⟨_,v⟩
      constructor
      · rcases a with rfl|rfl
        · exact .inl v
        · exact .inr v
      · rcases b with rfl|rfl
        · exact .inl v
        · exact .inr v
  · simp [partners,ends,j]

/-- A direct reconstruction algorithm: iterate over the low-response pairs.
All and only the vertex labels occur among the resulting intersections. -/
theorem Clean.row_algorithm (c : Clean G E) (h : Moore G k) (hk : 3 ≤ k)
    (full : ∀ x y, y ∈ G.N x → (x,y) ∈ E ∨ (y,x) ∈ E) (S : Finset (V × V)) :
    (∃ x, S = ends E x) ↔
    ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ increase G {e,f} = 8*k+2 ∧
      S = partners G k E e ∩ partners G k E f := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨e,pe,f,pf,n⟩ := one_lt_card.mp (show 1 < (ends E x).card by
      rw [c.ends_card h full]; omega)
    obtain ⟨p,a⟩ := mem_filter.mp pe
    obtain ⟨q,b⟩ := mem_filter.mp pf
    refine ⟨e,p,f,q,n,(c.probe h hk p q n).mpr ?_,(c.intersect_rows h hk p q n a b).symm⟩
    rcases a with rfl|rfl
    · exact .inl b
    · exact .inr b
  · rintro ⟨e,p,f,q,n,value,rfl⟩
    rcases (c.probe h hk p q n).mp value with b|b
    · exact ⟨e.1,c.intersect_rows h hk p q n (.inl rfl) b⟩
    · exact ⟨e.2,c.intersect_rows h hk p q n (.inr rfl) b⟩

#print axioms Clean.intersect_rows
#print axioms Clean.row_algorithm

/-- A conditional specialization. No existence claim is made for degree 57. -/
theorem Moore.example57 (h : Moore G 57) :
    (∀ F, Clean G F → F.card = 56 →
      9800 ≤ increase G F ∧ increase G F ≤ 12880 ∧ (¬star F → 9908 ≤ increase G F)) ∧
    (∃ F, Clean G F ∧ F.card = 56 ∧ increase G F = 9800) ∧
    (∃ F, Clean G F ∧ F.card = 56 ∧ ¬star F ∧ increase G F = 9908) ∧
    (∃ F, Clean G F ∧ F.card = 56 ∧ increase G F = 12880) := by
  obtain ⟨a,b⟩ := h.attainment (by decide) (m := 56) (by decide)
  refine ⟨?_,a,h.next_attainment (m := 56) (by decide) (by decide),b⟩
  intro F c n
  have v := c.extrema h (by omega)
  have u := c.next_bound h (by omega)
  rw [n] at v u
  exact ⟨v.1,v.2.1,u⟩

#print axioms Clean.probe
#print axioms Clean.quiet_iff
#print axioms Clean.reconstruct
#print axioms Moore.example57
end Shortcuts.Horizon
