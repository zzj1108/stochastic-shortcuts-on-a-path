import FaultMain

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {r a b x y z i : V}

/-- The children of a neighbor of the root. -/
def branch (G : Net V) (r a : V) : Finset V := (G.N a).erase r

theorem Moore.branch_card (h : Moore G k) (ha : a ∈ G.N r) :
    (branch G r a).card = k-1 := by
  rw [branch,card_erase_of_mem (G.sym ha),h.deg]

theorem Moore.outside (h : Moore G k) (ha : a ∈ G.N r) (hx : x ∈ branch G r a) :
    x ≠ r ∧ x ∉ G.N r :=
  ⟨(mem_erase.mp hx).1, fun p => h.triangle ha p (mem_erase.mp hx).2⟩

theorem Moore.parent_eq (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (hx : x ∈ branch G r a) (hy : x ∈ branch G r b) : a = b :=
  h.only (h.outside ha hx).1.symm ha (G.sym (mem_erase.mp hx).2) hb (G.sym (mem_erase.mp hy).2)

theorem Moore.branch_partition (h : Moore G k) (r x : V) :
    x ≠ r ∧ x ∉ G.N r ↔ ∃! a, a ∈ G.N r ∧ x ∈ branch G r a := by
  constructor
  · rintro ⟨n,o⟩
    obtain ⟨a,p,q⟩ := h.via n.symm o
    have hx : x ∈ branch G r a := mem_erase.mpr ⟨n,G.sym q⟩
    exact ⟨a,⟨p,hx⟩,fun _ t => h.parent_eq t.1 p t.2 hx⟩
  · rintro ⟨a,⟨p,q⟩,_⟩
    exact h.outside p q

theorem Moore.branch_free (h : Moore G k) (hx : x ∈ branch G r a)
    (hy : y ∈ branch G r a) : y ∉ G.N x :=
  fun e => h.triangle e (G.sym (mem_erase.mp hx).2) (G.sym (mem_erase.mp hy).2)

/-- A leaf in one branch has exactly one neighbor in every other branch. -/
theorem Moore.mate (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r) (ab : a ≠ b)
    (hx : x ∈ branch G r a) : ∃! y, y ∈ branch G r b ∧ y ∈ G.N x := by
  have o := h.outside ha hx
  have n : b ≠ x := fun e => o.2 (e ▸ hb)
  have q : x ∉ G.N b := fun p => ab (h.parent_eq ha hb hx (mem_erase.mpr ⟨o.1,p⟩))
  obtain ⟨y,p,t⟩ := h.via n q
  have u : y ≠ r := by rintro rfl; exact o.2 (G.sym t)
  exact ⟨y,⟨mem_erase.mpr ⟨u,p⟩,t⟩,fun _ j => h.only n (mem_erase.mp j.1).2 j.2 p t⟩

/-- Construct an equivalence from a relation with unique partners on both sides. -/
theorem partners_equiv {A B : Type} (R : A → B → Prop)
    (p : ∀ x, ∃! y, R x y) (q : ∀ y, ∃! x, R x y) :
    ∃ f : A ≃ B, ∀ x y, f x = y ↔ R x y := by
  choose f hf using fun x => (p x).exists
  choose g hg using fun y => (q y).exists
  have l : Function.LeftInverse g f := fun x => (q (f x)).unique (hg _) (hf x)
  have u : Function.RightInverse g f := fun y => (p (g y)).unique (hf _) (hg y)
  refine ⟨⟨f,g,l,u⟩,?_⟩
  intro x y
  change f x = y ↔ R x y
  exact ⟨fun e => e ▸ hf x,fun t => (p x).unique (hf _) t⟩

theorem Moore.branch_equiv (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r) (ab : a ≠ b) :
    ∃ f : ↥(branch G r a) ≃ ↥(branch G r b), ∀ x y, f x = y ↔ y.val ∈ G.N x.val := by
  apply partners_equiv
  · intro x
    obtain ⟨y,⟨p,q⟩,u⟩ := h.mate ha hb ab x.property
    exact ⟨⟨y,p⟩,q,fun z t => Subtype.ext (u z.val ⟨z.property,t⟩)⟩
  · intro y
    obtain ⟨x,⟨p,q⟩,u⟩ := h.mate hb ha ab.symm y.property
    exact ⟨⟨x,p⟩,G.sym q,fun z t => Subtype.ext (u z.val ⟨z.property,G.sym t⟩)⟩

/-- For fixed source and target branches, index the direct route by the
target branch b, and a two-edge route by its intermediate branch i. -/
def branchRoute (G : Net V) (r b x y i : V) : Prop :=
  (i = b ∧ y ∈ G.N x) ∨
  (i ≠ b ∧ ∃ z ∈ branch G r i, z ∈ G.N x ∧ z ∈ G.N y)

theorem Moore.middle_outside (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (ab : a ≠ b) (hx : x ∈ branch G r a) (hy : y ∈ branch G r b)
    (p : z ∈ G.N x) (q : z ∈ G.N y) : z ≠ r ∧ z ∉ G.N r := by
  constructor
  · rintro rfl; exact (h.outside ha hx).2 (G.sym p)
  · intro t
    have u := h.parent_eq ha t hx (mem_erase.mpr ⟨(h.outside ha hx).1,G.sym p⟩)
    have v := h.parent_eq hb t hy (mem_erase.mpr ⟨(h.outside hb hy).1,G.sym q⟩)
    exact ab (u.trans v.symm)

theorem Moore.branch_route (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (ab : a ≠ b) (hx : x ∈ branch G r a) (hy : y ∈ branch G r b) :
    ∃! i, i ∈ (G.N r).erase a ∧ branchRoute G r b x y i := by
  have n : x ≠ y := by rintro rfl; exact ab (h.parent_eq ha hb hx hy)
  by_cases e : y ∈ G.N x
  · refine ⟨b,⟨mem_erase.mpr ⟨ab.symm,hb⟩,.inl ⟨rfl,e⟩⟩,?_⟩
    rintro j ⟨_,⟨d,_⟩|⟨_,z,_,p,q⟩⟩
    · exact d
    · exact (h.triangle e p q).elim
  obtain ⟨z,p,q⟩ := h.via n e
  obtain ⟨i,⟨t,hz⟩,_⟩ := (h.branch_partition r z).mp (h.middle_outside ha hb ab hx hy p q)
  have u : i ≠ a := by rintro rfl; exact h.branch_free hx hz p
  have v : i ≠ b := by rintro rfl; exact h.branch_free hy hz q
  refine ⟨i,⟨mem_erase.mpr ⟨u,t⟩,.inr ⟨v,z,hz,p,q⟩⟩,?_⟩
  rintro j ⟨w,⟨_,g⟩|⟨_,c,r',s,t'⟩⟩
  · exact (e g).elim
  · have eq := h.only n s t' p q
    exact h.parent_eq (mem_erase.mp w).2 t (eq ▸ r') hz

#print axioms Moore.branch_card
#print axioms Moore.branch_partition
#print axioms Moore.branch_free
#print axioms Moore.mate
#print axioms Moore.branch_equiv
#print axioms Moore.branch_route
end Shortcuts.Horizon

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {r a b x y z i : V}

/-- A fixed route index and starting point select a unique endpoint. -/
theorem Moore.route_endpoint (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (ab : a ≠ b) (hx : x ∈ branch G r a) (hi : i ∈ (G.N r).erase a) :
    ∃! y, y ∈ branch G r b ∧ branchRoute G r b x y i := by
  by_cases e : i = b
  · simpa [branchRoute,e] using h.mate ha hb ab hx
  obtain ⟨n,u⟩ := mem_erase.mp hi
  obtain ⟨z,⟨hz,p⟩,w⟩ := h.mate ha u n.symm hx
  obtain ⟨y,⟨hy,q⟩,v⟩ := h.mate u hb e hz
  refine ⟨y,⟨hy,.inr ⟨e,z,hz,p,G.sym q⟩⟩,?_⟩
  rintro c ⟨hc,⟨f,_⟩|⟨_,d,hd,g,t⟩⟩
  · exact (e f).elim
  · have eq := w d ⟨hd,g⟩
    exact v c ⟨hc,G.sym (eq ▸ t)⟩

/-- A fixed route index and endpoint select a unique starting point. -/
theorem Moore.route_source (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (ab : a ≠ b) (hy : y ∈ branch G r b) (hi : i ∈ (G.N r).erase a) :
    ∃! x, x ∈ branch G r a ∧ branchRoute G r b x y i := by
  by_cases e : i = b
  · obtain ⟨x,⟨hx,p⟩,w⟩ := h.mate hb ha ab.symm hy
    refine ⟨x,⟨hx,.inl ⟨e,G.sym p⟩⟩,?_⟩
    rintro c ⟨hc,⟨_,q⟩|⟨n,_⟩⟩
    · exact w _ ⟨hc,G.sym q⟩
    · exact (n e).elim
  obtain ⟨n,u⟩ := mem_erase.mp hi
  obtain ⟨z,⟨hz,p⟩,w⟩ := h.mate hb u (Ne.symm e) hy
  obtain ⟨x,⟨hx,q⟩,v⟩ := h.mate u ha n hz
  refine ⟨x,⟨hx,.inr ⟨e,z,hz,G.sym q,p⟩⟩,?_⟩
  rintro c ⟨hc,⟨f,_⟩|⟨_,d,hd,g,t⟩⟩
  · exact (e f).elim
  · have eq := w d ⟨hd,t⟩
    exact v c ⟨hc,G.sym (eq ▸ g)⟩

/-- A Latin square presented by a relation on three finite sets. -/
def IsLatinOn (X Y I : Finset V) (R : V → V → V → Prop) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, ∃! i, i ∈ I ∧ R x y i) ∧
  (∀ x ∈ X, ∀ i ∈ I, ∃! y, y ∈ Y ∧ R x y i) ∧
  (∀ y ∈ Y, ∀ i ∈ I, ∃! x, x ∈ X ∧ R x y i)

theorem Moore.route_latin (h : Moore G k) (ha : a ∈ G.N r) (hb : b ∈ G.N r)
    (ab : a ≠ b) :
    IsLatinOn (branch G r a) (branch G r b) ((G.N r).erase a) (branchRoute G r b) :=
  ⟨fun _ hx _ hy => h.branch_route ha hb ab hx hy,
   fun _ hx _ hi => h.route_endpoint ha hb ab hx hi,
   fun _ hy _ hi => h.route_source ha hb ab hy hi⟩

theorem Moore.order_from_root [Fintype V] (h : Moore G k) (r : V) :
    Fintype.card V = k^2+1 := by
  have t : (others r).card = k^2 := by
    calc
      _ = ∑ _z ∈ others r, (1:ℕ) := by simp
      _ = ∑ z ∈ others r, routes G r z := sum_congr rfl
        (fun z j => (h.unique r z (mem_erase.mp j).1.symm).symm)
      _ = _ := by rw [row]; simp [h.deg,pow_two]
  rw [←t]
  simpa [others] using (card_erase_add_one (mem_univ r)).symm

theorem Moore.root57 [Fintype V] (h : Moore G 57) (r : V) :
    Fintype.card V = 3250 ∧ (G.N r).card = 57 ∧
    (∀ a ∈ G.N r, (branch G r a).card = 56) ∧
    (∀ a ∈ G.N r, ∀ b ∈ G.N r, a ≠ b →
      IsLatinOn (branch G r a) (branch G r b) ((G.N r).erase a) (branchRoute G r b)) :=
  ⟨h.order_from_root r, h.deg r, fun _ ha => h.branch_card ha,
    fun _ ha _ hb ab => h.route_latin ha hb ab⟩

#print axioms Moore.route_endpoint
#print axioms Moore.route_source
#print axioms Moore.route_latin
#print axioms Moore.order_from_root
#print axioms Moore.root57
end Shortcuts.Horizon
