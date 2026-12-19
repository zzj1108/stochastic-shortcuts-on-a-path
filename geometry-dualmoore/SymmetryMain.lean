import TransportMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
def rich127 (C : Large G) (x : V) (L : Finset (Large G)) (B : Large G) (p : V) :=
  ∃ E ∈ full119 C x L, B ≠ E ∧ p ∈ E.pts
include h s t in
theorem richPair127 (dense : 50 ≤ (full119 C x L).card) (bb : B ∈ L)
    (bp : p ∈ block97 x B) (bq : q ∈ block97 x B) (n : p ≠ q) :
    rich127 C x L B p ∨ rich127 C x L B q := by
  by_contra no
  let f := full119 C x L
  have sub : f ⊆ L := filter_subset _ _
  have small : (L \ f).card ≤ 7 := by rw [card_sdiff sub,t]; change 50 ≤ f.card at dense; omega
  have eq (y : V) (a : y ∈ block97 x B) (o : ¬ rich127 C x L B y) :
      (L.filter fun D => y ∈ D.pts).erase B = L \ f := by
    apply eq_of_subset_of_card_le
    · intro D m
      obtain ⟨ne,u⟩ := mem_erase.mp m
      obtain ⟨d,v⟩ := mem_filter.mp u
      exact mem_sdiff.mpr ⟨d,fun i => o ⟨D,i,ne.symm,v⟩⟩
    rw [card_erase_of_mem (mem_filter.mpr ⟨bb,(mem_inter.mp a).2⟩),pencil101 h s t (mem_inter.mp a).1]
    exact small
  obtain ⟨D,d,l,r⟩ := through108 h s t (mem_inter.mp bp).1 B
  have m : D ∈ (L.filter fun Y => p ∈ Y.pts).erase B := mem_erase.mpr ⟨l.symm,mem_filter.mpr ⟨d,r⟩⟩
  rw [eq p bp (fun a => no (Or.inl a)),←eq q bq (fun a => no (Or.inr a))] at m
  exact n (same109 h s bb d l bp (mem_inter.mpr ⟨(mem_inter.mp bp).1,r⟩)
    bq (mem_inter.mpr ⟨(mem_inter.mp bq).1,(mem_filter.mp (mem_erase.mp m).2).2⟩))

include h s t in
theorem flip127 (d : Dir111 C x L B A p q) (rp : rich127 C x L B p)
    (rq : rich127 C x L B q) : Dir111 C x L B A q p := by
  obtain ⟨E,e,be,pe⟩ := rp
  obtain ⟨H,u,bh,qh⟩ := rq
  obtain ⟨ee,fe⟩ := mem_filter.mp e
  obtain ⟨hh,fh⟩ := mem_filter.mp u
  have pp : p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp d.atP).1,pe⟩
  have qq : q ∈ block97 x H := mem_inter.mpr ⟨(mem_inter.mp d.atY).1,qh⟩
  have qno : q ∉ E.pts := fun i => d.diff h s (same109 h s d.base ee be d.atY
    (mem_inter.mpr ⟨(mem_inter.mp d.atY).1,i⟩) d.atP pp)
  have pno : p ∉ H.pts := fun i => d.diff h s (same109 h s d.base hh bh d.atY qq
    d.atP (mem_inter.mpr ⟨(mem_inter.mp d.atP).1,i⟩))
  have eh : E ≠ H := fun i => qno (i.symm ▸ qh)
  obtain ⟨j,je,jh⟩ := meet125 h s ee hh eh
  have pj : p ≠ j := fun i => pno (i.symm ▸ (mem_inter.mp jh).2)
  have qj : q ≠ j := fun i => qno (i.symm ▸ (mem_inter.mp je).2)
  obtain ⟨K,k'⟩ := realize115 h s t hh fh qq jh qj
  exact reverse126 h s t d k' ee pp je be eh bh pj (d.diff h s).symm qj.symm fe

include h s t b g in
theorem involution127 (dense : 50 ≤ (full119 C x L).card)
    {f : V → V} (a : perm110 C x L B A f) (m : ∀ z ∈ block97 x B, f z ∈ block97 x B)
    (i : Set.InjOn f ↑(block97 x B)) (p' : p ∈ block97 x B) : f (f p) = p := by
  have step (v : V) (u : v ∈ block97 x B) : Dir111 C x L B A (f v) v :=
    ⟨b,g,m v u,u,a v u⟩
  have rev (v : V) (u : v ∈ block97 x B) (l : rich127 C x L B v)
      (r : rich127 C x L B (f v)) : f (f v) = v :=
    (law110 h s t b g (m v u) (m v u) (a _ (m v u)) (flip127 h s t (step v u) r l).code).mp rfl
  have nxt (v : V) (u : v ∈ block97 x B) (o : ¬rich127 C x L B v) : f (f v) = v := by
    by_contra n
    have r := (richPair127 h s t dense b u (m v u) ((step v u).diff h s)).resolve_left o
    have l := (richPair127 h s t dense b u (m _ (m v u)) (Ne.symm n)).resolve_left o
    exact n (i (m _ (m v u)) u (rev _ (m v u) r l))
  by_cases l : rich127 C x L B p
  · by_cases r : rich127 C x L B (f p)
    · exact rev _ p' l r
    exact i (m _ (m p p')) p' (nxt _ (m p p') r)
  exact nxt _ p' l
#print axioms richPair127
#print axioms flip127
#print axioms involution127

end Shortcuts.Horizon.Trade
