import ObstructionMain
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
def Charts119 (G : Net V) (x : V) (L : Finset (Large G)) : Prop :=
  ∀ B ∈ L, ∀ E ∈ L, ∀ H ∈ L, B ≠ E → E ≠ H → B ≠ H →
    (¬ ∃ p ∈ G.N x, p ∈ B.pts ∧ p ∈ E.pts ∧ p ∈ H.pts) →
    ∃ ch : Chart116 G x L B E H, ch.o ≠ ch.q

noncomputable def full119 (C : Large G) (x : V) (L : Finset (Large G)) :=
  by classical exact L.filter (Full115 C x)
include h s t in
theorem pencil119 (ch : Charts119 G x L) (fb : B ∈ full119 C x L)
    (fe : E ∈ full119 C x L) (n : B ≠ E) :
    ∃ p ∈ G.N x, ∀ H ∈ full119 C x L, p ∈ H.pts := by
  obtain ⟨bb,ba⟩ := mem_filter.mp fb
  obtain ⟨ee,ea⟩ := mem_filter.mp fe
  obtain ⟨p,m⟩ := card_pos.mp (show 0 < (block97 x B ∩ block97 x E).card by
    rw [meet101 h s bb ee n]; decide)
  obtain ⟨pb,pe⟩ := mem_inter.mp m
  refine ⟨p,(mem_inter.mp pb).1,?_⟩
  intro H fh
  obtain ⟨hh,ha⟩ := mem_filter.mp fh
  by_cases a : B = H
  · exact a ▸ (mem_inter.mp pb).2
  by_cases c : E = H
  · exact c ▸ (mem_inter.mp pe).2
  by_contra po
  have no : ¬ ∃ q ∈ G.N x, q ∈ B.pts ∧ q ∈ E.pts ∧ q ∈ H.pts := by
    rintro ⟨q,r,u,v,w⟩
    have eq := same109 h s bb ee n (mem_inter.mpr ⟨r,u⟩) (mem_inter.mpr ⟨r,v⟩) pb pe
    exact po (eq ▸ w)
  obtain ⟨f,l⟩ := ch B bb E ee H hh n c a no
  exact triangle118 h s t bb ee hh n c a f l ba ea ha

include h s t in
theorem cap119 (ch : Charts119 G x L) : (full119 C x L).card ≤ 8 := by
  by_cases n : 1 < (full119 C x L).card
  · obtain ⟨B,b',E,e,ne⟩ := one_lt_card.mp n
    obtain ⟨p,r,q⟩ := pencil119 h s t ch b' e ne
    have sub : full119 C x L ⊆ L.filter (fun D => p ∈ D.pts) :=
      fun D m => mem_filter.mpr ⟨(mem_filter.mp m).1,q D m⟩
    exact (card_le_card sub).trans (pencil101 h s t r).le
  omega
#print axioms pencil119
#print axioms cap119

end Shortcuts.Horizon.Trade
