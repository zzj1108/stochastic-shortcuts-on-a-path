import ConcordMain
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
variable (d : Dir111 C x L B A p y) (e : Dir111 C x L E F p j)

include h s t d e in
theorem reflect113 (ne : B ≠ E) (m : D ∈ L) (l : y ∈ D.pts) (k : j ∈ D.pts)
    (vp : v ∈ G.N x) (vb : v ∉ B.pts) (ve : v ∉ E.pts)
    (ag : agree112 C x A F v) : v ∈ D.pts := by
  by_contra vo
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < (block97 x D \ (B.pts ∪ E.pts)).card by
    rw [six112 h s d e ne m l k]; decide)
  obtain ⟨id',o⟩ := mem_sdiff.mp a
  obtain ⟨ip,ii⟩ := mem_inter.mp id'
  have ib : i ∉ B.pts := fun r => o (mem_union_left _ r)
  have ie : i ∉ E.pts := fun r => o (mem_union_right _ r)
  have iv : i ≠ v := fun r => vo (r ▸ ii)
  obtain ⟨J,⟨r,ij,vj⟩,_⟩ := plane101 h s t ip vp iv
  have bj : B ≠ J := fun eq => ib (eq.symm ▸ ij)
  have ej : E ≠ J := fun eq => ie (eq.symm ▸ ij)
  obtain ⟨z,⟨za,zA⟩,_⟩ := pick107 h s d.base d.arm r bj
  obtain ⟨w,⟨wa,wF⟩,_⟩ := pick107 h s e.base e.arm r ej
  obtain ⟨u,ui,uA,uF⟩ := transfer112 h s t d e ne m l k id'
  obtain ⟨c,cv,cA,cF⟩ := ag
  have uc : u ≠ c := by
    intro eq
    subst c
    exact iv (h.only (data103 ui).1.symm ip (G.sym (data103 ui).2.1) vp (G.sym (data103 cv).2.1))
  have zw := h.only uc
    (G.sym (align108 h s t d.base d.arm ip ib ui uA r ij za zA))
    (G.sym (align108 h s t d.base d.arm vp vb cv cA r vj za zA))
    (G.sym (align108 h s t e.base e.arm ip ie ui uF r ij wa wF))
    (G.sym (align108 h s t e.base e.arm vp ve cv cF r vj wa wF))
  subst w
  obtain ⟨q,⟨qp,qz⟩,_⟩ := parent104 h za s.mem
  have qb := (base107 h s d.base d.arm r bj za zA qp qz).1
  have qe := (base107 h s e.base e.arm r ej za wF qp qz).1
  have eq := same109 h s d.base e.base ne (mem_inter.mpr ⟨qp,qb⟩) (mem_inter.mpr ⟨qp,qe⟩) d.atP e.atP
  subst q
  obtain ⟨a',ar⟩ := card_pos.mp (show 0 < (block97 x B ∩ block97 x J).card by
    rw [meet101 h s d.base r bj]; decide)
  obtain ⟨ab,aj⟩ := mem_inter.mp ar
  have ay := (law110 h s t d.base d.arm ab d.atY
    (show link110 C x L B A a' p from ⟨J,r,bj,aj,z,za,zA,qp,qz⟩) d.code).mpr rfl
  subst a'
  have dj : D ≠ J := fun e' => vo (e'.symm ▸ vj)
  exact ib ((same109 h s m r dj id' (mem_inter.mpr ⟨ip,ij⟩)
    (mem_inter.mpr ⟨(mem_inter.mp d.atY).1,l⟩) aj).symm ▸ (mem_inter.mp d.atY).2)
#print axioms reflect113

end Shortcuts.Horizon.Trade
