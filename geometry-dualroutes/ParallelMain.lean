import AffineMain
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

include h s in
theorem same109 (d : D ∈ L) (e : E ∈ L) (n : D ≠ E)
    (p : y ∈ block97 x D) (q : y ∈ block97 x E)
    (r : j ∈ block97 x D) (l : j ∈ block97 x E) : y = j :=
  card_le_one.mp (meet101 h s d e n).le _ (mem_inter.mpr ⟨p,q⟩) _ (mem_inter.mpr ⟨r,l⟩)
include h s t b g in
theorem parallel109 (d : D ∈ L) (e : E ∈ L) (nd : B ≠ D) (ne : B ≠ E)
    (a : z ∈ fib102 C x D) (c : w ∈ fib102 C x E) (az : z ∈ A.pts) (aw : w ∈ A.pts)
    (yd : y ∈ block97 x D) (yb : y ∈ block97 x B)
    (je : j ∈ block97 x E) (jb : j ∈ block97 x B)
    (ip : i ∈ G.N x) (iz : i ∈ G.N z) (kp : k ∈ G.N x) (kw : k ∈ G.N w) :
    y = j ↔ i = k := by
  by_cases eq : D = E
  · subst E
    have v := (pick107 h s b g d nd).unique ⟨a,az⟩ ⟨c,aw⟩
    subst w
    exact iff_of_true (same109 h s b d nd yb yd jb je)
      ((parent104 h a s.mem).unique ⟨ip,iz⟩ ⟨kp,kw⟩)
  have nz : z ≠ w := by
    intro v
    subst w
    exact eq (sep102 h s d e a (parts102 c).1)
  have zo : z ∉ B.pts := fun v => nd (sep102 h s d b a v).symm
  have wo : w ∉ B.pts := fun v => ne (sep102 h s e b c v).symm
  constructor
  · intro eqy
    subst j
    obtain ⟨u,uz,uw⟩ := h.via nz (fun r => A.ind.away az r aw)
    have ub := (mem_sdiff.mp (forced81 h g.step (mem_sdiff.mpr ⟨az,zo⟩)
      (mem_sdiff.mpr ⟨aw,wo⟩) nz uz uw)).1
    have uc : u ∉ C.pts := by
      intro m
      have ux : u ≠ x := fun v => s.out B b (v ▸ ub)
      obtain ⟨v,⟨p,r⟩,_⟩ := class103 h s m ux
      have vd := (del103 h s d p r).mp (D.ind.away (parts102 a).1 uz)
      have ve := (del103 h s e p r).mp (E.ind.away (parts102 c).1 uw)
      have vy := same109 h s d e eq (mem_inter.mpr ⟨p,vd⟩) (mem_inter.mpr ⟨p,ve⟩) yd je
      subst v
      exact (del103 h s b p r).mpr (mem_inter.mp yb).2 ub
    have ib := (base107 h s b g d nd a az ip iz).1
    have kb := (base107 h s b g e ne c aw kp kw).1
    exact ((one104 h s b (parts102 a).2.1 zo).unique
      ⟨mem_sdiff.mpr ⟨ib,C.ind.away s.mem ip⟩,iz⟩ ⟨mem_sdiff.mpr ⟨ub,uc⟩,uz⟩).trans
      ((one104 h s b (parts102 c).2.1 wo).unique
      ⟨mem_sdiff.mpr ⟨ub,uc⟩,uw⟩ ⟨mem_sdiff.mpr ⟨kb,C.ind.away s.mem kp⟩,kw⟩)
  intro v
  subst k
  obtain ⟨l,m⟩ := card_pos.mp (show 0 < (block97 x D ∩ block97 x E).card by
    rw [meet101 h s d e eq]; decide)
  obtain ⟨ld,le⟩ := mem_inter.mp m
  have p := (mem_inter.mp ld).1
  by_cases o : l ∈ B.pts
  · have lb : l ∈ block97 x B := mem_inter.mpr ⟨p,o⟩
    exact (same109 h s b d nd yb yd lb ld).trans (same109 h s b e ne lb le jb je)
  obtain ⟨u,⟨r,f⟩,_⟩ := mark108 h s t b g p o
  have uz := align108 h s t b g p o r f d (mem_inter.mp ld).2 a az
  have uw := align108 h s t b g p o r f e (mem_inter.mp le).2 c aw
  have ui := h.only nz uz uw iz kw
  exact False.elim (C.ind.away s.mem ip (ui ▸ (data103 r).2.2))
#print axioms parallel109

end Shortcuts.Horizon.Trade
