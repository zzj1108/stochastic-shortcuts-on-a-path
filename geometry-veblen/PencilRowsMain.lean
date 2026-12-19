import DeficitMain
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
include h s in
theorem meet125 (bb : B ∈ L) (ee : E ∈ L) (n : B ≠ E) :
    ∃ v, v ∈ block97 x B ∧ v ∈ block97 x E := by
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (block97 x B ∩ block97 x E).card by
    rw [meet101 h s bb ee n]; decide)
  exact ⟨v,mem_inter.mp m⟩

include h s t in
theorem move125 (d : Dir111 C x L B A p y) (f : Dir111 C x L E F p v)
    (k' : Dir111 C x L H K j k) (je : j ∈ block97 x E)
    (a' : Dir111 C x L B A q i) (c' : Dir111 C x L H K q z)
    (be : B ≠ E) (eh : E ≠ H) (bh : B ≠ H) (pj : p ≠ j)
    (pq : p ≠ q) (jq : j ≠ q)
    (vh : v ∉ H.pts) (l : D ∈ L) (dy : y ∈ D.pts) (dk : k ∈ D.pts) (dv : v ∈ D.pts) :
    on114 x i z v L := by
  obtain ⟨J,r,bj,hj,ji,jz,_,_⟩ := join111 h s t a' c' bh
  have vp := (mem_inter.mp f.atY).1
  have vd : v ∈ block97 x D := mem_inter.mpr ⟨vp,dv⟩
  have yd : y ∈ block97 x D := mem_inter.mpr ⟨(mem_inter.mp d.atY).1,dy⟩
  have kd : k ∈ block97 x D := mem_inter.mpr ⟨(mem_inter.mp k'.atY).1,dk⟩
  have bd : B ≠ D := by
    intro e
    subst D
    exact f.diff h s (same109 h s d.base f.base be vd f.atY d.atP f.atP)
  have ed : E ≠ D := by
    intro e
    subst D
    exact d.diff h s (same109 h s d.base f.base be d.atY yd d.atP f.atP)
  have hd : H ≠ D := fun e => vh (e.symm ▸ dv)
  by_cases eq : D = J
  · exact ⟨J,r,ji,jz,eq ▸ dv⟩
  obtain ⟨w,wd,wj⟩ := meet125 h s l r eq
  have wp := (mem_inter.mp wd).1
  have wb : w ∉ B.pts := by
    intro m
    have bw : w ∈ block97 x B := mem_inter.mpr ⟨wp,m⟩
    have yi := (same109 h s d.base l bd bw wd d.atY yd).symm.trans
      (same109 h s d.base r bj bw wj a'.atY (mem_inter.mpr ⟨(mem_inter.mp a'.atY).1,ji⟩))
    exact pq ((law110 h s t d.base d.arm d.atY a'.atY d.code a'.code).mp yi)
  have wh : w ∉ H.pts := by
    intro m
    have hw : w ∈ block97 x H := mem_inter.mpr ⟨wp,m⟩
    have kz := (same109 h s k'.base l hd hw wd k'.atY kd).symm.trans
      (same109 h s k'.base r hj hw wj c'.atY (mem_inter.mpr ⟨(mem_inter.mp c'.atY).1,jz⟩))
    exact jq ((law110 h s t k'.base k'.arm k'.atY c'.atY k'.code c'.code).mp kz)
  by_cases we : w ∈ E.pts
  · have wv := same109 h s f.base l ed (mem_inter.mpr ⟨wp,we⟩) wd f.atY vd
    exact ⟨J,r,ji,jz,wv ▸ (mem_inter.mp wj).2⟩
  obtain ⟨u,fu⟩ := inverse115 h s t f je
  have c := concur114 h s t f d be.symm bh eh a' c' fu k' wp we wb wh
    ⟨D,l,dv,dy,(mem_inter.mp wd).2⟩ ⟨J,r,ji,jz,(mem_inter.mp wj).2⟩
  obtain ⟨M,mm,mu,mk,mw⟩ := c
  have md : M = D := by
    by_contra nm
    have kw := same109 h s mm l nm (mem_inter.mpr ⟨(mem_inter.mp kd).1,mk⟩) kd
      (mem_inter.mpr ⟨wp,mw⟩) wd
    exact wh (kw ▸ (mem_inter.mp k'.atY).2)
  subst M
  have uv := same109 h s f.base l ed fu.atY (mem_inter.mpr ⟨(mem_inter.mp fu.atY).1,mu⟩) f.atY vd
  exact False.elim (pj ((law110 h s t f.base f.arm f.atY fu.atY f.code fu.code).mp uv.symm))
#print axioms move125

end Shortcuts.Horizon.Trade
