import LocalMoveMain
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
local notation "μ" => mate128 C x L
local notation "W" => reg132 C x L
include h s t in
theorem find135 {k : ℕ} (th : thick133 C x L k q) (qp : q ∈ G.N x)
    (e : E ∈ L) (qe : q ∉ E.pts) (ve : v ∈ block97 x E)
    (R : Finset (Large G)) (arms : ∀ F ∈ R, Arm107 C x E F) (big : 8 < R.card + k) :
    ∃ J ∈ W, q ∈ block97 x J ∧ v ∉ J.pts ∧ ∃ F, Dir111 C x L E F (μ E F v) v ∧
      μ E F v ∈ block97 x J := by
  let P := L.filter fun D => q ∈ D.pts
  have c : P.card = 8 := pencil101 h s t qp
  have get (F : Large G) (m : F ∈ R) : ∃ J ∈ P, μ E F v ∈ block97 x J := by
    have a := (mateDir128 h s t e (arms F m) ve).atP
    obtain ⟨J,⟨l,u,r⟩,_⟩ := plane101 h s t qp (mem_inter.mp a).1
      (fun i => qe (i.symm ▸ (mem_inter.mp a).2))
    exact ⟨J,mem_filter.mpr ⟨l,u⟩,mem_inter.mpr ⟨(mem_inter.mp a).1,r⟩⟩
  letI : Nonempty (Large G) := ⟨E⟩
  choose! D hd md using get
  have ne (F : Large G) (m : F ∈ R) : E ≠ D F :=
    fun i => qe (i.symm ▸ (mem_filter.mp (hd F m)).2)
  have inj : Set.InjOn D ↑R := by
    intro A a B b eq
    exact uniq130 h s t e (arms A a) (arms B b) ve
      (same109 h s e (mem_filter.mp (hd A a)).1 (ne A a)
        (mateDir128 h s t e (arms A a) ve).atP (md A a)
        (mateDir128 h s t e (arms B b) ve).atP (eq.symm ▸ md B b))
  let T := (W).filter fun J => q ∈ J.pts
  have sub : T ⊆ P := filter_subset_filter _ (fun _ m => (mem_filter.mp (mem_filter.mp m).1).1)
  have hit : (R.image D ∩ T).Nonempty := by
    have a := card_le_card (union_subset (image_subset_iff.mpr hd) sub)
    have z := card_union_add_card_inter (R.image D) T
    rw [card_image_of_injOn inj] at z
    change k ≤ T.card at th
    exact card_pos.mp (by omega)
  obtain ⟨J,j⟩ := hit
  obtain ⟨u,l⟩ := mem_inter.mp j
  obtain ⟨F,m,rfl⟩ := mem_image.mp u
  have d := mateDir128 h s t e (arms F m) ve
  refine ⟨_,(mem_filter.mp l).1,mem_inter.mpr ⟨qp,(mem_filter.mp l).2⟩,?_,F,d,md F m⟩
  exact fun i => d.diff h s (same109 h s e (mem_filter.mp (hd F m)).1 (ne F m) ve
    (mem_inter.mpr ⟨(mem_inter.mp ve).1,i⟩) d.atP (md F m))

variable {f : V → V} (pr : Ray128 x L B H q v f)
include h s t pr in
theorem relay135 {k : ℕ} (th : thick133 C x L k q) (br : B ∈ W) (hr : H ∈ W)
    (ga : Arm107 C x B A) (gk : Arm107 C x H K) (row : μ H K q = f (μ B A q))
    (pp : p ∈ block97 x B) (e : E ∈ L) (ep : p ∈ E.pts) (ev : v ∈ E.pts)
    (R : Finset (Large G)) (arms : ∀ F ∈ R, Arm107 C x E F) (big : 8 < R.card + k) :
    μ H K (f p) = f (μ B A p) := by
  by_cases pq : p = q
  · subst p; rw [pr.fix,row]
  have pe : p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp pp).1,ep⟩
  have ve : v ∈ block97 x E := mem_inter.mpr ⟨pr.vp,ev⟩
  have be : B ≠ E := fun i => pr.vb (i.symm ▸ ev)
  have qe : q ∉ E.pts := fun i => pq (same109 h s pr.left e be pp pe pr.qb
    (mem_inter.mpr ⟨(mem_inter.mp pr.qb).1,i⟩))
  obtain ⟨J,j,qj,vj,F,d,jp⟩ := find135 h s t th (mem_inter.mp pr.qb).1 e qe ve R arms big
  have fh := (mem_filter.mp (mem_filter.mp hr).1).2
  have fb := (mem_filter.mp (mem_filter.mp br).1).2
  let u := μ E F v
  have ue : u ∈ E.pts := (mem_inter.mp d.atP).2
  have aq := (mateDir128 h s t pr.left ga pr.qb).atP
  by_cases bj : B = J
  · subst J
    have pu := same109 h s pr.left e be pp pe jp d.atP
    rw [←pu] at d
    exact star134 h s t pr br hr ga fh gk row pp e d ep ev
  have jj := (mem_filter.mp (mem_filter.mp j).1).1
  obtain ⟨a,r⟩ := ray128 h s t pr.left jj bj pr.qb qj pr.vp pr.vb vj
  obtain ⟨b,w⟩ := ray128 h s t jj pr.left (Ne.symm bj) qj pr.qb pr.vp vj pr.vb
  have up : b u = p := same109 h s pr.left e be (w.maps _ jp)
    (mem_inter.mpr ⟨(mem_inter.mp (w.maps _ jp)).1,project128 h s t w jp e ue ev⟩) pp pe
  obtain ⟨U,du⟩ : ∃ U, Arm107 C x J U ∧ μ J U q = a (μ B A q) := by
    obtain ⟨U,m⟩ := realize115 h s t jj (mem_filter.mp (mem_filter.mp j).1).2 qj (r.maps _ aq)
      (fun i => (mateDir128 h s t pr.left ga pr.qb).diff h s (r.inj pr.qb aq (r.fix.trans i)))
    exact ⟨U,m.arm,value128 h s t m⟩
  have mb : μ B A q = b (μ J U q) := by rw [du.2,back134 h s t r w aq]
  have z := star134 h s t w j br du.1 fb ga mb jp e d ue ev
  change μ B A (b u) = b (μ J U u) at z
  rw [up] at z
  have um := (mateDir128 h s t jj du.1 jp).atP
  rw [z,←up]
  by_cases jh : J = H
  · subst J
    have same : μ H K q = μ H U q := by
      rw [row,mb,back134 h s t w pr (mateDir128 h s t pr.right du.1 pr.qh).atP]
    have eq := uniq130 h s t pr.right du.1 gk pr.qh same.symm
    subst U
    rw [back134 h s t w pr jp,back134 h s t w pr um]
  obtain ⟨c,l⟩ := ray128 h s t jj pr.right jh qj pr.qh pr.vp vj pr.vh
  have mc : μ H K q = c (μ J U q) := by rw [row,mb,compose134 h s t w pr l (mateDir128 h s t jj du.1 qj).atP]
  rw [compose134 h s t w pr l jp,compose134 h s t w pr l um]
  exact star134 h s t l j hr du.1 fh gk mc jp e d ue ev
#print axioms find135
#print axioms relay135

end Shortcuts.Horizon.Trade
