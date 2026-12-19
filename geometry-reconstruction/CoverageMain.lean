import RelayMain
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
variable {k : ℕ} {R : Large G → Finset (Large G)}
variable (arms : ∀ D ∈ L, ∀ A ∈ R D, Arm107 C x D A)
variable (few : (L.filter fun E => (R E).card + k ≤ 8).card ≤ 9)
variable {f : V → V} (pr : Ray128 x L B H q v f)
include h s t arms pr in
theorem good136 (br : B ∈ reg132 C x L) (hr : H ∈ reg132 C x L) (th : thick133 C x L k q) (ga : Arm107 C x B A) (fh : Full115 C x H)
    (ok : ((((L.filter fun E => (R E).card + k ≤ 8)).filter fun D => v ∈ D.pts)).card ≤ 3) :
    ∃ K, Arm107 C x H K ∧ ∀ p ∈ block97 x B, μ H K (f p) = f (μ B A p) := by
  have m := mateDir128 h s t pr.left ga pr.qb
  obtain ⟨K,d⟩ := realize115 h s t pr.right fh pr.qh (pr.maps _ m.atP)
    (fun e => m.diff h s (pr.inj pr.qb m.atP (pr.fix.trans e)))
  have row := value128 h s t d
  let X := (block97 x B).filter fun p => μ H K (f p) ≠ f (μ B A p)
  have small : X.card ≤ 3 := by
    have w (p : V) (m' : p ∈ X) : ∃ E ∈ (((L.filter fun E => (R E).card + k ≤ 8)).filter fun D => v ∈ D.pts), p ∈ E.pts := by
      obtain ⟨a,o⟩ := mem_filter.mp m'
      obtain ⟨E,⟨l,ep,u⟩,_⟩ := plane101 h s t (mem_inter.mp a).1 pr.vp
        (fun i => pr.vb (i ▸ (mem_inter.mp a).2))
      have nf : E ∈ (L.filter fun E => (R E).card + k ≤ 8) := by
        apply mem_filter.mpr
        refine ⟨l,le_of_not_gt fun big => o ?_⟩
        exact relay135 h s t pr th br hr ga d.arm row a l ep u _ (arms E l) big
      exact ⟨E,mem_filter.mpr ⟨nf,u⟩,ep⟩
    letI : Nonempty (Large G) := ⟨B⟩
    choose! R r j using w
    have inj : Set.InjOn R ↑X := by
      intro a m1 b m2 eq
      obtain ⟨l,u⟩ := mem_filter.mp (r a m1)
      have ap := (mem_filter.mp m1).1
      have bp := (mem_filter.mp m2).1
      exact same109 h s pr.left (mem_filter.mp l).1 (fun i => pr.vb (i.symm ▸ u)) ap
        (mem_inter.mpr ⟨(mem_inter.mp ap).1,j a m1⟩) bp
        (mem_inter.mpr ⟨(mem_inter.mp bp).1,eq.symm ▸ j b m2⟩)
    exact (card_le_card_of_injOn R r inj).trans ok
  have closed (a : V) (m' : a ∈ X) : μ B A a ∈ X := by
    obtain ⟨l,o⟩ := mem_filter.mp m'
    refine mem_filter.mpr ⟨(mateDir128 h s t pr.left ga l).atP,?_⟩
    rw [rev132 h s t pr.left ga br l]
    intro eq
    apply o
    rw [←eq,rev132 h s t pr.right d.arm hr (pr.maps _ (mateDir128 h s t pr.left ga l).atP)]
  refine ⟨K,d.arm,?_⟩
  intro a ap
  apply Classical.byContradiction; intro o
  have ax : a ∈ X := mem_filter.mpr ⟨ap,o⟩
  have eq : (block97 x B).image f = block97 x H := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr pr.maps)
    rw [card_image_of_injOn pr.inj,
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B pr.left),
      show (block97 x H).card = 8 from h.coclique400 H.ind H.sz x (s.out H pr.right)]
  have l := mateDir128 h s t pr.right d.arm (pr.maps _ ap)
  have lp := l.atP
  rw [←eq] at lp
  obtain ⟨c,cp,r⟩ := mem_image.mp lp
  have ac : a ≠ c := fun i => l.diff h s ((congrArg f i).trans r)
  have mc : μ B A a ≠ c := fun i => o (r.symm.trans (congrArg f i.symm))
  have ca : μ B A c ≠ a := fun i => mc ((congrArg (μ B A) i.symm).trans
    (rev132 h s t pr.left ga br cp))
  have cx : c ∈ X := by
    apply mem_filter.mpr
    refine ⟨cp,?_⟩
    rw [r,rev132 h s t pr.right d.arm hr (pr.maps _ ap)]
    exact fun i => ca (pr.inj (mateDir128 h s t pr.left ga cp).atP ap i.symm)
  have neq : μ B A a ≠ μ B A c := fun i => ac
    ((rev132 h s t pr.left ga br ap).symm.trans ((congrArg (μ B A) i).trans
      (rev132 h s t pr.left ga br cp)))
  have sub : ({a,μ B A a,c,μ B A c} : Finset V) ⊆ X :=
    insert_subset ax (insert_subset (closed a ax) (insert_subset cx (singleton_subset_iff.mpr (closed c cx))))
  have cnt := (card_le_card sub).trans small
  have am := (mateDir128 h s t pr.left ga ap).diff h s
  have cm := (mateDir128 h s t pr.left ga cp).diff h s
  simp [am,cm,ac,mc,ca.symm,neq] at cnt
#print axioms good136
include h s t few in
theorem clean136 (bb : B ∈ L) (br : r ∈ block97 x B) :
    ∃ E ∈ L, B ≠ E ∧ r ∈ E.pts ∧
      ∀ v ∈ block97 x E, v ≠ r → ((((L.filter fun E => (R E).card + k ≤ 8)).filter fun E => v ∈ E.pts)).card ≤ 3 := by
  classical
  by_contra! o
  let T := (L.filter fun D => r ∈ D.pts).erase B
  have sz : T.card = 7 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mpr ⟨bb,(mem_inter.mp br).2⟩),pencil101 h s t (mem_inter.mp br).1]
  have get (D : Large G) (d : D ∈ T) :
      ∃ v ∈ block97 x D, v ≠ r ∧ 3 < ((((L.filter fun E => (R E).card + k ≤ 8)).filter fun E => v ∈ E.pts)).card := by
    obtain ⟨n,k⟩ := mem_erase.mp d
    exact o D (mem_filter.mp k).1 n.symm (mem_filter.mp k).2
  choose! u hu nu big using get
  have inj : Set.InjOn u ↑T := by
    intro D d E e eq
    obtain ⟨a,l⟩ := mem_filter.mp (mem_erase.mp d).2
    obtain ⟨c,m⟩ := mem_filter.mp (mem_erase.mp e).2
    by_contra n
    exact nu D d (same109 h s a c n (hu D d) (eq.symm ▸ hu E e)
      (mem_inter.mpr ⟨(mem_inter.mp br).1,l⟩) (mem_inter.mpr ⟨(mem_inter.mp br).1,m⟩))

  let P := T.image u
  have a : P ⊆ G.N x := image_subset_iff.mpr fun D d => (mem_inter.mp (hu D d)).1
  obtain ⟨l,j⟩ := linear132 h s t P ((L.filter fun E => (R E).card + k ≤ 8)) a (filter_subset _ _)
  have low (v : V) (m : v ∈ P) : 4 ≤ (((L.filter fun E => (R E).card + k ≤ 8)).filter fun E => v ∈ E.pts).card := by
    obtain ⟨D,d,rfl⟩ := mem_image.mp m
    exact big D d
  have r := (bounds131 P ((L.filter fun E => (R E).card + k ≤ 8)) (fun p B => p ∈ B.pts) l j).2 few low
  unfold P at r
  rw [card_image_of_injOn inj,sz] at r
  omega
#print axioms clean136
include h s t arms few in
theorem bundle136 (br : B ∈ reg132 C x L) (hr : H ∈ reg132 C x L) (bh : B ≠ H) (qh : q ∈ H.pts) (th : thick133 C x L k q) 
    (qb : q ∈ block97 x B) (rb : r ∈ block97 x B) (qr : q ≠ r)
    :
    ∃ (Y : Finset V) (g : V → V → V),
      Y.card = 6 ∧
      (∀ v ∈ Y, respects130 C x L B B (g v) ∧ Set.InjOn (g v) ↑(block97 x B) ∧
        g v q = q ∧ g v r = r) ∧
      (∀ y ∈ block97 x B \ {q,r}, Set.InjOn (fun v => g v y) ↑Y) ∧
      (∀ v ∈ Y, ∀ y ∈ block97 x B \ {q,r}, g v y = y → ∀ z ∈ block97 x B, g v z = z) := by
  classical
  obtain ⟨bb,ff⟩ := mem_filter.mp (mem_filter.mp br).1
  obtain ⟨hh,fa⟩ := mem_filter.mp (mem_filter.mp hr).1
  obtain ⟨E,e,be,re,clean⟩ := clean136 h s t few bb rb
  have qh' : q ∈ block97 x H := mem_inter.mpr ⟨(mem_inter.mp qb).1,qh⟩
  have re' : r ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp rb).1,re⟩
  have qe : q ∉ E.pts := fun l => qr (same109 h s bb e be qb
    (mem_inter.mpr ⟨(mem_inter.mp qb).1,l⟩) rb re')
  have eh : E ≠ H := fun i => qe (i.symm ▸ qh)
  obtain ⟨j,je,jh⟩ := meet125 h s e hh eh
  have jr : j ≠ r := by
    intro l
    subst j
    exact qr (same109 h s bb hh bh qb qh' rb jh)
  let Y := block97 x E \ {j,r}
  have ys : Y.card = 6 := by
    unfold Y
    rw [card_sdiff (insert_subset je (singleton_subset_iff.mpr re')),
      show (block97 x E).card = 8 from h.coclique400 E.ind E.sz x (s.out E e)]
    simp [jr]
  have loc (v : V) (a : v ∈ Y) : v ∈ G.N x ∧ v ∉ B.pts ∧ v ∉ H.pts ∧
      ((((L.filter fun E => (R E).card + k ≤ 8)).filter fun E => v ∈ E.pts)).card ≤ 3 := by
    obtain ⟨ve,o⟩ := mem_sdiff.mp a
    have vp := (mem_inter.mp ve).1
    have vr : v ≠ r := fun i => o (mem_insert.mpr (Or.inr (mem_singleton.mpr i)))
    exact ⟨vp,fun l => vr (same109 h s bb e be (mem_inter.mpr ⟨vp,l⟩) ve rb re'),
      fun l => o (mem_insert.mpr (Or.inl (same109 h s e hh eh ve (mem_inter.mpr ⟨vp,l⟩) je jh))),
      clean v ve vr⟩
  have make (v : V) (a : v ∈ Y) : ∃ f, Ray128 x L B H q v f := by
    obtain ⟨p,u,l,_⟩ := loc v a
    exact ray128 h s t bb hh bh qb qh' p u l
  choose! f hf using make
  obtain ⟨w,wy⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨p,u,l,small⟩ := loc w wy
  obtain ⟨k,rev⟩ := ray128 h s t hh bb bh.symm qh' qb p l u
  have back : respects130 C x L H B k :=
    ⟨rev.maps,fun _ a => good136 h s t arms rev hr br th a ff small⟩
  let g := fun v y => k (f v y)
  have idw (y : V) (m : y ∈ block97 x B) : g w y = y := by
    obtain ⟨D,d,dy,df,dw⟩ := (hf w wy).line y m
    have ky := project128 h s t rev ((hf w wy).maps y m) d df dw
    exact same109 h s bb d (fun i => u (i.symm ▸ dw))
      (rev.maps _ ((hf w wy).maps y m))
      (mem_inter.mpr ⟨(mem_inter.mp (rev.maps _ ((hf w wy).maps y m))).1,ky⟩)
      m (mem_inter.mpr ⟨(mem_inter.mp m).1,dy⟩)
  have sep (y : V) (ym : y ∈ block97 x B \ {q,r}) : Set.InjOn (fun v => g v y) ↑Y := by
    obtain ⟨m,o⟩ := mem_sdiff.mp ym
    have yo : y ∉ E.pts := fun a => o (mem_insert.mpr (Or.inr (mem_singleton.mpr
      (same109 h s bb e be m (mem_inter.mpr ⟨(mem_inter.mp m).1,a⟩) rb re'))))
    intro v a z c eq
    have fy := (hf v a).maps y m
    have same := rev.inj fy ((hf z c).maps y m) eq
    have n : y ≠ f v y := by
      intro i
      rw [←i] at fy
      exact o (mem_insert.mpr (Or.inl (same109 h s bb hh bh m fy qb qh')))
    obtain ⟨D,d,dy,df,dv⟩ := (hf v a).line y m
    obtain ⟨J,j',jy,jf,jz⟩ := (hf z c).line y m
    rw [←same] at jf
    have dj := (plane101 h s t (mem_inter.mp m).1 (mem_inter.mp fy).1 n).unique
      ⟨d,dy,df⟩ ⟨j',jy,jf⟩
    subst J
    have ve := (mem_sdiff.mp a).1
    have ze := (mem_sdiff.mp c).1
    exact same109 h s e d (fun i => yo (i.symm ▸ dy)) ve
      (mem_inter.mpr ⟨(mem_inter.mp ve).1,dv⟩) ze (mem_inter.mpr ⟨(mem_inter.mp ze).1,jz⟩)
  refine ⟨Y,g,ys,?_,sep,?_⟩
  · intro v a
    have pr := hf v a
    have forw : respects130 C x L B H (f v) :=
      ⟨pr.maps,fun _ d => good136 h s t arms pr br hr th d fa (loc v a).2.2.2⟩
    refine ⟨comp130 forw back,fun _ m _ n i => pr.inj m n
      (rev.inj (pr.maps _ m) (pr.maps _ n) i),?_,?_⟩
    · exact (congrArg k pr.fix).trans rev.fix
    have atj (z : V) (zy : z ∈ Y) : f z r = j := by
      have m := (hf z zy).maps r rb
      exact same109 h s e hh eh (mem_inter.mpr ⟨(mem_inter.mp m).1,
        project128 h s t (hf z zy) rb e re (mem_inter.mp (mem_sdiff.mp zy).1).2⟩) m je jh
    exact (congrArg k ((atj v a).trans (atj w wy).symm)).trans (idw r rb)
  intro v a y m i
  have eq : v = w := sep y m a wy (i.trans (idw y (mem_sdiff.mp m).1).symm)
  subst v
  exact idw
#print axioms bundle136

end Shortcuts.Horizon.Trade
