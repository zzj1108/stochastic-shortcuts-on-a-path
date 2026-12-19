import SymmetryMain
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
noncomputable def mate128 (C : Large G) (x : V) (L : Finset (Large G)) (B A : Large G) (p : V) : V := 
  if h : (∃ y, Dir111 C x L B A y p) then h.choose else p
variable (dense : 50 ≤ (full119 C x L).card)
local notation "μ" => mate128 C x L

include h s t b g in
theorem mateDir128 (pp : p ∈ block97 x B) :
    Dir111 C x L B A (μ B A p) p := by
  obtain ⟨f,a,eq,_⟩ := derange110 h s t b g
  have m := mem_image_of_mem f pp
  rw [eq] at m
  have e : ∃ y, Dir111 C x L B A y p := ⟨f p,b,g,m,pp,a p pp⟩
  rw [mate128,dif_pos e]
  exact e.choose_spec

include h s t in
theorem value128 (d : Dir111 C x L B A y p) : μ B A p = y :=
  (law110 h s t d.base d.arm d.atY d.atY (mateDir128 h s t d.base d.arm d.atY).code d.code).mp rfl

include h s t b g dense in
theorem rev128 (pp : p ∈ block97 x B) : μ B A (μ B A p) = p :=
  involution127 h s t b g dense
    (fun _ m => (mateDir128 h s t b g m).code)
    (fun _ m => (mateDir128 h s t b g m).atP)
    (fun _ m _ n => (law110 h s t b g m n (mateDir128 h s t b g m).code
      (mateDir128 h s t b g n).code).mpr) pp

structure Ray128 (x : V) (L : Finset (Large G)) (B H : Large G) (q v : V) (f : V → V) : Prop where
  left : B ∈ L
  right : H ∈ L
  ne : B ≠ H
  qb : q ∈ block97 x B
  qh : q ∈ block97 x H
  vp : v ∈ G.N x
  vb : v ∉ B.pts
  vh : v ∉ H.pts
  fix : f q = q
  maps : ∀ y ∈ block97 x B, f y ∈ block97 x H
  inj : Set.InjOn f ↑(block97 x B)
  line : ∀ y ∈ block97 x B, on114 x y (f y) v L

variable {f : V → V} (pr : Ray128 x L B H q v f)
include h s t in
theorem ray128 (bb : B ∈ L) (hh : H ∈ L) (ne : B ≠ H)
    (qb : q ∈ block97 x B) (qh : q ∈ block97 x H)
    (vp : v ∈ G.N x) (vb : v ∉ B.pts) (vh : v ∉ H.pts) :
    ∃ f, Ray128 x L B H q v f := by
  have make (y : V) : ∃ i, y ∈ block97 x B → i ∈ block97 x H ∧ on114 x y i v L := by
    by_cases a : y ∈ block97 x B
    · have yv : y ≠ v := fun e => vb (e ▸ (mem_inter.mp a).2)
      obtain ⟨D,⟨d,dy,dv⟩,_⟩ := plane101 h s t (mem_inter.mp a).1 vp yv
      obtain ⟨i,l,r⟩ := meet125 h s d hh (fun e => vh (e ▸ dv))
      exact ⟨i,fun _ => ⟨r,D,d,dy,(mem_inter.mp l).2,dv⟩⟩
    exact ⟨y,fun r => False.elim (a r)⟩
  choose f hf using make
  refine ⟨f,bb,hh,ne,qb,qh,vp,vb,vh,?_,fun _ a => (hf _ a).1,?_,fun _ a => (hf _ a).2⟩
  · obtain ⟨D,d,dq,df,dv⟩ := (hf q qb).2
    exact same109 h s d hh (fun e => vh (e ▸ dv))
      (mem_inter.mpr ⟨(mem_inter.mp (hf q qb).1).1,df⟩) (hf q qb).1
      (mem_inter.mpr ⟨(mem_inter.mp qb).1,dq⟩) qh
  intro y a z c eq
  obtain ⟨D,d,dy,df,dv⟩ := (hf y a).2
  obtain ⟨E,e,ez,ef,ev⟩ := (hf z c).2
  have l := (hf y a).1
  rw [←eq] at ef
  have de := (plane101 h s t (mem_inter.mp l).1 vp
    (fun i => vh (i ▸ (mem_inter.mp l).2))).unique ⟨d,df,dv⟩ ⟨e,ef,ev⟩
  subst E
  exact same109 h s bb d (fun i => vb (i.symm ▸ dv)) a
    (mem_inter.mpr ⟨(mem_inter.mp a).1,dy⟩) c (mem_inter.mpr ⟨(mem_inter.mp c).1,ez⟩)

include h s t pr in
theorem project128 (p' : p ∈ block97 x B) (l : D ∈ L) (dp : p ∈ D.pts) (dv : v ∈ D.pts) :
    f p ∈ D.pts := by
  obtain ⟨J,r,jp,jf,jv⟩ := pr.line p p'
  have eq := (plane101 h s t (mem_inter.mp p').1 pr.vp
    (fun i => pr.vb (i ▸ (mem_inter.mp p').2))).unique ⟨r,jp,jv⟩ ⟨l,dp,dv⟩
  exact eq ▸ jf

include h s t pr dense in
theorem transport128 (ga : Arm107 C x B A) (fh : Full115 C x H)
    (gk : Arm107 C x H K) (row : μ H K q = f (μ B A q))
    (pp : p ∈ block97 x B) (ee : E ∈ full119 C x L) (ep : p ∈ E.pts) (ev : v ∈ E.pts) :
    μ H K (f p) = f (μ B A p) := by
  by_cases pq : p = q
  · subst p; rw [pr.fix,row]
  have b' := pr.left
  have hh := pr.right
  obtain ⟨e,fe⟩ := mem_filter.mp ee
  have be : B ≠ E := fun l => pr.vb (l.symm ▸ ev)
  have eh : E ≠ H := fun l => pr.vh (l ▸ ev)
  have mp := pr.maps p pp
  have pe : p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp pp).1,ep⟩
  have je : f p ∈ block97 x E := mem_inter.mpr ⟨(mem_inter.mp mp).1,project128 h s t pr pp e ep ev⟩
  have pj : p ≠ f p := by
    intro eq
    rw [←eq] at mp
    exact pq (same109 h s b' hh pr.ne pp mp pr.qb pr.qh)
  have jq : f p ≠ q := fun eq => pq (pr.inj pp pr.qb (eq.trans pr.fix.symm))
  let y := μ B A p
  have yp : y ∈ block97 x B := (mateDir128 h s t b' ga pp).atP
  have dy := mateDir128 h s t b' ga yp
  rw [show μ B A y = p from rev128 h s t b' ga dense pp] at dy
  have fy := pr.maps y yp
  obtain ⟨U,u⟩ := realize115 h s t hh fh fy mp (fun eq => dy.diff h s (pr.inj yp pp eq))
  obtain ⟨F,ff⟩ := realize115 h s t e fe (mem_inter.mpr ⟨pr.vp,ev⟩) pe
    (fun i => pr.vb (i.symm ▸ (mem_inter.mp pp).2))
  have ia := (mateDir128 h s t b' ga pr.qb).atP
  have zu := (mateDir128 h s t hh u.arm pr.qh).atP
  have da := mateDir128 h s t b' ga ia
  have du := mateDir128 h s t hh u.arm zu
  rw [rev128 h s t b' ga dense pr.qb] at da
  rw [rev128 h s t hh u.arm dense pr.qh] at du
  obtain ⟨J,r,jy,jk,jv⟩ := pr.line y yp
  obtain ⟨M,m,mi,mz,mv⟩ := move125 h s t dy ff u je da du be eh pr.ne pj pq jq pr.vh r jy jk jv
  have eq := same109 h s hh m (fun i => pr.vh (i.symm ▸ mv)) zu
    (mem_inter.mpr ⟨(mem_inter.mp zu).1,mz⟩) (pr.maps _ ia)
    (mem_inter.mpr ⟨(mem_inter.mp (pr.maps _ ia)).1,project128 h s t pr ia m mi mv⟩)
  have dk := mateDir128 h s t hh gk pr.qh
  rw [row,←eq] at dk
  have uk := swap115 h s t u dk (mateDir128 h s t hh u.arm pr.qh) dk
  subst U
  rw [← value128 h s t u,rev128 h s t hh gk dense fy]
#print axioms ray128
#print axioms transport128

noncomputable def bad128 (C : Large G) (x : V) (L : Finset (Large G)) (v : V) :=
  (L \ full119 C x L).filter fun D => v ∈ D.pts

include h s t pr dense in
theorem good128 (ga : Arm107 C x B A) (fh : Full115 C x H)
    (ok : (bad128 C x L v).card ≤ 3) :
    ∃ K, Arm107 C x H K ∧ ∀ p ∈ block97 x B, μ H K (f p) = f (μ B A p) := by
  have m := mateDir128 h s t pr.left ga pr.qb
  obtain ⟨K,d⟩ := realize115 h s t pr.right fh pr.qh (pr.maps _ m.atP)
    (fun e => m.diff h s (pr.inj pr.qb m.atP (pr.fix.trans e)))
  have row := value128 h s t d
  let X := (block97 x B).filter fun p => μ H K (f p) ≠ f (μ B A p)
  have small : X.card ≤ 3 := by
    have w (p : V) (m' : p ∈ X) : ∃ E ∈ bad128 C x L v, p ∈ E.pts := by
      obtain ⟨a,o⟩ := mem_filter.mp m'
      obtain ⟨E,⟨l,k,u⟩,_⟩ := plane101 h s t (mem_inter.mp a).1 pr.vp
        (fun i => pr.vb (i ▸ (mem_inter.mp a).2))
      have nf : E ∉ full119 C x L := fun e => o (transport128 h s t dense pr ga fh d.arm row a e k u)
      exact ⟨E,mem_filter.mpr ⟨mem_sdiff.mpr ⟨l,nf⟩,u⟩,k⟩
    letI : Nonempty (Large G) := ⟨B⟩
    choose! R r j using w
    have inj : Set.InjOn R ↑X := by
      intro a m1 b m2 eq
      obtain ⟨l,u⟩ := mem_filter.mp (r a m1)
      have ap := (mem_filter.mp m1).1
      have bp := (mem_filter.mp m2).1
      exact same109 h s pr.left (mem_sdiff.mp l).1 (fun i => pr.vb (i.symm ▸ u)) ap
        (mem_inter.mpr ⟨(mem_inter.mp ap).1,j a m1⟩) bp
        (mem_inter.mpr ⟨(mem_inter.mp bp).1,eq.symm ▸ j b m2⟩)
    exact (card_le_card_of_injOn R r inj).trans ok
  have closed (a : V) (m' : a ∈ X) : μ B A a ∈ X := by
    obtain ⟨l,o⟩ := mem_filter.mp m'
    refine mem_filter.mpr ⟨(mateDir128 h s t pr.left ga l).atP,?_⟩
    rw [rev128 h s t pr.left ga dense l]
    intro eq
    apply o
    rw [←eq,rev128 h s t pr.right d.arm dense (pr.maps _ (mateDir128 h s t pr.left ga l).atP)]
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
    (rev128 h s t pr.left ga dense cp))
  have cx : c ∈ X := by
    apply mem_filter.mpr
    refine ⟨cp,?_⟩
    rw [r,rev128 h s t pr.right d.arm dense (pr.maps _ ap)]
    exact fun i => ca (pr.inj (mateDir128 h s t pr.left ga cp).atP ap i.symm)
  have neq : μ B A a ≠ μ B A c := fun i => ac
    ((rev128 h s t pr.left ga dense ap).symm.trans ((congrArg (μ B A) i).trans
      (rev128 h s t pr.left ga dense cp)))
  have sub : ({a,μ B A a,c,μ B A c} : Finset V) ⊆ X :=
    insert_subset ax (insert_subset (closed a ax) (insert_subset cx (singleton_subset_iff.mpr (closed c cx))))
  have cnt := (card_le_card sub).trans small
  have am := (mateDir128 h s t pr.left ga ap).diff h s
  have cm := (mateDir128 h s t pr.left ga cp).diff h s
  simp [am,cm,ac,mc,ca.symm,neq] at cnt
#print axioms good128
end Shortcuts.Horizon.Trade
