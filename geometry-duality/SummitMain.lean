import LayersMain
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
theorem bounds150 {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (R : α → β → Prop) [∀ i j, Decidable (R i j)]
    (one : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (D.filter fun l => R i l ∧ R j l).card ≤ 1)
    (_dual : ∀ l ∈ D, ∀ k ∈ D, l ≠ k → (P.filter fun i => R i l ∧ R i k).card ≤ 1) :
    (D.card ≤ 27 → (∀ i ∈ P, 7 ≤ (D.filter fun l => R i l).card) → P.card ≤ 6) ∧
    (D.card ≤ 11 → (∀ i ∈ P, 4 ≤ (D.filter fun l => R i l).card) → P.card ≤ 6) := by
  constructor
  · intro sz low
    by_contra! n
    obtain ⟨Q,sub,c⟩ := exists_subset_card_eq (show 7 ≤ P.card by omega)
    have a := collisions131 Q D R (fun i m j l => one i (sub m) j (sub l))
    have b := sum_le_sum (s := Q) fun i m => low i (sub m)
    rw [sum_const,smul_eq_mul,degreeSum131 Q D R,c] at b
    rw [c] at a
    have k (u : ℕ) : 2*u ≤ 2 + u*(u-1) := by
      by_cases z : u < 2
      · omega
      have := Nat.mul_le_mul_left (u-1) (show 2 ≤ u by omega)
      rw [Nat.mul_comm (u-1) u] at this
      omega
    have y := sum_le_sum (s := D) fun l _ => k (Q.filter fun i => R i l).card
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
    omega
  · intro sz low
    by_contra! n
    obtain ⟨Q,sub,c⟩ := exists_subset_card_eq (show 7 ≤ P.card by omega)
    have a := collisions131 Q D R (fun i m j l => one i (sub m) j (sub l))
    have b := sum_le_sum (s := Q) fun i m => low i (sub m)
    rw [sum_const,smul_eq_mul,degreeSum131 Q D R,c] at b
    rw [c] at a
    have k (u : ℕ) : 4*u ≤ 6 + u*(u-1) := by
      by_cases z : u < 4
      · interval_cases u <;> decide
      have := Nat.mul_le_mul_left (u-1) (show 4 ≤ u by omega)
      rw [Nat.mul_comm (u-1) u] at this
      omega
    have y := sum_le_sum (s := D) fun l _ => k (Q.filter fun i => R i l).card
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
    omega
#print axioms bounds150
local notation "W" => reg132 C x L
include h s t in
theorem regular150 (sz : 30 ≤ (full119 C x L).card) :
    (full119 C x L).card ≤ (W).card + 3 := by
  let P := poor132 C x L
  let F := full119 C x L
  have pf : P ⊆ G.N x := filter_subset _ _
  have fl : F ⊆ L := filter_subset _ _
  obtain ⟨a,d⟩ := linear132 h s t P (L \ F) pf sdiff_subset
  have small : P.card ≤ 6 := (bounds150 P (L \ F) (fun i l => i ∈ l.pts) a d).1
    (by rw [card_sdiff fl,t];change 30 ≤ F.card at sz;omega) (fun _ m => (mem_filter.mp m).2)
  let D := F \ W
  have df : D ⊆ F := sdiff_subset
  have two (B : Large G) (m : B ∈ D) :
      2 ≤ (P.filter fun p => p ∈ B.pts).card := by
    obtain ⟨l,o⟩ := mem_sdiff.mp m
    exact Nat.lt_of_not_ge (fun i => o (mem_filter.mpr ⟨l,i⟩))
  -- Distinct exceptional full lines cannot share a poor point.
  have one (p : V) (m : p ∈ P) : (D.filter fun B => p ∈ B.pts).card ≤ 1 := by
    have l := pencil101 h s t (pf m)
    have b : 7 ≤ (bad128 C x L p).card := (mem_filter.mp m).2
    have sub : (D.filter fun B => p ∈ B.pts) ∪ bad128 C x L p ⊆ L.filter fun B => p ∈ B.pts := by
      intro B k
      rcases mem_union.mp k with u|u
      · exact mem_filter.mpr ⟨fl (df (mem_filter.mp u).1),(mem_filter.mp u).2⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
    have z := card_le_card sub
    have dis : Disjoint (D.filter fun B => p ∈ B.pts) (bad128 C x L p) := disjoint_left.mpr (fun _ i j =>
      (mem_sdiff.mp (mem_filter.mp j).1).2 (df (mem_filter.mp i).1))
    rw [card_union_of_disjoint dis,l] at z
    omega
  have u := sum_le_sum two
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,←degreeSum131 P D (fun p B => p ∈ B.pts)] at u
  rw [sum_const,smul_eq_mul] at v
  have k := u.trans v
  have eq : D.card = F.card - (W).card := card_sdiff (show W ⊆ F from filter_subset _ _)
  change F.card ≤ (W).card + 3
  omega

include h s t in
theorem pivots150 (br : B ∈ W) (k : ℕ) (kk : k = 4 ∨ k = 5 ∨ k = 6)
    (sz : 7*k ≤ (W).card + 5) :
    ∃ p ∈ block97 x B, ∃ q ∈ block97 x B, p ≠ q ∧ thick133 C x L k p ∧ thick133 C x L k q := by
  let P := block97 x B
  have wl : W ⊆ L := fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  have c : P.card = 8 := h.coclique400 B.ind B.sz x (s.out B (wl br))
  let D := (W).erase B
  have low (H : Large G) (m : H ∈ D) : 1 ≤ (P.filter fun p => p ∈ H.pts).card := by
    obtain ⟨n,u⟩ := mem_erase.mp m
    obtain ⟨v,a,b⟩ := meet125 h s (wl br) (wl u) n.symm
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨a,(mem_inter.mp b).2⟩⟩
  have a := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_one,←degreeSum131 P D (fun p H => p ∈ H.pts)] at a
  let Y := P.filter (thick133 C x L k)
  have bound (p : V) (m : p ∈ P) :
      (D.filter fun H => p ∈ H.pts).card ≤ (k-2) + (9-k)*(if p ∈ Y then 1 else 0) := by
    have cp := card_le_card (show (W).filter (fun H => p ∈ H.pts) ⊆ L.filter (fun H => p ∈ H.pts)
      from filter_subset_filter _ wl)
    rw [pencil101 h s t (mem_inter.mp m).1] at cp
    unfold D
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨br,(mem_inter.mp m).2⟩)]
    split
    · omega
    next o =>
      have n : ¬thick133 C x L k p := fun i => o (mem_filter.mpr ⟨m,i⟩)
      unfold thick133 at n
      omega
  have c1 := a.trans (sum_le_sum bound)
  rw [sum_add_distrib,sum_const,smul_eq_mul,c,←mul_sum,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr (show Y ⊆ P from filter_subset _ _)] at c1
  have ed : D.card = (W).card-1 := card_erase_of_mem br
  have ct : 1 < Y.card := by rcases kk with rfl|rfl|rfl <;> omega
  obtain ⟨p,u,q,v,n⟩ := one_lt_card.mp ct
  exact ⟨p,(mem_filter.mp u).1,q,(mem_filter.mp v).1,n,(mem_filter.mp u).2,(mem_filter.mp v).2⟩

section
variable {k : ℕ} {R : Large G → Finset (Large G)}
variable (arms : ∀ D ∈ L, ∀ A ∈ R D, Arm107 C x D A)
variable (few : (L.filter fun E => (R E).card + k ≤ 8).card ≤ 11)
include h s t few in
theorem clean150 (bb : B ∈ L) (br : r ∈ block97 x B) :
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
  have r := (bounds150 P ((L.filter fun E => (R E).card + k ≤ 8)) (fun p B => p ∈ B.pts) l j).2 few low
  unfold P at r
  rw [card_image_of_injOn inj,sz] at r
  omega
#print axioms clean150
include h s t arms few in
theorem bundle150 (br : B ∈ reg132 C x L) (hr : H ∈ reg132 C x L) (bh : B ≠ H) (qh : q ∈ H.pts) (th : thick133 C x L k q) 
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
  obtain ⟨E,e,be,re,clean⟩ := clean150 h s t few bb rb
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
#print axioms bundle150

variable (br : B ∈ reg132 C x L) (kk : k = 4 ∨ k = 5 ∨ k = 6)
include h s t arms few br kk in
theorem swap150 (th : thick133 C x L k q)  (fb : B ∈ full119 C x L) (ga : Arm107 C x B A)
    (qb : q ∈ block97 x B) (rb : r ∈ block97 x B) (qr : q ≠ r)
    (mate : μ B A q = r)  :
    ∃ f, respects130 C x L B B f ∧ f q = q ∧ f r = r ∧
      ∀ y ∈ block97 x B \ {q,r}, f y = μ B A y := by
  have large : 1 < ((reg132 C x L).filter fun H => q ∈ H.pts).card := by
    unfold thick133 at th
    omega
  obtain ⟨H,m,n⟩ := exists_mem_ne large B
  obtain ⟨hr,qh⟩ := mem_filter.mp m
  obtain ⟨Y,g,ys,facts,yi,fix⟩ := bundle150 h s t arms few br hr n.symm qh th qb rb qr
  have bb := (mem_filter.mp fb).1
  let X := block97 x B \ {q,r}
  have xs : X.card = 6 := by
    unfold X
    rw [card_sdiff (insert_subset qb (singleton_subset_iff.mpr rb)),
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B bb)]
    simp [qr]
  have mm := rev132 h s t bb ga br qb
  rw [mate] at mm
  have cl (y : V) (a : y ∈ X) : μ B A y ∈ X := by
    obtain ⟨l,o⟩ := mem_sdiff.mp a
    have rev := rev132 h s t bb ga br l
    refine mem_sdiff.mpr ⟨(mateDir128 h s t bb ga l).atP,fun m => o ?_⟩
    rcases mem_insert.mp m with eq|i
    · rw [eq,mate] at rev
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr rev.symm))
    rw [mem_singleton.mp i,mm] at rev
    exact mem_insert.mpr (Or.inl rev.symm)
  have maps (v : V) (l : v ∈ Y) (y : V) (a : y ∈ X) : g v y ∈ X := by
    obtain ⟨u,i,qf,rf⟩ := facts v l
    obtain ⟨m,o⟩ := mem_sdiff.mp a
    refine mem_sdiff.mpr ⟨u.1 _ m,fun r => o ?_⟩
    rcases mem_insert.mp r with eq|t'
    · exact mem_insert.mpr (Or.inl (i m qb (eq.trans qf.symm)))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (i m rb ((mem_singleton.mp t').trans rf.symm))))
  have orbit (y : V) (a : y ∈ X) : Y.image (fun v => g v y) = X := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun v l => maps v l y a)
    rw [card_image_of_injOn (yi y a),ys,xs]
  have stable (v : V) (l : v ∈ Y) {J : Large G} (j : Arm107 C x B J)
      (m : ∀ y ∈ block97 x B, μ B J (g v y) = g v (μ B J y)) (moved : ∀ z ∈ X, g v z ≠ z) : J = A := by
    obtain ⟨_,_,qf,rf⟩ := facts v l
    have eq : μ B J q = q ∨ μ B J q = r := by
      by_contra! bad
      have a : μ B J q ∈ X := mem_sdiff.mpr ⟨(mateDir128 h s t bb j qb).atP,by simp [bad.1,bad.2]⟩
      have z := m q qb
      rw [qf] at z
      have all' := fix v l _ a z.symm
      obtain ⟨y,yp⟩ := card_pos.mp (show 0 < X.card by omega)
      exact False.elim (by
        have dummy := all' y (mem_sdiff.mp yp).1
        exact moved y yp dummy)
    exact uniq130 h s t bb j ga qb
      ((eq.resolve_left ((mateDir128 h s t bb j qb).diff h s).symm).trans mate.symm)
  have comm (v : V) (l : v ∈ Y) (y : V) (p : y ∈ X) :
      g v (μ B A y) = μ B A (g v y) := by
    obtain ⟨u,_,qf,rf⟩ := facts v l
    obtain ⟨K,k,w⟩ := u.2 A ga
    have a := w q qb
    rw [qf,mate,rf] at a
    have ka := uniq130 h s t bb k ga qb (a.trans mate.symm)
    subst K
    exact (w y (mem_sdiff.mp p).1).symm
  have rev (v : V) (l : v ∈ Y) (y : V) (p : y ∈ X) (n : g v y ≠ y)
      (a : g v (g v y) = y) : g v y = μ B A y := by
    have r := (mem_sdiff.mp p).1
    have u := (facts v l).1
    obtain ⟨J,d⟩ := realize115 h s t bb (mem_filter.mp fb).2 r (u.1 _ r) n.symm
    obtain ⟨K,k,w⟩ := u.2 J d.arm
    have m := w y r
    rw [value128 h s t d,a] at m
    have inv := rev132 h s t bb d.arm br r
    rw [value128 h s t d] at inv
    have eq := uniq130 h s t bb k d.arm (u.1 _ r) (m.trans inv.symm)
    subst K
    have ja := stable v l d.arm w (fun z b' f => n (fix v l z b' f y r))
    subst J
    exact (value128 h s t d).symm
  obtain ⟨v,l,c⟩ := parity129 X Y xs (μ B A) cl
    (fun _ a => rev132 h s t bb ga br (mem_sdiff.mp a).1)
    (fun _ a => (mateDir128 h s t bb ga (mem_sdiff.mp a).1).diff h s)
    g orbit yi (fun v l _ m _ n => (facts v l).2.1 (mem_sdiff.mp m).1 (mem_sdiff.mp n).1)
    comm (fun v l y p e z a => fix v l y p e z (mem_sdiff.mp a).1) rev
  obtain ⟨u,_,qf,rf⟩ := facts v l
  exact ⟨_,comp130 (comp130 u u) u,by simp [qf],by simp [rf],c⟩
include h s t arms few br kk in
theorem pivot150 (qb : q ∈ block97 x B) (th : thick133 C x L k q) : Turns137 C x L B q := by
  intro A ga
  have fb := (mem_filter.mp br).1
  have d := mateDir128 h s t (mem_filter.mp fb).1 ga qb
  obtain ⟨f,l,m,n,a⟩ := swap150 h s t arms few br kk th fb ga qb d.atP (d.diff h s) rfl
  exact ⟨f,l,m,n,fun _ u i j => a _ (mem_sdiff.mpr ⟨u,by simp [i,j]⟩)⟩

end
include h s t in
theorem loss150 (f : Large G → Finset (Large G)) (arms : ∀ B ∈ L, ∀ A ∈ f B, Arm107 C x B A)
    (big : 344 ≤ ∑ B ∈ L, (f B).card) :
    ∃ k : ℕ, (k = 4 ∨ k = 5 ∨ k = 6) ∧ 7*k ≤ (W).card + 5 ∧ (W).Nonempty ∧
      (L.filter fun E => (f E).card + k ≤ 8).card ≤ 11 := by
  let F := full119 C x L
  have fl : F ⊆ L := filter_subset _ _
  have bound (B : Large G) (m : B ∈ L) :
      (f B).card ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
    have o : C ∉ f B := fun i => (arms B m C i).ne rfl
    have a := edge96 h (s.tight B m) L (insert C (f B)) s.tight (by
      intro A u
      rcases mem_insert.mp u with rfl|l
      · exact (sym B A).trans (s.tight B m)
      exact (arms B m A l).step)
    rw [card_insert_of_not_mem o] at a
    split
    · omega
    next n =>
      have r : ¬Full115 C x B := fun i => n (mem_filter.mpr ⟨m,i⟩)
      have i : (f B).card ≠ 6 := fun e => r (gap124 h _ (s.out B m) (s.tight B m) s.mem e (arms B m))
      have j : (f B).card ≠ 7 := fun e => r ⟨f B,e,arms B m⟩
      omega
  have a := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,
    filter_mem_eq_inter,inter_eq_right.mpr fl] at a
  have lo : 30 ≤ F.card := by omega
  have reg : F.card ≤ (W).card+3 := regular150 h s t lo
  have pos : (W).Nonempty := card_pos.mp (by omega)
  by_cases c : F.card ≤ 35
  · let D := L.filter fun E => (f E).card+4 ≤ 8
    have u (B : Large G) (m : B ∈ L) :
        (f B).card + 1*(if B ∈ D then 1 else 0) ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
      split
      next i => have := (mem_filter.mp i).2; omega
      simpa using bound B m
    have v := sum_le_sum u
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,←mul_sum,sum_boole,
      sum_boole,Nat.cast_id,Nat.cast_id,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr fl,inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
    exact ⟨4,.inl rfl,by omega,pos,show D.card ≤ 11 by omega⟩
  by_cases c : F.card ≤ 40
  · let D := L.filter fun E => (f E).card+5 ≤ 8
    have u (B : Large G) (m : B ∈ L) :
        (f B).card + 2*(if B ∈ D then 1 else 0) ≤ 5 + 2*(if B ∈ F then 1 else 0) := by
      split
      next i => have := (mem_filter.mp i).2; omega
      simpa using bound B m
    have v := sum_le_sum u
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,←mul_sum,sum_boole,
      sum_boole,Nat.cast_id,Nat.cast_id,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr fl,inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
    exact ⟨5,.inr (.inl rfl),by omega,pos,show D.card ≤ 11 by omega⟩
  let D := L.filter fun E => (f E).card+6 ≤ 8
  have u (B : Large G) (m : B ∈ L) :
      (f B).card + 5*(if B ∈ D then 1 else 0) ≤ 7 := by
    have := bound B m
    split
    next i => have := (mem_filter.mp i).2; omega
    split at this <;> omega
  have v := sum_le_sum u
  rw [sum_add_distrib,sum_const,smul_eq_mul,t,←mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,
      inter_eq_right.mpr (show D ⊆ L from filter_subset _ _)] at v
  exact ⟨6,.inr (.inr rfl),by omega,pos,show D.card ≤ 11 by omega⟩

include h s t in
theorem ceiling150 (f : Large G → Finset (Large G)) (arms : ∀ B ∈ L, ∀ A ∈ f B, Arm107 C x B A) :
    (∑ B ∈ L, (f B).card) ≤ 343 := by
  classical
  by_contra! o
  obtain ⟨k,kk,sz,⟨B,br⟩,few⟩ := loss150 h s t f arms o
  obtain ⟨i,bi,j,bj,ij,ti,tj⟩ := pivots150 h s t br k kk sz
  have turn (p : V) (m : p ∈ block97 x B) := spread137 h s t br bi bj ij
    (pivot150 h s t arms few br kk bi ti) (pivot150 h s t arms few br kk bj tj) m
  have fb := (mem_filter.mp br).1
  obtain ⟨bb,ff⟩ := mem_filter.mp fb
  let S := block97 x B
  have sz : S.card = 8 := h.coclique400 B.ind B.sz x (s.out B bb)
  obtain ⟨R,c,a⟩ := ff
  obtain ⟨A,ma⟩ := card_pos.mp (show 0 < R.card by omega)
  have ga := a A ma
  let m := μ B A
  have mp (u : V) (l : u ∈ S) : m u ∈ S := (mateDir128 h s t bb ga l).atP
  have mn (u : V) (l : u ∈ S) : u ≠ m u := (mateDir128 h s t bb ga l).diff h s
  have mm (u : V) (l : u ∈ S) : m (m u) = u := rev132 h s t bb ga br l
  obtain ⟨u,up⟩ := card_pos.mp (show 0 < S.card by omega)
  have pair : ({u,m u} : Finset V) ⊆ S := insert_subset up (singleton_subset_iff.mpr (mp _ up))
  obtain ⟨v,v'⟩ := card_pos.mp (show 0 < (S \ {u,m u}).card by
    rw [card_sdiff pair,sz];simp [mn _ up])
  obtain ⟨vp,vo⟩ := mem_sdiff.mp v'
  have vu : v ≠ u := fun i => vo (mem_insert.mpr (Or.inl i))
  have vm : v ≠ m u := fun i => vo (mem_insert.mpr (Or.inr (mem_singleton.mpr i)))
  obtain ⟨J,d⟩ := realize115 h s t bb ⟨R,c,a⟩ up vp vu.symm
  have gj := d.arm
  let n := μ B J
  have np (u : V) (l : u ∈ S) : n u ∈ S := (mateDir128 h s t bb gj l).atP
  have nn (u : V) (l : u ∈ S) : n (n u) = u := rev132 h s t bb gj br l
  have nu : n u = v := value128 h s t d
  have diff (y : V) (p : y ∈ S) : n y ≠ m y := by
    intro eq
    have ja := uniq130 h s t bb gj ga p eq
    exact vm (nu.symm.trans (congrArg (fun K => μ B K u) ja))
  let w := n (m u)
  have wp := np _ (mp _ up)
  have wu : w ≠ u := fun e => diff _ (mp _ up) (e.trans (mm _ up).symm)
  have wmu : w ≠ m u := ((mateDir128 h s t bb gj (mp _ up)).diff h s).symm
  have wv : w ≠ v := by
    intro l
    have h1 : n (m u) = n u := l.trans nu.symm
    exact mn u up ((nn _ up).symm.trans ((congrArg n h1.symm).trans (nn _ (mp _ up))))
  let P : Finset V := {u,m u,v,m v,w,m w}
  have low : P.card ≤ 6 := by
    unfold P
    apply (card_insert_le _ _).trans
    have b1 := card_insert_le (m u) ({v,m v,w,m w} : Finset V)
    have b2 := card_insert_le v ({m v,w,m w} : Finset V)
    have b3 := card_insert_le (m v) ({w,m w} : Finset V)
    have b4 := card_insert_le w ({m w} : Finset V)
    rw [card_singleton] at b4
    omega
  obtain ⟨z,zp,zo⟩ : ∃ z ∈ S, z ∉ P := by
    by_contra! bad
    have sub : S ⊆ P := fun z l => bad z l
    have := card_le_card sub
    omega
  have out (y : V) (_l : y ∈ S) (a : y ∈ P) (b : m y ∈ P) : y ≠ z ∧ y ≠ m z :=
    ⟨fun e => zo (e ▸ a),fun e => zo (((congrArg m e).trans (mm _ zp)) ▸ b)⟩
  obtain ⟨f,hf,fz,_,act⟩ := turn _ zp A ga
  have fu : f u = m u := by
    have c := out u up (by simp [P]) (by simp [P])
    exact act _ up c.1 c.2
  have fv : f v = m v := by
    have c := out v vp (by simp [P]) (by simp [P])
    exact act _ vp c.1 c.2
  have fm : f (m u) = m (m u) := by
    have c := out (m u) (mp _ up) (by simp [P]) (by rw [mm _ up]; simp [P])
    exact act _ (mp _ up) c.1 c.2
  have fw : f w = m w := by
    have c := out w wp (by simp [P]) (by simp [P])
    exact act _ wp c.1 c.2
  obtain ⟨K,gk,kf⟩ := hf.2 J gj
  have edge : μ B K (m u) = m v := fu ▸ ((kf _ up).trans ((congrArg f nu).trans fv))
  have target : w = m v := by
    by_contra l
    obtain ⟨g,hg,gw,_,act'⟩ := turn _ wp A ga
    have gu : g u = m u := act' _ up wu.symm (fun i => wmu
      ((mm _ wp).symm.trans (congrArg m i.symm)))
    have gv : g v = m v := act' _ vp wv.symm (fun i => l
      ((mm _ wp).symm.trans (congrArg m i.symm)))
    have gm : g (m u) = m (m u) := act' _ (mp _ up) wmu.symm (fun i =>
      wu ((mm _ wp).symm.trans ((congrArg m i.symm).trans (mm _ up))))
    obtain ⟨M,gm',kg⟩ := hg.2 J gj
    have edge' : μ B M (m u) = m v := gu ▸ ((kg _ up).trans ((congrArg g nu).trans gv))
    have eq := uniq130 h s t bb gk gm' (mp _ up) (edge.trans edge'.symm)
    subst M
    have i := kf _ (mp _ up)
    have j := kg _ (mp _ up)
    rw [fm] at i
    rw [gm] at j
    exact mn _ wp (gw.symm.trans ((j.symm.trans i).trans fw))
  have kj := uniq130 h s t bb gk gj (mp _ up) (edge.trans target.symm)
  subst K
  have fixed : n z = f (n z) := by
    have i := kf _ zp
    rw [fz] at i
    exact i
  have nz : n z ≠ z := ((mateDir128 h s t bb gj zp).diff h s).symm
  exact mn _ (np _ zp) (fixed.trans (act _ (np _ zp) nz (diff _ zp)))


theorem radius150 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M)
    (sz : (neighbors100 C M).card = 57) : M.card ≤ 401 := by
  classical
  let L := neighbors100 C M
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have sub : M ⊆ ({C} ∪ L) ∪ L.biUnion f := by
    intro A m
    by_cases q : A=C
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr q))
    rcases (r A m).resolve_left q with i|⟨B,u,v,w⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,i⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨u,v⟩,mem_filter.mpr ⟨m,Ne.symm q,w⟩⟩)
  have bound : (L.biUnion f).card ≤ 343 := by
    by_cases u : (L.biUnion f).Nonempty
    · obtain ⟨A,m⟩ := u
      obtain ⟨B,b,l⟩ := mem_biUnion.mp m
      obtain ⟨n,ab⟩ := (mem_filter.mp l).2
      obtain ⟨y,p⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h (a B b) ab n];decide)
      have fam : Family97 C y L := ⟨(mem_inter.mp p).1,a,fun D d => allDelete95 h (a B b) ab n p (a D d)⟩
      exact card_biUnion_le.trans (ceiling150 h fam sz f fun _ d _ e =>
        recover120 h fam sz d (mem_filter.mp e).2.2 (mem_filter.mp e).2.1)
    rw [not_nonempty_iff_eq_empty.mp u,card_empty];omega
  have a1 := card_le_card sub
  have a2 := card_union_le ({C} ∪ L) (L.biUnion f)
  have a3 := card_union_le {C} L
  rw [card_singleton] at a3
  change L.card = 57 at sz
  omega
#print axioms loss150
#print axioms ceiling150
#print axioms radius150

theorem component150 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≤ 401 := by
  by_cases m : M.Nonempty
  · obtain ⟨C,c,no⟩ := center90 h M m closed
    suffices r : RadiusTwo C M by
      rcases layers149 h M r (closed C c) with l|⟨l,_⟩
      · exact l
      exact radius150 h M r l
    intro A a
    obtain ⟨n,w⟩ := conn C c A a
    clear a
    induction w with
    | start => exact Or.inl rfl
    | @step _ B T _ e ih =>
      rcases ih with rfl|p|⟨U,u,p,q⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨B,closed C c B p,p,e⟩)
      by_cases i : C=B
      · rw [i] at *
        exact Or.inr (Or.inl e)
      by_cases j : U=T
      · exact Or.inr (Or.inl (j ▸ p))
      exact (no U B T ⟨p,q,e,i,j⟩).elim
  rw [not_nonempty_iff_eq_empty.mp m]; simp

#print axioms component150

end Shortcuts.Horizon.Trade
