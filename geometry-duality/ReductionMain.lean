import ObliqueMain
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
variable (dense : 50 ≤ (full119 C x L).card)
include h s t in
theorem cross130 (vp : v ∈ G.N x) (wp : w ∈ G.N x) (n : v ≠ w) :
    (bad128 C x L v ∩ bad128 C x L w).card ≤ 1 := by
  apply card_le_one.mpr
  have a (D : Large G) (m : D ∈ bad128 C x L v ∩ bad128 C x L w) :
      D ∈ L ∧ v ∈ D.pts ∧ w ∈ D.pts := by
    obtain ⟨l,r⟩ := mem_inter.mp m
    exact ⟨(mem_sdiff.mp (mem_filter.mp l).1).1,(mem_filter.mp l).2,(mem_filter.mp r).2⟩
  exact fun _ l _ r => (plane101 h s t vp wp n).unique (a _ l) (a _ r)

include h s t dense in
theorem clean130 (bb : B ∈ L) (br : r ∈ block97 x B) :
    ∃ E ∈ L, B ≠ E ∧ r ∈ E.pts ∧
      ∀ v ∈ block97 x E, v ≠ r → (bad128 C x L v).card ≤ 3 := by
  classical
  by_contra! o
  let T := (L.filter fun D => r ∈ D.pts).erase B
  have sz : T.card = 7 := by
    unfold T
    rw [card_erase_of_mem (mem_filter.mpr ⟨bb,(mem_inter.mp br).2⟩),pencil101 h s t (mem_inter.mp br).1]
  have get (D : Large G) (d : D ∈ T) :
      ∃ v ∈ block97 x D, v ≠ r ∧ 3 < (bad128 C x L v).card := by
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
  obtain ⟨D,d⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨E,e,H',l,n⟩ := one_lt_card.mp (show 1 < (T.erase D).card by
    rw [card_erase_of_mem d,sz];decide)
  obtain ⟨ed,et⟩ := mem_erase.mp e
  obtain ⟨hd,ht⟩ := mem_erase.mp l
  have pair (I : Large G) (i : I ∈ T) (J : Large G) (j : J ∈ T) (ne : I ≠ J) :=
    cross130 h s t (mem_inter.mp (hu I i)).1 (mem_inter.mp (hu J j)).1
      (show u I ≠ u J from fun eq => ne (inj i j eq))
  let U := bad128 C x L (u D)
  let W := bad128 C x L (u E)
  let Z := bad128 C x L (u H')
  have c1 := pair E et D d ed
  have c2 := pair H' ht D d hd
  have c3 := pair E et H' ht n
  have a := card_union_add_card_inter W U
  have c := card_union_add_card_inter (W ∪ U) Z
  have k : ((W ∪ U) ∩ Z).card ≤ 2 := by
    rw [show (W ∪ U) ∩ Z = W ∩ Z ∪ U ∩ Z by ext; simp [or_and_right],inter_comm U Z]
    exact (card_union_le _ _).trans (Nat.add_le_add c3 c2)
  have bound : ((W ∪ U) ∪ Z).card ≤ 7 := by
    have sub (y : V) : bad128 C x L y ⊆ L \ full119 C x L := filter_subset _ _
    apply (card_le_card (union_subset (union_subset (sub _) (sub _)) (sub _))).trans
    rw [card_sdiff (show full119 C x L ⊆ L from filter_subset _ _),t]
    omega
  have a1 := big D d
  have a2 := big E et
  have a3 := big H' ht
  change (W ∩ U).card ≤ 1 at c1
  change 3 < U.card at a1
  change 3 < W.card at a2
  change 3 < Z.card at a3
  omega

def respects130 (C : Large G) (x : V) (L : Finset (Large G)) (B H : Large G) (f : V → V) :=
  (∀ y ∈ block97 x B, f y ∈ block97 x H) ∧
  ∀ A, Arm107 C x B A → ∃ K, Arm107 C x H K ∧
    ∀ y ∈ block97 x B, mate128 C x L H K (f y) = f (mate128 C x L B A y)

omit [Nonempty V] in
theorem comp130 {f g : V → V} (a : respects130 C x L B E f) (l : respects130 C x L E H g) :
    respects130 C x L B H (fun y => g (f y)) := by
  refine ⟨fun y m => l.1 _ (a.1 y m),?_⟩
  intro A ga
  obtain ⟨D,d,r⟩ := a.2 A ga
  obtain ⟨K,k,q⟩ := l.2 D d
  exact ⟨K,k,fun y m => (q _ (a.1 y m)).trans (congrArg g (r y m))⟩

include h s t b in
theorem uniq130 (ga : Arm107 C x B A) (gf : Arm107 C x B F) (bp : p ∈ block97 x B)
    (eq : μ B A p = μ B F p) : A = F := by
  have a := mateDir128 h s t b ga bp
  have c := mateDir128 h s t b gf bp
  rw [eq] at a
  exact swap115 h s t a c a c
#print axioms clean130

include h s t dense in
theorem bundle130 (fb : B ∈ full119 C x L)
    (qb : q ∈ block97 x B) (rb : r ∈ block97 x B) (qr : q ≠ r)
    (rq : rich127 C x L B q) :
    ∃ (Y : Finset V) (g : V → V → V),
      Y.card = 6 ∧
      (∀ v ∈ Y, respects130 C x L B B (g v) ∧ Set.InjOn (g v) ↑(block97 x B) ∧
        g v q = q ∧ g v r = r) ∧
      (∀ y ∈ block97 x B \ {q,r}, Set.InjOn (fun v => g v y) ↑Y) ∧
      (∀ v ∈ Y, ∀ y ∈ block97 x B \ {q,r}, g v y = y → ∀ z ∈ block97 x B, g v z = z) := by
  classical
  obtain ⟨bb,ff⟩ := mem_filter.mp fb
  obtain ⟨H,fh,bh,qh⟩ := rq
  obtain ⟨hh,fa⟩ := mem_filter.mp fh
  obtain ⟨E,e,be,re,clean⟩ := clean130 h s t dense bb rb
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
      (bad128 C x L v).card ≤ 3 := by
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
    ⟨rev.maps,fun _ a => good128 h s t dense rev a ff small⟩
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
      ⟨pr.maps,fun _ d => good128 h s t dense pr d fa (loc v a).2.2.2⟩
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
#print axioms bundle130
include h s t dense in
theorem swapAll130 (fb : B ∈ full119 C x L) (ga : Arm107 C x B A)
    (qb : q ∈ block97 x B) (rb : r ∈ block97 x B) (qr : q ≠ r)
    (mate : μ B A q = r) (rq : rich127 C x L B q) :
    ∃ f, respects130 C x L B B f ∧ f q = q ∧ f r = r ∧
      ∀ y ∈ block97 x B \ {q,r}, f y = μ B A y := by
  obtain ⟨Y,g,ys,facts,yi,fix⟩ := bundle130 h s t dense fb qb rb qr rq
  have bb := (mem_filter.mp fb).1
  let X := block97 x B \ {q,r}
  have xs : X.card = 6 := by
    unfold X
    rw [card_sdiff (insert_subset qb (singleton_subset_iff.mpr rb)),
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B bb)]
    simp [qr]
  have mm := rev128 h s t bb ga dense qb
  rw [mate] at mm
  have cl (y : V) (a : y ∈ X) : μ B A y ∈ X := by
    obtain ⟨l,o⟩ := mem_sdiff.mp a
    have rev := rev128 h s t bb ga dense l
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
    have inv := rev128 h s t bb d.arm dense r
    rw [value128 h s t d] at inv
    have eq := uniq130 h s t bb k d.arm (u.1 _ r) (m.trans inv.symm)
    subst K
    have ja := stable v l d.arm w (fun z b' f => n (fix v l z b' f y r))
    subst J
    exact (value128 h s t d).symm
  obtain ⟨v,l,c⟩ := parity129 X Y xs (μ B A) cl
    (fun _ a => rev128 h s t bb ga dense (mem_sdiff.mp a).1)
    (fun _ a => (mateDir128 h s t bb ga (mem_sdiff.mp a).1).diff h s)
    g orbit yi (fun v l _ m _ n => (facts v l).2.1 (mem_sdiff.mp m).1 (mem_sdiff.mp n).1)
    comm (fun v l y p e z a => fix v l y p e z (mem_sdiff.mp a).1) rev
  obtain ⟨u,_,qf,rf⟩ := facts v l
  exact ⟨_,comp130 (comp130 u u) u,by simp [qf],by simp [rf],c⟩
#print axioms swapAll130
include h s t dense in
theorem turn130 (fb : B ∈ full119 C x L) (ga : Arm107 C x B A)
    (qb : q ∈ block97 x B) :
    ∃ f, respects130 C x L B B f ∧ f q = q ∧ f (μ B A q) = μ B A q ∧
      ∀ y ∈ block97 x B, y ≠ q → y ≠ μ B A q → f y = μ B A y := by
  have bb := (mem_filter.mp fb).1
  have a := mateDir128 h s t bb ga qb
  have n := a.diff h s
  rcases richPair127 h s t dense bb qb a.atP n with l|l
  · obtain ⟨f,u,i,j,c⟩ := swapAll130 h s t dense fb ga qb a.atP n rfl l
    exact ⟨f,u,i,j,fun _ m r k => c _ (mem_sdiff.mpr ⟨m,by simp [r,k]⟩)⟩
  obtain ⟨f,u,i,j,c⟩ := swapAll130 h s t dense fb ga a.atP qb n.symm
    (rev128 h s t bb ga dense qb) l
  exact ⟨f,u,j,i,fun _ m r k => c _ (mem_sdiff.mpr ⟨m,by simp [r,k]⟩)⟩

include h s t in
theorem cap130 : (full119 C x L).card ≤ 49 := by
  classical
  by_contra! o
  have dense : 50 ≤ (full119 C x L).card := by omega
  obtain ⟨B,fb⟩ := card_pos.mp (show 0 < (full119 C x L).card by omega)
  obtain ⟨bb,ff⟩ := mem_filter.mp fb
  let S := block97 x B
  have sz : S.card = 8 := h.coclique400 B.ind B.sz x (s.out B bb)
  obtain ⟨R,c,a⟩ := ff
  obtain ⟨A,ma⟩ := card_pos.mp (show 0 < R.card by omega)
  have ga := a A ma
  let m := μ B A
  have mp (u : V) (l : u ∈ S) : m u ∈ S := (mateDir128 h s t bb ga l).atP
  have mn (u : V) (l : u ∈ S) : u ≠ m u := (mateDir128 h s t bb ga l).diff h s
  have mm (u : V) (l : u ∈ S) : m (m u) = u := rev128 h s t bb ga dense l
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
  have nn (u : V) (l : u ∈ S) : n (n u) = u := rev128 h s t bb gj dense l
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
  obtain ⟨f,hf,fz,_,act⟩ := turn130 h s t dense fb ga zp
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
    obtain ⟨g,hg,gw,_,act'⟩ := turn130 h s t dense fb ga wp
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

theorem radius130 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M) :
    (∀ T, dist C T = 57 → T ∈ M) →
    M.card ≤ 441 := by
  classical
  intro closed
  let L := M.filter (fun B => dist C B = 57)
  let K := L.filter (extends88 C)
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have b : ∀ B ∈ K, extends88 C B := fun _ p => (mem_filter.mp p).2
  have c : ∀ B ∈ K, C ∉ f B := fun _ _ p => (mem_filter.mp p).2.1 rfl
  have e : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57 := fun _ _ _ p => (mem_filter.mp p).2.2
  have top := layers100 h L K f a (fun T d => mem_filter.mpr ⟨closed T d,d⟩) (filter_subset _ _) b c e
  have tight : L.card=57 → 1 + L.card + (K.biUnion f).card ≤ 441 := by
    intro sz
    by_cases k : K.Nonempty
    · obtain ⟨B,p⟩ := k
      obtain ⟨bc,A,ab,n⟩ := b B p
      obtain ⟨y,m⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h bc ab n]; decide)
      have fam : Family97 C y L := ⟨(mem_inter.mp m).1,a,fun D u => allDelete95 h bc ab n m (a D u)⟩
      have budget := budget124 h fam sz K f (filter_subset _ _) c e
      have cap := cap130 h fam sz
      omega
    rw [not_nonempty_iff_eq_empty.mp k,sz]; simp
  have sub : M ⊆ ({C} ∪ L) ∪ K.biUnion f := by
    intro A t
    by_cases q : A=C
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr q))
    rcases (r A t).resolve_left q with i|⟨B,u,v,w⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨t,i⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr
      ⟨mem_filter.mpr ⟨u,v⟩,v,A,w,Ne.symm q⟩,mem_filter.mpr ⟨t,Ne.symm q,w⟩⟩)
  have a1 := card_le_card sub
  have a2 := card_union_le ({C} ∪ L) (K.biUnion f)
  have a3 := card_union_le {C} L
  rw [card_singleton] at a3
  omega
theorem component130 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≤ 441 := by
  by_cases m : M.Nonempty
  · obtain ⟨C,c,no⟩ := center90 h M m closed
    suffices r : RadiusTwo C M by
      exact radius130 h M r (closed C c)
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

#print axioms cap130
#print axioms component130

end Shortcuts.Horizon.Trade
