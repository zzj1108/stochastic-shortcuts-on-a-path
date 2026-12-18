import ObstructionMain

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon.Route
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V] {X Y I U W : Finset V} {R : V → V → V → Prop}
variable {x u y i j : V}

/-- Choose a route endpoint. Off the specified domain this is unused. -/
def toPoint (Y : Finset V) (R : V → V → V → Prop) (x i : V) :=
  if p : ∃ y ∈ Y, R x y i then p.choose else x

omit [DecidableEq V] in
theorem point (L : IsLatinOn X Y I R) (hx : x ∈ X) (hi : i ∈ I) :
    toPoint Y R x i ∈ Y ∧ R x (toPoint Y R x i) i := by
  have p := (L.2.1 x hx i hi).exists
  rw [toPoint,dif_pos p]
  exact p.choose_spec

omit [DecidableEq V] in
theorem value (L : IsLatinOn X Y I R) (hx : x ∈ X) (hy : y ∈ Y) (hi : i ∈ I)
    (e : R x y i) : toPoint Y R x i = y :=
  (L.2.1 x hx i hi).unique (point L hx hi) ⟨hy,e⟩

theorem row_hits (L : IsLatinOn X Y I R) (hx : x ∈ X) (hw : W ⊆ Y) :
    (I.filter fun i => toPoint Y R x i ∈ W).card = W.card := by
  refine card_bij (fun i _ => toPoint Y R x i) (fun i h => (mem_filter.mp h).2) ?_ ?_
  · intro i hi j hj eq
    obtain ⟨p,q⟩ := point L hx (mem_filter.mp hi).1
    have r := (point L hx (mem_filter.mp hj).1).2
    change toPoint Y R x i = toPoint Y R x j at eq
    rw [←eq] at r
    exact (L.1 x hx _ p).unique ⟨(mem_filter.mp hi).1,q⟩ ⟨(mem_filter.mp hj).1,r⟩
  · intro y hy
    obtain ⟨i,⟨hi,t⟩,_⟩ := L.1 x hx y (hw hy)
    have e := value L hx (hw hy) hi t
    exact ⟨i,mem_filter.mpr ⟨hi,e.symm ▸ hy⟩,e⟩

/-- Source points in U sent into W by i. -/
def hits (Y U W : Finset V) (R : V → V → V → Prop) (i : V) :=
  U.filter fun x => toPoint Y R x i ∈ W

def full (Y I U W : Finset V) (R : V → V → V → Prop) :=
  I.filter fun i => (hits Y U W R i).card = U.card

def mixed (Y I U W : Finset V) (R : V → V → V → Prop) :=
  I.filter fun i => 0 < (hits Y U W R i).card ∧ (hits Y U W R i).card < U.card

theorem is_full :
    i ∈ full Y I U W R ↔ i ∈ I ∧ ∀ x ∈ U, toPoint Y R x i ∈ W := by
  simp only [full, hits, mem_filter, card_filter_eq_iff]

theorem residual (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y) (hx : x ∈ U) :
    ((mixed Y I U W R).filter fun i => toPoint Y R x i ∈ W).card =
      W.card - (full Y I U W R).card := by
  let T := I.filter fun i => toPoint Y R x i ∈ W
  have hsub : full Y I U W R ⊆ T := by
    intro i p
    exact mem_filter.mpr ⟨(is_full.mp p).1,(is_full.mp p).2 x hx⟩
  have e : (mixed Y I U W R).filter (fun i => toPoint Y R x i ∈ W) =
      T \ full Y I U W R := by
    ext i
    simp only [mixed,full,T,mem_filter,mem_sdiff]
    have b : (hits Y U W R i).card ≤ U.card := card_le_card (filter_subset _ _)
    constructor
    · rintro ⟨⟨hi,_,lt⟩,p⟩
      exact ⟨⟨hi,p⟩,fun t => lt.ne t.2⟩
    · rintro ⟨⟨hi,p⟩,n⟩
      have z : 0 < (hits Y U W R i).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,p⟩⟩
      exact ⟨⟨hi,z,lt_of_le_of_ne b (fun e => n ⟨hi,e⟩)⟩,p⟩
  rw [e,card_sdiff hsub,show T.card = W.card from row_hits L (hu hx) hw]

theorem hits_sum (J : Finset V) :
    ∑ i ∈ J, (hits Y U W R i).card =
      ∑ x ∈ U, (J.filter fun i => toPoint Y R x i ∈ W).card := by
  simp only [hits,card_filter]
  rw [sum_comm]

theorem all_hits (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y) :
    ∑ i ∈ I, (hits Y U W R i).card = U.card * W.card := by
  rw [hits_sum, sum_congr rfl (fun x hx => row_hits L (hu hx) hw), sum_const,
    smul_eq_mul]

theorem partial_hits (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y) :
    ∑ i ∈ mixed Y I U W R, (hits Y U W R i).card =
      U.card * (W.card - (full Y I U W R).card) := by
  rw [hits_sum,sum_congr rfl (fun _ hx => residual L hu hw hx), sum_const,smul_eq_mul]

theorem deficit (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y)
    (hi : i ∈ mixed Y I U W R) :
    0 < W.card - (full Y I U W R).card ∧
      W.card - (full Y I U W R).card < (mixed Y I U W R).card := by
  obtain ⟨_,p,q⟩ := mem_filter.mp hi
  obtain ⟨x,hx⟩ := card_pos.mp p
  obtain ⟨ux,t⟩ := mem_filter.mp hx
  have miss : ∃ u ∈ U, toPoint Y R u i ∉ W := by
    by_contra! n
    exact q.ne (card_filter_eq_iff.mpr n)
  obtain ⟨u,uu,m⟩ := miss
  constructor
  · rw [←residual L hu hw ux]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,t⟩⟩
  · rw [←residual L hu hw uu]
    exact card_lt_card ⟨filter_subset _ _, fun z => m (mem_filter.mp (z hi)).2⟩


/-- Reverse all bijections, retaining the original route labels. -/
def revR (R : V → V → V → Prop) (y x i : V) := R x y i

omit [DecidableEq V] in
theorem reversed (L : IsLatinOn X Y I R) : IsLatinOn Y X I (revR R) :=
  ⟨fun y hy x hx => L.1 x hx y hy, L.2.2, L.2.1⟩

theorem transpose (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y) (hi : i ∈ I) :
    (hits Y U W R i).card = (hits X W U (revR R) i).card := by
  have inv (x : V) (hx : x ∈ X) :
      toPoint X (revR R) (toPoint Y R x i) i = x :=
    value (reversed L) (point L hx hi).1 hx hi (point L hx hi).2
  refine card_bij (fun x _ => toPoint Y R x i) ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,t⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨t,by rw [inv x (hu u)]; exact u⟩
  · intro x hx y hy eq
    change toPoint Y R x i = toPoint Y R y i at eq
    have v := inv x (hu (mem_filter.mp hx).1)
    rw [eq,inv y (hu (mem_filter.mp hy).1)] at v
    exact v.symm
  · intro y hy
    obtain ⟨w,t⟩ := mem_filter.mp hy
    have v := value L (hu t) (hw w) hi (point (reversed L) (hw w) hi).2
    exact ⟨_,mem_filter.mpr ⟨t, v.symm ▸ w⟩,v⟩

theorem residual_target (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y)
    (size : U.card = W.card) (hy : y ∈ W) :
    ((mixed Y I U W R).filter fun i => toPoint X (revR R) y i ∈ U).card =
      W.card - (full Y I U W R).card := by
  have m : mixed Y I U W R = mixed X I W U (revR R) := by
    apply filter_congr
    intro i hi
    simp only [transpose L hu hw hi, size]
  have f : full Y I U W R = full X I W U (revR R) := by
    apply filter_congr
    intro i hi
    simp only [transpose L hu hw hi, size]
  rw [m,f,residual (reversed L) hw hu hy,size]

theorem pair_blocks (L : IsLatinOn X Y I R) (hu : U ⊆ X) (hw : W ⊆ Y)
    (size : U.card = 2) (sz : W.card = 2) :
    (mixed Y I U W R).card = 2*(2-(full Y I U W R).card) := by
  have t := partial_hits L hu hw
  have e (i : V) (hi : i ∈ mixed Y I U W R) : (hits Y U W R i).card = 1 := by
    obtain ⟨_,p,q⟩ := mem_filter.mp hi
    omega
  rw [sum_congr rfl e, sum_const,smul_eq_mul,mul_one,size,sz] at t
  exact t


variable {A : Type} (C : V → A)

/-- Each arrow starts at the color reached by x and ends at that reached by u. -/
def color (Y : Finset V) (R : V → V → V → Prop) (C : V → A) (x i : V) :=
  C (toPoint Y R x i)

def visits (Y I : Finset V) (R : V → V → V → Prop) (C : V → A)
    (x : V) (S : A → Prop) :=
  I.filter fun i => S (color Y R C x i)

def crossing (Y I : Finset V) (R : V → V → V → Prop) (C : V → A)
    (x u : V) (S : A → Prop) :=
  visits Y I R C x S \ visits Y I R C u S

theorem visit_count (L : IsLatinOn X Y I R) (hx : x ∈ X) (S : A → Prop) :
    (visits Y I R C x S).card = (Y.filter fun y => S (C y)).card := by
  rw [←row_hits L hx (filter_subset (fun y => S (C y)) Y)]
  congr 1
  apply filter_congr
  intro i hi
  simp only [color,mem_filter,(point L hx hi).1,true_and]

theorem cut (L : IsLatinOn X Y I R) (hx : x ∈ X) (hu : u ∈ X) (S : A → Prop) :
    (crossing Y I R C x u S).card = (crossing Y I R C u x S).card := by
  have ds (F H : Finset V) : (F \ H).card = F.card - (F ∩ H).card := by
    rw [←card_sdiff (inter_subset_left (s₁:=F) (s₂:=H))]
    congr 1
    ext j
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [crossing,crossing,ds,ds,inter_comm,visit_count C L hx,visit_count C L hu]

theorem reverse_cut (L : IsLatinOn X Y I R) (hx : x ∈ X) (hu : u ∈ X) (hi : i ∈ I)
    (S : A → Prop) (p : S (color Y R C x i)) (q : ¬ S (color Y R C u i)) :
    ∃ j ∈ I, j ≠ i ∧ S (color Y R C u j) ∧ ¬ S (color Y R C x j) := by
  have e : 0 < (crossing Y I R C x u S).card :=
    card_pos.mpr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,p⟩,fun t => q (mem_filter.mp t).2⟩⟩
  rw [cut C L hx hu] at e
  obtain ⟨j,hj⟩ := card_pos.mp e
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  obtain ⟨t,v⟩ := mem_filter.mp a
  exact ⟨j,t,by rintro rfl; exact q v,v,fun w => b (mem_filter.mpr ⟨t,w⟩)⟩

/-- Only arrows changing color may be used on the return walk. -/
def edge (Y I : Finset V) (R : V → V → V → Prop) (C : V → A) (x u : V)
    (a b : A) : Prop :=
  a ≠ b ∧ ∃ i ∈ I, color Y R C x i = a ∧ color Y R C u i = b

theorem circuit (L : IsLatinOn X Y I R) (hx : x ∈ X) (hu : u ∈ X) (hi : i ∈ I) :
    Relation.ReflTransGen (edge Y (I.erase i) R C x u) (color Y R C u i) (color Y R C x i) := by
  let S := Relation.ReflTransGen (edge Y (I.erase i) R C x u) (color Y R C u i)
  have t : S (color Y R C u i) := .refl
  by_contra n
  obtain ⟨j,hj,ji,p,q⟩ := reverse_cut C L hu hx hi S t n
  have ne : color Y R C x j ≠ color Y R C u j := by
    intro e
    rw [e] at p
    exact q p
  exact q (Relation.ReflTransGen.tail p ⟨ne,j,mem_erase.mpr ⟨ji,hj⟩,rfl,rfl⟩)

theorem two_arrows (L : IsLatinOn X Y I R) (hx : x ∈ X) (hu : u ∈ X) (hi : i ∈ I)
    (ne : color Y R C x i ≠ color Y R C u i)
    (only : ∀ k ∈ I, k ≠ i → color Y R C x k ≠ color Y R C u k → k = j) :
    j ∈ I ∧ j ≠ i ∧ color Y R C u j = color Y R C x i ∧
      color Y R C x j = color Y R C u i := by
  obtain ⟨k,hk,ki,p,q⟩ :=
    reverse_cut C L hx hu hi (fun z => z = color Y R C x i) rfl (Ne.symm ne)
  obtain ⟨l,hl,li,v,w⟩ :=
    reverse_cut C L hu hx hi (fun z => z = color Y R C u i) rfl ne
  have e := only k hk ki (fun a => q (a.trans p))
  have f := only l hl li (fun a => w (a.symm.trans v))
  subst k l
  exact ⟨hk,ki,p,v⟩


#print axioms row_hits
#print axioms residual
#print axioms all_hits
#print axioms partial_hits
#print axioms deficit
#print axioms transpose
#print axioms residual_target
#print axioms pair_blocks
#print axioms visit_count
#print axioms cut
#print axioms reverse_cut
#print axioms circuit
#print axioms two_arrows
end
end Shortcuts.Horizon.Route

namespace Shortcuts.Horizon.Split
open Finset Route
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c x u y v j : V}

noncomputable section
/-- Intermediate branches incident with a broken matching to either endpoint. -/
def eligible (r a c : V) := ((s.broken r a ∪ s.broken r c).erase a).erase c

theorem via_broken (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hx : x ∈ branch G r a) (hu : u ∈ branch G r a) (ux : u ∈ s.C x)
    (hj : j ∈ ((G.N r).erase a).erase c)
    (ne : color (branch G r c) (branchRoute G r c) s.C x j ≠
          color (branch G r c) (branchRoute G r c) s.C u j) :
    j ∈ s.eligible r a c := by
  obtain ⟨jc,ji⟩ := mem_erase.mp hj
  obtain ⟨ja,jr⟩ := mem_erase.mp ji
  have L := h.route_latin ha hc ac
  let y := toPoint (branch G r c) (branchRoute G r c) x j
  let v := toPoint (branch G r c) (branchRoute G r c) u j
  obtain ⟨hy,p⟩ := point L hx ji
  obtain ⟨hv,q⟩ := point L hu ji
  change s.C y ≠ s.C v at ne
  obtain ⟨_,m,hm,mx,my⟩ := p.resolve_left (fun t => jc t.1)
  obtain ⟨_,n,hn,nu,nv⟩ := q.resolve_left (fun t => jc t.1)
  apply mem_erase.mpr
  refine ⟨jc,mem_erase.mpr ⟨ja,mem_union.mpr ?_⟩⟩
  by_cases t : m ∈ s.C n
  · right
    apply (s.reverse_edge jr hc).mp
    exact (s.pair_criterion h rt jr hc jc).mpr
      ⟨m,hm,v,hv,n,hn,y,hy,nv,G.sym my,fun e => ne (s.C_eq (e.mp ((s.C_symm m n).mpr t)))⟩
  · left
    exact (s.pair_criterion h rt ha jr ja.symm).mpr
      ⟨x,hx,n,hn,u,hu,m,hm,G.sym nu,mx,fun e => t (e.mp ux)⟩

/-- A return walk uses only two-step routes. Every intermediate branch
is incident with a failed matching to the source or the target branch. -/
theorem return_walk (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hx : x ∈ branch G r a) (hu : u ∈ branch G r a) (ux : u ∈ s.C x)
    (hy : y ∈ branch G r c) (hv : v ∈ branch G r c) (xy : y ∈ G.N x)
    (uv : v ∈ G.N u) (ne : s.C y ≠ s.C v) :
    Relation.TransGen (edge (branch G r c) (s.eligible r a c) (branchRoute G r c)
      s.C x u) (s.C v) (s.C y) := by
  have L := h.route_latin ha hc ac
  have ci := mem_erase.mpr ⟨ac.symm,hc⟩
  have w := circuit s.C L hx hu ci
  have e : color (branch G r c) (branchRoute G r c) s.C x c = s.C y :=
    congrArg s.C (value L hx hy ci (.inl ⟨rfl,xy⟩))
  have f : color (branch G r c) (branchRoute G r c) s.C u c = s.C v :=
    congrArg s.C (value L hu hv ci (.inl ⟨rfl,uv⟩))
  rw [e,f] at w
  have t : Relation.ReflTransGen (edge (branch G r c) (s.eligible r a c)
      (branchRoute G r c) s.C x u) (s.C v) (s.C y) := by
    refine Relation.ReflTransGen.mono ?_ w
    rintro _ _ ⟨m,i,hi,rfl,rfl⟩
    exact ⟨m,i,s.via_broken h rt ha hc ac hx hu ux hi m,rfl,rfl⟩
  rcases t.cases_head with eq|⟨_,p,q⟩
  · exact (ne eq.symm).elim
  · exact Relation.TransGen.head' p q


/-- A split source pair on the direct matching with a positive return walk. -/
def HasReturn (r a c : V) : Prop :=
  ∃ x ∈ branch G r a, ∃ u ∈ branch G r a, u ∈ s.C x ∧
    ∃ y ∈ branch G r c, ∃ v ∈ branch G r c, y ∈ G.N x ∧ v ∈ G.N u ∧
    s.C y ≠ s.C v ∧ Relation.TransGen
      (edge (branch G r c) (s.eligible r a c) (branchRoute G r c) s.C x u) (s.C v) (s.C y)

theorem broken_walk (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c) (p : c ∈ s.broken r a) :
    s.HasReturn r a c ∨ s.HasReturn r c a := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,e,f,n⟩ := (s.pair_criterion h rt ha hc ac).mp p
  by_cases t : u ∈ s.C x
  · have z : s.C v ≠ s.C y := by
      intro eq
      have self : v ∈ s.C v := s.C_self (by rw [rt v,h.fiber_eq hc hv]; exact hv)
      exact n (iff_of_true t (eq ▸ self))
    exact .inl ⟨x,hx,u,hu,t,v,hv,y,hy,f,G.sym e,z,
      s.return_walk h rt ha hc ac hx hu t hv hy f (G.sym e) z⟩
  · have w : v ∈ s.C y := by by_contra q; exact n (iff_of_false t q)
    have z : s.C u ≠ s.C x := by
      intro eq
      have self : u ∈ s.C u := s.C_self (by rw [rt u,h.fiber_eq ha hu]; exact hu)
      exact t (eq ▸ self)
    exact .inr ⟨y,hy,v,hv,w,u,hu,x,hx,e,G.sym f,z,
      s.return_walk h rt hc ha ac.symm hy hv w hu hx e (G.sym f) z⟩

theorem rooted_walk (h : Moore G 57) (T : Refinement G r b) :
    ∃ a ∈ G.N r, ∃ c ∈ G.N r, a ≠ c ∧ (of_root h T).HasReturn r a c := by
  let t := of_root h T
  have rt : t.Rooted r := rooted_of_root h T
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 9) (t.nine h rt))
  obtain ⟨c,p⟩ := card_pos.mp (t.degree_rule h rt ha).1
  have ac := (mem_erase.mp (t.strict_sub h rt a p)).1
  have ma := t.active_sub r ha
  have mc := (mem_filter.mp p).1
  rcases t.broken_walk h rt ma mc ac.symm p with m|m
  · exact ⟨a,ma,c,mc,ac.symm,m⟩
  · exact ⟨c,mc,a,ma,ac,m⟩

#print axioms via_broken
#print axioms return_walk
#print axioms broken_walk
#print axioms rooted_walk
end
end Shortcuts.Horizon.Split


namespace Shortcuts.Horizon.Split
open Finset Route
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c x : V}

noncomputable section
/-- The blocks met by the direct images of the source block of x. -/
def footprint (r c x : V) :=
  (s.C x).image fun u => color (branch G r c) (branchRoute G r c) s.C u c

theorem coverage (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c) (hx : x ∈ branch G r a) :
    s.footprint r c x ⊆ (insert c (s.eligible r a c)).image
      (color (branch G r c) (branchRoute G r c) s.C x) := by
  intro W hw
  obtain ⟨u,ux,e⟩ := mem_image.mp hw
  have hu : u ∈ branch G r a := by
    have z := s.sub x ux
    rw [rt x,h.fiber_eq ha hx] at z
    exact z
  by_cases q : color (branch G r c) (branchRoute G r c) s.C x c = W
  · exact mem_image.mpr ⟨c,mem_insert_self _ _,q⟩
  obtain ⟨j,hj,jc,p,n⟩ := reverse_cut s.C (h.route_latin ha hc ac) hu hx
    (mem_erase.mpr ⟨ac.symm,hc⟩) (fun z => z = W) e q
  have t := s.via_broken h rt ha hc ac hx hu ux (mem_erase.mpr ⟨jc,hj⟩)
    (fun z => n (z.symm.trans p))
  exact mem_image.mpr ⟨j,mem_insert_of_mem t,p⟩

theorem footprint_bound (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c) (hx : x ∈ branch G r a) :
    (s.footprint r c x).card ≤ (s.eligible r a c).card + 1 := by
  have t := (card_le_card (s.coverage h rt ha hc ac hx)).trans card_image_le
  rw [card_insert_of_not_mem (by simp [eligible] : c ∉ s.eligible r a c)] at t
  exact t

#print axioms coverage
#print axioms footprint_bound
end
end Shortcuts.Horizon.Split

