import SaturationMain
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
def defect140 (n : ℕ) := n^2 + 56 - 15*n
def level140 (x : V) (L : Finset (Large G)) (n : ℕ) :=
  (G.N x).filter fun y => mult97 L y = n

include h s in
theorem profile140 (sz : L.card = 55) :
    (level140 x L 6).card = 1 ∧ (level140 x L 7).card = 14 ∧ (level140 x L 8).card = 42 ∧
    (∀ B ∈ L, 2*(block97 x B ∩ level140 x L 6).card + (block97 x B ∩ level140 x L 7).card = 2) := by
  have id (y : V) (m : y ∈ G.N x) :
      defect140 (mult97 L y) + 15*mult97 L y = (mult97 L y)^2+56 := by
    have u := s.cap h m
    generalize mult97 L y = n at u ⊢
    interval_cases n <;> decide
  have v := sum_congr rfl id
  rw [sum_add_distrib,←mul_sum,s.mass h,sum_add_distrib,s.square98 h,sum_const,smul_eq_mul,h.deg,sz] at v
  have two : (∑ y ∈ G.N x, defect140 (mult97 L y)) = 2 := by omega
  have range (y : V) (m : y ∈ G.N x) : 6 ≤ mult97 L y ∧ mult97 L y ≤ 8 := by
    have b : defect140 (mult97 L y) ≤ 2 := two ▸
      (single_le_sum (f := fun i => defect140 (mult97 L i)) (fun _ _ => Nat.zero_le _) m)
    have u := s.cap h m
    generalize mult97 L y = n at u b ⊢
    interval_cases n <;> norm_num [defect140] at b ⊢
  have tag (y : V) (m : y ∈ G.N x) : defect140 (mult97 L y) =
      2*(if mult97 L y = 6 then 1 else 0) := by
    obtain ⟨l,u⟩ := range y m
    generalize mult97 L y = n at l u ⊢
    interval_cases n <;> decide
  rw [sum_congr rfl tag,←mul_sum,sum_boole,Nat.cast_id] at two
  have six : (level140 x L 6).card = 1 := by unfold level140;omega
  have localEq (P : Finset V) (sub : P ⊆ G.N x) :
      (∑ y ∈ P, mult97 L y) + 2*(P ∩ level140 x L 6).card + (P ∩ level140 x L 7).card = P.card*8 := by
    have e (y : V) (m : y ∈ P) : mult97 L y + 2*(if y ∈ level140 x L 6 then 1 else 0) +
        (if y ∈ level140 x L 7 then 1 else 0) = 8 := by
      obtain ⟨l,u⟩ := range y (sub m)
      simp only [level140,mem_filter,sub m,true_and]
      generalize mult97 L y = n at l u ⊢
      interval_cases n <;> decide
    have a := sum_congr rfl e
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,
      filter_mem_eq_inter,filter_mem_eq_inter,sum_const,smul_eq_mul] at a
    exact a
  have g := localEq (G.N x) (Subset.refl _)
  have sub (n : ℕ) : level140 x L n ⊆ G.N x := filter_subset _ _
  rw [inter_eq_right.mpr (sub 6),inter_eq_right.mpr (sub 7),six,s.mass h,sz,h.deg] at g
  have seven : (level140 x L 7).card = 14 := by omega
  have all' (y : V) (m : y ∈ G.N x) :
      (if mult97 L y = 6 then 1 else 0) + (if mult97 L y = 7 then 1 else 0) +
      (if mult97 L y = 8 then 1 else 0) = (1:ℕ) := by
    obtain ⟨l,u⟩ := range y m
    generalize mult97 L y = n at l u ⊢
    interval_cases n <;> decide
  have m := sum_congr rfl all'
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,h.deg] at m
  change (level140 x L 6).card + (level140 x L 7).card + (level140 x L 8).card = 57*1 at m
  refine ⟨six,seven,by omega,?_⟩
  intro B b
  have l := localEq (block97 x B) inter_subset_left
  rw [s.row h b,sz,show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B b)] at l
  omega
#print axioms profile140

noncomputable def links140 (x : V) (L : Finset (Large G)) (p : V) :=
  (level140 x L 7).filter fun y => y ≠ p ∧ ∃ B ∈ L, p ∈ B.pts ∧ y ∈ B.pts

include h s in
theorem seven140 (sz : L.card = 55) (a : p ∈ level140 x L 7) :
    (links140 x L p).card = 7 := by
  let D := L.filter fun B => p ∈ B.pts
  let P := level140 x L 7
  obtain ⟨u,v⟩ := mem_filter.mp a
  unfold mult97 at v
  rw [sum_boole,Nat.cast_id] at v
  have c : D.card = 7 := v
  have get (B : Large G) (b : B ∈ D) : ∃ y ∈ P, y ≠ p ∧ y ∈ B.pts := by
    obtain ⟨l,r⟩ := mem_filter.mp b
    have i := (profile140 h s sz).2.2.2 B l
    have m : p ∈ block97 x B ∩ level140 x L 7 := mem_inter.mpr ⟨mem_inter.mpr ⟨u,r⟩,a⟩
    have t : 0 < (block97 x B ∩ level140 x L 7).card := card_pos.mpr ⟨p,m⟩
    obtain ⟨y,n,o⟩ := exists_mem_ne (show 1 < (block97 x B ∩ level140 x L 7).card by omega) p
    exact ⟨y,(mem_inter.mp n).2,o,(mem_inter.mp (mem_inter.mp n).1).2⟩
  choose! f m n y using get
  have inj : Set.InjOn f ↑D := by
    intro B b E e eq
    obtain ⟨l,r⟩ := mem_filter.mp b
    obtain ⟨k,j⟩ := mem_filter.mp e
    have o := (mem_filter.mp (m B b)).1
    apply Classical.byContradiction; intro ne
    exact n B b (same109 h s l k ne (mem_inter.mpr ⟨o,y B b⟩) (mem_inter.mpr ⟨o,eq.symm ▸ y E e⟩)
      (mem_inter.mpr ⟨u,r⟩) (mem_inter.mpr ⟨u,j⟩))
  have eq : D.image f = links140 x L p := by
    apply Subset.antisymm
    · refine image_subset_iff.mpr fun B b => ?_
      obtain ⟨l,r⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨m B b,n B b,B,l,r,y B b⟩
    intro z e
    obtain ⟨zp,zp',B,l,r,t⟩ := mem_filter.mp e
    have b : B ∈ D := mem_filter.mpr ⟨l,r⟩
    have i := (profile140 h s sz).2.2.2 B l
    let Q := block97 x B ∩ level140 x L 7
    have low : p ∈ Q := mem_inter.mpr ⟨mem_inter.mpr ⟨u,r⟩,a⟩
    have one : (Q.erase p).card ≤ 1 := by rw [card_erase_of_mem low];unfold Q;omega
    have both (w : V) (o : w ∈ P) (ne : w ≠ p) (j : w ∈ B.pts) : w ∈ Q.erase p :=
      mem_erase.mpr ⟨ne,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp o).1,j⟩,o⟩⟩
    exact mem_image.mpr ⟨B,b,card_le_one.mp one _ (both _ (m B b) (n B b) (y B b)) _ (both _ zp zp' t)⟩
  rw [←eq,card_image_of_injOn inj,c]

include h s in
theorem equalLinks140 (sz : L.card = 55) (a : p ∈ level140 x L 7) (b : q ∈ level140 x L 7)
    (o : q ∉ links140 x L p) : links140 x L p = links140 x L q := by
  by_cases eq : q = p
  · rw [eq]
  apply eq_of_subset_of_card_le _ (by rw [seven140 h s sz a,seven140 h s sz b])
  intro z m
  obtain ⟨zp,n,B,l,bp,bz⟩ := mem_filter.mp m
  have qb : q ∉ B.pts := fun i => o (mem_filter.mpr ⟨b,eq,B,l,bp,i⟩)
  let D := L.filter fun E => q ∈ E.pts
  obtain ⟨u,v⟩ := mem_filter.mp b
  unfold mult97 at v
  rw [sum_boole,Nat.cast_id] at v
  have ne (E : Large G) (e : E ∈ D) : B ≠ E := fun i => qb (i.symm ▸ (mem_filter.mp e).2)
  have get (E : Large G) (e : E ∈ D) := meet125 h s l (mem_filter.mp e).1 (ne E e)
  choose! f y j using get
  have inj : Set.InjOn f ↑D := by
    intro E e F d r
    obtain ⟨i,k⟩ := mem_filter.mp e
    obtain ⟨w,m⟩ := mem_filter.mp d
    by_contra z
    exact qb ((same109 h s i w z (j E e) (r.symm ▸ j F d)
      (mem_inter.mpr ⟨u,k⟩) (mem_inter.mpr ⟨u,m⟩)) ▸ (mem_inter.mp (y E e)).2)
  have cover : D.image f = (block97 x B).erase p := by
    apply eq_of_subset_of_card_le
    · refine image_subset_iff.mpr fun E e => mem_erase.mpr ⟨fun i => o ?_,y E e⟩
      exact mem_filter.mpr ⟨b,eq,E,(mem_filter.mp e).1,i ▸ (mem_inter.mp (j E e)).2,(mem_filter.mp e).2⟩
    rw [card_image_of_injOn inj,card_erase_of_mem (show p ∈ block97 x B from mem_inter.mpr ⟨(mem_filter.mp a).1,bp⟩),
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B l)]
    exact v.ge
  have hit : z ∈ D.image f := cover.symm ▸ mem_erase.mpr ⟨n,mem_inter.mpr ⟨(mem_filter.mp zp).1,bz⟩⟩
  obtain ⟨E,e,rfl⟩ := mem_image.mp hit
  exact mem_filter.mpr ⟨zp,fun i => qb (i ▸ bz),E,(mem_filter.mp e).1,(mem_filter.mp e).2,(mem_inter.mp (j E e)).2⟩
#print axioms seven140
#print axioms equalLinks140

include h s in
theorem split140 (sz : L.card = 55) (a : p ∈ level140 x L 7) :
    ∃ U T : Finset V, U.card = 7 ∧ T.card = 7 ∧ Disjoint U T ∧ U ∪ T = level140 x L 7 ∧
      (∀ q ∈ U, links140 x L q = T) ∧ (∀ q ∈ T, links140 x L q = U) := by
  let T := links140 x L p
  let U := level140 x L 7 \ T
  have t : T.card = 7 := seven140 h s sz a
  have sub : T ⊆ level140 x L 7 := filter_subset _ _
  have u : U.card = 7 := by
    unfold U
    rw [card_sdiff sub,t,(profile140 h s sz).2.1]
  have f (q : V) (m : q ∈ U) : links140 x L q = T :=
    (equalLinks140 h s sz a (mem_sdiff.mp m).1 (mem_sdiff.mp m).2).symm
  refine ⟨U,T,u,t,disjoint_left.mpr (fun _ m => (mem_sdiff.mp m).2),sdiff_union_of_subset sub,f,?_⟩
  intro q m
  symm
  apply eq_of_subset_of_card_le _ (by rw [u,seven140 h s sz (sub m)])
  intro r k
  obtain ⟨_,n,B,b,l,j⟩ := mem_filter.mp (show q ∈ links140 x L r by rw [f r k];exact m)
  exact mem_filter.mpr ⟨(mem_sdiff.mp k).1,n.symm,B,b,j,l⟩
#print axioms split140

include h s in
theorem traces140 (sz : L.card = 55) :
    ∃ U T : Finset V, U.card = 7 ∧ T.card = 7 ∧ Disjoint U T ∧ U ∪ T = level140 x L 7 ∧
      ∀ B ∈ L, (block97 x B ∩ (U ∪ level140 x L 6)).card = 1 ∧
        (block97 x B ∩ (T ∪ level140 x L 6)).card = 1 := by
  obtain ⟨_,c,_,line⟩ := profile140 h s sz
  obtain ⟨p,a⟩ := card_pos.mp (show 0 < (level140 x L 7).card by omega)
  obtain ⟨U,T,u,t,d,e,f,g⟩ := split140 h s sz a
  refine ⟨U,T,u,t,d,e,?_⟩
  intro B b
  let Q := block97 x B
  have cap (I J : Finset V) (dis : Disjoint I J) (sub : I ⊆ level140 x L 7)
      (m : ∀ y ∈ I, links140 x L y = J) : (Q ∩ I).card ≤ 1 := by
    apply card_le_one.mpr
    intro y l z r
    obtain ⟨yp,yi⟩ := mem_inter.mp l
    obtain ⟨zp,zi⟩ := mem_inter.mp r
    apply Classical.byContradiction; intro ne
    apply disjoint_left.mp dis zi
    rw [←m y yi]
    exact mem_filter.mpr ⟨sub zi,Ne.symm ne,B,b,(mem_inter.mp yp).2,(mem_inter.mp zp).2⟩
  have dl (I : Finset V) (sub : I ⊆ level140 x L 7) : Disjoint (Q ∩ I) (Q ∩ level140 x L 6) := by
    apply disjoint_left.mpr
    intro z r l
    have i := (mem_filter.mp (sub (mem_inter.mp r).2)).2
    have j := (mem_filter.mp (mem_inter.mp l).2).2
    omega
  have su : U ⊆ level140 x L 7 := e ▸ subset_union_left
  have st : T ⊆ level140 x L 7 := e ▸ subset_union_right
  have cu := cap U T d su f
  have ct := cap T U d.symm st g
  have both := line B b
  rw [←e,inter_union_distrib_left,card_union_of_disjoint (show Disjoint (Q ∩ U) (Q ∩ T) from
    disjoint_left.mpr fun _ i j => disjoint_left.mp d (mem_inter.mp i).2 (mem_inter.mp j).2)] at both
  change (Q ∩ _).card = 1 ∧ (Q ∩ _).card = 1
  rw [inter_union_distrib_left,inter_union_distrib_left,card_union_of_disjoint (dl U su),card_union_of_disjoint (dl T st)]
  unfold Q at *
  omega
#print axioms traces140

theorem component140 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) (sz : M.card = 441) :
    ∃ C ∈ M, ∃ x, let L := neighbors100 C M
                  L.card = 55 ∧ Family97 C x L ∧ (∀ B ∈ L, (fan139 C M B).card = 7) ∧
                  (L.biUnion (fan139 C M)).card = 385 ∧
                  (level140 x L 6).card = 1 ∧ (level140 x L 7).card = 14 ∧ (level140 x L 8).card = 42 ∧
                  (∀ B ∈ L, 2*(block97 x B ∩ level140 x L 6).card + (block97 x B ∩ level140 x L 7).card = 2) := by
  obtain ⟨C,c,no⟩ := center90 h M (card_pos.mp (by omega)) closed
  have r : RadiusTwo C M := by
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
  obtain ⟨u,⟨x,f⟩,v,w⟩ := equality139 h M r (closed C c) sz
  exact ⟨C,c,x,u,f,v,w,profile140 h f u⟩
#print axioms component140

end Shortcuts.Horizon.Trade
