import NewDegreeMain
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
def Unique180 (C : Large G) :=
  ∀ J : Completion175 C, signature177 J = rows177 C

omit [Fintype V] [Nonempty V] in
theorem permutation180 (J K : Completion175 C) :
    signature177 J = signature177 K ↔
      ∃ e : ↥C.pts ≃ ↥C.pts, ∀ i : ↥C.pts, J.graph.N i = K.graph.N (e i) := by
  constructor
  · intro eq
    have find (i : ↥C.pts) : ∃ j : ↥C.pts, J.graph.N i = K.graph.N j := by
      have a : J.graph.N i ∈ signature177 J := mem_image_of_mem _ i.property
      rw [eq] at a
      obtain ⟨j,m,k⟩ := mem_image.mp a
      exact ⟨⟨j,m⟩,k.symm⟩
    choose f a using find
    have inj : Function.Injective f := by
      intro i j k
      apply Subtype.ext
      apply inj176 J i.property j.property
      rw [a i,a j,k]
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj),a⟩
  rintro ⟨e,a⟩
  ext R
  constructor
  · intro m
    obtain ⟨x,n,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨_,(e ⟨x,n⟩).property,(a ⟨x,n⟩).symm⟩
  intro m
  obtain ⟨x,n,rfl⟩ := mem_image.mp m
  have b := a (e.symm ⟨x,n⟩)
  rw [e.apply_symm_apply] at b
  exact mem_image.mpr ⟨_,(e.symm ⟨x,n⟩).property,b⟩

omit [Nonempty V] in
theorem exact180 (C : Large G) : ∃ L, Exact153 C L := by
  classical
  letI : Fintype (Large G) := Fintype.ofInjective (fun B : Large G => B.pts)
    (fun _ _ e => same e)
  exact ⟨univ.filter (fun B => dist C B = 57),fun _ b => (mem_filter.mp b).2,
    fun _ d => mem_filter.mpr ⟨mem_univ _,d⟩⟩

include h in
theorem local180 (C : Large G) :
    (¬ Unique180 C) ↔ Geometry168 C := by
  obtain ⟨L,f⟩ := exact180 C
  rw [←geometry168 h f,criterion178 h f]
  unfold Unique180
  push_neg
  rfl

include h in
theorem threshold180 :
    (∀ M : Finset (Large G), Component160 M → M.card ≤ 399) ↔
      ∀ C : Large G, Unique180 C := by
  rw [threshold160 h]
  apply forall_congr'
  intro C
  obtain ⟨L,f⟩ := exact180 C
  rw [←criterion155 h f,geometry168 h f,←local180 h C,not_not]

include h in
theorem alternative180 :
    (∃ M : Finset (Large G), Component160 M ∧ M.card = 401) ↔
      ∃ C : Large G, ∃ J : Completion175 C, signature177 J ≠ rows177 C := by
  constructor
  · rintro ⟨M,c,sz⟩
    rcases split160 h c with l|⟨_,C,_,k,_⟩
    · omega
    obtain ⟨L,f⟩ := exact180 C
    exact ⟨C,(criterion178 h f).mp ((criterion155 h f).mpr k)⟩
  rintro ⟨C,j,n⟩
  obtain ⟨L,f⟩ := exact180 C
  obtain ⟨M,c,_,sz⟩ := realize160 h ((criterion155 h f).mp ((criterion178 h f).mpr ⟨j,n⟩))
  exact ⟨M,c,sz⟩
#print axioms permutation180
#print axioms local180
#print axioms threshold180
#print axioms alternative180

end Shortcuts.Horizon.Trade
