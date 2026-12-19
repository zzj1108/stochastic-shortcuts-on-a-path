import ParallelMain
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

def link110 (C : Large G) (x : V) (L : Finset (Large G)) (B A : Large G) (y i : V) :=
  ∃ D ∈ L, B ≠ D ∧ y ∈ block97 x D ∧ ∃ z ∈ fib102 C x D, z ∈ A.pts ∧
    i ∈ G.N x ∧ i ∈ G.N z
def perm110 (C : Large G) (x : V) (L : Finset (Large G)) (B A : Large G) (f : V → V) :=
  ∀ y ∈ block97 x B, link110 C x L B A y (f y)
include h s t b g in
theorem law110 (p : y ∈ block97 x B) (q : j ∈ block97 x B)
    (l : link110 C x L B A y i) (m : link110 C x L B A j k) :
    y = j ↔ i = k := by
  obtain ⟨D,d,n,yd,z,a,r,ip,iz⟩ := l
  obtain ⟨E,e,o,je,w,c,v,kp,kw⟩ := m
  exact parallel109 h s t b g d e n o a c r v yd p je q ip iz kp kw
include h s t b g in
theorem derange110 :
    ∃ f : V → V, perm110 C x L B A f ∧ (block97 x B).image f = block97 x B ∧
      Set.InjOn f ↑(block97 x B) ∧ ∀ y ∈ block97 x B, f y ≠ y := by
  have total (y : V) : ∃ i, y ∈ block97 x B → link110 C x L B A y i := by
    by_cases p : y ∈ block97 x B
    · have r := (mem_inter.mp p).1
      obtain ⟨D,d,n,l⟩ := through108 h s t r B
      obtain ⟨z,⟨a,m⟩,_⟩ := pick107 h s b g d n
      obtain ⟨i,⟨ip,iz⟩,_⟩ := parent104 h a s.mem
      exact ⟨i,fun _ => ⟨D,d,n,mem_inter.mpr ⟨r,l⟩,z,a,m,ip,iz⟩⟩
    exact ⟨y,fun r => False.elim (p r)⟩
  choose f hf using total
  have inj : Set.InjOn f ↑(block97 x B) :=
    fun _ p _ q => (law110 h s t b g p q (hf _ p) (hf _ q)).mpr
  have row (y : V) (p : y ∈ block97 x B) : f y ∈ block97 x B ∧ f y ≠ y := by
    obtain ⟨D,d,n,l,z,a,m,ip,iz⟩ := hf y p
    obtain ⟨r,o⟩ := base107 h s b g d n a m ip iz
    exact ⟨mem_inter.mpr ⟨ip,r⟩,fun e => o (e.symm ▸ (mem_inter.mp l).2)⟩
  refine ⟨f,hf,?_,inj,fun _ p => (row _ p).2⟩
  apply eq_of_subset_of_card_le
  · intro i m
    obtain ⟨y,p,rfl⟩ := mem_image.mp m
    exact (row _ p).1
  rw [card_image_of_injOn inj]
include h s t b g in
theorem separate110 (g' : Arm107 C x B F) (n : A ≠ F)
    {f kf : V → V} (a : perm110 C x L B A f) (c : perm110 C x L B F kf)
    (p : y ∈ block97 x B) : f y ≠ kf y := by
  obtain ⟨D,d,nd,l,z,m,r,ip,iz⟩ := a y p
  obtain ⟨w,⟨u,v⟩,_⟩ := pick107 h s b g' d nd
  obtain ⟨j,⟨jp,jw⟩,_⟩ := parent104 h u s.mem
  have eq := (law110 h s t b g' p p (c y p)
    (show link110 C x L B F y j from ⟨D,d,nd,l,w,u,v,jp,jw⟩)).mp rfl
  have zw : z ≠ w := by
    intro e
    subst w
    have o : z ∉ B.pts := fun j => nd (sep102 h s d b m j).symm
    have one := single84 h ((sym A B).trans g.step) g'.step n
    have zx := card_le_one.mp one.le z (mem_inter.mpr ⟨r,mem_sdiff.mpr ⟨v,o⟩⟩)
      x (mem_inter.mpr ⟨g.take,mem_sdiff.mpr ⟨g'.take,s.out B b⟩⟩)
    exact (parts102 m).2.1 (zx.symm ▸ s.mem)
  intro e
  have q : f y ∈ G.N w := (e.trans eq).symm ▸ jw
  exact C.ind.away s.mem ip (mem_sdiff.mp (forced81 h (s.tight D d)
    (mem_sdiff.mp m).1 (mem_sdiff.mp u).1 zw iz q)).1
#print axioms law110
#print axioms derange110
#print axioms separate110

include h s t b in
theorem latin110 (R : Finset (Large G)) (sz : R.card = 8) (root : C ∈ R)
    (arms : ∀ S ∈ R, S ≠ C → Arm107 C x B S) :
    ∃ f : Large G → V → V, f C = id ∧
      (∀ S ∈ R, S ≠ C → perm110 C x L B S (f S)) ∧
      (∀ S ∈ R, (block97 x B).image (f S) = block97 x B) ∧
      ∀ y ∈ block97 x B, R.image (fun S => f S y) = block97 x B := by
  have row (S : Large G) : ∃ F : V → V, S ∈ R →
      (S = C → F = id) ∧ (S ≠ C → perm110 C x L B S F ∧ ∀ y ∈ block97 x B, F y ≠ y) ∧
      (block97 x B).image F = block97 x B := by
    by_cases m : S ∈ R
    · by_cases n : S = C
      · exact ⟨id,fun _ => ⟨fun _ => rfl,fun e => False.elim (e n),image_id⟩⟩
      obtain ⟨F,p,q,_,j⟩ := derange110 h s t b (arms S m n)
      exact ⟨F,fun _ => ⟨fun e => False.elim (n e),fun _ => ⟨p,j⟩,q⟩⟩
    exact ⟨id,fun r => False.elim (m r)⟩
  choose f hf using row
  have fc := (hf C root).1 rfl
  refine ⟨f,fc,fun S m n => ((hf S m).2.1 n).1,fun S m => (hf S m).2.2,?_⟩
  intro y p
  have inj : Set.InjOn (fun S => f S y) ↑R := by
    intro S m T l eq
    change f S y = f T y at eq
    by_cases a : S = C
    · subst S
      by_contra n
      rw [fc] at eq
      exact ((hf T l).2.1 (Ne.symm n)).2 y p eq.symm
    by_cases c : T = C
    · subst T
      rw [fc] at eq
      exact False.elim (((hf S m).2.1 a).2 y p eq)
    by_contra n
    exact separate110 h s t b (arms S m a) (arms T l c) n
      ((hf S m).2.1 a).1 ((hf T l).2.1 c).1 p eq
  apply eq_of_subset_of_card_le
  · intro i v
    obtain ⟨S,m,rfl⟩ := mem_image.mp v
    have l := mem_image_of_mem (f S) p
    rwa [(hf S m).2.2] at l
  rw [card_image_of_injOn inj,sz,
    show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B b)]
#print axioms latin110
end Shortcuts.Horizon.Trade
