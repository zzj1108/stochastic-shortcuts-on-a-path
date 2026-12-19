import DeficiencyMain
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
def Component160 (M : Finset (Large G)) :=
  (∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M) ∧
  (∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T)

variable {M : Finset (Large G)}
include h in
theorem split160 (comp : Component160 M) :
    M.card ≤ 399 ∨ (M.card = 401 ∧ ∃ C, Hub152 C M ∧ Local155 C ∧
      ∀ A ∈ M, A ≠ C → ∀ D, dist A D = 57 → D = C) := by
  by_cases small : M.card ≤ 399
  · exact .inl small
  obtain ⟨B,b,u⟩ := star152 h M comp.1 comp.2 (by omega)
  have f := exactHub153 b comp.1
  have a := card_erase_of_mem b.1
  have gap := degree159 h f
  have eq : (M.erase B).card = 400 := by omega
  exact .inr ⟨by omega,B,b,(criterion155 h f).mp eq,u⟩

include h in
theorem realize160 (loc : Local155 C) :
    ∃ M : Finset (Large G), Component160 M ∧ Hub152 C M ∧ M.card = 401 := by
  classical
  letI : Fintype (Large G) := Fintype.ofInjective (fun B : Large G => B.pts)
    (fun _ _ e => same e)
  let R := (univ : Finset (Large G)).filter fun B => dist C B = 57
  have f : Exact153 C R := ⟨fun _ b => (mem_filter.mp b).2,
    fun _ d => mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have sz := (criterion155 h f).mpr loc
  have o : C ∉ R := by intro m;have d := f.adj C m;simp at d
  refine ⟨insert C R,⟨?_,?_⟩,⟨mem_insert_self _ _,fun A a n =>
    f.adj A ((mem_insert.mp a).resolve_left n)⟩,by rw [card_insert_of_not_mem o,sz]⟩
  · intro S s T d
    rcases mem_insert.mp s with rfl|a
    · exact mem_insert_of_mem (f.all T d)
    by_cases e : C = T
    · exact mem_insert.mpr (.inl e.symm)
    have u := degree95 h R f.adj (show extends88 C S from ⟨f.adj S a,T,d,e⟩)
    omega
  intro S s T t
  have path : ∃ n, Walk S n C := by
    rcases mem_insert.mp s with rfl|a
    · exact ⟨0,.start⟩
    exact ⟨1,.step .start ((sym S C).trans (f.adj S a))⟩
  obtain ⟨n,w⟩ := path
  rcases mem_insert.mp t with rfl|b
  · exact ⟨n,w⟩
  exact ⟨n+1,.step w (f.adj T b)⟩

include h in
theorem threshold160 :
    (∀ M : Finset (Large G), Component160 M → M.card ≤ 399) ↔
      ∀ C : Large G, ¬ Local155 C := by
  constructor
  · intro bound C loc
    obtain ⟨M,a,_,b⟩ := realize160 h loc
    have := bound M a
    omega
  intro no M comp
  rcases split160 h comp with a|⟨_,C,_,l,_⟩
  · exact a
  exact (no C l).elim
#print axioms split160
#print axioms realize160
#print axioms threshold160

end Shortcuts.Horizon.Trade
