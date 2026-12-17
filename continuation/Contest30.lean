import Prices30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p t c d : ℝ} {u : Trio}

def arena30 := hubSet ∪ wideSet
def restricted30 (p : ℝ) := sInf ((fun v=>energy v p) '' arena30)
def wins30 (u : Trio) (p : ℝ) := u∈arena30 ∧ ∀ v∈arena30,energy u p≤energy v p

theorem arena_compact30 : IsCompact arena30 := hub_compact.union wide_compact
theorem arena_nonempty30 : arena30.Nonempty := hub_exists.mono Set.subset_union_left

theorem arena_valid30 (h : u∈arena30) : u∈box 3 := by
  rcases h with h|h
  · exact h.1
  · exact wide_mem h

theorem restricted_eq30 (h : wins30 u p) : restricted30 p=energy u p := by
  have s : IsLeast ((fun v=>energy v p) '' arena30) (energy u p) := by
    refine ⟨⟨u,h.1,rfl⟩,?_⟩
    rintro _ ⟨v,g,rfl⟩
    exact h.2 v g
  exact s.csInf_eq

theorem restricted_le30 (h : u∈arena30) (p : ℝ) : restricted30 p≤energy u p := by
  obtain ⟨v,j,k⟩:=family_min arena_compact30 arena_nonempty30 p
  rw [restricted_eq30 (show wins30 v p from ⟨j,k⟩)]
  exact k _ h

theorem global_le30 (h : u∈box 3) (p : ℝ) : bestValue24 p≤energy u p := by
  obtain ⟨v,j⟩:=best_exists 3 p
  rw [best_val24 j]
  exact j.2 _ h

theorem braid_min30 (hp : 0<p) (o : OptimalB p c d) (h : u∈wideSet) :
    energy (strip c d) p≤energy u p := by
  obtain ⟨a,b,g,rfl⟩:=h
  rw [(formula o.1 p).2,(formula g p).2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (o.2 _ _ g) hp.le)

theorem hub_wins30 (h : SwitchAt t) (hp : Range30 p) (o : u∈hubSet) :
    wins30 u p ↔ p≤t ∧ aligned30 p u := by
  constructor
  · intro w
    refine ⟨?_,(best_hub30 hp o).mp (fun v g=>w.2 v (Or.inl g))⟩
    by_contra! a
    obtain ⟨v,g,k⟩:=h.2.2.2.2 p a (by linarith [hp.2])
    exact (not_lt_of_ge (w.2 v (Or.inr g))) (k u o)
  · rintro ⟨a,b⟩
    have e:=(best_hub30 hp o).mpr b
    refine ⟨Or.inl o,?_⟩
    rintro v (g|g)
    · exact e v g
    have j : leads hubSet wideSet p := by
      rcases a.lt_or_eq with l|rfl
      · exact lead_of_dom (h.2.2.2.1 p hp.1 l)
      · exact h.2.2.1.1
    obtain ⟨w,f,k⟩:=j
    exact (e w f).trans (k v g)

theorem braid_wins30 (h : SwitchAt t) (hp : Range30 p) (o : u∈wideSet) :
    wins30 u p ↔ t≤p ∧ ∃ c d, OptimalB p c d ∧ u=strip c d := by
  constructor
  · intro w
    obtain ⟨c,d,g,rfl⟩:=o
    refine ⟨?_,c,d,⟨g,?_⟩,rfl⟩
    · by_contra! a
      obtain ⟨v,j,k⟩:=h.2.2.2.1 p hp.1 a
      exact (not_lt_of_ge (w.2 v (Or.inl j))) (k _ ⟨_,_,g,rfl⟩)
    · intro a b f
      have s:=w.2 _ (Or.inr ⟨_,_,f,rfl⟩)
      rw [(formula g p).2,(formula f p).2] at s
      exact le_of_mul_le_mul_left (le_of_add_le_add_left s) hp.1
  · rintro ⟨a,c,d,k,rfl⟩
    refine ⟨Or.inr o,?_⟩
    rintro v (g|g)
    · have j : leads wideSet hubSet p := by
        rcases a.lt_or_eq with l|rfl
        · exact lead_of_dom (h.2.2.2.2 p l (by linarith [hp.2]))
        · exact h.2.2.1.2
      obtain ⟨w,f,e⟩:=j
      exact (braid_min30 hp.1 k f).trans (e v g)
    · exact braid_min30 hp.1 k g

theorem hub_tie30 (h : SwitchAt t) : wins30 (layout30 t) t := by
  have hp:=window_range30 (window_switch30 h)
  have o:=hub_mem30 hp
  exact (hub_wins30 h hp o).mpr ⟨le_rfl,(best_hub30 hp o).mp (fun _ g=>hub_min30 hp g)⟩

theorem braid_tie30 (h : SwitchAt t) (o : OptimalB t c d) : wins30 (strip c d) t :=
  (braid_wins30 h (window_range30 (window_switch30 h)) ⟨_,_,o.1,rfl⟩).mpr ⟨le_rfl,_,_,o,rfl⟩

#print axioms hub_wins30
#print axioms braid_wins30
#print axioms hub_tie30
#print axioms braid_tie30
end
end LimitPath
