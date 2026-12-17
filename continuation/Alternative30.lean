import Corner30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {t p : ℝ} {u : Trio}

theorem global_branch30 (h : SwitchAt t) (hp : 0<p) (hq : p<1)
    (o : Best u p) (k : HasHub u) :
    p≤t ∧ Range30 p ∧ aligned30 p u ∧ (∀ r, Four23 u r ↔ r<spacing30 p) := by
  have l : p≤t := le_of_not_gt fun j=>excludes_global (h.2.2.2.2 p j hq) ⟨u,o,k⟩
  have v:=window_range30 (window_switch30 h)
  have g : Range30 p:=⟨hp,l.trans v.2⟩
  have a:=(best_hub30 g ⟨o.1,k⟩).mp (fun _ j=>o.2 _ j.1)
  exact ⟨l,g,a,fun _=>gap_exact30 g a⟩

theorem global_bound30 (p : ℝ) : bestValue24 p≤restricted30 p := by
  obtain ⟨u,j,k⟩:=family_min arena_compact30 arena_nonempty30 p
  rw [restricted_eq30 (show wins30 u p from ⟨j,k⟩)]
  exact global_le30 (arena_valid30 j) p

theorem promote30 (e : bestValue24 p=restricted30 p) (h : wins30 u p) : Best u p := by
  refine ⟨arena_valid30 h.1,fun v g=>?_⟩
  rw [←restricted_eq30 h,←e]
  exact global_le30 g p

theorem external30 (h : SwitchAt t) (m : ¬HubAt t) :
    ∃ u ∈ box 3, Best u t ∧ ∀ᶠ p in 𝓝 t, 0<p ∧ p<1 ∧
      (∀ v∈arena30,energy u p<energy v p) ∧ (∀ v,Best v p → v∉arena30) := by
  obtain ⟨u,o⟩:=best_exists 3 t
  refine ⟨u,o.1,o,?_⟩
  have v:=window_range30 (window_switch30 h)
  have j : t<1:=by linarith [v.2]
  have r : ¬leads arena30 {u} t := by
    rintro ⟨w,g,s⟩
    have k:=s u (Set.mem_singleton _)
    have a:=hub_tie30 h
    exact m ⟨_,⟨(hub_mem30 v).1,fun x y=>(a.2 w g).trans (k.trans (o.2 x y))⟩,(hub_mem30 v).2⟩
  have f : t ∈ {p : ℝ | p∈Set.Icc 0 1 ∧ leads arena30 {u} p}ᶜ := fun b=>r b.2
  have d:= (closed_race (T:={u}) arena_compact30 0 1).isOpen_compl.mem_nhds f
  filter_upwards [d,Ioo_mem_nhds v.1 j] with p hp e
  have b : ∀ w∈arena30,energy u p<energy w p := by
    intro w g
    by_contra! z
    apply hp
    refine ⟨⟨e.1.le,e.2.le⟩,w,g,?_⟩
    rintro q (rfl : q=u)
    exact z
  exact ⟨e.1,e.2,b,fun w k g=>not_lt_of_ge (k.2 u o.1) (b w g)⟩

theorem alternative30 (h : SwitchAt t) :
    (HubAt t ∧ Best (layout30 t) t ∧ (∀ c d,OptimalB t c d → Best (strip c d) t) ∧
       ¬DifferentiableAt ℝ bestValue24 t) ∨
    (¬HubAt t ∧ ∃ u ∈ box 3, Best u t ∧ ∀ᶠ p in 𝓝 t, 0<p ∧ p<1 ∧
      (∀ v∈arena30,energy u p<energy v p) ∧ (∀ v,Best v p → v∉arena30)) := by
  by_cases g : HubAt t
  · left
    have e : bestValue24 t=restricted30 t := by
      obtain ⟨u,o,k⟩:=g
      exact le_antisymm (global_bound30 t)
        ((restricted_le30 (u:=u) (Or.inl ⟨o.1,k⟩) t).trans (best_val24 o).symm.le)
    exact ⟨g,promote30 e (hub_tie30 h),fun _ _ o=>promote30 e (braid_tie30 h o),
      obstruction30 h global_bound30 e⟩
  · exact Or.inr ⟨g,external30 h g⟩

#print axioms global_branch30
#print axioms external30
#print axioms alternative30
end
end LimitPath
