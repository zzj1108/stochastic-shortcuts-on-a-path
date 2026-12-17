import WideFormula
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b x y z p : ℝ}
def hubSet : Set Trio := box 3 ∩ {u | HasHub u}
def wideSet : Set Trio := {v | ∃ a b, admissible a b ∧ v=strip a b}
def leads (S T : Set Trio) (p : ℝ) := ∃ u∈S,∀ v∈T,energy u p≤energy v p
def dominates (S T : Set Trio) (p : ℝ) := ∃ u∈S,∀ v∈T,energy u p<energy v p

theorem wide_mem {v : Trio} (h : v∈wideSet) : v∈box 3 := by
  obtain ⟨a,b,o,rfl⟩:=h
  exact (formula o 0).1

theorem outer_hub (o : Ordered4 a x y z) : triple a x y z∈hubSet :=
  ⟨outer_mem o,⟨a,fun _=>Or.inl rfl⟩⟩
theorem hub_compact : IsCompact hubSet := (compact_box 3).inter_right hub_closed
theorem wide_compact : IsCompact wideSet := by
  let W : Set (ℝ × ℝ):={u | admissible u.1 u.2}
  have h : IsClosed W := by
    simp only [W,admissible,Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_) <;> apply isClosed_le <;> fun_prop
  have c : IsCompact W := by
    apply (isCompact_Icc (a:=((0,0):ℝ × ℝ)) (b:=(1,1))).of_isClosed_subset h
    rintro ⟨a,b⟩ ⟨a0,ab,l⟩
    change 0≤a at a0
    change a≤b at ab
    change 3*b≤1+a at l
    exact ⟨⟨a0,a0.trans ab⟩,⟨by change a≤1;linarith,by change b≤1;linarith⟩⟩
  have e : wideSet=(fun u : ℝ × ℝ=>strip u.1 u.2) '' W := by
    ext v
    constructor
    · rintro ⟨a,b,o,rfl⟩;exact ⟨(a,b),o,rfl⟩
    · rintro ⟨⟨a,b⟩,o,rfl⟩;exact ⟨a,b,o,rfl⟩
  rw [e]
  apply c.image
  apply continuous_pi
  intro i
  have t : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases t with rfl|rfl|rfl <;> simp only [strip,braid0,braid1,braid2] <;> fun_prop

theorem hub_exists : hubSet.Nonempty :=
  ⟨triple 0 0 0 0,outer_hub ⟨le_rfl,le_rfl,le_rfl,le_rfl,zero_le_one⟩⟩
theorem wide_exists : wideSet.Nonempty :=
  ⟨strip 0 0,0,0,by norm_num [admissible],rfl⟩
theorem family_min {S : Set Trio} (h : IsCompact S) (k : S.Nonempty) (p : ℝ) :
    ∃ u∈S,∀ v∈S,energy u p≤energy v p := by
  obtain ⟨u,g,t⟩:=h.exists_isMinOn k (cont_energy continuous_id (continuous_const (y:=p))).continuousOn
  exact ⟨u,g,fun _ e=>t e⟩

theorem either_leads (p : ℝ) : leads hubSet wideSet p ∨ leads wideSet hubSet p := by
  obtain ⟨u,h,g⟩:=family_min hub_compact hub_exists p
  obtain ⟨v,r,s⟩:=family_min wide_compact wide_exists p
  rcases le_total (energy u p) (energy v p) with f|f
  · exact Or.inl ⟨u,h,fun w t=>f.trans (s w t)⟩
  · exact Or.inr ⟨v,r,fun w t=>f.trans (g w t)⟩

theorem excludes {S T : Set Trio} (h : dominates S T p) : ¬ leads T S p := by
  obtain ⟨u,o,g⟩:=h
  rintro ⟨v,r,t⟩
  exact not_le.mpr (g v r) (t u o)

theorem dominates_of_not {S T : Set Trio} (s : IsCompact S) (hs : S.Nonempty)
    (h : ¬ leads T S p) : dominates S T p := by
  obtain ⟨u,r,g⟩:=family_min s hs p
  refine ⟨u,r,fun v t=>lt_of_not_ge fun k=>h ⟨v,t,fun w o=>k.trans (g w o)⟩⟩

theorem closed_race {S T : Set Trio} (s : IsCompact S) (l r : ℝ) :
    IsClosed {p : ℝ | p∈Set.Icc l r ∧ leads S T p} := by
  let E : Set (ℝ × Trio):={u | ∀ v∈T,energy u.2 u.1≤energy v u.1}
  have f : IsClosed E:=by
    unfold E
    simp only [Set.setOf_forall]
    apply isClosed_iInter;intro v
    apply isClosed_iInter;intro _
    exact isClosed_le (cont_energy continuous_snd continuous_fst)
      (cont_energy continuous_const continuous_fst)
  have g : {p : ℝ | p∈Set.Icc l r ∧ leads S T p}=Prod.fst '' ((Set.Icc l r ×ˢ S) ∩ E) := by
    ext p
    constructor
    · rintro ⟨i,u,h,k⟩;exact ⟨(p,u),⟨⟨i,h⟩,k⟩,rfl⟩
    · rintro ⟨⟨q,u⟩,⟨⟨i,h⟩,k⟩,rfl⟩;exact ⟨i,u,h,k⟩
  rw [g]
  exact (((isCompact_Icc.prod s).inter_right f).image continuous_fst).isClosed
#print axioms wide_compact
#print axioms closed_race
end
end LimitPath
