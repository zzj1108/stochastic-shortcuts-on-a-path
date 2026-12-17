import Exclusion
import LowOrbit
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {u : Trio}

theorem common_has (h : Common u) : HasHub u := by
  rcases h with e|e
  · exact ⟨(u 0).1,fun n=>Or.inl (e n)⟩
  · exact ⟨(u 0).2,fun n=>Or.inr (e n)⟩

theorem hub_closed : IsClosed {u : Trio | HasHub u} := by
  have e : {u : Trio | HasHub u} =
      {u | ∀ i,(u i).1=(u 0).1 ∨ (u i).2=(u 0).1} ∪
      {u | ∀ i,(u i).1=(u 0).2 ∨ (u i).2=(u 0).2} := by
    ext u
    constructor
    · rintro ⟨b,h⟩
      rcases h 0 with rfl|rfl
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
  rw [e]
  apply IsClosed.union <;> simp only [Set.setOf_forall] <;> apply isClosed_iInter <;>
    intro i <;> rw [Set.setOf_or] <;> apply IsClosed.union <;> apply isClosed_eq <;> fun_prop

def HubAt (p : ℝ) := ∃ u : Trio,Best u p ∧ HasHub u

theorem range_closed : IsClosed {p : ℝ | p∈Set.Icc (1/20000000) (19/50) ∧ HubAt p} := by
  let K:=Set.Icc ((1:ℝ)/20000000) (19/50) ×ˢ box 3
  let E : Set (ℝ × Trio) := {w | ∀ v∈box 3,energy w.2 w.1≤energy v w.1}
  have f : IsClosed E := by
    unfold E
    simp only [Set.setOf_forall]
    apply isClosed_iInter;intro v
    apply isClosed_iInter;intro _
    exact isClosed_le (cont_energy continuous_snd continuous_fst)
      (cont_energy continuous_const continuous_fst)
  have h : IsCompact K:=isCompact_Icc.prod (compact_box 3)
  have c:=((h.inter_right f).inter_right (hub_closed.preimage continuous_snd)).image
    (continuous_fst (X:=ℝ) (Y:=Trio))
  have d : {p : ℝ | p∈Set.Icc (1/20000000) (19/50) ∧ HubAt p} =
      Prod.fst '' ((K ∩ E) ∩ Prod.snd ⁻¹' {u : Trio | HasHub u}) := by
    ext p
    constructor
    · rintro ⟨i,u,⟨o,z⟩,g⟩
      exact ⟨(p,u),⟨⟨⟨i,o⟩,z⟩,g⟩,rfl⟩
    · rintro ⟨⟨q,u⟩,⟨⟨⟨i,o⟩,z⟩,g⟩,rfl⟩
      exact ⟨i,u,⟨o,z⟩,g⟩
  rw [d];exact c.isClosed

theorem last_hub : ∃ p : ℝ, 1/20000000≤p ∧ p<19/50 ∧ HubAt p ∧
    ∀ q : ℝ, p<q → q<1 → ¬HubAt q := by
  have c : IsCompact {p : ℝ | p∈Set.Icc (1/20000000) (19/50) ∧ HubAt p} :=
    isCompact_Icc.of_isClosed_subset range_closed fun _ h=>h.1
  obtain ⟨u,o⟩:=best_exists 3 (1/20000000)
  have b : HubAt (1/20000000):=⟨u,o,common_has (stable ⟨by norm_num,le_rfl⟩ o)⟩
  obtain ⟨p,⟨i,h⟩,s⟩:=c.exists_isMaxOn ⟨1/20000000,⟨le_rfl,by norm_num⟩,b⟩
    (continuous_id (X:=ℝ)).continuousOn
  have w : ∀ q : ℝ, HubAt q → q<1 → q<19/50 := by
    rintro q ⟨v,e,g⟩ t
    exact lt_of_not_ge fun a=>no_hub a t e g
  refine ⟨p,i.1,w p h (by linarith [i.2]),h,?_⟩
  intro q f g d
  exact not_le.mpr f (s (show q∈{p : ℝ | p∈Set.Icc (1/20000000) (19/50) ∧ HubAt p}
    from ⟨⟨i.1.trans f.le,(w q d g).le⟩,d⟩))
#print axioms range_closed
#print axioms last_hub
end
end LimitPath
