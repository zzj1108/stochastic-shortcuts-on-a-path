import Std
namespace Study381

def Near (A : Nat → Nat → Prop) (v y : Nat) := v = y ∨ A v y

-- At most one point of an open neighborhood is in a different closed one.
structure Moore (A : Nat → Nat → Prop) : Prop where
  symm : ∀ {i j}, A i j → A j i
  loop : ∀ i, ¬ A i i
  unique : ∀ {u v y z}, u ≠ v → A u y → A u z → Near A v y → Near A v z → y=z
  route : ∀ {i j}, i ≠ j → ∃ v, A i v ∧ Near A v j

theorem packing {L M : List Nat} {P : Nat → Nat → Prop} (nd : L.Nodup)
    (hit : ∀ x ∈ L, ∃ y ∈ M, P x y)
    (one : ∀ y ∈ M, ∀ x ∈ L, ∀ z ∈ L, P x y → P z y → x=z) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    obtain ⟨y,h,k⟩ := hit x (by simp)
    have step : L.length ≤ (M.erase y).length := by
      apply ih b
      · intro z hz
        obtain ⟨v,hv,p⟩ := hit z (by simp [hz])
        have ne : v ≠ y := by
          intro eq
          subst v
          exact a ((one y h x (by simp) z (by simp [hz]) k p).symm ▸ hz)
        exact ⟨v,(List.mem_erase_of_ne ne).mpr hv,p⟩
      · intro v hv z hz t ht
        exact one v (List.erase_subset hv) z (by simp [hz]) t (by simp [ht])
    rw [List.length_erase_of_mem h] at step
    have pos := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

theorem boundary {A B : Nat → Nat → Prop} (g : Moore A) (f : Moore B)
    {x u : Nat} (lost : A x u) (gone : ¬ B x u)
    {C D : List Nat} (distinct : C.Nodup)
    (keep : ∀ y ∈ C, A u y ∧ ∀ t, A t y ↔ B t y)
    (gain : ∀ v, v ∈ D ↔ B x v ∧ ¬ A x v) :
    C.length ≤ D.length := by
  apply packing (P := fun y v => Near A v y) distinct
  · intro y hy
    obtain ⟨ay,fix⟩ := keep y hy
    have n : x ≠ y := by
      intro e
      subst y
      exact gone (f.symm ((fix u).mp ay))
    obtain ⟨v,bv,p⟩ := f.route n
    have near : Near A v y := Or.imp_right (fix v).mpr p
    refine ⟨v,(gain v).mpr ⟨bv,?_⟩,near⟩
    intro av
    have diff : u ≠ v := fun e => gone (e.symm ▸ bv)
    exact n (g.unique diff (g.symm lost) ay (Or.inr (g.symm av)) near)
  · intro v hv y hy z hz p q
    have bv := ((gain v).mp hv).1
    exact g.unique (u := u) (v := v) (fun e => gone (e.symm ▸ bv)) (keep y hy).1 (keep z hz).1 p q

theorem budgets (k ext internal : Nat) (h : ext ≤ k)
    (degree : ext+internal=57) : 57 ≤ internal+k ∧ (k≤1 → 56≤internal) := by
  omega

-- audit
#print axioms packing
#print axioms boundary
#print axioms budgets
end Study381
