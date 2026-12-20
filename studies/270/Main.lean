import Std
set_option autoImplicit false
namespace Projection
theorem bare (m u : Nat) (positive : 1≤m) (seven : u≥7*m)
    (cap : 64*u ≤ 38*(7+u)) : m=1 := by omega

theorem multiplicity (a b : Nat) (residual : a+b=7)
    (positive : b>0) (u : Nat) (bareLines : 6*b ≤ u)
    (cap : 64*u ≤ 38*(7+u)) : a=6 ∧ b=1 := by omega

-- Two ordinary points cannot have distinct pencil indices on a line through the centre.
structure Row where
  ordinary : Nat
  exceptional : Nat
  onPencil : Prop
  meetsAxis : Prop
  size : 7=ordinary+exceptional
  few : exceptional≤1
  distinct : onPencil → ordinary≤1
  hit : ¬onPencil → meetsAxis
  avoids : ¬meetsAxis

theorem impossible (r : Row) : False := by
  have p := r.size
  have q := r.few
  apply r.avoids
  apply r.hit
  intro h
  have := r.distinct h
  omega

-- An auxiliary label can be chosen at most once along a ray.
theorem singleUse {α β : Type} (xs : List α) (labels : List β)
    (f : α → β) (uniq : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y)
    (sub : ∀ x ∈ xs, f x ∈ labels) : xs.length ≤ labels.length := by
  have h : (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp uniq
      apply List.nodup_cons.mpr
      constructor
      · intro a
        obtain ⟨y,h,e⟩ := List.mem_map.mp a
        have := inj y (by simp [h]) x (by simp) e
        exact u (this ▸ h)
      · exact ih v (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))
          (fun a ha => sub a (by simp [ha]))
  have c : xs.map f ⊆ labels := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact sub x hx
  have bound (vs : List β) (N : vs.Nodup) (w : List β) (H : vs ⊆ w) :
      vs.length ≤ w.length := by
    classical
    induction vs generalizing w with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp N
      have z : x ∈ w := H (by simp)
      have a := ih v (w.erase x) (by
        intro b hb
        apply (List.mem_erase_of_ne (show b ≠ x from fun e => u (e ▸ hb))).mpr
        exact H (by simp [hb]))
      rw [List.length_erase_of_mem z] at a
      have p := List.length_pos_of_mem z
      simp only [List.length_cons]
      omega
  simpa using bound _ h _ c
#print axioms bare
#print axioms multiplicity
#print axioms impossible
#print axioms singleUse
end Projection
