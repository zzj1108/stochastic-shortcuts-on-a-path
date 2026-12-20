import Std
set_option autoImplicit false
namespace Axis
variable {α β : Type}
theorem smallPoint (L : Nat) (xs : List Nat) (count : xs.length=7)
    (sum : xs.sum=L+35) (lt : L<231) : ∃ y ∈ xs, y≤37 := by
  suffices h : ∀ l : List Nat, (∀ y ∈ l, 38≤y) → 38*l.length≤l.sum by
    apply Classical.byContradiction
    intro neg
    have u := h xs (by
      intro y hy
      have v : ¬y≤37 := fun t => neg ⟨y,hy,t⟩
      omega)
    omega
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    have u := h a (by simp)
    have v := ih (by intro x hx;exact h x (by simp [hx]))
    simp [Nat.mul_add];omega

-- Pencils at the selected directions contain 8r incidences. The sum of
-- squared multiplicities counts ordered distinct pairs plus incidences.
theorem tooMany (e : Nat) (lo : e≤37)
    (moment : 112*112≤e*(112+14*13)) : False := by omega

theorem offPlanes (e n : Nat) (lt : e≤37) (count : n+e+1=57) : 8<n := by omega
theorem onePerColumn (a b : Nat) (grid : a+b=7)
    (mix : 0<a) (bare : 7*a<14) : a=1 ∧ b=6 := by omega

-- At most one entry on the opposite row can belong to the distinguished set.
theorem atMostOne (A : List α) (mark : α → Prop) [DecidablePred mark]
    (col : α → β) (b : β)
    (same : ∀ x ∈ A, mark x → col x=b)
    (clash : ∀ x ∈ A, ∀ y ∈ A, mark x → mark y → col x=col y → x=y)
    (nd : A.Nodup) : (A.filter (fun x => decide (mark x))).length ≤ 1 := by
  let l := A.filter (fun x => decide (mark x))
  have p : ∀ x ∈ l, ∀ y ∈ l, x=y := by
    intro x hx y hy
    obtain ⟨a,c⟩ := List.mem_filter.mp hx
    obtain ⟨d,e⟩ := List.mem_filter.mp hy
    have i := of_decide_eq_true c
    have j := of_decide_eq_true e
    exact clash x a y d i j ((same x a i).trans (same y d j).symm)
  have n : l.Nodup := nd.sublist (List.filter_sublist)
  change l.length ≤ 1
  generalize l = xs at p n ⊢
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h := p x (by simp) y (by simp)
      subst y
      simp at n

theorem cross (xs : List α) (row : α → β)
    (distinct : ∀ x ∈ xs, ∀ y ∈ xs, row x=row y → x=y)
    (nd : xs.Nodup) (many : 6≤xs.length)
    (common : ∃ i, ∀ x ∈ xs, row x=i) : False := by
  obtain ⟨i,h⟩ := common
  cases xs with
  | nil => simp at many
  | cons x xs =>
    cases xs with
    | nil => simp at many
    | cons y ys =>
      have a := distinct x (by simp) y (by simp)
        ((h x (by simp)).trans (h y (by simp)).symm)
      subst y
      simp at nd

theorem witness (k n : Nat) (s : 57=50+7*k+n) (lo : 1≤n) (anchor : n≤6) :
    False := by omega
#print axioms smallPoint
#print axioms tooMany
#print axioms offPlanes
#print axioms onePerColumn
#print axioms atMostOne
#print axioms cross
#print axioms witness
end Axis
