import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Capacity

-- Lists of ceilings and actual usages. Every feasible allocation
-- has an entry in the recursive set of attainable states.
def limit (h a p : Nat) : Nat :=
  let b := 7*(7-a)+(h-7)
  min p (49+h-(64*b+6+b)/(7+b))

theorem charge : ∀ h : Fin 9, h.val≥7 → ∀ a : Fin 7, a.val≥1 →
    ∀ r : Fin 22, 64*(7*(7-a.val)+(h.val-7)) ≤
      (49+h.val-r.val)*(7+7*(7-a.val)+(h.val-7)) →
    ∀ p : Nat, r.val≤p → r.val≤limit h.val a.val p := by
  intro h hh a ha r hd p hp
  unfold limit
  refine Nat.le_min.mpr ⟨hp,?_⟩
  have q : ∀ i : Fin 9, i.val≥7 → ∀ j : Fin 7, j.val≥1 →
      ∀ k : Fin 22, 64*(7*(7-j.val)+(i.val-7)) ≤
        (49+i.val-k.val)*(7+7*(7-j.val)+(i.val-7)) →
        k.val ≤ 49+i.val-(64*(7*(7-j.val)+(i.val-7))+6+
          (7*(7-j.val)+(i.val-7)))/(7+(7*(7-j.val)+(i.val-7))) := by decide +kernel
  exact q h hh a ha r hd

def states (h : Nat) : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | p::ps => (states h ps).flatMap fun z =>
    (List.range 7).filterMap fun a =>
      if 1≤a ∧ z.1+a≤49 ∧ 0<limit h a p then some (z.1+a,z.2+limit h a p) else none

inductive Realized (h : Nat) : List Nat → Nat → Nat → Prop where
 | empty : Realized h [] 0 0
 | add {ps p u s a r} : Realized h ps u s → 1≤a → a≤6 → u+a≤49 →
     0<r → r≤limit h a p → Realized h (p::ps) (u+a) (s+r)

theorem domination {h ps u s} (e : Realized h ps u s) :
    ∃ w, (u,w) ∈ states h ps ∧ s≤w := by
  induction e with
  | empty => exact ⟨0,by simp [states],by decide⟩
  | @add ps p u s a r _ ha hb hu hr hp ih =>
    obtain ⟨w,hw,hs⟩ := ih
    refine ⟨w+limit h a p,?_,by omega⟩
    rw [states]
    apply List.mem_flatMap.mpr
    refine ⟨(u,w),hw,?_⟩
    apply List.mem_filterMap.mpr
    have hl : 0<limit h a p := by omega
    exact ⟨a,List.mem_range.mpr (by omega),by simp [ha,hu,hl]⟩

theorem bound {h ps u s} (e : Realized h ps u s) (N m A : Nat)
    (need : N≤s+m) (multi : m+u≤49)
    (test : ∀ z ∈ states h ps, z.2+49-z.1≤A) : N≤A := by
  obtain ⟨w,hw,hs⟩ := domination e
  have := test (u,w) hw
  simp only at this
  omega

theorem arc (d M r : Nat) (many : 1+M≤r) (low : d≤38)
    (s : 36+(r-1)*(r-2)/2≤d) :
    M≤2 ∧ (M≥2 → 38≤d ∨ d=37) := by
  by_cases u : r≥4
  · have := Nat.mul_le_mul (show 3≤r-1 by omega) (show 2≤r-2 by omega)
    omega
  have : r=1 ∨ r=2 ∨ r=3 := by omega
  rcases this with rfl|rfl|rfl <;> omega

theorem fallback (L d e c : Nat) (l : L≤225)
    (data : (d=7 ∧ e≥24 ∧ c=38) ∨ (d=8 ∧ e≥26 ∧ c=39))
    (b : 7*c+e≤L+7*d) : False := by omega
theorem plane (L d : Nat) (hi : L≤226) (pos : 248≤L+7*d) : d≥4 := by omega
theorem total (L : Nat) (hi : L≤226) (p : 57*32≤8*L) : False := by omega
theorem endgame (P L : Nat) (n : P+L=400) (old : P=400 ∨ P≤181)
    (step : 219≤L → L≤225 → False) : P=400 ∨ P≤174 := by
  by_cases h : 219≤L ∧ L≤225
  · exact (step h.1 h.2).elim
  omega
#print axioms charge
#print axioms domination
#print axioms bound
#print axioms arc
#print axioms fallback
#print axioms total
#print axioms endgame
end Capacity
