import Std

namespace Study351
inductive Coset | a | b | c | d deriving DecidableEq

variable {α β : Type}
def part (color : α → Coset) (k : Coset) (s : List α) :=
  s.filter (fun x => decide (color x = k))

theorem fourParts (color : α → Coset) (s : List α) :
    (part color .a s).length + (part color .b s).length +
    (part color .c s).length + (part color .d s).length = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    unfold part at *
    cases h : color x <;> simp [h] <;> omega

def Sep (act : α → β → β) (g h : α) := ∀ x, act g x ≠ act h x
def Sharp (act : α → β → β) (s : List α) :=
  s.length = 56 ∧ s.Pairwise (Sep act) ∧ ∀ x y, ∃ g ∈ s, act g x = y

theorem witness14 (act : α → β → β) (color : α → Coset)
    (s : List α) (h : Sharp act s) :
    ∃ k : Coset, ∃ u : List α, u.length = 14 ∧ u.Pairwise (Sep act) ∧
      ∀ x ∈ u, x ∈ s ∧ color x = k := by
  have t := fourParts color s
  have n := h.1
  have big : ∃ k, 14 ≤ (part color k s).length := by
    apply Classical.byContradiction
    intro hn
    have small : ∀ k, (part color k s).length < 14 := by
      intro k
      exact Nat.lt_of_not_ge (fun e => hn ⟨k,e⟩)
    have := small .a
    have := small .b
    have := small .c
    have := small .d
    omega
  obtain ⟨k,hk⟩ := big
  refine ⟨k,(part color k s).take 14,?_,?_,?_⟩
  · simp [List.length_take, Nat.min_eq_left hk]
  · exact h.2.1.sublist ((List.take_sublist _ _).trans (List.filter_sublist))
  · intro x hx
    have hp : x ∈ part color k s := List.mem_of_mem_take hx
    have hq := List.mem_filter.mp hp
    exact ⟨hq.1, of_decide_eq_true hq.2⟩

-- A cover refutation may stop at an uncovered cell with no choices.
-- It may also branch at any uncovered cell, provided every option is refuted.
def Covers (hit : α → β → Prop) (full : α → Prop) (b : β) :=
  ∃ x, full x ∧ hit x b
def Ext (hit : α → β → Prop) (taken live full : α → Prop) :=
  (∀ x, taken x → full x) ∧ (∀ x, full x → ¬taken x → live x) ∧
  (∀ b, Covers hit full b) ∧
  (∀ x y b, full x → full y → hit x b → hit y b → x = y)
def add (taken : α → Prop) (x : α) := fun y => taken y ∨ y = x
def keep (hit : α → β → Prop) (live : α → Prop) (x : α) :=
  fun y => live y ∧ ∀ b, hit y b → ¬hit x b

inductive Refuted (hit : α → β → Prop) : (α → Prop) → (α → Prop) → Prop
  | branch (taken live : α → Prop) (b : β)
    (free : ¬Covers hit taken b)
    (kids : ∀ x, live x → hit x b → Refuted hit (add taken x) (keep hit live x)) :
    Refuted hit taken live

theorem sound (hit : α → β → Prop) (taken live full : α → Prop)
    (r : Refuted hit taken live) : ¬Ext hit taken live full := by
  induction r with
  | branch a l b free _ ih =>
    rintro ⟨sub,inside,fill,unique⟩
    obtain ⟨x,fx,hx⟩ := fill b
    have lx := inside x fx (fun ax => free ⟨x,ax,hx⟩)
    refine ih x lx hx ⟨?_,?_,fill,unique⟩
    · intro y h
      rcases h with hy|rfl
      · exact sub y hy
      · exact fx
    · intro y fy hy
      refine ⟨inside y fy (fun ay => hy (Or.inl ay)),?_⟩
      intro c yc xc
      exact hy (Or.inr (unique y x c fy fx yc xc))

theorem capacity (full taken remaining : List α) (size : full.length=56)
    (split : taken.length + remaining.length = full.length)
    (live : List α) (nd : remaining.Nodup) (sub : remaining ⊆ live) :
    56 ≤ taken.length + live.length := by
  have aux : ∀ u v : List α, u.Nodup → u ⊆ v → u.length ≤ v.length := by
    classical
    intro u
    induction u with
    | nil => simp
    | cons x xs ih =>
      intro v h hv
      have hx : x ∈ v := hv (by simp)
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
      have hs : xs ⊆ v.erase x := by
        intro y hy
        have ne : y ≠ x := by intro e; subst y; contradiction
        exact (List.mem_erase_of_ne ne).mpr (hv (by simp [hy]))
      have a := ih _ hd hs
      have b := List.length_erase_of_mem hx
      have c := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega
  have := aux _ _ nd sub
  omega

theorem priorityCut (score : α → Nat) (w : α) (triples : α → Prop)
    (first : ∀ v, triples v → score w ≤ score v)
    (v : α) (low : score v < score w) : ¬triples v := by
  intro hv
  exact Nat.not_lt.mpr (first v hv) low

-- The finite non-completion premise is supplied outside Lean.
def NoCompletion (act : α → β → β) (color : α → Coset) :=
  ∀ (k : Coset) (u : List α), u.length = 14 → u.Pairwise (Sep act) →
  (∀ x ∈ u, color x = k) → ∀ s : List α, u ⊆ s → ¬Sharp act s

theorem noSharp (act : α → β → β) (color : α → Coset)
    (checked : NoCompletion act color) (s : List α) : ¬Sharp act s := by
  intro h
  obtain ⟨k,u,n,p,t⟩ := witness14 act color s h
  exact checked k u n p (fun x hx => (t x hx).2) s (fun x hx => (t x hx).1) h

theorem eliminate (act : α → β → β) (color : α → Coset)
    (checked : NoCompletion act color) (i : Nat)
    (catalog : i=3 ∨ i=4 ∨ i=5 ∨ i=8 ∨ i=9)
    (routes : i ≤ 5 → ∃ s, Sharp act s) : i=8 ∨ i=9 := by
  have gt : 5 < i := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨s,hs⟩ := routes le
    exact noSharp act color checked s hs
  omega

#print axioms fourParts
#print axioms witness14
#print axioms sound
#print axioms capacity
#print axioms priorityCut
#print axioms noSharp
#print axioms eliminate

-- A family indexed by 56 routes with a unique index for each ordered pair.
theorem routeFamily (act : α → β → β) (r : Fin 56 → α)
    (existsRoute : ∀ x y, ∃ i, act (r i) x = y)
    (unique : ∀ x (i j : Fin 56), act (r i) x = act (r j) x → i = j) :
    Sharp act (List.ofFn r) := by
  refine ⟨List.length_ofFn, List.pairwise_iff_getElem.mpr ?_, ?_⟩
  · intro i j hi hj lt x
    rw [List.getElem_ofFn, List.getElem_ofFn]
    intro he
    have eq := unique x _ _ he
    have := congrArg Fin.val eq
    exact (Nat.ne_of_lt lt) this
  · intro x y
    obtain ⟨i,hi⟩ := existsRoute x y
    exact ⟨r i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩

theorem noRouteFamily (act : α → β → β) (color : α → Coset)
    (checked : NoCompletion act color) (r : Fin 56 → α)
    (existsRoute : ∀ x y, ∃ i, act (r i) x = y)
    (unique : ∀ x (i j : Fin 56), act (r i) x = act (r j) x → i = j) : False :=
  noSharp act color checked _ (routeFamily act r existsRoute unique)
#print axioms routeFamily
#print axioms noRouteFamily
end Study351
