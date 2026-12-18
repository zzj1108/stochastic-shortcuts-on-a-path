import BranchesMain
import Trace58

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

/-- A partition of the active vertices into independent 56-sets,
each refined into b blocks of the same size d. Inactive rows are empty. -/
structure Split (G : Net V) (b : ℕ) where
  d : ℕ
  B : V → Finset V
  C : V → Finset V
  sub : ∀ x, C x ⊆ B x
  B_eq : ∀ {x y}, y ∈ B x → B y = B x
  C_eq : ∀ {x y}, y ∈ C x → C y = C x
  B_self : ∀ {x}, (B x).Nonempty → x ∈ B x
  C_self : ∀ {x}, x ∈ B x → x ∈ C x
  B_card : ∀ {x}, x ∈ B x → (B x).card = 56
  C_card : ∀ {x}, x ∈ B x → (C x).card = d
  sized : b*d = 56
  lo : 2 ≤ b
  hi : b < 56
  count : (univ.filter (fun x => x ∈ B x)).card = 3192
  free : ∀ x, Disjoint (B x) (G.N x)

namespace Split
variable {G : Net V} {b : ℕ} (s : Split G b) {x y z : V}

/-- A scaled projection onto vectors constant on blocks
and summing to zero on each branch. -/
def P : Matrix V V ℚ := Matrix.of fun x y =>
  (if y ∈ s.C x then (b:ℚ) else 0) - (if y ∈ s.B x then 1 else 0)

theorem entry (x y : V) : s.P x y =
    (if y ∈ s.C x then (b:ℚ) else 0) - (if y ∈ s.B x then 1 else 0) := rfl

theorem B_symm (x y : V) : y ∈ s.B x ↔ x ∈ s.B y := by
  constructor
  · intro t; rw [s.B_eq t]; exact s.B_self ⟨y,t⟩
  · intro t; rw [s.B_eq t]; exact s.B_self ⟨x,t⟩

theorem C_symm (x y : V) : y ∈ s.C x ↔ x ∈ s.C y := by
  constructor
  · intro t; rw [s.C_eq t]; exact s.C_self (s.B_self ⟨y,s.sub x t⟩)
  · intro t; rw [s.C_eq t]; exact s.C_self (s.B_self ⟨x,s.sub y t⟩)

theorem symm (x y : V) : s.P x y = s.P y x := by
  simp only [s.entry,s.B_symm x y,s.C_symm x y]

theorem zero_of_notMem (t : y ∉ s.B x) : s.P x y = 0 := by
  have q : y ∉ s.C x := fun p => t (s.sub _ p)
  simp [s.entry,t,q]

theorem inactive (t : x ∉ s.B x) (y : V) : s.P x y = 0 :=
  s.zero_of_notMem (fun p => t (s.B_self ⟨y,p⟩))

theorem sum_row (x : V) : ∑ y, s.P x y = 0 := by
  by_cases h : x ∈ s.B x
  · simp only [s.entry,sum_sub_distrib]
    rw [←sum_filter,←sum_filter]
    simp [s.C_card h,s.B_card h]
    have j : (b:ℚ)*s.d = 56 := by exact_mod_cast s.sized
    linarith
  · simp [s.inactive h]

theorem sum_col (y : V) : ∑ x, s.P x y = 0 := by
  simp_rw [fun x => s.symm x y]
  exact s.sum_row y

theorem ones_mul : (Matrix.of fun _ _ : V => (1:ℚ)) * s.P = 0 := by
  ext x y
  simp [Matrix.mul_apply,s.sum_col]

theorem same_block (hxz : z ∈ s.C x) (y : V) : s.P z y = s.P x y := by
  rw [s.entry,s.entry,s.C_eq hxz,s.B_eq (s.sub _ hxz)]

theorem sum_branch (x y : V) : ∑ z ∈ s.B x, s.P z y = 0 := by
  by_cases h : y ∈ s.B x
  · rw [←s.sum_col y]
    apply sum_subset (subset_univ _)
    intro z _ n
    rw [s.symm]
    exact s.zero_of_notMem (by rw [s.B_eq h]; exact n)
  apply sum_eq_zero
  intro z t
  exact s.zero_of_notMem (by rw [s.B_eq t]; exact h)

theorem square : s.P * s.P = (56:ℚ) • s.P := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases a : x ∈ s.B x
  · have part (z : V) : s.P x z * s.P z y =
        (if z ∈ s.C x then (b:ℚ)*s.P x y else 0) -
        (if z ∈ s.B x then s.P z y else 0) := by
      rw [s.entry x z,sub_mul,ite_mul,ite_mul,one_mul,zero_mul]
      by_cases t : z ∈ s.C x
      · rw [s.same_block t]
      · rw [if_neg t,if_neg t]
    simp_rw [part]
    rw [sum_sub_distrib,←sum_filter,←sum_filter]
    simp [s.C_card a,s.sum_branch]
    have j : (b:ℚ)*s.d = 56 := by exact_mod_cast s.sized
    rw [←mul_assoc,mul_comm _ (b:ℚ),j]
  · simp [s.inactive a]

theorem trace_P : s.P.trace = 3192*((b:ℚ)-1) := by
  have diag (x : V) : s.P x x = if x ∈ s.B x then (b:ℚ)-1 else 0 := by
    by_cases t : x ∈ s.B x
    · simp [s.entry,t,s.C_self t]
    · simp [s.inactive t,t]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,diag]
  rw [←sum_filter,sum_const,s.count]
  simp

theorem trace_support (A : Matrix V V ℚ)
    (support : ∀ x y, y ∉ G.N x → A x y = 0) : (A * s.P).trace = 0 := by
  rw [Matrix.trace]
  apply sum_eq_zero
  intro x _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_eq_zero
  intro y _
  by_cases t : y ∈ G.N x
  · have n : y ∉ s.B x := fun p => disjoint_left.mp (s.free x) p t
    rw [s.symm y x,s.zero_of_notMem n,mul_zero]
  · rw [support x y t,zero_mul]

include s in
theorem residue : b % 5 ≠ 1 := by
  have f : ∀ i : Fin 56, 2 ≤ i.val → 56 % i.val = 0 → i.val % 5 ≠ 1 := by decide
  exact f ⟨b,s.hi⟩ s.lo (Nat.mod_eq_zero_of_dvd ⟨s.d,s.sized.symm⟩)

theorem obstruction (A : Matrix V V ℚ) (support : ∀ x y, y ∉ G.N x → A x y = 0)
    (test : s.P * s.P = (56:ℚ) • s.P →
      (Matrix.of fun _ _ : V => (1:ℚ)) * s.P = 0 → A * s.P = s.P * A →
      ∃ n : ℕ, (A*s.P).trace + 8*s.P.trace = 840*(n:ℚ)) :
    A * s.P ≠ s.P * A := by
  intro e
  obtain ⟨n,t⟩ := test s.square s.ones_mul e
  rw [s.trace_support A support,s.trace_P] at t
  have v : 152*b = 5*n + 152 := by
    have u : 152*(b:ℚ) = 5*(n:ℚ)+152 := by linarith
    exact_mod_cast u
  exact s.residue (by omega)

#print axioms symm
#print axioms sum_row
#print axioms sum_col
#print axioms ones_mul
#print axioms square
#print axioms trace_P
#print axioms trace_support
#print axioms residue
#print axioms obstruction
end Split
end Shortcuts.Horizon

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k b : ℕ} {r a c x y u v : V}

/-- The second-layer branch containing x. Empty for the root and its neighbors. -/
def fiber (G : Net V) (r x : V) : Finset V :=
  ((G.N r).filter (fun a => x ∈ branch G r a)).biUnion (branch G r)

theorem mem_fiber : y ∈ fiber G r x ↔
    ∃ a ∈ G.N r, x ∈ branch G r a ∧ y ∈ branch G r a := by
  simp only [fiber,mem_biUnion,mem_filter,and_assoc]

theorem Moore.fiber_eq (h : Moore G k) (ha : a ∈ G.N r) (hx : x ∈ branch G r a) :
    fiber G r x = branch G r a := by
  ext y
  rw [mem_fiber]
  constructor
  · rintro ⟨c,hc,t,p⟩
    rw [h.parent_eq ha hc hx t]
    exact p
  · exact fun p => ⟨a,ha,hx,p⟩

theorem Moore.in_fiber (h : Moore G k) (r x : V) :
    x ∈ fiber G r x ↔ x ≠ r ∧ x ∉ G.N r := by
  constructor
  · intro p
    obtain ⟨_,ha,hx,_⟩ := mem_fiber.mp p
    exact h.outside ha hx
  · intro p
    obtain ⟨a,⟨ha,hx⟩,_⟩ := (h.branch_partition r x).mp p
    exact mem_fiber.mpr ⟨a,ha,hx,hx⟩

theorem Moore.active_count [Fintype V] (h : Moore G 57) (r : V) :
    (univ.filter (fun x => x ∈ fiber G r x)).card = 3192 := by
  have eq : univ.filter (fun x => x ∈ fiber G r x) = univ \ insert r (G.N r) := by
    ext x
    simp [h.in_fiber]
  rw [eq,card_sdiff (subset_univ _),card_univ,h.order_from_root r,
      card_insert_of_not_mem (G.loop r),h.deg]
  decide

/-- The input consists only of a uniform refinement of the actual root branches. -/
structure Refinement (G : Net V) (r : V) (b : ℕ) where
  d : ℕ
  C : V → Finset V
  sub : ∀ x, C x ⊆ fiber G r x
  C_eq : ∀ {x y}, y ∈ C x → C y = C x
  C_self : ∀ {x}, x ∈ fiber G r x → x ∈ C x
  C_card : ∀ {x}, x ∈ fiber G r x → (C x).card = d
  sized : b*d = 56
  lo : 2 ≤ b
  hi : b < 56

namespace Split
variable [Fintype V] (s : Split G b)

def Rooted (r : V) := ∀ x, s.B x = fiber G r x

def of_root (h : Moore G 57) (T : Refinement G r b) : Split G b where
  d := T.d
  B := fiber G r
  C := T.C
  sub := T.sub
  B_eq := by
    intro x y p
    obtain ⟨a,ha,hx,hy⟩ := mem_fiber.mp p
    rw [h.fiber_eq ha hx,h.fiber_eq ha hy]
  C_eq := T.C_eq
  B_self := by
    rintro x ⟨y,p⟩
    obtain ⟨a,ha,hx,_⟩ := mem_fiber.mp p
    exact mem_fiber.mpr ⟨a,ha,hx,hx⟩
  C_self := T.C_self
  B_card := by
    intro x t
    obtain ⟨a,ha,hx,_⟩ := mem_fiber.mp t
    rw [h.fiber_eq ha hx,h.branch_card ha]
  C_card := T.C_card
  sized := T.sized
  lo := T.lo
  hi := T.hi
  count := h.active_count r
  free := by
    intro x
    apply disjoint_left.mpr
    intro y p t
    obtain ⟨a,_,hx,hy⟩ := mem_fiber.mp p
    exact h.branch_free hx hy t

theorem rooted_of_root (h : Moore G 57) (T : Refinement G r b) :
    (of_root h T).Rooted r := fun _ => rfl

/-- Every cross-branch matching respects the equivalence relation on leaves. -/
def Preserves : Prop :=
  ∀ ⦃x y u v⦄, y ∈ G.N x → v ∈ G.N u → u ∈ s.B x → v ∈ s.B y →
    (u ∈ s.C x ↔ v ∈ s.C y)

def rowAction (x y : V) := ∑ z ∈ G.N x, s.P z y

theorem row_inactive_right (x : V) (p : y ∉ s.B y) : s.rowAction x y = 0 := by
  apply sum_eq_zero
  intro z _
  exact (s.symm z y).trans (s.inactive p z)

/-- Outside the root's second layer, the row sum either misses the
whole target branch or sums a whole zero-sum column. -/
theorem row_inactive_left (h : Moore G 57) (rt : s.Rooted r)
    (p : x ∉ s.B x) (y : V) : s.rowAction x y = 0 := by
  by_cases a : ∃ z ∈ G.N x, z ∈ s.B y
  · obtain ⟨z,hz,zB⟩ := a
    rw [rt y] at zB
    obtain ⟨i,hi,hy,t⟩ := mem_fiber.mp zB
    have ne : x ≠ r := fun e => (h.outside hi t).2 (e ▸ hz)
    have n : x ∈ G.N r := by
      by_contra j
      rw [rt x] at p
      exact p ((h.in_fiber r x).mpr ⟨ne,j⟩)
    have eq := h.parent_eq n hi (mem_erase.mpr ⟨(h.outside hi t).1,hz⟩) t
    have sub : s.B y ⊆ G.N x := by
      rw [rt y,h.fiber_eq hi hy,eq]
      exact erase_subset _ _
    unfold rowAction
    rw [←s.sum_branch y y]
    symm
    apply sum_subset sub
    intro w _ j
    exact (s.symm w y).trans (s.zero_of_notMem j)
  apply sum_eq_zero
  intro z hz
  exact (s.symm z y).trans (s.zero_of_notMem (fun p => a ⟨z,hz,p⟩))

theorem row_same (p : y ∈ s.B x) : s.rowAction x y = 0 := by
  apply sum_eq_zero
  intro z hz
  rw [s.symm z y]
  apply s.zero_of_notMem
  rw [s.B_eq p]
  exact fun j => disjoint_left.mp (s.free x) j hz

/-- For the two different branches, a row sum evaluates on one matched leaf. -/
theorem row_mate (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hx : x ∈ branch G r a) (hy : y ∈ branch G r c)
    (hv : v ∈ branch G r c) (ev : v ∈ G.N x) :
    s.rowAction x y = s.P v y := by
  unfold rowAction
  apply sum_eq_single_of_mem v ev
  intro w ew ne
  rw [s.symm w y]
  apply s.zero_of_notMem
  rw [rt y,h.fiber_eq hc hy]
  exact fun j => ne ((h.mate ha hc ac hx).unique ⟨j,ew⟩ ⟨hv,ev⟩)

theorem action_symm (h : Moore G 57) (rt : s.Rooted r) (t : s.Preserves) (x y : V) :
    s.rowAction x y = s.rowAction y x := by
  by_cases px : x ∈ s.B x
  case neg => rw [s.row_inactive_left h rt px,s.row_inactive_right _ px]
  by_cases py : y ∈ s.B y
  case neg => rw [s.row_inactive_left h rt py,s.row_inactive_right _ py]
  rw [rt x] at px
  rw [rt y] at py
  obtain ⟨a,ha,hx,_⟩ := mem_fiber.mp px
  obtain ⟨c,hc,hy,_⟩ := mem_fiber.mp py
  by_cases ac : a = c
  · subst c
    have q : y ∈ s.B x := by rw [rt x,h.fiber_eq ha hx]; exact hy
    rw [s.row_same q,s.row_same ((s.B_symm x y).mp q)]
  obtain ⟨v,⟨hv,ev⟩,_⟩ := h.mate ha hc ac hx
  obtain ⟨u,⟨hu,eu⟩,_⟩ := h.mate hc ha (Ne.symm ac) hy
  have p : u ∈ s.B x := by rw [rt x,h.fiber_eq ha hx]; exact hu
  have q : y ∈ s.B v := by rw [rt v,h.fiber_eq hc hv]; exact hy
  have test := t ev (G.sym eu) p q
  rw [s.row_mate h rt ha hc ac hx hy hv ev,
    s.row_mate h rt hc ha (Ne.symm ac) hy hx hu eu,s.symm u x]
  simp only [s.entry,p,q,test]

#print axioms Moore.in_fiber
#print axioms Moore.active_count
#print axioms rooted_of_root
#print axioms row_inactive_left
#print axioms row_mate
#print axioms action_symm
end Split
end Shortcuts.Horizon

namespace Shortcuts.Horizon.Split
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r x y : V}

theorem trace_AP : (G.adjQ * s.P).trace = 0 :=
  s.trace_support G.adjQ (by intro x y n; simp [Net.adjQ,n])

theorem no_commute (h : Moore G 57) : G.adjQ * s.P ≠ s.P * G.adjQ :=
  s.obstruction G.adjQ (by intro x y n; simp [Net.adjQ,n]) (h.trace_test s.P)

theorem transpose_P : s.P.transpose = s.P := by
  ext x y
  exact s.symm y x

theorem AP_transpose : (G.adjQ * s.P).transpose = s.P * G.adjQ := by
  rw [Matrix.transpose_mul,s.transpose_P,G.adj_symm]

theorem PA_entry (x y : V) : (s.P * G.adjQ) x y = (G.adjQ * s.P) y x := by
  rw [←s.AP_transpose,Matrix.transpose_apply]

theorem boundary (h : Moore G 57) (rt : s.Rooted r) (p : x ∉ s.B x ∨ y ∉ s.B y) :
    (G.adjQ * s.P) x y = 0 := by
  rw [G.mul_row]
  rcases p with q|q
  · exact s.row_inactive_left h rt q y
  · exact s.row_inactive_right x q

theorem same_zero (p : y ∈ s.B x) : (G.adjQ * s.P) x y = 0 := by
  rw [G.mul_row]
  exact s.row_same p

theorem commutes (h : Moore G 57) (rt : s.Rooted r) (t : s.Preserves) :
    G.adjQ * s.P = s.P * G.adjQ := by
  ext x y
  rw [s.PA_entry,G.mul_row,G.mul_row]
  exact s.action_symm h rt t x y

theorem no_preserve (h : Moore G 57) (rt : s.Rooted r) : ¬s.Preserves :=
  fun t => s.no_commute h (s.commutes h rt t)

/-- Every proper equal-sized refinement of the root branches is broken
by at least one of their perfect matchings. -/
theorem rooted_obstruction (h : Moore G 57) (T : Refinement G r b) :
    ∃ x y u v, y ∈ G.N x ∧ v ∈ G.N u ∧ u ∈ fiber G r x ∧ v ∈ fiber G r y ∧
      ¬ (u ∈ T.C x ↔ v ∈ T.C y) := by
  by_contra! f
  exact (of_root h T).no_preserve h (rooted_of_root h T) (fun {_ _ _ _} => f _ _ _ _)

#print axioms trace_AP
#print axioms no_commute
#print axioms AP_transpose
#print axioms boundary
#print axioms same_zero
#print axioms commutes
#print axioms no_preserve
#print axioms rooted_obstruction
end Shortcuts.Horizon.Split
