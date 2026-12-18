import FaultMain

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Shortcuts.Horizon
open Finset

/-- For each pair of different branch labels we specify mutually inverse maps.
The diagonal entries are never used. -/
structure Chart (I A : Type) where
  P : I → I → A → A
  rev : ∀ {i j}, i ≠ j → ∀ a, P j i (P i j a) = a

namespace Chart
variable {I A : Type} (c : Chart I A)

def Steps : Prop := ∀ i j, i ≠ j → ∀ a b, c.P i j a = b ∨
  ∃ t, i ≠ t ∧ j ≠ t ∧ c.P t j (c.P i t a) = b

theorem swap {i j : I} (ne : i ≠ j) {a b : A} :
    c.P i j a = b ↔ c.P j i b = a :=
  ⟨fun e => e ▸ c.rev ne a, fun e => e ▸ c.rev ne.symm b⟩

theorem perm {i j : I} (ne : i ≠ j) : Function.Bijective (c.P i j) :=
  ⟨Function.LeftInverse.injective (c.rev ne), Function.RightInverse.surjective (c.rev ne.symm)⟩

abbrev Vertex (I A : Type) := Option (I × Option A)

def link : Vertex I A → Vertex I A → Prop
  | none, some (_,none) => True
  | some (_,none), none => True
  | some (i,none), some (j,some _) => i = j
  | some (i,some _), some (j,none) => i = j
  | some (i,some a), some (j,some b) => i ≠ j ∧ c.P i j a = b
  | _, _ => False

theorem reciprocal {x y : Vertex I A} (e : c.link x y) : c.link y x := by
  rcases x with _|⟨i,_|a⟩ <;> rcases y with _|⟨j,_|b⟩ <;> simp only [link] at *
  all_goals first | trivial | exact e.symm | exact ⟨e.1.symm,(c.swap e.1).mp e.2⟩

variable [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def hood : Vertex I A → Finset (Vertex I A)
  | none => univ.image (fun i : I => some (i,none))
  | some (i,none) => insert none (univ.image (fun a : A => some (i,some a)))
  | some (i,some a) => insert (some (i,none))
      ((univ.erase i).image (fun j => some (j,some (c.P i j a))))

theorem mem_hood (x y : Vertex I A) : y ∈ c.hood x ↔ c.link x y := by
  rcases x with _|⟨i,_|a⟩ <;> rcases y with _|⟨j,_|b⟩ <;>
    simp [hood,link,eq_comm,ne_comm]

def net : Net (Vertex I A) where
  N := c.hood
  loop x := by
    rw [c.mem_hood]
    rcases x with _|⟨i,_|a⟩ <;> simp [link]
  sym := by
    intro x y p
    exact (c.mem_hood y x).mpr (c.reciprocal ((c.mem_hood x y).mp p))

theorem edge (x y : Vertex I A) : y ∈ c.net.N x ↔ c.link x y := c.mem_hood x y

theorem degree (size : Fintype.card A + 1 = Fintype.card I) (x : Vertex I A) :
    (c.net.N x).card = Fintype.card I := by
  change (c.hood x).card = _
  rcases x with _|⟨i,_|a⟩
  · rw [hood,card_image_of_injective,card_univ]
    exact fun _ _ eq => (Prod.mk.inj (Option.some.inj eq)).1
  · rw [hood,card_insert_of_not_mem (by simp),card_image_of_injective,card_univ,size]
    exact fun _ _ eq => Option.some.inj (Prod.mk.inj (Option.some.inj eq)).2
  · rw [hood,card_insert_of_not_mem (by simp),card_image_of_injective,
        card_erase_add_one (mem_univ i),card_univ]
    exact fun _ _ eq => (Prod.mk.inj (Option.some.inj eq)).1

omit [DecidableEq I] [DecidableEq A] in
theorem order (size : Fintype.card A + 1 = Fintype.card I) :
    Fintype.card (Vertex I A) = (Fintype.card I)^2 + 1 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_option,size,pow_two]

/-- Any missing entry in a two-branch table is exactly a pair of leaves
that cannot reach each other in at most two steps. -/
def short (x y : Vertex I A) : Prop :=
  c.link x y ∨ ∃ z, c.link x z ∧ c.link y z

theorem short_iff (x y : Vertex I A) : c.short x y ↔ 1 ≤ routes c.net x y := by
  rw [short,routes,← c.edge x y]
  by_cases a : y ∈ c.net.N x
  · simp [a]
  rw [if_neg a,zero_add,or_iff_right a]
  change _ ↔ 0 < _
  rw [card_pos]
  unfold Finset.Nonempty
  simp only [mem_inter,c.edge]

omit [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] in
theorem leaf_pair {i j : I} (ne : i ≠ j) (a b : A) :
    c.short (some (i,some a)) (some (j,some b)) ↔
    c.P i j a = b ∨ ∃ t, i ≠ t ∧ j ≠ t ∧ c.P t j (c.P i t a) = b := by
  constructor
  · rintro (e|⟨_|⟨t,_|d⟩,u,v⟩)
    · exact .inl e.2
    · exact False.elim u
    · exact False.elim (ne (Eq.trans u (Eq.symm v)))
    · refine .inr ⟨t,u.1,v.1,?_⟩
      rw [u.2]
      exact (c.swap v.1).mp v.2
  · rintro (e|⟨t,u,v,w⟩)
    · exact .inl ⟨ne,e⟩
    · exact .inr ⟨some (t,some (c.P i t a)),⟨u,rfl⟩,⟨v,(c.swap v).mpr w⟩⟩

theorem coverage : covers c.net ↔ c.Steps := by
  constructor
  · intro cov i j ne a b
    apply (c.leaf_pair ne a b).mp
    exact (c.short_iff _ _).mpr (cov _ _ (by simp [ne]))
  intro steps x y _diff
  apply (c.short_iff _ _).mp
  rcases x with _|⟨i,_|a⟩ <;> rcases y with _|⟨j,_|b⟩
  · exact False.elim (_diff rfl)
  · exact .inl trivial
  · exact .inr ⟨some (j,none), trivial,rfl⟩
  · exact .inl trivial
  · exact .inr ⟨none,trivial,trivial⟩
  · by_cases eq : i = j
    · exact .inl eq
    · exact .inr ⟨some (i,some (c.P j i b)),rfl,⟨Ne.symm eq,rfl⟩⟩
  · exact .inr ⟨some (i,none),rfl,trivial⟩
  · by_cases eq : i = j
    · exact .inl eq
    · exact .inr ⟨some (j,some (c.P i j a)),⟨eq,rfl⟩,rfl⟩
  · by_cases eq : i = j
    · exact .inr ⟨some (i,none),rfl,eq.symm⟩
    · exact (c.leaf_pair eq a b).mpr (steps i j eq a b)

theorem moore_iff (size : Fintype.card A + 1 = Fintype.card I) :
    Moore c.net (Fintype.card I) ↔ c.Steps := by
  rw [← c.coverage]
  exact ⟨fun h x y neq => (h.unique x y neq).ge,
    saturation (fun x => (c.degree size x).le) (order size) (by omega)⟩

#print axioms swap
#print axioms perm
#print axioms degree
#print axioms order
#print axioms leaf_pair
#print axioms coverage
#print axioms moore_iff

/-- For a fixed pair i,j, slot i is the direct step. Every other slot
except for j is a two-step journey through one of the other branches. -/
def via (i j t : I) (a : A) : A :=
  if t = i then c.P i j a else c.P t j (c.P i t a)

def entry (i j : I) (a b : A) : ℕ :=
  ∑ t ∈ univ.erase j, if c.via i j t a = b then 1 else 0

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem via_bij {i j t : I} (ne : i ≠ j) (tj : t ≠ j) :
    Function.Bijective (c.via i j t) := by
  by_cases ti : t = i
  · simpa only [show c.via i j t = c.P i j from funext (fun a => if_pos ti)] using c.perm ne
  have e : c.via i j t = c.P t j ∘ c.P i t := funext (fun _ => if_neg ti)
  rw [e]
  exact (c.perm tj).comp (c.perm (Ne.symm ti))

omit [Fintype A] in
theorem entry_pos {i j : I} (ne : i ≠ j) (a b : A) :
    1 ≤ c.entry i j a b ↔ c.short (some (i,some a)) (some (j,some b)) := by
  rw [entry,sum_boole,Nat.cast_id,c.leaf_pair ne]
  change 0 < _ ↔ _
  rw [card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨t,e,w⟩
    by_cases ti : t = i
    · exact .inl (by simpa [via,ti] using w)
    · exact .inr ⟨t, Ne.symm ti, e.symm, by simpa [via,ti] using w⟩
  · rintro (e|⟨t,p,q,v⟩)
    · exact ⟨i,ne,by simpa [via] using e⟩
    · exact ⟨t,q.symm,by simpa [via,p.symm] using v⟩

theorem margin (size : Fintype.card A + 1 = Fintype.card I)
    {i j : I} (ne : i ≠ j) (a : A) :
    (∑ b, c.entry i j a b) = Fintype.card A ∧
    (∑ b, c.entry i j b a) = Fintype.card A := by
  have count : (univ.erase j).card = Fintype.card A := by
    have h := card_erase_add_one (mem_univ j)
    rw [card_univ] at h
    omega
  unfold entry
  constructor
  · rw [sum_comm]
    simp [count]
  · rw [sum_comm]
    calc
      _ = ∑ _ ∈ univ.erase j, (1:ℕ) := by
        apply sum_congr rfl
        intro t p
        obtain ⟨inj,onto⟩ := c.via_bij ne (mem_erase.mp p).1
        obtain ⟨b,q⟩ := onto a
        rw [← q]
        simp [inj.eq_iff]
      _ = _ := by simp [count]

omit [Fintype I] [DecidableEq I] in
theorem complete_line (f : A → ℕ) (tot : ∑ a, f a = Fintype.card A)
    (u : A) (part : ∀ a, a ≠ u → f a = 1) (a : A) : f a = 1 := by
  by_cases p : a = u
  · subst a
    have sums := sum_erase_add univ f (mem_univ u)
    have vals : (∑ x ∈ univ.erase u, f x) = ∑ _x ∈ univ.erase u, (1:ℕ) :=
      sum_congr rfl (fun x t => part x (mem_erase.mp t).1)
    rw [vals,tot] at sums
    have h := card_erase_add_one (mem_univ u)
    rw [card_univ] at h
    simp only [sum_const,smul_eq_mul,mul_one] at sums
    omega
  · exact part a p

theorem test_iff (size : Fintype.card A + 1 = Fintype.card I)
    {i j : I} (ne : i ≠ j) (u v : A) :
    (∀ a b, 1 ≤ c.entry i j a b) ↔
    ∀ a b, a ≠ u → b ≠ v → c.entry i j a b = 1 := by
  constructor
  · intro all1 a b _ _
    have w : (∑ _b : A, (1:ℕ)) = ∑ t, c.entry i j a t := by
      rw [(c.margin size ne a).1]
      simp
    exact ((sum_eq_sum_iff_of_le (fun t _ => all1 a t)).mp w b (mem_univ b)).symm
  intro test a b
  have rows (x : A) (p : x ≠ u) (y : A) : c.entry i j x y = 1 :=
    complete_line _ (c.margin size ne x).1 v (fun t q => test x t p q) y
  exact (complete_line (fun x => c.entry i j x b) (c.margin size ne b).2 u
    (fun x p => rows x p b) a).ge

/-- One may omit any one row and column from each pair table.
'Reaching' becomes 'reaching exactly once' in the reduced test. -/
theorem minor_iff (size : Fintype.card A + 1 = Fintype.card I) (u v : I → I → A) :
    Moore c.net (Fintype.card I) ↔
    ∀ i j, i ≠ j → ∀ a b, a ≠ u i j → b ≠ v i j → c.entry i j a b = 1 := by
  rw [c.moore_iff size,Steps]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro ne
  rw [← c.test_iff size ne]
  simp_rw [c.entry_pos ne,c.leaf_pair ne]

#print axioms entry_pos
#print axioms margin
#print axioms test_iff
#print axioms minor_iff

/-- For every unordered pair one can choose either orientation.
The omitted labels may depend on that choice. -/
theorem oriented_iff (size : Fintype.card A + 1 = Fintype.card I)
    (select : I → I → Prop) (ir : ∀ i j, select i j → i ≠ j)
    (pick : ∀ i j, i ≠ j → select i j ∨ select j i) (u v : I → I → A) :
    Moore c.net (Fintype.card I) ↔
    ∀ i j, select i j → ∀ a b, a ≠ u i j → b ≠ v i j → c.entry i j a b = 1 := by
  constructor
  · exact fun h i j s => (c.minor_iff size u v).mp h i j (ir i j s)
  intro reduced
  have hit (i j : I) (s : select i j) (a b : A) :
      c.short (some (i,some a)) (some (j,some b)) :=
    (c.entry_pos (ir i j s) a b).mp
      ((c.test_iff size (ir i j s) (u i j) (v i j)).mpr (reduced i j s) a b)
  apply (c.moore_iff size).mpr
  intro i j ne a b
  apply (c.leaf_pair ne a b).mp
  rcases pick i j ne with s|s
  · exact hit i j s a b
  rcases hit j i s b a with edge|⟨z,p,q⟩
  · exact .inl (c.reciprocal edge)
  · exact .inr ⟨z,q,p⟩

theorem degree57 (d : Chart (Fin 57) (Fin 56)) :
    Moore d.net 57 ↔
    ∀ i j, i < j → ∀ a b, a ≠ 0 → b ≠ 0 → d.entry i j a b = 1 := by
  simpa only [Fintype.card_fin] using
    d.oriented_iff (by simp) (· < ·) (fun _ _ t => ne_of_lt t)
      (fun _ _ n => lt_or_gt_of_ne n) (fun _ _ => 0) (fun _ _ => 0)

#print axioms oriented_iff
#print axioms degree57

end Chart
end Shortcuts.Horizon
