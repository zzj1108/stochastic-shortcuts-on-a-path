import MomentsMain

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {S : Finset V}

theorem zero_inside (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) : inside G S = 0 :=
  sum_eq_zero ind

/-- Eight minus the external hit count, extended by zero on a coclique. -/
def gap399 (G : Net V) (S : Finset V) (x : V) : ℤ :=
  8 - hits G S x - (if x ∈ S then 8 else 0)

def neg399 (G : Net V) (S : Finset V) (x : V) : ℤ := max 0 (-gap399 G S x)

theorem gap_on (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (x : V) (p : x ∈ S) :
    gap399 G S x = 0 := by simp [gap399,hits,p,ind x p]

variable [Fintype V] [Nonempty V]

theorem Moore.coclique_bound (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) : S.card ≤ 400 := by
  have t := (h.cut57 S).1
  have a := h.cut_inside S
  rw [zero_inside ind, add_zero] at a
  rw [a] at t
  push_cast at t
  by_contra! j
  have b : (400:ℤ) < S.card := by exact_mod_cast j
  nlinarith

theorem Moore.coclique400 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 400)
    (y : V) (hy : y ∉ S) : (G.N y ∩ S).card = 8 := by
  have a := h.cut_inside S
  rw [zero_inside ind, add_zero] at a
  have t := (h.cut57 S).2.2.1.mp (by rw [a,size]; norm_num) y
  simp only [residual,hits,if_neg hy] at t
  omega

theorem Moore.coclique_defects (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) :
    (∑ x, gap399 G S x) = 65*(400-S.card) ∧
    (∑ x, (gap399 G S x)^2) = (400-(S.card:ℤ))*(520-S.card) := by
  have t (x : V) : gap399 G S x = -residual G S 8 1 8 x := by
    unfold gap399 residual
    ring
  simp_rw [t,neg_sq]
  rw [sum_neg_distrib,h.shifted_first,h.shifted_second,zero_inside ind,h.order_from_row]
  push_cast
  constructor <;> ring

omit [Fintype V] [Nonempty V] in
theorem Moore.gap_row399 (h : Moore G 57) (size : S.card = 399) (x : V) (p : x ∉ S) :
    (∑ y ∈ G.N x, gap399 G S y) = 1 + 7 * gap399 G S x := by
  have a : (hits G S x : ℤ) + ∑ y ∈ G.N x, (hits G S y:ℤ) = 399 := by
    have t := h.hits_row S x
    simp only [if_neg p,add_zero,size] at t
    exact_mod_cast t
  have b : (∑ y ∈ G.N x, if y ∈ S then 8 else 0 : ℤ) = hits G S x * (8:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have u : (G.N x).filter (· ∈ S) = G.N x ∩ S := by ext; simp
    rw [u,hits]
  simp only [gap399,sum_sub_distrib,b,if_neg p,sum_const,h.deg,nsmul_eq_mul]
  omega

#print axioms Moore.coclique_bound
#print axioms Moore.coclique400
#print axioms Moore.coclique_defects
#print axioms Moore.gap_row399

omit [Nonempty V] in
theorem Moore.weighted57 (h : Moore G 57) (w : V → ℤ) (x : V) :
    (∑ y ∈ G.N x, w y) + (∑ y ∈ G.N x, ∑ z ∈ G.N y, w z) =
    (∑ y, w y) + 56*w x := by
  have a (y : V) : ∑ z ∈ G.N y, w z = ∑ z, if y ∈ G.N z then w z else 0 := by
    have u (z : V) : y ∈ G.N z ↔ z ∈ G.N y := ⟨fun p => G.sym p,fun p => G.sym p⟩
    simp_rw [u]
    simp
  have b (z : V) : (∑ y ∈ G.N x, if y ∈ G.N z then w z else 0) =
      ((G.N x ∩ G.N z).card:ℤ)*w z := by
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    have eq : (G.N x).filter (· ∈ G.N z) = G.N x ∩ G.N z := by ext; simp
    rw [eq]
  have step (z : V) :
      (if z ∈ G.N x then w z else 0) + ((G.N x ∩ G.N z).card:ℤ)*w z =
      w z + (if z = x then 56*w x else 0) := by
    by_cases u : z=x
    · subst z
      simp [G.loop,h.deg]; ring
    have t := h.unique x z (Ne.symm u)
    unfold routes at t
    by_cases p : z ∈ G.N x
    · simp [p] at t; simp [t,p,u]
    · simp [p] at t; simp [t,p,u]
  have m := sum_congr (s₁ := univ) rfl (fun z _ => step z)
  simp_rw [a]
  rw [sum_comm (s := G.N x)]
  simp_rw [b]
  rw [← a x]
  simpa [sum_add_distrib] using m

omit [DecidableEq V] [Nonempty V] in
theorem negative_budget (d : V → ℤ) (m : ∑ x, d x = 65) (n : ∑ x, (d x)^2 ≤ 121) :
    ∑ x, max 0 (-d x) ≤ 28 := by
  have p (x : V) (_ : x ∈ univ) :
      2 * max 0 (-d x) ≤ (d x)^2 - d x := by
    rcases le_or_gt (d x) 0 with a|a
    · rw [max_eq_right (by omega)]
      rcases eq_or_lt_of_le a with b|b
      · rw [b]; norm_num
      have m : d x ≤ -1 := by omega
      nlinarith
    · rw [max_eq_left (by omega)]
      have m : 1 ≤ d x := by omega
      nlinarith
  have t := sum_le_sum p
  rw [← mul_sum, sum_sub_distrib] at t
  omega

theorem Moore.negative_budget399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399) :
    ∑ x, neg399 G S x ≤ 28 := by
  unfold neg399
  apply negative_budget
  · simpa [size] using (h.coclique_defects ind).1
  · exact le_of_eq (by simpa [size] using (h.coclique_defects ind).2)

omit [Fintype V] [Nonempty V] in
theorem Moore.negative_step399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399)
    (x : V) (m : 0 < neg399 G S x) :
    7 * neg399 G S x - 1 ≤ ∑ y ∈ G.N x, neg399 G S y := by
  have off : x ∉ S := by
    intro a
    simp [neg399,gap_on ind x a] at m
  have a := h.gap_row399 size x off
  have b : (∑ y ∈ G.N x, -gap399 G S y) ≤ ∑ y ∈ G.N x, neg399 G S y :=
    sum_le_sum (fun _ _ => le_max_right _ _)
  rw [sum_neg_distrib] at b
  unfold neg399 at m ⊢
  rw [max_eq_right (by omega)]
  unfold neg399 at b
  omega

/- Negative mass amplifies along two steps. -/
omit [Nonempty V] in
theorem Moore.no_negatives (h : Moore G 57) (w : V → ℤ) (pos : ∀ z, 0 ≤ w z)
    (budget : ∑ z, w z ≤ 28)
    (propagate : ∀ x, 0 < w x → 7*w x-1 ≤ ∑ y ∈ G.N x,w y)
    (x : V) (a : 0 < w x) : False := by
  have l := propagate x a
  have cap : w x ≤ 4 := by
    have t : (∑ y ∈ G.N x,w y) ≤ ∑ y,w y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)
    omega
  have step (y : V) (p : y ∈ G.N x) :
      w x + (6-w x)*w y ≤ ∑ z ∈ G.N y,w z := by
    rcases (pos y).eq_or_lt with a'|a'
    · rw [← a',mul_zero,add_zero]
      exact single_le_sum (f := w) (fun i _ => pos i) (G.sym p)
    · have t : 7*w y-1 ≤ ∑ z ∈ G.N y,w z := propagate y a'
      have u : 1 ≤ w y := by omega
      nlinarith only [t, u, a]
  have u := sum_le_sum step
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,h.deg,← mul_sum] at u
  have m := h.weighted57 w x
  have r : w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4 := by omega
  rcases r with j|j|j|j <;> rw [j] at u <;> norm_num at u <;> omega

theorem Moore.nonnegative399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399)
    (x : V) : 0 ≤ gap399 G S x := by
  by_contra! v
  let w := neg399 G S
  have pos (z : V) : 0 ≤ w z := le_max_left _ _
  have a : 0 < w x := lt_of_lt_of_le (by omega : 0 < -gap399 G S x) (le_max_right _ _)
  have budget : ∑ z, w z ≤ 28 := h.negative_budget399 ind size
  exact h.no_negatives w pos budget (h.negative_step399 ind size) x a

#print axioms negative_budget
#print axioms Moore.no_negatives
#print axioms Moore.weighted57
#print axioms Moore.negative_budget399
#print axioms Moore.negative_step399
#print axioms Moore.nonnegative399

theorem Moore.gap_values399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399)
    (x : V) : gap399 G S x = 0 ∨ gap399 G S x = 1 ∨ gap399 G S x = 8 := by
  have nonneg := h.nonnegative399 ind size
  by_cases a : x ∈ S
  · exact .inl (gap_on ind x a)
  by_cases b : gap399 G S x ≤ 1
  · have := nonneg x
    omega
  have d (y : V) (p : y ∈ G.N x) :
      1 ≤ gap399 G S y + (if y ∈ S then 1 else 0) := by
    by_cases t : y ∈ S
    · simp [gap_on ind y t,t]
    have l : gap399 G S x ≤ ∑ z ∈ G.N y, gap399 G S z :=
      single_le_sum (f := gap399 G S) (fun z _ => nonneg z) (G.sym p)
    rw [h.gap_row399 size y t] at l
    rw [if_neg t]
    omega
  have m := sum_le_sum d
  rw [sum_const,nsmul_eq_mul,h.deg,sum_add_distrib,h.gap_row399 size x a,← sum_filter] at m
  have u : (G.N x).filter (· ∈ S) = G.N x ∩ S := by ext; simp
  rw [u,sum_const,nsmul_eq_mul] at m
  simp only [gap399,hits,if_neg a] at m ⊢
  omega

theorem Moore.available399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399) :
    ∃ x, x ∉ S ∧ (G.N x ∩ S).card = 0 := by
  by_contra! p
  have eq (x : V) (_ : x ∈ univ) : (gap399 G S x)^2 = gap399 G S x := by
    rcases h.gap_values399 ind size x with a|a|a
    · rw [a]; norm_num
    · rw [a]; norm_num
    by_cases t : x ∈ S
    · rw [gap_on ind x t] at a; omega
    simp only [gap399,hits,if_neg t] at a
    have := p x t
    omega
  have s := sum_congr rfl eq
  obtain ⟨l,r⟩ := h.coclique_defects ind
  rw [l,r,size] at s
  norm_num at s

omit [Fintype V] [Nonempty V] in
theorem insert_hit_zero (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0)
    {x : V} (good : (G.N x ∩ S).card = 0) :
    ∀ y ∈ insert x S, (G.N y ∩ insert x S).card = 0 := by
  have none (a : V) (e : (G.N a ∩ S).card = 0) {z : V} (p : z ∈ S) (q : z ∈ G.N a) : False := by
    have u := card_pos.mpr (show (G.N a ∩ S).Nonempty from ⟨z,mem_inter.mpr ⟨q,p⟩⟩)
    omega
  intro y t
  rw [card_eq_zero]
  ext z
  simp only [not_mem_empty, iff_false]
  intro p
  obtain ⟨q,r⟩ := mem_inter.mp p
  rcases mem_insert.mp t with rfl|a <;> rcases mem_insert.mp r with rfl|b
  · exact G.loop _ q
  · exact none _ good b q
  · exact none _ good a (G.sym q)
  · exact none _ (ind _ a) b q

/-- Every independent 399-set admits exactly one additional vertex. -/
theorem Moore.unique_extension399 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 399) :
    ∃! x, x ∉ S ∧ ∀ y ∈ insert x S, (G.N y ∩ insert x S).card = 0 := by
  obtain ⟨x,p,t⟩ := h.available399 ind size
  have enlarged := insert_hit_zero ind t
  have bigger : (insert x S).card = 400 := by rw [card_insert_of_not_mem p,size]
  refine ⟨x,⟨p,enlarged⟩,?_⟩
  rintro y ⟨q,m⟩
  apply Classical.byContradiction
  intro nexy
  have off : y ∉ insert x S := fun r => (mem_insert.mp r).elim nexy q
  have out := h.coclique400 enlarged bigger y off
  have z := m y (mem_insert_self y S)
  have u : G.N y ∩ insert x S ⊆ {x} := by
    intro v r
    obtain ⟨i,j⟩ := mem_inter.mp r
    rcases mem_insert.mp j with e|e
    · exact mem_singleton.mpr e
    have pos := card_pos.mpr (show (G.N y ∩ insert y S).Nonempty from
      ⟨v,mem_inter.mpr ⟨i,mem_insert_of_mem e⟩⟩)
    omega
  have b := card_le_card u
  rw [out,card_singleton] at b
  omega

#print axioms Moore.gap_values399
#print axioms Moore.available399
#print axioms insert_hit_zero
#print axioms Moore.unique_extension399


def excess401 (G : Net V) (S : Finset V) (x : V) : ℤ :=
  residual G S 8 1 8 x

theorem Moore.excess_moments401 (h : Moore G 57) (size : S.card = 401) :
    (∑ x, excess401 G S x) = 65 ∧
      (∑ x, (excess401 G S x)^2) = 15*(inside G S:ℤ)-119 := by
  unfold excess401
  rw [h.shifted_first,h.shifted_second,size,h.order_from_row]
  norm_num
  ring

omit [Fintype V] [Nonempty V] in
theorem Moore.excess_row401 (h : Moore G 57) (size : S.card = 401) (x : V) :
    ∑ y ∈ G.N x, excess401 G S y = 1+7*excess401 G S x := by
  have eq := h.hits_row S x
  have b : (∑ y ∈ G.N x, if y ∈ S then 8 else 0 : ℤ) = hits G S x * (8:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have u : (G.N x).filter (· ∈ S) = G.N x ∩ S := by ext; simp
    rw [u,hits]
  simp only [excess401,residual,one_mul,sum_sub_distrib,sum_add_distrib,b,
    sum_const,h.deg,nsmul_eq_mul,← Nat.cast_sum]
  by_cases p : x ∈ S <;> simp only [p,if_pos,if_neg,not_false_eq_true] at eq ⊢ <;> omega

theorem Moore.nonnegative401 (h : Moore G 57)
    (size : S.card = 401) (few : inside G S ≤ 16) (x : V) :
    0 ≤ excess401 G S x := by
  let d := excess401 G S
  let w (y : V) := max 0 (-d y)
  obtain ⟨m,n⟩ := h.excess_moments401 size
  have budget : ∑ z, w z ≤ 28 := negative_budget d m (by dsimp [d]; omega)
  have step (y : V) (p : 0 < w y) : 7*w y-1 ≤ ∑ z ∈ G.N y,w z := by
    have t : ∑ z ∈ G.N y, d z = 1+7*d y := h.excess_row401 size _
    have v : (∑ z ∈ G.N y, -d z) ≤ ∑ z ∈ G.N y,w z :=
      sum_le_sum (fun _ _ => le_max_right _ _)
    rw [sum_neg_distrib] at v
    have e : w y = -d y := by dsimp [w] at p ⊢; omega
    omega
  by_contra! bad
  exact h.no_negatives w (fun _ => le_max_left _ _) budget step x
    (lt_of_lt_of_le (by omega : 0 < -excess401 G S x) (le_max_right _ _))

theorem Moore.center401 (h : Moore G 57) (size : S.card = 401) (few : inside G S ≤ 16) :
    inside G S = 16 ∧ ∃ x, excess401 G S x = 8 ∧
      ∀ y, 0 < excess401 G S y → y = x ∨ y ∈ G.N x := by
  let d := excess401 G S
  have pos : ∀ y, 0 ≤ d y := h.nonnegative401 size few
  have rowD : ∀ y, (∑ z ∈ G.N y, d z) = 1+7*d y := h.excess_row401 size
  have m : ∑ y, d y = 65 := (h.excess_moments401 size).1
  have n : ∑ y, (d y)^2 = 15*(inside G S:ℤ)-119 := (h.excess_moments401 size).2
  have big : ∃ x, 2 ≤ d x := by
    by_contra! p
    have eq : (∑ y, (d y)^2) = ∑ y,d y := by
      apply sum_congr rfl
      intro y _
      have t := pos y
      have u := p y
      rcases (show d y = 0 ∨ d y = 1 by omega) with j|j <;> rw [j] <;> norm_num
    omega
  obtain ⟨x,a⟩ := big
  have pu (y : V) (j : y ∈ G.N x) : 1 ≤ d y := by
    have low : d x ≤ ∑ z ∈ G.N y,d z := single_le_sum (f := d) (fun z _ => pos z) (G.sym j)
    rw [rowD] at low; omega
  have bound := sum_le_sum pu
  rw [sum_const,nsmul_eq_mul,h.deg,rowD] at bound
  have ne (y : V) (_ : y ∈ univ) : 0 ≤ (d y)^2 - d y := by
    rcases (pos y).eq_or_lt with b|b
    · rw [← b]; norm_num
    have u : 1 ≤ d y := by omega
    nlinarith
  have loc := single_le_sum ne (mem_univ x)
  rw [sum_sub_distrib,n,m] at loc
  have low : 8 ≤ d x := by omega
  have upper : (inside G S : ℤ) ≤ 16 := by omega
  have eight : d x = 8 := by nlinarith only [loc,low,upper]
  rw [eight] at loc
  norm_num at loc
  refine ⟨by omega,x,eight,?_⟩
  intro y hy
  change 0 < d y at hy
  by_contra! bad
  have m0 : y ∉ insert x (G.N x) := fun r => (mem_insert.mp r).elim bad.1 bad.2
  have cap : (∑ z ∈ insert y (insert x (G.N x)), d z) ≤ ∑ z,d z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)
  rw [sum_insert m0,sum_insert (G.loop x),rowD,m] at cap
  omega

theorem Moore.star401 (h : Moore G 57) (size : S.card = 401) (few : inside G S ≤ 16) :
    inside G S = 16 ∧ ∃ x ∈ S, hits G S x = 8 ∧
      ∀ y ∈ S, ∀ z ∈ S, z ∈ G.N y → y = x ∨ z = x := by
  obtain ⟨total,x,eight,support⟩ := h.center401 size few
  have pos (y z : V) (p : y ∈ S) (q : z ∈ S) (e : z ∈ G.N y) :
      0 < excess401 G S y := by
    have a : 0 < hits G S y := card_pos.mpr ⟨z,mem_inter.mpr ⟨e,q⟩⟩
    simp [excess401,residual,p,a]
  have star (y : V) (p : y ∈ S) (z : V) (q : z ∈ S) (e : z ∈ G.N y) :
      y = x ∨ z = x := by
    rcases support y (pos y z p q e) with r|r
    · exact .inl r
    rcases support z (pos z y q p (G.sym e)) with t|t
    · exact .inr t
    exact (h.triangle r t e).elim
  have xs : x ∈ S := by
    by_contra bad
    have u : inside G S = 0 := by
      apply zero_inside
      intro y p
      by_contra! b
      obtain ⟨z,r⟩ := card_pos.mp (Nat.pos_of_ne_zero b)
      obtain ⟨e,q⟩ := mem_inter.mp r
      rcases star y p z q e with rfl|rfl <;> contradiction
    omega
  refine ⟨total,x,xs,?_,star⟩
  simp only [excess401,residual,one_mul,if_pos xs] at eight
  omega

omit [Fintype V] [Nonempty V] in
theorem inside_insert (x : V) (out : x ∉ S) (ind : ∀ y ∈ S, (G.N y ∩ S).card = 0) :
    inside G (insert x S) = 2*hits G S x := by
  have a : hits G (insert x S) x = hits G S x := by
    have b : G.N x ∩ insert x S = G.N x ∩ S := by
      ext y
      by_cases t : y = x
      · subst y; simp [G.loop]
      · simp [t]
    exact congrArg card b
  have step (y : V) (p : y ∈ S) : hits G (insert x S) y = if y ∈ G.N x then 1 else 0 := by
    have e : G.N y ∩ S = ∅ := card_eq_zero.mp (ind y p)
    have l : G.N y ∩ insert x S = if y ∈ G.N x then {x} else ∅ := by
      ext z
      have u : ¬(z ∈ G.N y ∧ z ∈ S) := fun t => by
        have j := mem_inter.mpr t
        rw [e] at j
        exact not_mem_empty _ j
      have sym : y ∈ G.N x ↔ x ∈ G.N y := ⟨fun t => G.sym t,fun t => G.sym t⟩
      by_cases n : z=x
      · subst z
        by_cases e : y ∈ G.N x
        · simp [e,sym.mp e]
        · simp [e,mt sym.mpr e]
      · simp only [mem_inter,mem_insert,n,false_or]
        split <;> simp [n,u]
    unfold hits
    rw [l]
    split <;> simp
  unfold inside
  rw [sum_insert out,a,sum_congr rfl step,← hits_eq,two_mul]

theorem Moore.supersaturation401 (h : Moore G 57) (size : S.card = 401) :
    16 ≤ inside G S ∧ (inside G S = 16 ↔
      ∃! x, x ∈ S ∧ ∀ y ∈ S.erase x, (G.N y ∩ S.erase x).card = 0) := by
  constructor
  · by_contra! p
    have := (h.star401 size p.le).1
    omega
  constructor
  · intro p
    obtain ⟨_,x,m,r,star⟩ := h.star401 size p.le
    refine ⟨x,⟨m,?_⟩,?_⟩
    · intro y py
      by_contra! b
      obtain ⟨z,u⟩ := card_pos.mp (Nat.pos_of_ne_zero b)
      obtain ⟨e,pz⟩ := mem_inter.mp u
      obtain ⟨i,j⟩ := mem_erase.mp py
      obtain ⟨a,b'⟩ := mem_erase.mp pz
      exact (star y j z b' e).elim i a
    · rintro y ⟨_,ind⟩
      apply Classical.byContradiction
      intro n
      have cap : G.N x ∩ S ⊆ {y} := by
        intro z q
        obtain ⟨e,g⟩ := mem_inter.mp q
        rw [mem_singleton]
        apply Classical.byContradiction
        intro t
        have b := ind x (mem_erase.mpr ⟨Ne.symm n,m⟩)
        have u : 0 < (G.N x ∩ S.erase y).card :=
          card_pos.mpr ⟨z,mem_inter.mpr ⟨e,mem_erase.mpr ⟨t,g⟩⟩⟩
        omega
      have b : hits G S x ≤ 1 := (card_le_card cap).trans_eq (card_singleton _)
      omega
  · rintro ⟨x,⟨m,ind⟩,_⟩
    have t := h.coclique400 ind (by rw [card_erase_of_mem m,size]) x (not_mem_erase _ _)
    have a := inside_insert x (not_mem_erase x S) ind
    rw [insert_erase m,hits,t] at a
    exact a

#print axioms Moore.excess_moments401
#print axioms Moore.excess_row401
#print axioms Moore.nonnegative401
#print axioms Moore.center401
#print axioms Moore.star401
#print axioms inside_insert
#print axioms Moore.supersaturation401
end Shortcuts.Horizon
