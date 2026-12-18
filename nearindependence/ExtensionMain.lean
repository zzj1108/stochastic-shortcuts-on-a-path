import CocliqueMain

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {S : Finset V}

def Completion398 (G : Net V) (S T : Finset V) : Prop :=
  S ⊆ T ∧ T.card = 400 ∧ ∀ x ∈ T, (G.N x ∩ T).card = 0

theorem Moore.gap_row398 (h : Moore G 57) (size : S.card = 398) (x : V) :
    (∑ y ∈ G.N x, gap399 G S y) = 2 + 7*gap399 G S x := by
  have eq := h.hits_row S x
  have b : (∑ y ∈ G.N x, if y ∈ S then 8 else 0 : ℤ) = hits G S x * (8:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have u : (G.N x).filter (· ∈ S) = G.N x ∩ S := by ext; simp
    rw [u,hits]
  simp only [gap399,sum_sub_distrib,b,sum_const,h.deg,nsmul_eq_mul,← Nat.cast_sum]
  by_cases p : x ∈ S <;> simp only [p,if_pos,if_neg,not_false_eq_true] at eq ⊢ <;> omega

variable [Fintype V] [Nonempty V]

/-- A completion imposes both upper and lower bounds on all remaining vertices. -/
theorem Moore.completion_hits398 (h : Moore G 57) (size : S.card = 398)
    {T : Finset V} (c : Completion398 G S T) (x : V) :
    (x ∈ T ∧ hits G S x = 0) ∨ (x ∉ T ∧ 6 ≤ hits G S x ∧ hits G S x ≤ 8) := by
  obtain ⟨sub,sz,ind⟩ := c
  have small := card_le_card (show G.N x ∩ S ⊆ G.N x ∩ T from inter_subset_inter_left sub)
  unfold hits
  by_cases p : x ∈ T
  · have t := ind x p
    exact Or.inl ⟨p,by omega⟩
  have t := h.coclique400 ind sz x p
  have bound : G.N x ∩ T ⊆ (G.N x ∩ S) ∪ (T \ S) := by
    intro y hy
    obtain ⟨u,v⟩ := mem_inter.mp hy
    by_cases a : y ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨u,a⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨v,a⟩)
  have b := (card_le_card bound).trans (card_union_le _ _)
  rw [card_sdiff sub] at b
  exact Or.inr ⟨p,by omega,by omega⟩

theorem Moore.build_completion398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398)
    (free : ∃ x, x ∉ S ∧ hits G S x = 0) :
    ∃! T, Completion398 G S T := by
  obtain ⟨x,off,z⟩ := free
  have t : (insert x S).card = 399 := by rw [card_insert_of_not_mem off,size]
  obtain ⟨y,⟨out,big⟩,_⟩ := h.unique_extension399 (insert_hit_zero ind z) t
  let T := insert y (insert x S)
  have c : Completion398 G S T :=
    ⟨(subset_insert _ _).trans (subset_insert _ _),by unfold T; rw [card_insert_of_not_mem out,t],big⟩
  refine ⟨T,c,?_⟩
  intro U u
  ext a
  have p := h.completion_hits398 size c a
  have q := h.completion_hits398 size u a
  constructor
  · intro au
    by_contra at'
    have t0 := (q.resolve_right fun r => r.1 au).2
    have t1 := (p.resolve_left fun r => at' r.1).2.1
    omega
  · intro at'
    by_contra au
    have t0 := (p.resolve_right fun r => r.1 at').2
    have t1 := (q.resolve_left fun r => au r.1).2.1
    omega

omit [Fintype V] [Nonempty V] in
/-- In the absence of an entry 8, nonnegative deviations are 0, 1 or 2. -/
theorem Moore.low_values398 (h : Moore G 57) (d : V → ℤ)
    (rowD : ∀ x, ∑ y ∈ G.N x, d y = 2+7*d x)
    (small : ∀ x, 0 ≤ d x ∧ d x ≤ 7) (x : V) :
    d x = 0 ∨ d x = 1 ∨ d x = 2 := by
  have a := small x
  by_contra b
  have step (y : V) (p : y ∈ G.N x) : (1:ℤ) ≤ d y := by
    have q : d x ≤ ∑ z ∈ G.N y, d z := single_le_sum (f := d) (fun z _ => (small z).1) (G.sym p)
    rw [rowD] at q
    omega
  have l := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,h.deg,rowD] at l
  omega

omit [Nonempty V] in
theorem Moore.exclude_low398 (h : Moore G 57) (d : V → ℤ)
    (rowD : ∀ x, ∑ y ∈ G.N x, d y = 2+7*d x)
    (m : ∑ x, d x = 130) (n : ∑ x, (d x)^2 = 244)
    (small : ∀ x, 0 ≤ d x ∧ d x ≤ 7) : False := by
  have vals := h.low_values398 d rowD small
  let f (x : V) := 2 * d x - (d x)^2
  have pos (x : V) : 0 ≤ f x := by
    unfold f
    rcases vals x with a|a|a <;> rw [a] <;> norm_num
  have total : ∑ x, f x = 16 := by
    unfold f
    rw [sum_sub_distrib,← mul_sum,m,n]; norm_num
  have one : ∃ x, d x = 1 := by
    by_contra! no
    have zero : (∑ x, f x) = 0 := by
      apply sum_eq_zero
      intro x _
      unfold f
      rcases vals x with a|a|a
      · rw [a]; norm_num
      · exact (no x a).elim
      · rw [a]; norm_num
    omega
  obtain ⟨x,x1⟩ := one
  have fx : f x = 1 := by unfold f; rw [x1]; norm_num
  have step (y : V) (p : y ∈ G.N x) : 2 - d y ≤ ∑ z ∈ G.N y, f z := by
    by_cases zero : d y = 0
    · have eq (z : V) (q : z ∈ G.N y) : f z = d z := by
        have cap : d z ≤ 1 := by
          by_cases e : z=x
          · rw [e,x1]
          have b : (∑ i ∈ ({z,x} : Finset V),d i) ≤ ∑ i ∈ G.N y,d i :=
            sum_le_sum_of_subset_of_nonneg
              (insert_subset q (singleton_subset_iff.mpr (G.sym p))) (fun i _ _ => (small i).1)
          rw [sum_pair e,rowD,x1,zero] at b
          omega
        unfold f
        rcases vals z with j|j|j
        · rw [j]; norm_num
        · rw [j]; norm_num
        · omega
      rw [sum_congr rfl eq,rowD,zero]; norm_num
    have b : f x ≤ ∑ z ∈ G.N y, f z := single_le_sum (f := f) (fun i _ => pos i) (G.sym p)
    have t := small y
    omega
  have low := sum_le_sum step
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h.deg,rowD,x1] at low
  have t := h.weighted57 f x
  have l : 0 ≤ ∑ y ∈ G.N x,f y := sum_nonneg (fun y _ => pos y)
  omega

theorem Moore.complete_iff398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398) :
    (∃! T, Completion398 G S T) ↔ ∀ x, hits G S x ≤ 8 := by
  constructor
  · rintro ⟨T,c,_⟩ x
    rcases h.completion_hits398 size c x with t|t
    · exact le_trans t.2.le (by decide)
    · exact t.2.2
  intro bound
  apply h.build_completion398 ind size
  by_contra! none
  obtain ⟨m,n⟩ := h.coclique_defects ind
  rw [size] at m n
  apply h.exclude_low398 (gap399 G S) (h.gap_row398 size) (by norm_num at m; exact m)
    (by norm_num at n; exact n)
  intro x
  by_cases onS : x ∈ S
  · rw [gap_on ind x onS]; norm_num
  have a := bound x
  have b := none x onS
  rw [gap399,if_neg onS]
  omega

#print axioms Moore.gap_row398
#print axioms Moore.completion_hits398
#print axioms Moore.build_completion398
#print axioms Moore.low_values398
#print axioms Moore.exclude_low398
#print axioms Moore.complete_iff398

def high398 (G : Net V) (S : Finset V) : Finset V := univ.filter (fun x => 8 < hits G S x)

omit [Fintype V] [Nonempty V] in
theorem Moore.deficit_step398 (h : Moore G 57) (size : S.card = 398) (x : V) :
    7 * neg399 G S x - 2 ≤ ∑ y ∈ G.N x, neg399 G S y := by
  by_cases p : 0 < neg399 G S x
  · have t := h.gap_row398 size x
    have b : (∑ y ∈ G.N x, -gap399 G S y) ≤ ∑ y ∈ G.N x, neg399 G S y :=
      sum_le_sum (fun _ _ => le_max_right _ _)
    rw [sum_neg_distrib] at b
    unfold neg399 at p ⊢
    rw [max_eq_right (by omega)]
    unfold neg399 at b
    omega
  have t : (0:ℤ) ≤ ∑ y ∈ G.N x, neg399 G S y :=
    sum_nonneg (fun _ _ => le_max_left _ _)
  omega

omit [Nonempty V] in
/-- Lower bounds obtained from two layers around one negative entry. -/
theorem Moore.propagate398 (h : Moore G 57) (w : V → ℤ) (pos : ∀ z, 0 ≤ w z)
    (step : ∀ z, 7*w z-2 ≤ ∑ y ∈ G.N z,w y)
    (x : V) :
    8*w x-2 ≤ ∑ y,w y ∧
    (w x ≤ 6 → w x+(6-w x)*(7*w x-2) ≤ ∑ y,w y) := by
  have low := step x
  have u : (∑ z ∈ insert x (G.N x),w z) ≤ ∑ z,w z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)
  rw [sum_insert (G.loop _)] at u
  refine ⟨by omega,?_⟩
  intro small
  have q (y : V) (p : y ∈ G.N x) :
      w x + (5-w x)*w y ≤ ∑ z ∈ G.N y,w z := by
    rcases (pos y).eq_or_lt with a|a
    · rw [← a,mul_zero,add_zero]
      exact single_le_sum (f := w) (fun i _ => pos i) (G.sym p)
    · have t := step y
      have b : 1 ≤ w y := by omega
      nlinarith only [t,b,pos x]
  have b := sum_le_sum q
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,h.deg,← mul_sum] at b
  have m := h.weighted57 w x
  norm_num at b
  nlinarith only [b,m,mul_le_mul_of_nonneg_left low (sub_nonneg.mpr small)]

theorem Moore.mass_budget398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398) :
    (∑ z, (neg399 G S z)^2) + (∑ z, neg399 G S z) ≤ 114 ∧
    ∀ x, (neg399 G S x)^2 - neg399 G S x + 2*(∑ z, neg399 G S z) ≤ 114 ∧
      (gap399 G S x)^2 - gap399 G S x - 2*neg399 G S x + 2*(∑ z, neg399 G S z) ≤ 114 := by
  obtain ⟨m,n⟩ := h.coclique_defects ind
  rw [size] at m n
  norm_num at m n
  let d := gap399 G S
  let w := neg399 G S
  have nonneg (z : V) : 0 ≤ (w z)^2-w z := by
    rcases (show 0 ≤ w z from le_max_left _ _).eq_or_lt with p|p
    · rw [← p]; norm_num
    have a : 1 ≤ w z := by omega
    nlinarith
  have bound (z : V) : (w z)^2-w z ≤ (d z)^2 - d z - 2*w z := by
    have e : w z = max 0 (-d z) := rfl
    rcases le_or_gt (d z) 0 with p|p
    · rw [e,max_eq_right (by omega)]; linarith
    · have a : 1 ≤ d z := by omega
      rw [e,max_eq_left (by omega)]; nlinarith
  have global := sum_le_sum (s := univ) (fun z _ => bound z)
  dsimp [d] at global
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,m,n] at global
  change (∑ z, (w z)^2) + (∑ z,w z) ≤ 114 ∧ _
  refine ⟨by omega,?_⟩
  intro x
  have loc := single_le_sum (s := univ) (f := fun z => (d z)^2 - d z - 2*w z)
    (fun z _ => (nonneg z).trans (bound z)) (mem_univ x)
  have b := bound x
  dsimp [d,w] at loc b
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,m,n] at loc
  omega

theorem Moore.negative_values398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398) (x : V) :
    let W := ∑ z, neg399 G S z
    neg399 G S x = 0 ∨
      (neg399 G S x = 1 ∧ 26 ≤ W) ∨
      (neg399 G S x = 2 ∧ 50 ≤ W ∧ W ≤ 56) ∨
      (neg399 G S x = 5 ∧ 38 ≤ W ∧ W ≤ 47) := by
  have pos (z : V) : 0 ≤ neg399 G S z := le_max_left _ _
  obtain ⟨u,v⟩ := h.propagate398 _ pos (h.deficit_step398 size) x
  have b := ((h.mass_budget398 ind size).2 x).1
  have cap : neg399 G S x ≤ 5 := by
    by_contra! a
    have p : 6 ≤ neg399 G S x := by omega
    nlinarith only [u,b,p]
  have r := v (by omega)
  dsimp only
  have a := pos x
  interval_cases t : neg399 G S x <;> norm_num at b r <;> omega

theorem Moore.positive_values398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398)
    (x : V) (big : 3 ≤ gap399 G S x) :
    gap399 G S x = 3 ∨ gap399 G S x = 7 ∨ gap399 G S x = 8 := by
  let d := gap399 G S
  let w := neg399 G S
  have cap : d x ≤ 8 := by
    dsimp [d,gap399]; split <;> omega
  have a : 3 ≤ d x := big
  have e : w x = 0 := max_eq_left (by omega)
  have rowD : ∀ z, ∑ y ∈ G.N z,d y = 2+7*d z := h.gap_row398 size
  have step (y : V) (p : y ∈ G.N x) :
      (d x-2)*(1-d y) ≤ ∑ z ∈ G.N y,w z := by
    have pos (z : V) : 0 ≤ w z := le_max_left _ _
    by_cases low : d y ≤ 0
    · have h0 (z : V) : 0 ≤ w z+d z := by
        have l : -d z ≤ w z := le_max_right _ _
        omega
      have t : w x + d x ≤ ∑ z ∈ G.N y, (w z + d z) :=
        single_le_sum (f := fun z => w z+d z) (fun i _ => h0 i) (G.sym p)
      rw [sum_add_distrib,rowD] at t
      nlinarith only [t,e,low,cap]
    have r : 1 ≤ d y := by omega
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))
      (sum_nonneg fun i _ => pos i)
  have s := sum_le_sum step
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,h.deg,rowD] at s
  have g := h.weighted57 w x
  have q : 0 ≤ ∑ y ∈ G.N x,w y := sum_nonneg fun _ _ => le_max_left _ _
  have b : (d x)^2 - d x - 2*w x + 2*(∑ z,w z) ≤ 114 :=
    ((h.mass_budget398 ind size).2 x).2
  change d x = 3 ∨ d x = 7 ∨ d x = 8
  interval_cases t : d x <;> norm_num at b s <;> omega

omit [Fintype V] [Nonempty V] in
theorem weight_high398 (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (x : V) :
    neg399 G S x = max 0 ((hits G S x:ℤ)-8) := by
  by_cases a : x ∈ S
  · rw [neg399,gap_on ind x a,hits,ind x a]; norm_num
  simp [neg399,gap399,a]

theorem Moore.unextendible_hits398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398)
    (no : ¬ ∃ T, Completion398 G S T) (x : V) (p : x ∉ S) :
    hits G S x ∈ ({1,5,6,7,8,9,10,13} : Finset ℕ) := by
  have u : hits G S x ≠ 0 := fun a => no (h.build_completion398 ind size ⟨x,p,a⟩).exists
  have a := h.negative_values398 ind size x
  have b := h.positive_values398 ind size x
  simp only [weight_high398 ind] at a
  simp only [gap399,if_neg p] at b
  simp only [mem_insert,mem_singleton]
  omega

theorem Moore.high_count398 (h : Moore G 57)
    (ind : ∀ x ∈ S, (G.N x ∩ S).card = 0) (size : S.card = 398)
    (no : ¬ ∃ T, Completion398 G S T) :
    26 ≤ (high398 G S).card ∧ (high398 G S).card ≤ 57 := by
  let w := neg399 G S
  let W := ∑ z,w z
  let f (z : V) : ℤ := if 8 < hits G S z then 1 else 0
  have count : ∑ z, f z = ((high398 G S).card:ℤ) := by
    unfold f high398
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have wt (z : V) : 0 ≤ w z := le_max_left _ _
  have desc (z : V) : w z = 0 ∨ (w z = 1 ∧ 26 ≤ W) ∨
      (w z = 2 ∧ 50 ≤ W ∧ W ≤ 56) ∨ (w z = 5 ∧ 38 ≤ W ∧ W ≤ 47) :=
    h.negative_values398 ind size z
  have flag (z : V) : f z = if w z = 0 then 0 else 1 := by
    dsimp [f,w]
    rw [weight_high398 ind]
    split <;> split <;> omega
  have large : ¬ ∀ x, hits G S x ≤ 8 := fun t => no ((h.complete_iff398 ind size).mpr t).exists
  push_neg at large
  obtain ⟨x,a⟩ := large
  have xp : 0 < w x := by dsimp [w]; rw [weight_high398 ind]; omega
  have low : 26 ≤ W := by have r := desc x; omega
  have mass : (∑ z, (w z)^2) + W ≤ 114 := (h.mass_budget398 ind size).1
  have upper (z : V) (_ : z ∈ univ) : 2*f z ≤ (w z)^2 + w z := by
    rw [flag]
    rcases desc z with e|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num
  have u := sum_le_sum upper
  rw [← mul_sum,sum_add_distrib,count] at u
  change 2*((high398 G S).card:ℤ) ≤ (∑ z, (w z)^2) + W at u
  refine ⟨?_,by omega⟩
  by_cases many : 50 ≤ W
  · have step (z : V) (_ : z ∈ univ) : 4*w z - 2*f z ≤ (w z)^2+w z := by
      rw [flag]
      rcases desc z with e|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num
    have l := sum_le_sum step
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,count] at l
    change 4*W-2*((high398 G S).card:ℤ) ≤ (∑ z, (w z)^2) + W at l
    omega
  by_cases few : W < 38
  · have eq : ∑ z,f z = W := by
      apply sum_congr rfl
      intro z _
      rw [flag]
      have t := desc z
      split <;> omega
    omega
  have step (z : V) (_ : z ∈ univ) : 7*w z - 5*f z ≤ (w z)^2+w z := by
    rw [flag]
    rcases desc z with e|⟨e,_⟩|⟨e,t⟩|⟨e,_⟩
    · rw [e]; norm_num
    · rw [e]; norm_num
    · omega
    · rw [e]; norm_num
  have l := sum_le_sum step
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,count] at l
  change 7*W-5*((high398 G S).card:ℤ) ≤ (∑ z, (w z)^2) + W at l
  omega

#print axioms Moore.deficit_step398
#print axioms Moore.propagate398
#print axioms Moore.mass_budget398
#print axioms Moore.negative_values398
#print axioms Moore.positive_values398
#print axioms weight_high398
#print axioms Moore.unextendible_hits398
#print axioms Moore.high_count398
end Shortcuts.Horizon
