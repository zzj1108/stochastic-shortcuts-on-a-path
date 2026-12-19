import DesignMain

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Shortcuts.Horizon.Overlap
open Finset Design
variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {G : Net V}
  {S T R A C : Finset V}

omit [Fintype V] [Nonempty V] in
theorem part_hits (i : Independent G S) (T : Finset V) {z : V} (p : z ∈ S) :
    hits G (T \ S) z = hits G T z := by
  have eq : G.N z ∩ (T \ S) = G.N z ∩ T := by
    ext y
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,i.away p h.1⟩⟩
  rw [hits,eq,hits]

theorem hits_inside (h : Moore G 57) (i : Independent G S)
    (j : Independent G T) (ts : T.card = 400) {z : V} (p : z ∈ S) :
    hits G (T \ S) z = if z ∈ S \ T then 8 else 0 := by
  rw [part_hits i T p]
  by_cases q : z ∈ T
  · rw [if_neg (fun b => (mem_sdiff.mp b).2 q)]
    exact j z q
  · rw [if_pos (mem_sdiff.mpr ⟨p,q⟩)]
    exact h.coclique400 j ts z q

omit [Fintype V] [Nonempty V] in
theorem hits_subset (j : Independent G T) (at' : A ⊆ T) {z : V} (q : z ∈ T) :
    hits G A z = 0 := by
  have le : (G.N z ∩ A).card ≤ (G.N z ∩ T).card := card_le_card (inter_subset_inter_left at')
  rw [j z q] at le
  exact Nat.eq_zero_of_le_zero le

omit [Fintype V] [Nonempty V] in
theorem sizes (sz : S.card = 400) (ts : T.card = 400) :
    (S \ T).card = (T \ S).card := by
  have a := card_sdiff_add_card_inter S T
  have b := card_sdiff_add_card_inter T S
  rw [inter_comm] at a
  omega

theorem outer_first (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) :
    ∑ z ∈ univ \ S, hits G (T \ S) z = 49 * (T \ S).card := by
  have inner : (∑ z ∈ S, hits G (T \ S) z) = (T \ S).card * 8 := by
    rw [sum_congr rfl (fun z p => hits_inside h i j ts p), ←sum_filter, sum_const]
    have eq : S.filter (· ∈ S \ T) = S \ T := by ext; simp
    rw [eq,sizes sz ts,smul_eq_mul]
  have eq := sum_sdiff (f:=hits G (T \ S)) (subset_univ S)
  rw [h.hits_first,inner] at eq
  omega

/-- For nested exchanges, the smaller row family sees the larger at a constant rate. -/
theorem outer_mixed (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) (k : Independent G R) (rs : R.card = 400)
    (sub : R \ S ⊆ T \ S) (rev : S \ R ⊆ S \ T) :
    (∑ z ∈ univ \ S, hits G (R \ S) z * hits G (T \ S) z) + 8 * (R \ S).card =
      (R \ S).card * (T \ S).card := by
  have one (x : V) (p : x ∈ R \ S) :
      ∑ z ∈ G.N x, hits G (T \ S) z = (T \ S).card + 56 := by
    have row := h.hits_row (T \ S) x
    rw [hits_subset j sdiff_subset (mem_sdiff.mp (sub p)).1,if_pos (sub p),if_pos (sub p)] at row
    omega
  have two (z : V) (p : z ∈ S) :
      hits G (R \ S) z * hits G (T \ S) z = if z ∈ S \ R then 64 else 0 := by
    rw [hits_inside h i k rs p,hits_inside h i j ts p]
    by_cases a : z ∈ S \ R
    · simp [a,rev a]
    · simp [a]
  have eq := sum_sdiff (f:=fun z => hits G (R \ S) z * hits G (T \ S) z) (subset_univ S)
  rw [hits_swap,sum_congr rfl one,sum_const,smul_eq_mul,sum_congr rfl two,
    ← sum_filter,sum_const,smul_eq_mul] at eq
  have id : S.filter (· ∈ S \ R) = S \ R := by ext; simp
  rw [id,sizes sz rs,mul_add] at eq
  nlinarith

theorem outer_second (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) :
    (∑ z ∈ univ \ S, (hits G (T \ S) z)^2) + 8 * (T \ S).card =
      (T \ S).card^2 := by
  simpa only [pow_two] using outer_mixed h i sz j ts j ts (Subset.refl _) (Subset.refl _)

def cost (G : Net V) (C : Finset V) (z : V) :=
    3 * hits G C z + (if z ∈ C then 2 else 0)

omit [Fintype V] [Nonempty V] in
theorem integer_bound (j : Independent G T) (s : C ⊆ T) (z : V) :
    cost G C z ≤ (hits G C z)^2 + 2 := by
  unfold cost
  by_cases p : z ∈ C
  · rw [if_pos p,hits_subset j s (s p)]; decide
  rw [if_neg p]
  by_cases d : hits G C z ≤ 1
  · interval_cases (hits G C z) <;> decide
  · nlinarith

theorem total_cost (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) :
    ∑ z ∈ univ \ S, cost G (T \ S) z = 149 * (T \ S).card := by
  have eq : (univ \ S).filter (· ∈ T \ S) = T \ S := by ext; simp
  unfold cost
  rw [sum_add_distrib,← mul_sum,outer_first h i sz j ts,← sum_filter,eq,sum_const,smul_eq_mul]
  omega

theorem capacity (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) :
    (∑ z ∈ univ \ S, ((hits G (T \ S) z)^2 + 2)) + 8 * (T \ S).card =
      (T \ S).card^2 + 5700 := by
  have p := outer_second h i sz j ts
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_sdiff (subset_univ S),card_univ,
    h.order_from_row,sz]
  omega

theorem overlap_gap (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) (d : T ≠ S) :
    (T ∩ S).card ≤ 300 ∨ (T ∩ S).card = 343 := by
  have bound := Design.overlap_bound h i sz j ts d
  have eq := card_sdiff_add_card_inter T S
  have a := capacity h i sz j ts
  have b := sum_le_sum (s:=univ \ S) (fun z _ => integer_bound j (C:=T \ S) sdiff_subset z)
  rw [total_cost h i sz j ts] at b
  by_contra! bad
  have p : 57 < (T \ S).card := by omega
  have q : (T \ S).card < 100 := by omega
  nlinarith

theorem at_300 (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) (d : (T ∩ S).card = 300)
    (z : V) (u : z ∉ S) (v : z ∉ T) :
    hits G (T \ S) z = 1 ∨ hits G (T \ S) z = 2 := by
  have eq := card_sdiff_add_card_inter T S
  have m : (T \ S).card = 100 := by omega
  have a := capacity h i sz j ts
  have b := total_cost h i sz j ts
  rw [m] at a b
  have same : (∑ z ∈ univ \ S, cost G (T \ S) z) =
      ∑ z ∈ univ \ S, ((hits G (T \ S) z)^2 + 2) := by omega
  have t := (sum_eq_sum_iff_of_le (fun x _ =>
    integer_bound j (C:=T \ S) sdiff_subset x)).mp same z (mem_sdiff.mpr ⟨mem_univ _,u⟩)
  unfold cost at t
  rw [if_neg (fun p => v (mem_sdiff.mp p).1)] at t
  generalize hits G (T \ S) z = q at t ⊢
  by_cases low : q ≤ 2
  · interval_cases q <;> simp_all
  · exfalso; nlinarith

omit [Fintype V] [Nonempty V] [DecidableEq V] in
theorem weighted_square (X : Finset V) (w u : V → ℕ) (m a : ℕ) :
    (2*m*a) * (∑ z ∈ X, w z * u z) ≤
    m^2 * (∑ z ∈ X, (w z)^2) + a^2 * (∑ z ∈ X, (u z)^2) := by
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  nlinarith [sq_nonneg ((m:ℤ) * w z - (a:ℤ) * u z)]

theorem nested_size {m a w u v : ℕ} (w2 : w + 8*a = a^2) (u2 : u + 8*m = m^2)
    (vu : v + 8*a = a*m) (pos : 0 < a) (ord : a ≤ m)
    (ineq : (2*m*a)*v ≤ m^2*w + a^2*u) : a = m := by
  have f := congrArg (fun n => m^2*n) w2
  have g := congrArg (fun n => a^2*n) u2
  have h := congrArg (fun n => (2*m*a)*n) vu
  dsimp at f g h
  by_contra ne
  have lt := lt_of_le_of_ne ord ne
  have p := mul_lt_mul_of_pos_left lt (show 0 < a*m by nlinarith)
  nlinarith only [ineq,f,g,h,p]

/-- A third full-size coclique cannot lie inside the union of two others. -/
theorem union_rigid (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) (k : Independent G R) (rs : R.card = 400)
    (hi : R ⊆ S ∪ T) : R = S ∨ R = T := by
  have sub : R \ S ⊆ T \ S := by
    intro x p
    obtain ⟨u,v⟩ := mem_sdiff.mp p
    exact mem_sdiff.mpr ⟨(mem_union.mp (hi u)).resolve_left v,v⟩
  have rev : S \ R ⊆ S \ T := by
    intro x p
    obtain ⟨u,v⟩ := mem_sdiff.mp p
    refine mem_sdiff.mpr ⟨u,?_⟩
    intro t
    obtain ⟨y,q⟩ := card_pos.mp (show 0 < (G.N x ∩ R).card by rw [h.coclique400 k rs x v]; decide)
    obtain ⟨e,r⟩ := mem_inter.mp q
    exact (mem_union.mp (hi r)).elim (i.away u e) (j.away t e)
  by_cases first : R = S
  · exact Or.inl first
  right
  have nz : 0 < (R \ S).card := by
    have b := Design.overlap_bound h i sz k rs first
    have a := card_sdiff_add_card_inter R S
    omega
  have eq := nested_size (outer_second h i sz k rs) (outer_second h i sz j ts)
    (outer_mixed h i sz j ts k rs sub rev) nz (card_le_card sub)
    (weighted_square (univ \ S) (hits G (R \ S)) (hits G (T \ S)) _ _)
  have same := eq_of_subset_of_card_le rev (by rw [sizes sz ts,sizes sz rs,eq])
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro x p
  rcases mem_union.mp (hi p) with a|b
  · by_contra v
    have e : x ∈ S \ R := same.symm ▸ (mem_sdiff.mpr ⟨a,v⟩ : x ∈ S \ T)
    exact (mem_sdiff.mp e).2 p
  · exact b

#print axioms outer_first
#print axioms outer_mixed
#print axioms outer_second
#print axioms integer_bound
#print axioms overlap_gap
#print axioms at_300
#print axioms weighted_square
#print axioms nested_size
#print axioms union_rigid

/-- Connectedness expressed by the absence of a proper nonempty closed part. -/
theorem no_split (h : Moore G 57) (i : Independent G S) (sz : S.card = 400)
    (j : Independent G T) (ts : T.card = 400) {B : Finset V}
    (ac : A ⊆ T \ S) (bu : B ⊆ S \ T)
    (left : A.Nonempty) (right : ((T \ S) \ A).Nonempty)
    (p : ∀ x ∈ A, ∀ a ∈ S \ T, a ∈ G.N x → a ∈ B)
    (q : ∀ a ∈ B, ∀ x ∈ T \ S, x ∈ G.N a → x ∈ A) : False := by
  have r (x : V) (hx : x ∈ A) : (B ∩ G.N x).card = 8 := by
    have eq : B ∩ G.N x = G.N x ∩ S := by
      ext a
      rw [mem_inter,mem_inter]
      exact ⟨fun z => ⟨z.2,(mem_sdiff.mp (bu z.1)).1⟩, fun z =>
        ⟨p x hx a (mem_sdiff.mpr ⟨z.2,j.away (mem_sdiff.mp (ac hx)).1 z.1⟩) z.1,z.1⟩⟩
    rw [eq,h.coclique400 i sz x (mem_sdiff.mp (ac hx)).2]
  have s (a : V) (ha : a ∈ B) : freq G A a = 8 := by
    have eq : G.N a ∩ A = G.N a ∩ T := by
      ext x
      rw [mem_inter,mem_inter]
      exact ⟨fun z => ⟨z.1,(mem_sdiff.mp (ac z.2)).1⟩, fun z =>
        ⟨z.1,q a ha x (mem_sdiff.mpr ⟨z.2,i.away (mem_sdiff.mp (bu ha)).1 z.1⟩) z.1⟩⟩
    rw [freq,eq,h.coclique400 j ts a (mem_sdiff.mp (bu ha)).2]
  have balance := Design.transpose G A B
  rw [sum_congr rfl r,sum_congr rfl s,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at balance
  let X := (S \ B) ∪ A
  have xr : X \ S = A := by
    ext x
    rw [mem_sdiff,show x ∈ X ↔ x ∈ S \ B ∨ x ∈ A from mem_union]
    exact ⟨fun z => z.1.resolve_left (fun u => z.2 (mem_sdiff.mp u).1),
      fun z => ⟨.inr z,(mem_sdiff.mp (ac z)).2⟩⟩
  have xi : X ∩ S = S \ B := by
    ext x
    rw [mem_inter,show x ∈ X ↔ x ∈ S \ B ∨ x ∈ A from mem_union]
    exact ⟨fun z => z.1.resolve_right (fun u => (mem_sdiff.mp (ac u)).2 z.2),
      fun z => ⟨.inl z,(mem_sdiff.mp z).1⟩⟩
  have size : X.card = 400 := by
    have ct := card_sdiff_add_card_inter X S
    have small : B ⊆ S := fun _ hb => (mem_sdiff.mp (bu hb)).1
    rw [xr,xi,card_sdiff small] at ct
    have := card_le_card small
    omega
  have cross {x a : V} (u : x ∈ A) (v : a ∈ S \ B) (e : a ∈ G.N x) : False :=
    (mem_sdiff.mp v).2 (p x u a (mem_sdiff.mpr
      ⟨(mem_sdiff.mp v).1,j.away (mem_sdiff.mp (ac u)).1 e⟩) e)
  have ind : Independent G X := by
    intro x hx
    rw [card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨e,f⟩ := mem_inter.mp hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp f with b|b
    · exact i.away (mem_sdiff.mp a).1 e (mem_sdiff.mp b).1
    · exact cross b a (G.sym e)
    · exact cross a b e
    · exact j.away (mem_sdiff.mp (ac a)).1 e (mem_sdiff.mp (ac b)).1
  have sub : X ⊆ S ∪ T := by
    intro x hx
    rcases mem_union.mp hx with a|a
    · exact mem_union_left _ (mem_sdiff.mp a).1
    · exact mem_union_right _ (mem_sdiff.mp (ac a)).1
  rcases union_rigid h i sz j ts ind size sub with u|u
  · obtain ⟨x,hx⟩ := left
    exact (mem_sdiff.mp (ac hx)).2 (u ▸ (mem_union_right _ hx : x ∈ X))
  · obtain ⟨x,hx⟩ := right
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    rw [u] at xr
    exact b (xr ▸ a)

#print axioms no_split
end Shortcuts.Horizon.Overlap
