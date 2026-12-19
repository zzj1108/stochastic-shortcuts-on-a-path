import SharpMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
def load80 (S : Large G) (F : Finset (Large G)) (x : V) : ℕ :=
  ∑ T ∈ F, if x ∈ add S T then 1 else 0

variable (F : Finset (Large G))
theorem mass80 (S : Large G) (D : Finset V) :
    ∑ x ∈ D, load80 S F x = ∑ T ∈ F, (D ∩ add S T).card := by
  unfold load80
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [sum_boole,Nat.cast_id]
  congr 1

theorem integrate80 (S : Large G) (D : Finset V) (f : V → ℕ)
    (sub : ∀ T ∈ F, add S T ⊆ D) :
    ∑ x ∈ D, f x * load80 S F x = ∑ T ∈ F, ∑ x ∈ add S T, f x := by
  unfold load80
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro T t
  have a : D.filter (fun x => x ∈ add S T) = add S T := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun p => sub T t p))
  rw [←sum_filter,a]

variable [Fintype V] [Nonempty V]
theorem moments80 (h : Moore G 57) (tight : ∀ T ∈ F, dist S T = 57) :
    (∑ x ∈ univ \ S.pts, load80 S F x) = 57*F.card ∧
    (∑ x ∈ univ \ S.pts, (load80 S F x)^2) = F.card*(F.card+56) := by
  classical
  have sub (T : Large G) (_ : T ∈ F) : add S T ⊆ univ \ S.pts :=
    fun x p => mem_sdiff.mpr ⟨mem_univ x,(mem_sdiff.mp p).2⟩
  constructor
  · have a := integrate80 F S _ (fun _ => 1) sub
    simp only [one_mul,sum_const,smul_eq_mul,mul_one] at a
    rw [a,sum_congr rfl (show ∀ T ∈ F, (add S T).card = 57 from tight),sum_const,smul_eq_mul,mul_comm]
  · have row (T : Large G) (t : T ∈ F) :
        ∑ x ∈ add S T, load80 S F x = F.card+56 := by
      rw [mass80]
      have f (U : Large G) (u : U ∈ F) :
          (add S T ∩ add S U).card = 1 + if U=T then 56 else 0 := by
        by_cases e : U=T
        · subst U
          rw [inter_self,if_pos rfl,show (add S T).card=57 from tight T t]
        rw [if_neg e]
        have b : add S T ∩ add S U = T.pts ∩ add S U := by
          ext x; simp [add]; tauto
        rw [b]
        exact (wedge h (tight U u) (tight T t) e).2.1
      rw [sum_congr rfl f,sum_add_distrib]
      simp [t]
    simp only [pow_two]
    rw [integrate80 F S _ _ sub,sum_congr rfl row,sum_const,smul_eq_mul]

theorem degree80 (h : Moore G 57) (tight : ∀ T ∈ F, dist S T = 57) :
    F.card ≤ 400 := by
  obtain ⟨a,b⟩ := moments80 F h tight
  have c := sum_mul_sq_le_sq_mul_sq (univ \ S.pts) (load80 S F) (fun _ => 1)
  simp only [mul_one,a,b,one_pow,sum_const,smul_eq_mul,card_sdiff (subset_univ _),
    card_univ,h.order_from_row,S.sz] at c
  by_contra! l
  norm_num at c
  nlinarith

theorem branching80 (h : Moore G 57) (tight : ∀ T ∈ F, dist S T = 57)
    (d : dist S T = 57) (e : dist T R = 57) (ne : S ≠ R) :
    F.card ≤ 363 := by
  classical
  have w := wedge h ((sym T S).trans d) e ne
  have step (U : Large G) (u : U ∈ F) :
      (add S R ∩ add S U).card ≤ 1 + if U=T then 48 else 0 := by
    have b : add S R ∩ add S U = R.pts ∩ add S U := by
      ext x; simp [add]; tauto
    rw [b]
    change cross S U R ≤ _
    by_cases z : U=T
    · subst U
      rw [if_pos rfl,w.2.2]
    rw [if_neg z]
    have m := matching76 h R (tight U u) d z
    have a := row105 h (tight U u) w.1
    omega
  have small := sum_le_sum step
  rw [←mass80,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at small
  have upper : ∑ x ∈ add S R, load80 S F x ≤ F.card+48 := by
    by_cases t : T ∈ F <;> simp [t] at small <;> omega
  obtain ⟨a,b⟩ := moments80 F h tight
  have sub : add S R ⊆ univ \ S.pts :=
    fun x p => mem_sdiff.mpr ⟨mem_univ x,(mem_sdiff.mp p).2⟩
  have sum1 := sum_sdiff (f:=load80 S F) sub
  have sum2 := sum_sdiff (f:=fun x => (load80 S F x)^2) sub
  have slope (D : Finset V) (k : ℕ) :
      (2*k+1)*(∑ x ∈ D, load80 S F x) ≤
      (∑ x ∈ D, (load80 S F x)^2) + D.card*(k*(k+1)) := by
    have cc : D.card*(k*(k+1)) = ∑ _x ∈ D, k*(k+1) := by rw [sum_const,smul_eq_mul]
    rw [mul_sum,cc,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    rcases Nat.lt_or_ge k (load80 S F x) with l|l <;> nlinarith
  have u := slope (add S R) 3
  have v := slope ((univ \ S.pts) \ add S R) 7
  have sz : (add S R).card=105 := w.1
  rw [sz] at u
  rw [card_sdiff sub,card_sdiff (subset_univ _),card_univ,h.order_from_row,S.sz,sz] at v
  have top := degree80 F h tight
  rw [b] at sum2
  change (∑ x ∈ (univ \ S.pts) \ add S R, (load80 S F x)^2) + (∑ x ∈ add S R, (load80 S F x)^2) = F.card*(F.card+56) at sum2
  have q : 847*F.card ≤ F.card*(F.card+56)+155364 := by omega
  by_cases ok : F.card ≤ 363
  · exact ok
  have bad : 364 ≤ F.card := by omega
  zify at bad top q
  nlinarith
#print axioms moments80
#print axioms degree80
#print axioms branching80
end Shortcuts.Horizon.Trade
