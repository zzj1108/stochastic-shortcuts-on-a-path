import Reciprocal
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Ends.Sieve
open Filter Topology Finset
open scoped Classical
variable {p n a b N : ℕ} {S : Finset ℕ}

variable {M : ℕ} {A : Finset ℕ}
def protects (A : Finset ℕ) (N : ℕ) :=
  ∀ a∈A, 0<a ∧ a≤N ∧ ∀ p, bad p → p∣a → p*p∣a

def img (A : Finset ℕ) (M p : ℕ) :=
  (A.filter (fun n => ¬p∣n)).image (fun n => (p*n)%M)

private theorem pack1 (c : protects A N) (h : bad p) (mn : N<M) :
    A.card≤ N/p + p*(img A M p).card := by
  have pp := h.1.pos
  have less : (A.filter (fun n => p∣n)).card ≤ (Icc 1 (N/p)).card := by
    refine card_le_card_of_injOn (fun n => n/p) ?_ ?_
    · intro i u
      obtain ⟨a,d⟩ := mem_filter.mp u
      have v := c i a
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le pp).mpr (by rw [one_mul];exact Nat.le_of_dvd v.1 d),
        Nat.div_le_div_right v.2.1⟩
    · intro i u j v e
      have t := congrArg (p*·) e;dsimp only at t
      rwa [Nat.mul_div_cancel' (mem_filter.mp u).2,Nat.mul_div_cancel' (mem_filter.mp v).2] at t
  rw [Nat.card_Icc,Nat.add_sub_cancel] at less
  have y : (A.filter fun n => ¬p∣n).card ≤ (range p ×ˢ img A M p).card := by
    refine card_le_card_of_injOn (fun i => (p*i/M,p*i%M)) ?_ ?_
    · intro i u
      have v := (c i (mem_filter.mp u).1).2.1
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        ((Nat.mul_lt_mul_left pp).mpr (v.trans_lt mn))),mem_image.mpr ⟨i,u,rfl⟩⟩
    · intro i u j v e
      simp only [Prod.mk.injEq] at e
      have x := Nat.mod_add_div (p*i) M; rw [e.1,e.2,Nat.mod_add_div] at x
      exact Nat.eq_of_mul_eq_mul_left pp x.symm
  rw [card_product,card_range] at y
  rw [←filter_card_add_filter_neg_card_eq_card (s:=A) (fun i => p∣i)]
  exact Nat.add_le_add less y

private theorem pack2 (c : protects A N) (m : 0<M)
    (s : onlyBad S) (dv : ∀ p∈S, p*p∣M) :
    (∑ p∈S, (img A M p).card)≤M := by
  have dis : (↑S : Set ℕ).PairwiseDisjoint (img A M) := by
    intro p u q v e
    apply disjoint_left.mpr
    intro r g h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp g
    obtain ⟨j,hj,k⟩ := mem_image.mp h
    have a := dv p u
    have i0 := (mem_filter.mp hi).2
    have d : q*j ≡ p*i [MOD M] := k
    have x : p∣q*j := (d.dvd_iff (dvd_trans (dvd_mul_right p p) a)).mpr (dvd_mul_right p i)
    have y : p∣j := ((s p u).1.dvd_mul.mp x).resolve_left
      (fun z => e ((Nat.prime_dvd_prime_iff_eq (s p u).1 (s q v).1).mp z))
    have g := (c j (mem_filter.mp hj).1).2.2 p (s p u) y
    exact i0 (Nat.dvd_of_mul_dvd_mul_left (s p u).1.pos ((d.dvd_iff a).mp (dvd_mul_of_dvd_right g q)))
  rw [←card_biUnion dis]
  have sub : S.biUnion (img A M)⊆range M := by
    intro n h
    obtain ⟨p,_,t⟩ := mem_biUnion.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (Nat.mod_lt _ m)
  simpa using card_le_card sub

theorem scarcity {δ : ℝ} (d : 0<δ) :
    ∃ B, ∀ n : ℕ, B≤n → ∀ A, protects A n → (A.card:ℝ)<δ*n := by
  obtain ⟨S,ok,l,g⟩ := far (4/δ) ⌈2/δ⌉₊
  let b := ∏ p ∈ S, p*p
  have bp : 0<b := prod_pos fun p h => Nat.mul_pos (ok p h).1.pos (ok p h).1.pos
  refine ⟨b,fun n hn A a => ?_⟩
  let m := b*(n/b+1)
  have q := Nat.mod_add_div n b
  have r := Nat.mod_lt n bp
  have lo : n<m := by unfold m;rw [Nat.mul_add,mul_one];omega
  have up : m≤2*n := by unfold m;rw [Nat.mul_add,mul_one];omega
  have dv (p : ℕ) (h : p∈S) : p*p∣m :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i => i*i) h) _
  have y := pack2 a (by omega : 0<m) ok dv
  by_contra! high
  have low (p : ℕ) (h : p∈S) : (δ*n/2)*weight p≤(img A m p).card := by
    have pp := (ok p h).1.pos
    have pr : 0<(p:ℝ) := by exact_mod_cast pp
    have sz : 2/δ<(p:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast l p h)
    have x : (A.card:ℝ)≤((n/p:ℕ):ℝ)+p*((img A m p).card:ℝ) := by exact_mod_cast pack1 a (ok p h) lo
    have z : ((n/p:ℕ):ℝ)*p≤n := by exact_mod_cast Nat.div_mul_le_self n p
    have j : 2*((n/p:ℕ):ℝ)≤δ*n := by
      linarith only [mul_le_mul_of_nonneg_left z d.le,mul_le_mul_of_nonneg_left
        ((div_lt_iff₀ d).mp sz).le (Nat.cast_nonneg (α:=ℝ) (n/p))]
    rw [weight,←mul_div_assoc,mul_one,div_le_iff₀ pr]
    linarith only [j,x,high]
  have lc : δ*n/2*mass S≤((∑ p∈S,(img A m p).card : ℕ):ℝ) := by
    rw [mass,mul_sum,Nat.cast_sum];exact sum_le_sum low
  have rc : ((∑ p∈S,(img A m p).card : ℕ):ℝ)≤2*n := by exact_mod_cast y.trans up
  have np : 0<(n:ℝ) := by exact_mod_cast bp.trans_le hn
  linarith only [lc,rc,mul_lt_mul_of_pos_left ((div_lt_iff₀ d).mp g) np]

#print axioms scarcity
end Ends.Sieve
