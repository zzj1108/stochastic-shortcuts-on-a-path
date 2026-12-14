import Budget
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Fractions
abbrev Pair := ℕ × ℕ
def box (N : ℕ) := Icc 1 N ×ˢ Icc 1 N
def reduced (N : ℕ) := (box N).filter (fun p=>Nat.Coprime p.1 p.2)
def multiples (N d : ℕ) := (box (N/d)).image (fun p=>(p.1*d,p.2*d))
def ratio (p : Pair) : ℝ := (p.1:ℝ)/(p.1+p.2:ℝ)
def grid (N : ℕ) := (reduced N).image ratio
variable {N : ℕ} {p q : Pair}
theorem box_size (N : ℕ) : (box N).card=N^2 := by
  simp [box,card_product,Nat.card_Icc,pow_two]

theorem in_box (h : p∈box N) : (1≤p.1 ∧ p.1≤N) ∧ 1≤p.2 ∧ p.2≤N := by
  simpa only [box,mem_product,mem_Icc] using h

theorem cover (N : ℕ) : box N ⊆ reduced N ∪ (Icc 2 N).biUnion (multiples N) := by
  rintro ⟨a,b⟩ h
  obtain ⟨⟨ha,ua⟩,hb,ub⟩ := in_box h
  change 1≤a at ha;change 1≤b at hb;change a≤N at ua;change b≤N at ub
  by_cases c : a.Coprime b
  · exact mem_union_left _ (mem_filter.mpr ⟨h,c⟩)
  let d := Nat.gcd a b
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  have dp : 0<d := Nat.gcd_pos_of_pos_left b ha
  have ma : d≤a := Nat.le_of_dvd ha da
  have mb : d≤b := Nat.le_of_dvd hb db
  change d≠1 at c
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,ma.trans ua⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(a/d,b/d),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos ma dp,Nat.div_le_div_right ua⟩,
    mem_Icc.mpr ⟨Nat.div_pos mb dp,Nat.div_le_div_right ub⟩⟩,?_⟩
  exact Prod.ext (Nat.div_mul_cancel da) (Nat.div_mul_cancel db)

private theorem series (N : ℕ) (hn : 2≤N) :
    (∑ d∈Icc 2 N, 1/(d:ℝ)^2) ≤ 3/4-1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => norm_num [Icc_self]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have step : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ)-1/((n:ℝ)+1) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith only [step,ih]

private theorem small (N : ℕ) (hn : 2≤N) :
    4*((Icc 2 N).biUnion (multiples N)).card ≤ 3*N^2 := by
  have le : ((Icc 2 N).biUnion (multiples N)).card ≤ ∑ d∈Icc 2 N, (N/d)^2 := by
    apply le_trans card_biUnion_le
    apply sum_le_sum;intro d _
    exact card_image_le.trans (box_size (N/d)).le
  have b : (∑ d∈Icc 2 N, (↑(N/d:ℕ):ℝ)^2) ≤ (N:ℝ)^2 * (3/4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((series N hn).trans (sub_le_self _ (by positivity))) (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum; intro d hd
    have p : (0:ℝ)<d := by exact_mod_cast (show 0<d by have := (mem_Icc.mp hd).1;omega)
    have k : (↑(N/d:ℕ):ℝ)*d ≤ N := by exact_mod_cast (Nat.div_mul_le_self N d)
    have u := pow_le_pow_left₀ (by positivity) k 2
    rw [mul_pow] at u
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact u
  have t : (4:ℝ)*(↑(∑ d∈Icc 2 N, (N/d)^2):ℝ) ≤ 3*(N:ℝ)^2 := by
    push_cast;linarith only [b]
  exact (Nat.mul_le_mul_left 4 le).trans (by exact_mod_cast t)

theorem injective (h : p∈reduced N) (j : q∈reduced N) (eq : ratio p=ratio q) : p=q := by
  obtain ⟨a,c⟩ := mem_filter.mp h
  obtain ⟨b,d⟩ := mem_filter.mp j
  have u : 0<p.1 := (in_box a).1.1
  have v : 0<q.1 := (in_box b).1.1
  unfold ratio at eq
  rw [div_eq_div_iff (by positivity) (by positivity)] at eq
  have t : p.1*q.2=q.1*p.2 := by
    exact_mod_cast (show (p.1:ℝ)*q.2=q.1*p.2 by linarith only [eq])
  have i : p.1 ∣ q.1 := c.dvd_of_dvd_mul_right (t ▸ dvd_mul_right _ q.2)
  have k : q.1 ∣ p.1 := d.dvd_of_dvd_mul_right (t.symm ▸ dvd_mul_right _ p.2)
  have e := Nat.dvd_antisymm i k
  rw [←e] at t
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left u t.symm)

theorem count (N : ℕ) (hn : 2≤N) : N^2 ≤ 4*(grid N).card := by
  have a := (card_le_card (cover N)).trans (card_union_le _ _)
  rw [box_size] at a
  have b := small N hn
  have t : (grid N).card=(reduced N).card :=
    card_image_iff.mpr (fun _ h _ j e => injective h j e)
  omega

#print axioms count
end Fractions
end Reentry
