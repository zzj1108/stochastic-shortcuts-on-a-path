import LimitSet
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Ends.Sieve
open Filter Topology Finset
open scoped Classical
variable {p n a b N : ℕ} {S : Finset ℕ}

def bad (p : ℕ) := p.Prime ∧ (p%8=3 ∨ p%8=5)
def onlyBad (S : Finset ℕ) := ∀ p∈S, bad p
def weight (p : ℕ) : ℝ := 1/p
def mass (S : Finset ℕ) := ∑ p ∈ S, weight p

theorem nonsquare (u : bad p) (z w : ℤ) (h : (p:ℤ) ∣ Pell.norm z w) :
    (p:ℤ)*(p:ℤ) ∣ Pell.norm z w := by
  letI : Fact p.Prime := ⟨u.1⟩
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  unfold Pell.norm at g;push_cast at g
  have no : ¬IsSquare (2:ZMod p) := by
    have := u.2
    rw [ZMod.exists_sq_eq_two_iff (by omega)];omega
  have d : (w:ZMod p)=0 := by
    by_contra h
    apply no
    refine ⟨(z:ZMod p)/w,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero h h)]
    exact (sub_eq_zero.mp g).symm
  have e : (z:ZMod p)=0 := by rw [d] at g;simpa using g
  have dw := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp d
  have dz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
  exact dvd_sub (mul_dvd_mul dz dz) (dvd_mul_of_dvd_right (mul_dvd_mul dw dw) 2)

theorem factor (h : n%8=3) : ∃ p, bad p ∧ p ∣ n := by
  have dich (m : ℕ) : 2∣m ∨ m%8=1 ∨ m%8=7 ∨ ∃ p, bad p ∧ p ∣ m := by
    induction m using Nat.recOnMul with
    | h0 => simp
    | h1 => simp
    | hp p t =>
      by_cases r : 2∣p ∨ p%8=1 ∨ p%8=7
      · tauto
      · exact Or.inr (Or.inr (Or.inr ⟨p,⟨t,by omega⟩,dvd_refl _⟩))
    | h i j hi hj =>
      have u (g : ∃ p, bad p ∧ p∣i*j) : 2∣i*j ∨ i*j%8=1 ∨ i*j%8=7 ∨ ∃ p, bad p ∧ p ∣ i*j :=
        Or.inr (Or.inr (Or.inr g))
      rcases hi with l|l|l|⟨p,k,d⟩
      · exact Or.inl (dvd_mul_of_dvd_left l _)
      · rcases hj with r|r|r|⟨p,k,d⟩
        · exact Or.inl (dvd_mul_of_dvd_right r _)
        · right;left;rw [Nat.mul_mod,l,r]
        · right;right;left;rw [Nat.mul_mod,l,r]
        · exact u ⟨p,k,dvd_mul_of_dvd_right d _⟩
      · rcases hj with r|r|r|⟨p,k,d⟩
        · exact Or.inl (dvd_mul_of_dvd_right r _)
        · right;right;left;rw [Nat.mul_mod,l,r]
        · right;left;rw [Nat.mul_mod,l,r]
        · exact u ⟨p,k,dvd_mul_of_dvd_right d _⟩
      · exact u ⟨p,k,dvd_mul_of_dvd_left d _⟩
  rcases dich n with d|d|d|d <;> first | exact d | omega

theorem odd_product (s : onlyBad S) : (∏ p ∈ S, p)%2=1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p a ha ih =>
    have v := (s p (mem_insert_self ..)).2
    have t := ih (fun q h => s q (mem_insert_of_mem h))
    rw [prod_insert ha,Nat.mul_mod,t,show p%2=1 by omega]

def slice (a b N p : ℕ) := (range N).filter fun i => p ∣ a+b*i

theorem filter_bound (pp : p.Prime) (np : ¬p∣b) (small : p≤N) :
    ((slice a b N p).card:ℝ) ≤ (2*N)*weight p := by
  have u (i j : ℕ) (hi : i ∈ slice a b N p) (hj : j ∈ slice a b N p) (eq : i/p=j/p)
      (h : i<j) : False := by
    have dv : p∣b*(j-i) := by
      rw [Nat.mul_sub_left_distrib,←Nat.add_sub_add_left a (b*j) (b*i)]
      exact Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have u := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((pp.dvd_mul.mp dv).resolve_left np)
    have l := Nat.mod_add_div i p;have m := Nat.mod_add_div j p
    rw [eq] at l; have v := Nat.mod_lt j pp.pos;omega
  have w : (slice a b N p).card≤(range (N/p+1)).card := by
    refine card_le_card_of_injOn (fun i => i/p) (fun i h => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp h).1).le))) ?_
    intro i g j h e
    rcases lt_trichotomy i j with d|d|d
    · exact (u i j g h e d).elim
    · exact d
    · exact (u j i h g e.symm d).elim
  rw [card_range] at w
  have size : (slice a b N p).card*p≤2*N := by
    have q := Nat.mul_le_mul_right p w
    rw [Nat.add_mul,one_mul] at q;have := Nat.div_mul_le_self N p;omega
  rw [weight,←mul_div_assoc,mul_one,le_div_iff₀ (show 0<(p:ℝ) by exact_mod_cast pp.pos)]
  exact_mod_cast size

theorem large_bound (pp : p.Prime) (ha : 0<a) (hb : 0<b) (hn : 0<N) :
    ((slice a b N p).card:ℝ) ≤ (((a+b:ℕ):ℝ)*N)*weight p := by
  have val (i : ℕ) (u : i∈slice a b N p) : p*((a+b*i)/p)=a+b*i :=
    Nat.mul_div_cancel' (mem_filter.mp u).2
  have w : (slice a b N p).card≤(Icc 1 ((a+b)*N/p)).card := by
    apply card_le_card_of_injOn (fun i => (a+b*i)/p)
    · intro i h
      have v := val i h
      have l := mem_range.mp (mem_filter.mp h).1
      apply mem_Icc.mpr
      constructor
      · by_contra! q;rw [Nat.lt_one_iff.mp q,mul_zero] at v;omega
      · rw [Nat.le_div_iff_mul_le pp.pos,mul_comm,v];nlinarith
    · intro i g j h e
      have eq := congrArg (p*·) e;dsimp only at eq;rw [val i g,val j h] at eq
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel eq)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at w
  rw [weight,←mul_div_assoc,mul_one,le_div_iff₀ (show 0<(p:ℝ) by exact_mod_cast pp.pos)]
  exact_mod_cast (Nat.le_div_iff_mul_le pp.pos).mp w

end Ends.Sieve
