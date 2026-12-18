import ObstructionMain
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Shortcuts.Horizon.Split
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Net V} {b : ℕ} (s : Split G b)
variable {r a c x y : V}

def hits (U : Finset V) (z : V) := (s.C z ∩ U).card
theorem sum_hits (U B : Finset V) (sub : U ⊆ B) (parent : ∀ z ∈ B, s.B z = B)
    (f : V → ℕ) (same : ∀ z ∈ B, ∀ w ∈ s.C z, f w = f z) :
    ∑ z ∈ B, s.hits U z * f z = s.d * ∑ y ∈ U, f y := by
  have e (z : V) : s.hits U z * f z =
      ∑ w ∈ U, if z ∈ s.C w then f z else 0 := by
    have et : U.filter (fun w => z ∈ s.C w) = s.C z ∩ U := by
      ext w
      rw [mem_filter,mem_inter,s.C_symm z w,and_comm]
    rw [←sum_filter,et,sum_const,smul_eq_mul,hits]
  simp_rw [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro w p
  have m : w ∈ s.B w := by rw [parent w (sub p)]; exact sub p
  have n : s.C w ⊆ B := (parent w (sub p)) ▸ s.sub w
  have h : B.filter (fun z => z ∈ s.C w) = s.C w := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp fun t => n t)
  rw [← sum_filter,h]
  calc
    _ = ∑ _z ∈ s.C w, f w := sum_congr rfl (same w (sub p))
    _ = _ := by simp [s.C_card m]

theorem average (U B : Finset V) (sub : U ⊆ B) (parent : ∀ z ∈ B, s.B z = B)
    (cU : U.card = s.d) (cB : B.card = 56) (q : ℕ) :
    (∑ z ∈ U, (s.C z \ U).card) + (2*q+1)*s.d ≤ s.d*s.d + b*q*(q+1) := by
  have t := s.sum_hits U B sub parent (fun _ => 1) (fun _ _ _ _ => rfl)
  simp only [mul_one,sum_const,smul_eq_mul,cU] at t
  have v := s.sum_hits U B sub parent (s.hits U)
    (fun z _ w p => by rw [hits,hits,s.C_eq p])
  have pt (n : ℕ) : (2*q+1)*n ≤ n*n + q*(q+1) := by
    by_cases l : n ≤ q
    · exact_mod_cast (show (2*(q:ℤ)+1)*n ≤ (n:ℤ)*n + q*(q+1:ℤ) by nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-n by omega) (show 0 ≤ (q:ℤ)-n+1 by omega)])
    · exact_mod_cast (show (2*(q:ℤ)+1)*n ≤ (n:ℤ)*n + q*(q+1:ℤ) by nlinarith [show (0:ℤ) ≤ (↑n-(q:ℤ))*(↑n-q-1) from mul_nonneg (by omega) (by omega)])
  have z := sum_le_sum (s:=B) (fun i _ => pt (s.hits U i))
  rw [← mul_sum,t,sum_add_distrib,v,sum_const,smul_eq_mul,cB,← s.sized] at z
  have k : (∑ z ∈ U, (s.C z \ U).card) + (∑ z ∈ U, s.hits U z) = s.d*s.d := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _z ∈ U, s.d := by
        apply sum_congr rfl
        intro i hi
        have p : i ∈ s.B i := by rw [parent i (sub hi)];exact sub hi
        rw [hits,card_sdiff_add_card_inter,s.C_card p]
      _ = _ := by simp [cU]
  have pos : 0 < s.d := Nat.pos_of_ne_zero (fun zero => by have := s.sized;rw [zero,mul_zero] at this;omega)
  have l : (2*q+1)*s.d ≤ (∑ z ∈ U, s.hits U z) + b*q*(q+1) := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [z]
  omega
#print axioms sum_hits
#print axioms average
end Shortcuts.Horizon.Split
