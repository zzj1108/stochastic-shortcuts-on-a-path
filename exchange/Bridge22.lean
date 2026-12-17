import Rounds22
import Trial22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

theorem scaled (n : ℕ) (hn:7≤n) :
    (n:ℝ)^2*(n-9)<392*trial (T n) (L n) (R n) := by
  have g:=check_all n hn
  unfold test at g
  have t:=trial_exact (T n) (L n) (R n)
  have k:=Int.ofNat_inj.mpr t
  have z : 1≤2*T n:=by have :=(fits hn).1;omega
  push_cast [Nat.cast_sub z] at k
  have l : (n:ℤ)^2*(n-9)<392*trial (T n) (L n) (R n) := by
    linarith only [g,k]
  exact_mod_cast l

theorem refined_floor {es : Net n} {law : Cases n} {e : Chord n}
    (lawful : Law es law) (a : reply es law e) (bg : es.length<3) (hn:7≤n) :
    (n:ℝ)-9<98*avg law (excess e) := by
  obtain ⟨ht,_,room⟩:=fits hn
  have k:=trial_reply lawful a bg room ht
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (n:ℝ))
  linarith only [k,scaled n hn]

#print axioms scaled
#print axioms refined_floor
end Reentry.Exchange
