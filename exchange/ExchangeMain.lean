import Spread22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {e a b : Chord n} {p q r : ℝ} {w : ℕ}

theorem cutoff_trial (hn:106≤n) :
    n^2<4*trial (T n) (L n) (R n) := by
  by_cases h:n=106
  · subst n
    have k:=trial_exact (T 106) (L 106) (R 106)
    rw [show T 106=11 by decide,show L 106=6 by decide,show R 106=7 by decide] at *
    omega
  have d:=scaled n (by omega)
  have g : (107:ℝ)≤n:=by exact_mod_cast (show 107≤n by omega)
  have u : (n:ℝ)^2<4*trial (T n) (L n) (R n) := by
    linarith only [d,mul_le_mul_of_nonneg_left g (sq_nonneg (n:ℝ))]
  exact_mod_cast u

/-- A fixed chord in the floating slot strictly improves each active background. -/
theorem replace_two (es : Net n) (bg : es.length<3) (hn:106≤n)
    (len : span e=2) :
    ∃ f : Chord n, admissible f ∧ f∉es ∧
      ∀ fs : Net n, (∀ g∈fs, g∈es) → saving (e::fs)<saving (f::fs) := by
  obtain ⟨ht,_,room⟩:=fits (show 7≤n by omega)
  obtain ⟨f,ok,miss,_,g⟩:=insert_block es bg room
    (x:=L n) (y:=L n+2*T n) (by omega) (by omega)
  refine ⟨f,ok,miss,?_⟩
  intro fs sub
  have t:=g fs sub
  rw [show L n+2*T n+R n+1=L n+(2*T n+1+R n) by omega] at t
  change trial (T n) (L n) (R n) ≤ marginal f fs at t
  have k:=cutoff_trial hn
  have h:=upper e fs
  have y:=span_bound (e:=e) ((admissible_span e).mpr len.ge) fs
  have v : n^2*(residual e fs-1)≤n^2 := by
    simpa using Nat.mul_le_mul_left (n^2) (show residual e fs-1≤1 by omega)
  unfold marginal at t h
  omega

theorem no_two (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:106≤n) :
    3≤span e := by
  have g:=trial_reply (iid_law a b hp hu) (best_reply opt hp)
    (by simp : [a,b].length<3) (fits (show 7≤n by omega)).2.2 (fits (show 7≤n by omega)).1
  have t : avg (iid a b p) (excess e)≤avg (iid a b p) (fun _=> (↑(span e-1):ℝ)) :=
    avg_mono (iid_law a b hp hu).support (fun fs _=>span_cost opt.1.1 fs)
  rw [avg_const (iid_law a b hp hu)] at t
  have z : (n:ℝ)^2<4*trial (T n) (L n) (R n):=by exact_mod_cast cutoff_trial hn
  by_contra! bad
  have w : (↑(span e-1):ℝ)≤1:=by exact_mod_cast (show span e-1≤1 by omega)
  linarith only [g,z,mul_le_mul_of_nonneg_left (t.trans w) (sq_nonneg (n:ℝ))]

theorem all_lengths (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n) :
    n+89<98*span e ∧ n+89<98*span a ∧ n+89<98*span b :=
  ⟨long opt hp hu hn,long opt.flip hp hu hn,long opt.swap.flip hp hu hn⟩

/-- The final observation must itself pass the separation test. -/
theorem return_test (ok : legal e a b)
    (hp:0<p) (pq:p<q) (qr:q<r) (hu:r≤1) (hn:7≤n)
    (start : Best (feasible n) (triple e a b) p)
    (_loss : ¬Best (feasible n) (triple e a b) q)
    (finish : Best (feasible n) (triple e a b) r)
    (packed : ¬Four (Site e a b) w) :
    n+89<98*span e ∧ (98*r-97)*n<294*(w:ℝ)+107 := by
  have hr:=hp.trans (pq.trans qr)
  refine ⟨long ⟨ok,start⟩ hp ((pq.trans qr).le.trans hu) hn,?_⟩
  exact lt_of_not_ge fun h=>packed (four_sites ⟨ok,finish⟩ hr hu hn h)

#print axioms cutoff_trial
#print axioms replace_two
#print axioms no_two
#print axioms all_lengths
#print axioms four_sites
#print axioms return_test
end Reentry.Exchange
