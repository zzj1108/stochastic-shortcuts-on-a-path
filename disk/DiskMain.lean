import Classify29
import Residual29
import Truncate29
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p : ℝ} {u : Trio}

/-- Complex evaluation of the endpoint expansion. -/
def base29 (p : ℝ) := embed29 (position28 p 0)
def polySites29 (k : ℕ) (p : ℝ) : C4 := base29 p + (p:ℂ)^2 • partial29 k p

theorem sites_embed29 (hp : Range29 p) :
    embed29 (site29 p) = base29 p + (p:ℂ)^2 • branch29 p := by
  rw [←real_spec29 hp.1.le hp.2]
  simp only [site29,base29,embed29,position28,Prod.fst_zero,Prod.snd_zero,Prod.smul_mk,
    Prod.mk_add_mk,smul_eq_mul,Prod.mk.injEq]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem series_sites29 (hp : 0<p) (hq : p≤1/8) :
    HasSum (fun n => (p:ℂ)^(n+2) • diskSeries29.coeff n) (embed29 (site29 p)-base29 p) := by
  rw [sites_embed29 ⟨hp,hq⟩,add_sub_cancel_left]
  have t:=series29 (p:=(p:ℂ)) ((coe_norm29 hp.le).trans_lt (show p<251/2000 by linarith))
  have k : (fun n : ℕ => (p:ℂ)^(n+2) • diskSeries29.coeff n) =
      (fun n : ℕ => (p:ℂ)^2 • (p:ℂ)^n • diskSeries29.coeff n) := by
    funext n
    rw [add_comm n 2,pow_add,mul_smul]
  rw [k]
  exact t.const_smul ((p:ℂ)^2)

theorem sites_bound29 (hp : 0<p) (hq : p≤1/8) (k : ℕ) :
    ‖embed29 (site29 p)-polySites29 k p‖ ≤ 4*p^2*((2000/251)*p)^k/(1-(2000/251)*p) := by
  rw [polySites29,sites_embed29 ⟨hp,hq⟩,add_sub_add_left_eq_sub,←smul_sub,norm_smul,
    norm_pow,coe_norm29 hp.le]
  have h:=truncation29 (p:=(p:ℂ)) ((coe_norm29 hp.le).trans_lt (show p<251/2000 by linarith)) k
  rw [coe_norm29 hp.le] at h
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg p)).trans
  exact le_of_eq (by ring)

theorem global_series29 (hp : Narrow p) (o : Best u p) :
    aligned29 p u ∧
    (∀ n, ‖position28 p (iterate28 n p) - site29 p‖ ≤ 4*p^2*(31/4*p)^n) ∧
    (∀ k, ‖embed29 (site29 p)-polySites29 k p‖ ≤ 4*p^2*((2000/251)*p)^k/(1-(2000/251)*p)) ∧
    (∀ r : ℝ, Four23 u r ↔ r<spacing29 p) :=
  ⟨(classify29 hp o.1).mp o,orbit_sites29 (narrow_range29 hp),
    sites_bound29 hp.1 (by linarith [hp.2]),fun _=>best_spacing29 hp o⟩

#print axioms series_sites29
#print axioms sites_bound29
#print axioms global_series29
end
end LimitPath

