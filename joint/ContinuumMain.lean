import Return
import Motion
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Filter Topology

theorem affine_two (u w : Layout 2) :
    ∃ s t : ℝ, ∀ p : ℝ, energy u p - energy w p = p*((1-p)*s+p*t) := by
  let h := fun l=>area (metric u 0 l) - area (metric w 0 l)
  refine ⟨h [0]+h [1],h [0,1],?_⟩
  intro p
  rw [energy,energy,show List.finRange 2 = [0,1] from rfl]
  simp only [mean,h,metric]
  ring

theorem no_two {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hd : 0<d) :
    ¬ Pattern 2 a b c d := by
  rintro ⟨u,w,h1,h2,hw,hm⟩
  obtain ⟨s,t,h⟩ := affine_two u w
  let F := fun x : ℝ=>(1-x)*s+x*t
  have l (x : ℝ) (hx : 0<x) (hopt : Best u x) : F x ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hx
    rw [show x*F x=energy u x - energy w x from (h x).symm]
    exact sub_nonpos.mpr (hopt.2 w hw)
  have m : 0<F b := by
    by_contra! z
    have y := mul_nonpos_of_nonneg_of_nonpos (ha.trans hab).le z
    rw [show b*F b=energy u b - energy w b from (h b).symm] at y
    linarith only [y,hd,hm]
  have x := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc.le) (l a ha h1)
  have y := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (l c (ha.trans (hab.trans hbc)) h2)
  have z := mul_pos (sub_pos.mpr (hab.trans hbc)) m
  unfold F at x y z
  linarith only [x,y,z]

theorem no_two_limit {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c≤1)
    (hd : 0<d) : ¬ Asymptotic 2 a b c d := by
  rw [← iff_limit 2 d ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,hc⟩]
  exact no_two ha hab hbc hd

theorem separated {n k : ℕ} {v z : Plan n k} {b d ε : ℝ} (hn : 0<n) (hb : Prob b)
    (loss : value z b + d ≤ value v b + ε) :
    d-ε ≤ b*motion (draw v) (draw z) := by
  linarith only [loss,finite_move v z hn hb]

theorem collapsing {k : ℕ} {n : ℕ→ℕ} {v z : ∀ j, Plan (n j) k} {p : ℕ→ℝ}
    (hn : Tendsto n atTop atTop) (hp : ∀ j, Prob (p j))
    (h : Tendsto (fun j=>motion (draw (v j)) (draw (z j))) atTop (𝓝 0)) :
    Tendsto (fun j=>|value (v j) (p j)-value (z j) (p j)|) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _=>abs_nonneg _) ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact (finite_motion _ _ hj (hp j)).trans (mul_le_of_le_one_left
    (by unfold motion total;apply List.sum_nonneg;intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        unfold shift;positivity) (hp j).2)
#print axioms affine_two
#print axioms no_two_limit
#print axioms separated
#print axioms collapsing
end
end LimitPath
