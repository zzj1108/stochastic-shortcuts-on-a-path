import ContinuumMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section

variable {ι : Type} {n k r : ℕ} {p ε : ℝ}

theorem sub_mean (p : ℝ) (s : List ι) (f g : List ι→ℝ) :
    mean p s (fun l=>f l-g l) = mean p s f-mean p s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons i s ih =>
    simp only [mean]
    rw [ih f g,ih (fun l=>f (i::l)) (fun l=>g (i::l))]
    ring

def discreteState (v : Plan n k) (s : List (Fin k)) :=
  square n (metric (draw v) (1/n) s)
def continuousState (v : Plan n k) (s : List (Fin k)) :=
  area (metric (draw v) 0 s)

theorem toll_bounds (v : Plan n k) (s : List (Fin k)) (hn : 0<n) :
    continuousState v s ≤ discreteState v s+1/(n:ℝ) ∧
    discreteState v s ≤ continuousState v s+1/(n:ℝ)+s.length*(1/(n:ℝ)) := by
  have a : (0:ℝ)≤1/n := by positivity
  have g := quadrature hn (regular (draw v) s a)
  have t : ∀ x y, metric (draw v) 0 s x y≤metric (draw v) (1/n) s x y+0 := by
    intro x y
    rw [add_zero]
    exact maximal (draw v) s (good _ _ le_rfl) (direct _ _ _)
      (fun i hi=>(uses _ le_rfl s i hi).trans a) x y
  have h := defect (draw v) s le_rfl a (good (draw v) s a) (direct _ _ _)
    (fun i hi=>by rw [zero_add];exact uses _ a s i hi)
  unfold continuousState discreteState
  exact ⟨by linarith only [g.1,area_le (regular _ _ le_rfl) (regular _ _ a) t],
    by linarith only [g.2,area_le (regular _ _ a) (regular _ _ le_rfl) h]⟩

theorem relative_grid (v w : Plan n k) (hn : 0<n) (hp : Prob p) :
    energy (draw v) p-energy (draw w) p ≤ value v p-value w p+3*k*p/(n:ℝ) := by
  let f := fun l=>continuousState v l-continuousState w l
  let g := fun l=>discreteState v l-discreteState w l
  have h (l : List (Fin k)) : f l ≤ g l+0+l.length*(3/(n:ℝ)) := by
    cases l with
    | nil => simp [f,g,continuousState,discreteState,metric]
    | cons i l =>
      have a := (toll_bounds v (i::l) hn).1
      have b := (toll_bounds w (i::l) hn).2
      unfold f g
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at b ⊢
      have eq : 3/(n:ℝ)=3*(1/(n:ℝ)) := by ring
      rw [eq]
      linarith only [a,b,show 0≤l.length*(1/(n:ℝ)) by positivity]
  have m := mean_le hp (List.finRange k) h
  unfold f g at m
  rw [sub_mean,sub_mean,List.length_finRange,add_zero] at m
  rw [show 3*k*p/(n:ℝ)=k*p*(3/(n:ℝ)) by ring]
  exact m

/-- Transfer near-optimality, cancelling the empty state before estimating the error. -/
theorem scaled_transfer {v : Plan n k} {u : Layout k} (hr : k≤r*r)
    (hn : 2*r+1≤n) (hp : Prob p) (hv : Near v p ε) (hu : u∈box k) :
    energy (draw v) p ≤ energy u p + k*p*(4*r+7)/(n:ℝ) + ε := by
  obtain ⟨w,hw,h⟩ := distinct_grid hu hr hn
  have a := relative_grid v w (by omega) hp
  have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
    (mul_nonneg (Nat.cast_nonneg k) hp.1)
  have eq : k*p*(4*r+7)/(n:ℝ)=3*k*p/n+k*p*(2*((2*(r:ℝ)+2)/n)) := by ring
  rw [eq]
  linarith only [hv.2 w hw,a,t,move (draw w) u hp]
#print axioms relative_grid
#print axioms scaled_transfer
end
end LimitPath
