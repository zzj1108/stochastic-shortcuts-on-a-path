import Model
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
variable {ι : Type} {p a b : ℝ}

def Prob (p : ℝ) := 0≤p ∧ p≤1
/-- Average over independent activations in the supplied list of labels. -/
def mean (p : ℝ) : List ι → (List ι → ℝ) → ℝ
  | [], f => f []
  | i::s, f => (1-p)*mean p s f + p*mean p s (fun t=>f (i::t))

theorem mean_le (hp : Prob p) (s : List ι) {f g : List ι → ℝ}
    (h : ∀ l, f l ≤ g l + a + l.length*b) :
    mean p s f ≤ mean p s g + a + s.length*p*b := by
  induction s generalizing a f g with
  | nil => simpa [mean] using h []
  | cons i s ih =>
    have z := ih h
    have r : mean p s (fun t=>f (i::t)) ≤ mean p s (fun t=>g (i::t)) + (a+b) + s.length*p*b := by
      apply ih
      intro l
      have q := h (i::l)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at q
      linarith
    simp only [mean,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left r hp.1]

theorem mean_cont {X : Type} [TopologicalSpace X] (s : List ι) {q : X→ℝ} (hq : Continuous q)
    {f : X→List ι→ℝ} (h : ∀ l, Continuous fun x=>f x l) :
    Continuous fun x=>mean (q x) s (f x) := by
  induction s generalizing f with
  | nil => exact h []
  | cons i s ih =>
    exact ((continuous_const.sub hq).mul (ih h)).add
      (hq.mul (ih (f:=fun x t=>f x (i::t)) fun l=>h (i::l)))

variable {k n : ℕ} {u v : Layout k}

def energy (u : Layout k) (p : ℝ) : ℝ := mean p (List.finRange k) fun s=>area (metric u 0 s)
def value (v : Plan n k) (p : ℝ) : ℝ :=
  mean p (List.finRange k) fun s=>square n (metric (draw v) (1/n) s)

theorem state_move (u v : Layout k) (s : List (Fin k)) :
    area (metric u 0 s) ≤ area (metric v 0 s) + s.length * (2*dist u v) := by
  apply area_le (regular _ _ le_rfl) (regular _ _ le_rfl)
  refine defect v s le_rfl (by positivity) (good u s le_rfl) (direct u 0 s) ?_
  intro i hi
  have m := dist_le_pi_dist v u i
  rw [dist_comm v u,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at m
  let d := metric u 0 s
  have h := good u s (le_refl (0:ℝ))
  have t := h.tri (v i).1 (u i).1 (v i).2
  have r := h.tri (u i).1 (u i).2 (v i).2
  linarith only [t,r,uses u le_rfl s i hi,m.1,m.2,direct u 0 s (v i).1 (u i).1,
    direct u 0 s (u i).2 (v i).2,abs_sub_comm (u i).2 (v i).2]

theorem move (u v : Layout k) (hp : Prob p) :
    energy u p ≤ energy v p + k*p*(2*dist u v) := by
  simpa only [energy,add_zero,List.length_finRange] using
    mean_le hp (List.finRange k) (a:=0) (b:=2*dist u v) (f:=fun s=>area (metric u 0 s))
      (g:=fun s=>area (metric v 0 s)) (by intro l;rw [add_zero];exact state_move u v l)

theorem state_cont (s : List (Fin k)) : Continuous fun u : Layout k=>area (metric u 0 s) := by
  suffices LipschitzWith (s.length*2) (fun u : Layout k=>area (metric u 0 s)) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
  have h := state_move v u s
  rw [dist_comm v u] at h
  rw [abs_le]
  constructor <;> linarith [state_move u v s]

theorem cont_energy {X : Type} [TopologicalSpace X] {u : X→Layout k} {q : X→ℝ}
    (hu : Continuous u) (hq : Continuous q) : Continuous fun x=>energy (u x) (q x) :=
  mean_cont (List.finRange k) hq (f:=fun x s=>area (metric (u x) 0 s))
    fun s=>(state_cont s).comp hu

theorem grid_lower (v : Plan n k) (hn : 0<n) (hp : Prob p) :
    energy (draw v) p ≤ value v p+1/(n:ℝ) := by
  let f := fun s=>area (metric (draw v) 0 s)
  let g := fun s=>square n (metric (draw v) (1/n) s)
  have h (s : List (Fin k)) : f s ≤ g s+1/(n:ℝ)+s.length*(0:ℝ) := by
    have a : (0:ℝ)≤1/n := by positivity
    rw [mul_zero,add_zero]
    refine le_trans ?_ (quadrature hn (regular (draw v) s a)).1
    have t : ∀ x y, metric (draw v) 0 s x y≤metric (draw v) (1/n) s x y+0 := by
      intro x y
      rw [add_zero]
      exact maximal (draw v) s (good _ _ le_rfl) (direct _ _ _)
        (fun i hi=>(uses _ le_rfl s i hi).trans a) x y
    simpa only [add_zero,f] using area_le (regular _ _ le_rfl) (regular _ _ a) t
  simpa only [mul_zero,add_zero] using mean_le hp (List.finRange k) h

theorem grid_upper (v : Plan n k) (hn : 0<n) (hp : Prob p) :
    value v p ≤ energy (draw v) p+1/(n:ℝ)+k*p*(1/n) := by
  let f := fun s=>square n (metric (draw v) (1/n) s)
  let g := fun s=>area (metric (draw v) 0 s)
  have h (s : List (Fin k)) : f s ≤ g s+1/(n:ℝ)+s.length*(1/(n:ℝ)) := by
    have a : (0:ℝ)≤1/n := by positivity
    have t := defect (draw v) s le_rfl a (good (draw v) s a) (direct _ _ _)
      (fun i hi=>by rw [zero_add];exact uses _ a s i hi)
    have m := area_le (regular _ _ a) (regular _ _ le_rfl) t
    unfold f g
    linarith only [m,(quadrature hn (regular (draw v) s a)).2]
  simpa only [List.length_finRange] using mean_le hp (List.finRange k) h
#print axioms mean_le
#print axioms move
#print axioms cont_energy
#print axioms grid_lower
#print axioms grid_upper
end
end LimitPath
