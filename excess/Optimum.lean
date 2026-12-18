import Energy
import Rounding
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
variable {n k r : ℕ} {p ε : ℝ} {u : Layout k} {v : Plan n k}

def Best (u : Layout k) (p : ℝ) :=
  u∈box k ∧ ∀ w∈box k, energy u p ≤ energy w p
def Near (v : Plan n k) (p ε : ℝ) :=
  Legal v ∧ ∀ w : Plan n k, Legal w → value v p ≤ value w p + ε

theorem best_exists (k : ℕ) (p : ℝ) : ∃ u : Layout k, Best u p := by
  obtain ⟨u,hu,h⟩ := (compact_box k).exists_isMinOn ⟨_,origin k⟩
    (cont_energy continuous_id (continuous_const (y:=p))).continuousOn
  exact ⟨u,hu,fun _ hw=>h hw⟩

theorem finite_exists (hr : k≤r*r) (hn : 2*r+1≤n) (p : ℝ) :
    ∃ v : Plan n k, Near v p 0 := by
  classical
  obtain ⟨t,ht,_⟩ := distinct_grid (origin k) hr hn
  let S := Finset.univ.filter (@Legal n k)
  have z (w : Plan n k) : w∈S ↔ Legal w := by simp [S]
  obtain ⟨v,hv,h⟩ := Finset.exists_min_image S (fun w=>value w p) ⟨t,(z t).mpr ht⟩
  exact ⟨v,(z v).mp hv,fun w hw=>by rw [add_zero];exact h w ((z w).mpr hw)⟩

theorem recovery (hr : k≤r*r) (hn : 2*r+1≤n) (hu : u∈box k) :
    ∃ w : Plan n k, Legal w ∧ dist (draw w) u ≤ (2*(r:ℝ)+2)/n ∧
    ∀ p, Prob p → value w p ≤ energy u p + (1+k*p*(4*r+5))/(n:ℝ) := by
  obtain ⟨w,hw,h⟩ := distinct_grid hu hr hn
  refine ⟨w,hw,h,?_⟩
  intro p hp
  have t := grid_upper w (by omega) hp
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
    (mul_nonneg (Nat.cast_nonneg k) hp.1)
  have eq : (1+k*p*(4*r+5))/(n:ℝ) =
      1/(n:ℝ)+k*p*(1/n)+k*p*(2*((2*(r:ℝ)+2)/n)) := by ring
  rw [eq]
  linarith only [t,a,move (draw w) u hp]

theorem comparison (hr : k≤r*r) (hn : 2*r+1≤n) (hp : Prob p) (hv : Near v p ε)
    (hu : u∈box k) : value v p ≤ energy u p + (1+k*p*(4*r+5))/(n:ℝ) + ε := by
  obtain ⟨w,hw,_,h⟩ := recovery hr hn hu
  exact (hv.2 w hw).trans (add_le_add_right (h p hp) ε)

theorem optimal_bounds (hr : k≤r*r) (hn : 2*r+1≤n) (hp : Prob p) (hv : Near v p 0)
    (hu : Best u p) :
    -(1/(n:ℝ)) ≤ value v p - energy u p ∧
    value v p - energy u p ≤ (1+k*p*(4*r+5))/(n:ℝ) := by
  constructor
  · linarith only [hu.2 _ (drawn hv.1),grid_lower v (by omega) hp]
  · linarith only [comparison hr hn hp hv hu.1]

theorem near_bound (hr : k≤r*r) (hn : 2*r+1≤n) (hp : Prob p) (hv : Near v p ε)
    (hu : u∈box k) :
    energy (draw v) p ≤ energy u p + (2+k*p*(4*r+5))/(n:ℝ) + ε := by
  have eq : (2+k*p*(4*r+5))/(n:ℝ) = 1/(n:ℝ)+(1+k*p*(4*r+5))/(n:ℝ) := by ring
  rw [eq]
  linarith only [comparison hr hn hp hv hu,grid_lower v (by omega) hp]

/-- A strict comparison between continuum layouts excludes a whole neighbourhood
from near-optimality on the finite paths. -/
theorem exclude {w : Layout k} (hr : k≤r*r) (hn : 2*r+1≤n) (hp : Prob p)
    (hu : u∈box k) (h : energy u p + (2+k*p*(4*r+5))/(n:ℝ) + ε +
      k*p*(2*dist w (draw v)) < energy w p) : ¬ Near v p ε := by
  intro hv
  linarith only [h,move w (draw v) hp,near_bound hr hn hp hv hu]
#print axioms best_exists
#print axioms finite_exists
#print axioms recovery
#print axioms optimal_bounds
#print axioms near_bound
#print axioms exclude
end
end LimitPath
