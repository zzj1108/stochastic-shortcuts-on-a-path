import LawReal
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Finset
namespace PathLaw

def stepSize : ℝ := R-1
local notation "θ" => stepSize
theorem stepBounds : 0<θ ∧ θ<1/2 := by unfold stepSize; constructor <;> linarith [rb.1,rb.2]
theorem stepSq : θ^2+2*θ-1=0 := by unfold stepSize; nlinarith [rsq]
theorem stepInv : θ*(2+θ)=1 := by nlinarith [stepSq]

def floors (n : ℕ) (u : ℝ) := ∑ k ∈ range n, (⌊u+k*θ⌋₊:ℝ)
def drift (n : ℕ) (u : ℝ) := ∑ k ∈ range n, (Int.fract (u+k*θ)-1/2)

private theorem count_floor {n : ℕ} {w : ℝ} (hw : 0≤w) (hn : w<(n:ℝ)+1) :
    (∑ j ∈ range n, if (j:ℝ)+1 ≤ w then (1:ℝ) else 0) = (⌊w⌋₊:ℝ) := by
  have h : ⌊w⌋₊≤n := by
    have hh := lt_of_le_of_lt (Nat.floor_le hw) hn
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have eq : (range n).filter (fun j : ℕ => (j:ℝ)+1≤w) = range ⌊w⌋₊ := by
    ext i
    simp only [mem_filter,mem_range]
    have iff : (i:ℝ)+1≤w ↔ i+1≤⌊w⌋₊ := by rw [Nat.le_floor_iff hw];push_cast;rfl
    rw [iff];omega
  rw [sum_boole,eq,card_range]

private theorem sum_lin (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ))=(n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

/-- Count lattice points with the axes exchanged. The remainder v takes care
of strictness when the line happens to pass through a lattice point. -/
theorem floor_reciprocity {u v : ℝ} {n m : ℕ} (hu : 0≤u) (hu' : u<1)
    (hv : 0≤v) (hv' : v<1) (he : u+(n:ℝ)*θ=m+v) :
    floors n u = (m:ℝ)*(m-1)+floors m (v*(2+θ)) := by
  have p := stepBounds.1
  let row := fun k j : ℕ => if (j:ℝ)+1≤u+k*θ then (1:ℝ) else 0
  have rows : floors n u = ∑ k ∈ range n, ∑ j ∈ range m, row k j := by
    unfold floors
    apply sum_congr rfl
    intro k hk
    have hkn : (k:ℝ)<n := by exact_mod_cast mem_range.mp hk
    exact (count_floor (by positivity) (by linarith [mul_lt_mul_of_pos_right hkn p])).symm
  have col (j : ℕ) (h : j∈range m) :
      (∑ k ∈ range n, row k (m-1-j)) =
      2*(j:ℝ) + (⌊v*(2+θ)+j*θ⌋₊:ℝ) := by
    have hj := mem_range.mp h
    have hj' : (j:ℝ)+1≤m := by exact_mod_cast (show j+1≤m by omega)
    let w := v*(2+θ)+j*θ+↑(2*j : ℕ)
    have heq : w*θ=v+j := by
      unfold w; push_cast
      linear_combination (v+j)*stepSq
    have up : w<(n:ℝ)+1 := by
      apply lt_of_mul_lt_mul_right _ p.le
      rw [heq];linarith
    have pos : 0≤w := by unfold w; positivity
    rw [←sum_range_reflect (fun k => row k (m-1-j)) n]
    calc
      _ = (∑ i ∈ range n, if (i:ℝ)+1≤w then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro i hi
        have hin := mem_range.mp hi
        change row (n-1-i) (m-1-j) = _
        unfold row
        have a : ((m-1-j:ℕ):ℝ)=(m:ℝ)-1-j := by
          rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
        have b : ((n-1-i:ℕ):ℝ)=(n:ℝ)-1-i := by
          rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
        rw [a,b]
        have iff : (m:ℝ)-1-j+1≤u+((n:ℝ)-1-i)*θ ↔ (i:ℝ)+1≤w := by
          constructor
          · intro h
            apply le_of_mul_le_mul_right _ p
            linarith only [h,he,heq]
          · intro h
            linarith only [he,heq,mul_le_mul_of_nonneg_right h p.le]
        simp only [iff]
      _ = _ := by
        rw [count_floor pos up]
        unfold w
        rw [Nat.floor_add_natCast (by positivity)]
        push_cast
        ring
  rw [rows,sum_comm,←sum_range_reflect (fun j => ∑ k ∈ range n, row k j) m]
  rw [sum_congr rfl col,sum_add_distrib,←mul_sum,sum_lin]
  unfold floors
  ring

theorem drift_formula (n : ℕ) {u : ℝ} (hu : 0≤u) :
    drift n u=(n:ℝ)*(u-1/2)+θ*n*(n-1)/2-floors n u := by
  have p := stepBounds.1
  have pt (k : ℕ) :
      Int.fract (u+k*θ)-1/2 = (u-1/2)+θ*k-(⌊u+k*θ⌋₊:ℝ) := by
    unfold Int.fract
    rw [←Int.natCast_floor_eq_floor (by positivity)]
    push_cast
    ring
  unfold drift floors
  simp only [pt,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_lin]
  ring

def correctionTerm (u : ℝ) := θ*(-u^2+u)/2-u^2+3*u/2
theorem reciprocity {u v : ℝ} {n m : ℕ} (hu : 0≤u) (hu' : u<1)
    (hv : 0≤v) (hv' : v<1) (he : u+(n:ℝ)*θ=m+v) :
    drift n u = drift m (v*(2+θ)) + (correctionTerm u - correctionTerm v) := by
  have p := stepBounds.1
  rw [drift_formula n hu,drift_formula m (by positivity),floor_reciprocity hu hu' hv hv' he]
  unfold correctionTerm
  have eq : (m:ℝ)=u+n*θ-v := by linarith
  rw [eq]
  linear_combination -(n:ℝ)*(n*θ+2*u-1)/2 * stepSq

end PathLaw
