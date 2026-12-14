import Rotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter Topology
namespace PathLaw
local notation "θ" => stepSize
private theorem reduce_phase (u : ℝ) (n : ℕ) : drift n (Int.fract u)=drift n u := by
  unfold drift
  refine sum_congr rfl (fun i _ => ?_)
  rw [show Int.fract u+i*θ=u+i*θ-↑⌊u⌋ by unfold Int.fract; ring,Int.fract_sub_intCast]

private theorem corr_bound {u : ℝ} (h : 0≤u) (g : u<1) : |correctionTerm u|≤4 := by
  have a : 0≤ -u^2+u := by nlinarith
  have b : -u^2+u≤1 := by nlinarith
  have c := mul_nonneg stepBounds.1.le a
  have d := mul_le_mul stepBounds.2.le b a (by norm_num)
  unfold correctionTerm
  rw [abs_le]
  constructor <;> nlinarith

theorem drift_bound (k n : ℕ) (u : ℝ) (h : n≤2^k) : |drift n u|≤8*k+1 := by
  induction k generalizing n u with
  | zero =>
    rw [pow_zero] at h
    have a : n=0 ∨ n=1 := by omega
    rcases a with rfl|rfl
    · simp [drift]
    · simp [drift]
      rw [abs_le]
      constructor <;> linarith [Int.fract_nonneg u,Int.fract_lt_one u]
  | succ k ih =>
    let v := Int.fract u
    let y := v+n*θ
    let m := ⌊y⌋₊
    let z := y-m
    have v0 : 0≤v := Int.fract_nonneg _
    have v1 : v<1 := Int.fract_lt_one _
    have y0 : 0≤y := by have := stepBounds.1; unfold y; positivity
    have z0 : 0≤z := sub_nonneg.mpr (Nat.floor_le y0)
    have z1 : z<1 := by unfold z m;linarith [Nat.lt_floor_add_one y]
    have eq : v+n*θ=(m:ℝ)+z := by dsimp [z,y];ring
    have cap : m≤2^k := by
      rw [pow_succ] at h
      have cn : (n:ℝ)≤↑(2^k:ℕ)*2 := by exact_mod_cast h
      have cm : (m:ℝ)<↑(2^k:ℕ)+1 := by
        linarith only [cn,v1,eq,z0,mul_le_mul_of_nonneg_left stepBounds.2.le (Nat.cast_nonneg n)]
      exact Nat.le_of_lt_succ (by exact_mod_cast cm)
    rw [←reduce_phase u,reciprocity v0 v1 z0 z1 eq]
    have q := ih m (z*(2+θ)) cap
    push_cast
    exact (abs_add_le _ _).trans (by linarith [abs_sub (correctionTerm v) (correctionTerm z),corr_bound v0 v1,corr_bound z0 z1])

def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
def hits (n : ℕ) (u b : ℝ) : ℝ := ∑ i ∈ range n, ind (Int.fract (u+i*θ)<b)

theorem digit (u b : ℝ) (hb : 0≤b) (hb' : b≤1) :
    ind (Int.fract u<b) = Int.fract (u-b)-Int.fract u+b := by
  have a := Int.fract_nonneg u
  have c := Int.fract_lt_one u
  unfold ind
  split
  · rename_i h
    have eq : Int.fract (u-b)=Int.fract u-b+1 := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith,by linarith,⌊u⌋-1,?_⟩
      unfold Int.fract;push_cast;ring
    linarith
  · rename_i h
    have eq : Int.fract (u-b)=Int.fract u-b := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith,by linarith,⌊u⌋,?_⟩
      unfold Int.fract;ring
    linarith

theorem hit_identity (n : ℕ) (u b : ℝ) (hb : 0≤b) (hb' : b≤1) :
    hits n u b-n*b=drift n (u-b)-drift n u := by
  have e (i : ℕ) : ind (Int.fract (u+i*θ)<b)=
      (Int.fract (u-b+i*θ)-1/2)-(Int.fract (u+i*θ)-1/2)+b := by
    rw [digit _ b hb hb',show u+i*θ-b=u-b+i*θ by ring];ring
  unfold hits drift
  simp only [e,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

theorem discrepancy (k n : ℕ) (hn : n≤2^k) (u b : ℝ) (hb : 0≤b) (hb' : b≤1) :
    |hits n u b-n*b|≤16*k+2 := by
  rw [hit_identity n u b hb hb']
  refine (abs_sub _ _).trans ?_
  linarith [drift_bound k n (u-b) hn,drift_bound k n u hn]
#print axioms discrepancy
end PathLaw
