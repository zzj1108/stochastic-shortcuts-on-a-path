import Quad
import Shortcuts
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Shortcuts
abbrev Layout (k : ℕ) := Fin k → Edge
abbrev Plan (n k : ℕ) := Fin k → Chord n
variable {n k : ℕ}

def box (k : ℕ) : Set (Layout k) :=
  Set.Icc (fun _=>(0,0)) (fun _=>(1,1)) ∩ {u | ∀ i, (u i).1≤(u i).2}

theorem compact_box (k : ℕ) : IsCompact (box k) := by
  apply isCompact_Icc.inter_right
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i=>isClosed_le (continuous_apply i).fst (continuous_apply i).snd

theorem origin (k : ℕ) : (fun _ => ((0,0):Edge)) ∈ box k :=
  ⟨⟨le_rfl,fun _=>⟨zero_le_one,zero_le_one⟩⟩,fun _=>le_rfl⟩

def Legal (v : Plan n k) := Function.Injective v ∧ ∀ i, (v i).1.val + 1 < (v i).2.val
def draw (v : Plan n k) : Layout k :=
  fun i=>(pt n (v i).1.val, pt n (v i).2.val)

theorem drawn {v : Plan n k} (h : Legal v) : draw v ∈ box k := by
  have upper (x : Fin n) : pt n x.val ≤ 1 := by
    have a : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
    exact (div_le_one a).mpr (by exact_mod_cast x.isLt.le)
  refine ⟨⟨fun i=>⟨?_,?_⟩,fun i=>⟨upper _,upper _⟩⟩,fun i=>?_⟩
  · simp [draw,pt]; positivity
  · simp [draw,pt]; positivity
  · have a : (v i).1.val ≤ (v i).2.val := by have := h.2 i;omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast a) (Nat.cast_nonneg _)

def adj (v : Plan n k) : List (Fin k) → Fin n → Fin n → Prop
  | [] => PathAdj
  | i::s => addEdge (adj v s) (v i).1 (v i).2

def hops (v : Plan n k) : List (Fin k) → Fin n → Fin n → ℕ
  | [] => pathDist
  | i::s => relax (hops v s) (v i).1 (v i).2

theorem graph (v : Plan n k) (s : List (Fin k)) : ExactMetric (adj v s) (hops v s) := by
  induction s with
  | nil => exact pathExact n
  | cons i s ih => exact insertExact ih _ _

theorem scale (v : Plan n k) (s : List (Fin k)) (x y : Fin n) :
    metric (draw v) (1/n) s (pt n x.val) (pt n y.val) = (hops v s x y:ℝ)/n := by
  induction s generalizing x y with
  | nil =>
    simp only [metric,base,pt,hops,pathDist,← sub_div,abs_div, Nat.abs_cast]
    rcases le_total x.val y.val with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
        (sub_nonneg.mpr (by exact_mod_cast h))]
  | cons i s ih =>
    simp only [metric,ins,draw,hops,relax,Nat.cast_min,Nat.cast_add,Nat.cast_one]
    simp only [draw] at ih
    simp only [ih,← add_div,min_div_div_right (Nat.cast_nonneg (α:=ℝ) n)]

theorem sampled (n : ℕ) (f : ℝ → ℝ) :
    avg n f=(∑ x : Fin n, f (pt n x.val))/(n:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>f (pt n i))]
  rfl

theorem ordered_sum (v : Plan n k) (s : List (Fin k)) :
    square n (metric (draw v) (1/n) s) =
      (∑ x : Fin n, ∑ y : Fin n, (hops v s x y:ℝ))/(n:ℝ)^3 := by
  unfold square
  simp only [sampled,scale,← Finset.sum_div]
  rw [div_div,div_div]
  ring
#print axioms compact_box
#print axioms graph
#print axioms ordered_sum
end
end LimitPath
