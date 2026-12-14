import VariableGap
import RectTable
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Shortcuts.SmallExample
open PathLaw

private theorem add_cap {U : Type} (l : List U) (f g k : U → Nat)
    (h : ∀ x, f x≤g x+k x) : (l.map f).sum≤(l.map g).sum+(l.map k).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := h x
    simp only [List.map_cons,List.sum_cons];omega

variable {n : Nat}
theorem half_shift (hn : n=2858) (d t : Fin n→Fin n→Nat) (K : Nat)
    (h : ∀ i j, d i j≤t i j+K) : total d≤total t+4100000*K := by
  let k := fun i : Fin n => K*(n-i.val)
  have bound : ((List.finRange n).map k).sum≤4100000*K := by
    rw [fin_to_prefix n (fun x => K*(n-x)),prefix_scale]
    have s := stair n
    have p : prefixSum n (fun i=>n-i) ≤4100000 := by
      have z : n*(n+1)=8171022 := by rw [hn]
      omega
    rw [Nat.mul_comm 4100000];exact Nat.mul_le_mul_left _ p
  apply Nat.le_trans _ (Nat.add_le_add_left bound (total t))
  unfold total
  apply add_cap
  intro x
  let g := fun i : Nat=>if i<x.val then 0 else K
  have eq : ((List.finRange n).map (fun y=>g y.val)).sum=k x := by
    rw [fin_to_prefix n g,chunk n x.val 0 (by have := x.isLt;omega) g 0 0 K
      (fun i hi => if_pos hi) (by intros;omega) (by intros;exact if_neg (by omega))]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,k];exact Nat.mul_comm _ _
  rw [←eq];apply add_cap
  intro y
  have z := h x y
  unfold g;split <;> split <;> omega

theorem gain_cap (hn : n=2858) (e f q : Chord n) :
    (profile e f).joint≤chordGain q+4100000*(2*moveCost e q+moveCost f q) := by
  have h := half_shift hn (relax pathDist q.1 q.2) (bothDist e f) (2*moveCost e q+moveCost f q)
    (fun i j=>(compareTwo e f q i j).1)
  change total pathDist-total (bothDist e f) ≤
    (total pathDist-total (relax pathDist q.1 q.2))+_
  omega
#print axioms gain_cap
end Shortcuts.SmallExample
