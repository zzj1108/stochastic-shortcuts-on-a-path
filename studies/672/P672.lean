import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S672
theorem packing (ys : List Nat) (f : Nat → Nat) (pool : List Nat)
    (nd : ys.Nodup) (mem : ∀ y ∈ ys, f y ∈ pool)
    (unique : ∀ y ∈ ys, ∀ z ∈ ys, f y = f z → y = z) :
    ys.length ≤ pool.length := by
  induction ys generalizing pool with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have m := mem x (by simp)
    have sm : ∀ y ∈ t, f y ∈ pool.erase (f x) := by
      intro y hy
      have hy' : y ∈ x::t := by simp [hy]
      have ne : f y ≠ f x := by
        intro a
        have e := unique y hy' x (by simp) a
        exact hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (mem y hy')
    have l := ih _ ht sm (fun y a z b => unique y (by simp [a]) z (by simp [b]))
    rw [List.length_erase_of_mem m] at l
    have pos : 0 < pool.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem three (x y z : Int)
    (a : x = -y) (b : x = -z) (c : y = -z) : x=0 ∧ y=0 ∧ z=0 := by omega
theorem witness (xs : List Int) (h : xs.sum ≠ 0) :
    ∃ a ∈ xs, a ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = 0
    · simp [e] at h
      obtain ⟨a,b,c⟩ := ih h
      exact ⟨a,by simp [b],c⟩
    · exact ⟨x,by simp,e⟩
theorem crossBudget (xs pool : List Nat) (f : Nat → Nat)
    (nd : xs.Nodup) (mem : ∀ x ∈ xs, f x ∈ pool)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (deg : 13 ≤ xs.length) : 13 ≤ pool.length :=
  Nat.le_trans deg (packing xs f pool nd mem unique)
theorem rows (s j b t rank : Nat)
    (a : s+12*j ≤ 2*b) (c : rank ≤ t+j) :
    12*rank+s ≤ 12*t+2*b := by omega
#print axioms packing
#print axioms three
#print axioms witness
#print axioms crossBudget
#print axioms rows
end S672
