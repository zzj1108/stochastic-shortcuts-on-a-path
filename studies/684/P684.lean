import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S684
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

theorem reference (zs pool : List Nat) (block : Nat → Nat)
    (nd : zs.Nodup) (large : pool.length < zs.length)
    (unique : ∀ y ∈ zs, ∀ z ∈ zs, block y = block z → y=z) :
    ¬ (∀ z ∈ zs, block z ∈ pool) := by
  intro h
  have e := packing zs block pool nd h unique
  omega
theorem cancel (a b c : Int) (unit : c=1 ∨ c= -1)
    (law : a*c=b*c) : a=b := by
  rcases unit with h|h <;> simp [h] at law <;> omega
theorem three (a b c : Int)
    (x : a= -b) (y : a= -c) (z : b= -c) : a=0 ∧ b=0 ∧ c=0 := by omega
theorem forced (r q hit lost : Nat)
    (p : 0 < r) (s : 57 ≤ q+1+hit+lost)
    (m : hit ≤ r-1) : 57 ≤ q+r+lost := by omega
#print axioms packing
#print axioms reference
#print axioms cancel
#print axioms three
#print axioms forced
end S684
