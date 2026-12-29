import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S664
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

theorem obstruction (ys pool : List Nat) (w : Nat) (f a : Nat → Nat)
    (nd : ys.Nodup) (mem : ∀ y ∈ ys, f y ∈ pool)
    (u : ∀ y ∈ ys, ∀ z ∈ ys, f y = f z → a y = a z)
    (v : ∀ y ∈ ys, ∀ z ∈ ys, a y = a z → y = z)
    (large : 58 ≤ ys.length+w) (small : pool.length+2 ≤ w)
    (cap : w ≤ 29) : False := by
  have e := packing ys f pool nd mem (fun y h z k t => v y h z k (u y h z k t))
  omega

theorem cross (t e a b : Bool) (eq : (t ^^ e ^^ a) = b)
    (h : t = false) (k : a = false) (l : b = false) : e = false := by
  simpa [h,k,l] using eq
#print axioms packing
#print axioms obstruction
#print axioms cross
end S664
