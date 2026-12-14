import Reduced
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace EndPell
open Pell

private theorem modNorm (z w n : Int) :
    norm z w % n = norm (z%n) (w%n) % n := by
  unfold norm
  rw [Int.sub_emod,Int.sub_emod (z%n*(z%n)),Int.mul_emod z z n,
      Int.mul_emod 2 (w*w) n, Int.mul_emod w w n, Int.mul_emod 2 (w%n*(w%n)) n]

private theorem exclude5 : ∀ i j : Fin 25,
    norm i.val j.val % 25 ≠ 5 ∧ norm i.val j.val % 25 ≠ 20 := by decide +kernel
private theorem exclude3 : ∀ i j : Fin 9,
    norm i.val j.val % 9 ≠ 3 ∧ norm i.val j.val % 9 ≠ 6 := by decide +kernel

theorem no_seventh_level (z w : Int) :
    norm z w ≠ 55 ∧ norm z w ≠ -55 ∧ norm z w ≠ 57 ∧ norm z w ≠ -57 := by
  have u := exclude5 ⟨(z%25).toNat,by omega⟩ ⟨(w%25).toNat,by omega⟩
  have v := exclude3 ⟨(z%9).toNat,by omega⟩ ⟨(w%9).toNat,by omega⟩
  dsimp only at u v
  rw [Int.toNat_of_nonneg (by omega : 0≤z%25),Int.toNat_of_nonneg (by omega : 0≤w%25),←modNorm] at u
  rw [Int.toNat_of_nonneg (by omega : 0≤z%9),Int.toNat_of_nonneg (by omega : 0≤w%9),←modNorm] at v
  omega

theorem first_six (h : Int) (a : 1≤h) (b : h≤6) :
    ∃ z w : Int, 0<z ∧ 0≤w ∧ (norm z w=8*h+1 ∨ norm z w=8*h-1) := by
  have u : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,0,by decide⟩
  · exact ⟨5,2,by decide⟩
  · exact ⟨5,0,by decide⟩
  · exact ⟨7,3,by decide⟩
  · exact ⟨7,2,by decide⟩
  · exact ⟨7,0,by decide⟩
#print axioms no_seventh_level
#print axioms first_six
end EndPell
