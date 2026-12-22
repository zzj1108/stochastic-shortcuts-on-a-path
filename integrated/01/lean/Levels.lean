import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PathLevels

def norm (z w : Int) := z*z - 2*(w*w)
def level (h : Int) : Prop := ∃ z w : Int, norm z w = 8*h - 1 ∨ norm z w = 8*h + 1

theorem six : level 1 ∧ level 2 ∧ level 3 ∧ level 4 ∧ level 5 ∧ level 6 := by
  exact ⟨⟨3,0,by decide⟩,⟨5,2,by decide⟩,⟨5,0,by decide⟩,⟨7,3,by decide⟩,
    ⟨7,2,by decide⟩,⟨7,0,by decide⟩⟩

theorem reduceNorm (z w d : Int) :
    norm z w % d = norm (z % d) (w % d) % d := by
  unfold norm
  rw [Int.sub_emod,Int.mul_emod z z,Int.mul_emod 2 (w*w), Int.mul_emod w w]
  conv => rhs; rw [Int.sub_emod, Int.mul_emod 2, Int.mul_emod (z%d) (z%d), Int.mul_emod (w%d) (w%d)]
  simp only [Int.emod_emod]

theorem no55 (a b : Fin 25) : norm a.val b.val % 25 ≠ 55 % 25 := by
  revert a b
  decide +kernel

theorem no57 (a b : Fin 9) : norm a.val b.val % 9 ≠ 57 % 9 := by
  revert a b
  decide +kernel

theorem seven : ¬ level 7 := by
  rintro ⟨z,w,h|h⟩
  · let a : Fin 25 := ⟨(z%25).toNat, by omega⟩
    let b : Fin 25 := ⟨(w%25).toNat, by omega⟩
    apply no55 a b
    have ha : (a.val : Int) = z%25 := by dsimp [a]; omega
    have hb : (b.val : Int) = w%25 := by dsimp [b]; omega
    rw [ha, hb, ← reduceNorm, h]; decide
  · let a : Fin 9 := ⟨(z%9).toNat, by omega⟩
    let b : Fin 9 := ⟨(w%9).toNat, by omega⟩
    apply no57 a b
    have ha : (a.val : Int) = z%9 := by dsimp [a]; omega
    have hb : (b.val : Int) = w%9 := by dsimp [b]; omega
    rw [ha, hb, ← reduceNorm, h]; decide

#print axioms six
#print axioms seven
end PathLevels
