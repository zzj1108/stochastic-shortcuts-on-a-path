import Std
namespace Study342
abbrev F := Fin 4
def mul (a b : F) : F :=
  match a.val,b.val with
  | 0,_ | _,0 => 0
  | 1,_ => b
  | _,1 => a
  | 2,2 => 3
  | 3,3 => 2
  | _,_ => 1

def conj (a : F) := mul a a

theorem noZero : ∀ a b : F, (mul a b = 0 ↔ a = 0 ∨ b = 0) := by decide

theorem unitNorm : ∀ a : F, mul a (conj a) = if a = 0 then 0 else 1 := by
  decide

def diag (a : F) : F := if mul a (conj a) = 1 then 0 else 1

theorem defectEdge : ∀ a b : F, mul a (conj b) ≠ 0 ↔ diag a = 0 ∧ diag b = 0 := by
  decide

theorem projector {X Y : Type} (M : X → Y) (T : Y → X) (G : Y → Y)
    (splits : ∀ x, M (T (G (M x))) = M x) (x : X) :
    T (G (M (T (G (M x))))) = T (G (M x)) := by rw [splits]

theorem dimensions (d r n : Nat) (h : r ≤ d) (loss : 2*d ≤ r+n) :
   (r = 6 ∧ n = 11 → d = 6 ∨ d = 7 ∨ d = 8) ∧
   (r = 8 ∧ n = 9 → d = 8) ∧ (r = 9 ∧ n = 9 → d = 9) := by omega

theorem outsideTwice (r a b : Nat) (x : r = 6) (y : a = r+1) (z : b = a+1) :
    b = 8 := by omega

theorem directions : 21*21 = 25+32+128+80+64+96+16 := by decide
#print axioms noZero
#print axioms unitNorm
#print axioms defectEdge
#print axioms projector
#print axioms dimensions
#print axioms outsideTwice
#print axioms directions
end Study342
